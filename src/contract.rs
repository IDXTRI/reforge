//! What a C signature does not say: how long a buffer is, and which numbers make sense.
//! Written in a comment above the function, for example `reforge: a[n] s:str x:0..10`.

use crate::cast::*;
use crate::plan::{FnPlan, Ptr};
use serde::{Deserialize, Serialize};

/// A length: a sum of `factor * param * param ...`. A text parameter counts as its length.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Len(pub Vec<(i128, Vec<usize>)>);

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Leaf {
    pub at: usize,
    pub ty: Ty,
    pub lo: i128,
    pub hi: i128,
    pub name: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Kind {
    Num { ty: Ty, lo: i128, hi: i128 },
    Buf { len: Len, size: usize, leaves: Vec<Leaf>, null: bool },
    Text { signed: bool, null: bool },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    pub kind: Kind,
}

/// The `reforge:` words in the comment right above line `line` (1-based).
pub fn comment_above(src: &str, line: u32) -> Option<String> {
    let before: Vec<&str> = src.lines().take(line as usize - 1).collect();
    let before = before.join("\n");
    let t = before.trim_end();
    let comment = if t.ends_with("*/") {
        &t[t.rfind("/*")?..t.len() - 2]
    } else {
        let last = t.lines().last()?;
        last.trim_start().strip_prefix("//")?
    };
    Some(comment.split("reforge:").nth(1)?.trim().to_string())
}

fn range(s: &str) -> Option<(i128, i128)> {
    let (a, b) = s.split_once("..")?;
    Some((a.parse().ok()?, b.parse().ok()?))
}

fn bounds(t: &Ty) -> (i128, i128) {
    match t {
        Ty::Int(i) => (i.min(), i.max()),
        _ => (0, 1),
    }
}

fn leaves(t: &Ty, at: usize, name: &str, structs: &[StructDef], out: &mut Vec<Leaf>) {
    match t {
        Ty::Array(e, n) => {
            let s = layout(e, structs).map_or(0, |l| l.0);
            (0..*n).for_each(|i| leaves(e, at + i * s, &format!("{name}[{i}]"), structs, out));
        }
        Ty::Struct(s) => {
            let Some(d) = structs.iter().find(|d| &d.name == s) else { return };
            let mut off = 0usize;
            for f in &d.fields {
                let Some((s, a)) = layout(&f.ty, structs) else { return };
                off = off.div_ceil(a) * a;
                let dot = if name.is_empty() { String::new() } else { format!("{name}.") };
                leaves(&f.ty, at + off, &format!("{dot}{}", f.name), structs, out);
                off += s;
            }
        }
        t => {
            let (lo, hi) = bounds(t);
            out.push(Leaf { at, ty: t.clone(), lo, hi, name: name.into() })
        }
    }
}

fn parse_len(s: &str, names: &[&str]) -> Option<Len> {
    let mut v = vec![];
    for term in s.split('+') {
        let (mut k, mut p) = (1i128, vec![]);
        for x in term.split('*') {
            match x.trim().parse::<i128>() {
                Ok(n) => k *= n,
                Err(_) => p.push(names.iter().position(|n| *n == x.trim())?),
            }
        }
        v.push((k, p));
    }
    Some(Len(v))
}

/// Combines the comment, the plan and a few safe guesses. The error says what to add.
pub fn params(
    params: &[(String, Ty)],
    ids: &[DeclId],
    plan: Option<&FnPlan>,
    words: &str,
    structs: &[StructDef],
) -> Result<Vec<Param>, String> {
    let names: Vec<&str> = params.iter().map(|p| p.0.as_str()).collect();
    let mut out: Vec<Param> = vec![];
    if params.len() > 12 {
        return Err("more than 12 parameters".into());
    }
    let words: Vec<&str> = words.split_whitespace().collect();
    for (i, (name, ty)) in params.iter().enumerate() {
        let after = |sep: &str| {
            words.iter().filter_map(|w| w.strip_prefix(name.as_str())?.strip_prefix(sep)).collect::<Vec<_>>()
        };
        let kind = match ty {
            Ty::Bool | Ty::Int(_) => {
                let (lo, hi) = after(":").iter().find_map(|w| range(w)).unwrap_or(bounds(ty));
                Kind::Num { ty: ty.clone(), lo, hi }
            }
            Ty::Struct(_) => return Err(format!("`{name}` is a whole struct, passed by value")),
            Ty::Ptr(e) => {
                let ptr = ids.get(i).and_then(|id| plan?.ptrs.get(id));
                let null = after(":").contains(&"null") || matches!(ptr, Some(Ptr::Param { nullable: true, .. }));
                let one_byte = e.int().is_some_and(|i| i.bits == 8);
                let next_len = params.get(i + 1).is_some_and(|p| p.1.int().is_some_and(|i| i.bits >= 32));
                let single = matches!(ptr, Some(Ptr::Param { slice: false, .. }));
                let len = if let Some(w) = after("[").first() {
                    let w = w.strip_suffix(']').unwrap_or(w);
                    parse_len(w, &names).ok_or(format!("cannot read the length `{w}` of `{name}`"))?
                } else if after(":").contains(&"str") {
                    if !one_byte {
                        return Err(format!("`{name}` is marked as text but is not made of characters"));
                    }
                    out.push(Param { name: name.clone(), kind: Kind::Text { signed: e.int().unwrap().signed, null } });
                    continue;
                } else if single {
                    Len(vec![(1, vec![])])
                } else if next_len {
                    Len(vec![(1, vec![i + 1])])
                } else {
                    return Err(format!(
                        "nothing says how long `{name}` is; add for example `reforge: {name}[n]` above it"
                    ));
                };
                let Some((size, _)) = layout(e, structs) else {
                    return Err(format!("`{name}` points to data of unknown size"));
                };
                let mut l = vec![];
                leaves(e, 0, "", structs, &mut l);
                for leaf in &mut l {
                    let plain: String = leaf.name.split('[').next().unwrap_or("").into();
                    if let Some(r) =
                        after(".").iter().find_map(|w| range(w.strip_prefix(plain.as_str())?.strip_prefix(':')?))
                    {
                        (leaf.lo, leaf.hi) = r;
                    }
                }
                Kind::Buf { len, size, leaves: l, null }
            }
            _ => return Err(format!("`{name}` has a type the tester cannot make")),
        };
        out.push(Param { name: name.clone(), kind });
    }
    // Lengths must not depend on another buffer's length.
    Ok(out)
}

/// The contract in words, for the report.
pub fn explain(ps: &[Param]) -> Vec<String> {
    let mut v = vec![];
    for p in ps {
        match &p.kind {
            Kind::Num { ty, lo, hi } if (*lo, *hi) != bounds(ty) => {
                v.push(format!("{} is between {lo} and {hi}", p.name))
            }
            Kind::Num { .. } => {}
            Kind::Text { null, .. } => {
                v.push(format!("{} is text that ends with a zero{}", p.name, if *null { ", or NULL" } else { "" }))
            }
            Kind::Buf { len, null, leaves, .. } => {
                let l: Vec<String> = len
                    .0
                    .iter()
                    .map(|(k, xs)| {
                        let mut w: Vec<String> = xs.iter().map(|x| ps[*x].name.clone()).collect();
                        if *k != 1 || w.is_empty() {
                            w.push(k.to_string());
                        }
                        w.join(" x ")
                    })
                    .collect();
                let l = l.join(" + ");
                let n = if *null { ", or is NULL" } else { "" };
                v.push(if l == "1" {
                    format!("{} points to one element{n}", p.name)
                } else {
                    format!("{} holds {l} elements{n}", p.name)
                });
                let mut done = vec![];
                for f in leaves.iter().filter(|f| (f.lo, f.hi) != bounds(&f.ty)) {
                    let f_name = f.name.split('[').next().unwrap_or("");
                    if !done.contains(&f_name) {
                        done.push(f_name);
                        v.push(format!("{}.{f_name} is between {} and {}", p.name, f.lo, f.hi));
                    }
                }
            }
        }
    }
    v
}
