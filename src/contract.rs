//! What a C signature does not say: how long a buffer is, and which numbers make sense.
//! Written in a comment above the function, for example `reforge: a[n] s:str x:0..10`.

use crate::cast::*;
use crate::plan::{FnPlan, Ptr};
use serde::{Deserialize, Serialize};

/// A length: a sum of `factor * param * param ...`. A text parameter counts as its length.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Len(pub Vec<(i128, Vec<Size>)>);

/// A number that a length depends on.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub enum Size {
    Param(usize),
    /// A field of what a parameter points to: `b.len`.
    Field(usize, usize),
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Leaf {
    pub at: usize,
    pub ty: Ty,
    pub lo: i128,
    pub hi: i128,
    pub name: String,
    /// For a pointer: which buffer it leads into. Otherwise it is NULL in every test.
    pub to: Option<usize>,
    /// For a pointer: what lies behind it, as a place in the list of shapes.
    pub points: Option<usize>,
}

/// One element of memory that is found by following a pointer.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Shape {
    pub size: usize,
    pub leaves: Vec<Leaf>,
}

/// Stands for "any" as the bounds of a floating-point number.
const ANY: i128 = 1 << 100;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Kind {
    Num {
        ty: Ty,
        lo: i128,
        hi: i128,
    },
    /// `linked`: as many elements as the test likes, joined through their own pointers.
    Buf {
        len: Len,
        size: usize,
        leaves: Vec<Leaf>,
        null: bool,
        linked: bool,
    },
    Text {
        signed: bool,
        null: bool,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    /// Not an argument itself: memory that a field of another one points to.
    pub inner: bool,
    /// Not an argument either, but a global variable: its place in the list.
    pub global: Option<usize>,
    /// Memory for a struct that the function returns. What it holds before the call means nothing.
    pub output: bool,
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

pub fn bounds(t: &Ty) -> (i128, i128) {
    match t {
        Ty::Int(i) => (i.min(), i.max()),
        Ty::Float(_) => (-ANY, ANY),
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
            if d.union {
                // Which part is in use is not known, so it is a row of bytes, unless one part
                // is a pointer: no byte pattern is a sensible address.
                let mut parts = vec![];
                d.fields.iter().for_each(|f| leaves(&f.ty, 0, "", structs, &mut parts));
                let byte = Ty::Int(IntTy::new(8, false));
                let bad = parts.iter().any(|l| l.ty.is_ptr() || l.ty == Ty::Void || l.ty == Ty::Bool);
                let n = if bad { 1 } else { layout(t, structs).map_or(0, |l| l.0) };
                for i in 0..n {
                    let ty = if bad { Ty::Void } else { byte.clone() };
                    let name = format!("{name}[{i}]");
                    out.push(Leaf { at: at + i, ty, lo: 0, hi: 255, name, to: None, points: None });
                }
                return;
            }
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
            out.push(Leaf { at, ty: t.clone(), lo, hi, name: name.into(), to: None, points: None })
        }
    }
}

pub fn parse_len(s: &str, names: &[&str], done: &[Param]) -> Option<Len> {
    let size = |x: &str| match x.split_once('.') {
        None => names.iter().position(|n| *n == x).map(Size::Param),
        Some((p, f)) => {
            let p = names.iter().position(|n| *n == p)?;
            let Kind::Buf { leaves, .. } = &done.get(p)?.kind else { return None };
            Some(Size::Field(p, leaves.iter().position(|l| l.name == f && l.ty.int().is_some())?))
        }
    };
    let mut v = vec![];
    for term in s.split('+') {
        let (mut k, mut p) = (1i128, vec![]);
        for x in term.split('*') {
            match x.trim().parse::<i128>() {
                Ok(n) => k *= n,
                Err(_) => p.push(size(x.trim())?),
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
            Ty::Bool | Ty::Int(_) | Ty::Float(_) => {
                let (lo, hi) = after(":").iter().find_map(|w| range(w)).unwrap_or(bounds(ty));
                Kind::Num { ty: ty.clone(), lo, hi }
            }
            Ty::Struct(_) => return Err(format!("`{name}` is a whole struct, passed by value")),
            Ty::Ptr(e) => {
                // With a length, a `void *` leads to that many bytes.
                let bytes = Box::new(Ty::Int(IntTy::new(8, false)));
                let e = if **e == Ty::Void && !after("[").is_empty() { &bytes } else { e };
                let ptr = ids.get(i).and_then(|id| plan?.ptrs.get(id));
                let null = after(":").contains(&"null") || matches!(ptr, Some(Ptr::Param { nullable: true, .. }));
                let one_byte = e.int().is_some_and(|i| i.bits == 8);
                let next_len = params.get(i + 1).is_some_and(|p| p.1.int().is_some_and(|i| i.bits >= 32));
                let single = matches!(ptr, Some(Ptr::Param { slice: false, .. }));
                let itself = |t: &Ty| matches!(t, Ty::Ptr(x) if x == e);
                let fields = |s: &String| structs.iter().find(|d| &d.name == s).map(|d| &d.fields);
                let joined =
                    matches!(&**e, Ty::Struct(s) if fields(s).is_some_and(|f| f.iter().any(|f| itself(&f.ty))));
                let linked = joined && after("[").is_empty();
                let len = if linked {
                    Len(vec![])
                } else if let Some(w) = after("[").first() {
                    let w = w.strip_suffix(']').unwrap_or(w);
                    parse_len(w, &names, &out).ok_or(format!("cannot read the length `{w}` of `{name}`"))?
                } else if after(":").contains(&"str") {
                    if !one_byte {
                        return Err(format!("`{name}` is marked as text but is not made of characters"));
                    }
                    let kind = Kind::Text { signed: e.int().unwrap().signed, null };
                    out.push(Param { name: name.clone(), inner: false, global: None, output: false, kind });
                    continue;
                } else if single {
                    Len(vec![(1, vec![])])
                } else if next_len {
                    Len(vec![(1, vec![Size::Param(i + 1)])])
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
                    if linked && itself(&leaf.ty) {
                        leaf.to = Some(i);
                    }
                    let plain: String = leaf.name.split('[').next().unwrap_or("").into();
                    if let Some(r) =
                        after(".").iter().find_map(|w| range(w.strip_prefix(plain.as_str())?.strip_prefix(':')?))
                    {
                        (leaf.lo, leaf.hi) = r;
                    }
                }
                Kind::Buf { len, size, leaves: l, null, linked }
            }
            _ => return Err(format!("`{name}` has a type the tester cannot make")),
        };
        out.push(Param { name: name.clone(), inner: false, global: None, output: false, kind });
    }
    // `b.data[b.len]`, `b.name:str`: memory behind a pointer field.
    for i in 0..params.len() {
        let Kind::Buf { leaves: all, linked: false, .. } = &out[i].kind else { continue };
        for (k, leaf) in all.clone().iter().enumerate() {
            let Ty::Ptr(e) = &leaf.ty else { continue };
            let name = format!("{}.{}", names[i], leaf.name);
            let one_byte = e.int().is_some_and(|i| i.bits == 8);
            let rest: Vec<&str> = words.iter().filter_map(|w| w.strip_prefix(name.as_str())).collect();
            let kind = if one_byte && rest.contains(&":str") {
                Kind::Text { signed: e.int().unwrap().signed, null: false }
            } else if let Some(w) = rest.iter().find_map(|w| w.strip_prefix('[')?.strip_suffix(']')) {
                let len = parse_len(w, &names, &out).ok_or(format!("cannot read the length `{w}` of `{name}`"))?;
                let Some((size, _)) = layout(e, structs) else {
                    return Err(format!("`{name}` points to data of unknown size"));
                };
                let mut l = vec![];
                leaves(e, 0, "", structs, &mut l);
                Kind::Buf { len, size, leaves: l, null: false, linked: false }
            } else {
                continue;
            };
            let at = out.len();
            if let Kind::Buf { leaves, .. } = &mut out[i].kind {
                leaves[k].to = Some(at);
            }
            out.push(Param { name, inner: true, global: None, output: false, kind });
        }
    }
    if out.len() > 16 {
        return Err("more than 16 pieces of memory".into());
    }
    Ok(out)
}

/// Adds the global variables a function uses, as memory that is filled in before each call.
pub fn globals(ps: &mut Vec<Param>, all: &[(usize, &Var)], words: &str, structs: &[StructDef]) -> Result<(), String> {
    for (i, g) in all {
        let Some((size, _)) = layout(&g.ty, structs) else { return Err(format!("`{}` has an unknown size", g.name)) };
        let mut l = vec![];
        leaves(&g.ty, 0, "", structs, &mut l);
        if let (Some(e), true) = (&g.init, l.iter().any(|l| l.ty.is_ptr())) {
            if crate::plan::root(e) != crate::plan::Root::Null {
                return Err(format!("the global variable `{}` starts as a pointer to something", g.name));
            }
        }
        let limits = words.split_whitespace().find_map(|w| range(w.strip_prefix(g.name.as_str())?.strip_prefix(':')?));
        if let (Some((lo, hi)), [one]) = (limits, l.as_mut_slice()) {
            (one.lo, one.hi) = (lo, hi);
        }
        let kind = Kind::Buf { len: Len(vec![(1, vec![])]), size, leaves: l, null: false, linked: false };
        ps.push(Param { name: g.name.clone(), inner: true, global: Some(*i), output: false, kind });
    }
    if ps.len() > 16 {
        return Err("more than 16 pieces of memory".into());
    }
    Ok(())
}

/// Describes everything that can be reached by following pointers. Returns the shapes, and
/// which of them the function's result points to.
pub fn shapes(ps: &mut [Param], ret: &Ty, structs: &[StructDef]) -> Result<(Vec<Shape>, Option<usize>), String> {
    fn of(t: &Ty, structs: &[StructDef], known: &mut Vec<Ty>, out: &mut Vec<Shape>) -> Option<usize> {
        let to = t.pointee()?;
        if let Some(i) = known.iter().position(|k| k == to) {
            return Some(i);
        }
        let (size, _) = layout(to, structs)?;
        let mut l = vec![];
        leaves(to, 0, "", structs, &mut l);
        let i = out.len();
        known.push(to.clone());
        out.push(Shape { size, leaves: vec![] });
        for x in l.iter_mut().filter(|x| x.ty.is_ptr()) {
            x.points = of(&x.ty, structs, known, out);
        }
        out[i].leaves = l;
        Some(i)
    }
    let (mut known, mut out) = (vec![], vec![]);
    for p in ps.iter_mut() {
        if let Kind::Buf { leaves, .. } = &mut p.kind {
            for l in leaves.iter_mut().filter(|l| l.ty.is_ptr()) {
                l.points = of(&l.ty, structs, &mut known, &mut out);
            }
        }
    }
    let ret = of(ret, structs, &mut known, &mut out);
    let used = ps.iter().filter_map(|p| if let Kind::Buf { leaves, .. } = &p.kind { Some(leaves) } else { None });
    if used.chain(out.iter().map(|s| &s.leaves)).flatten().any(|l| l.ty == Ty::Void) {
        return Err("a union that may hold a pointer: only the program knows when".into());
    }
    Ok((out, ret))
}

/// The contract in words, for the report.
pub fn explain(ps: &[Param]) -> Vec<String> {
    let mut v = vec![];
    for p in ps.iter().filter(|p| !p.output) {
        if let (Some(_), Kind::Buf { leaves, .. }) = (p.global, &p.kind) {
            v.push(match leaves.as_slice() {
                [l] if l.ty.is_ptr() => format!("the global {} starts as NULL", p.name),
                [l] if (l.lo, l.hi) != bounds(&l.ty) => {
                    format!("the global {} starts between {} and {}", p.name, l.lo, l.hi)
                }
                _ => format!("the global {} may hold anything at the start", p.name),
            });
            continue;
        }
        match &p.kind {
            Kind::Num { ty, lo, hi } if (*lo, *hi) != bounds(ty) => {
                v.push(format!("{} is between {lo} and {hi}", p.name))
            }
            Kind::Num { .. } => {}
            Kind::Text { null, .. } => {
                v.push(format!("{} is text that ends with a zero{}", p.name, if *null { ", or NULL" } else { "" }))
            }
            Kind::Buf { len, null, leaves, linked, .. } => {
                let l: Vec<String> = len
                    .0
                    .iter()
                    .map(|(k, xs)| {
                        let mut w: Vec<String> = xs
                            .iter()
                            .map(|x| match x {
                                Size::Param(x) => ps[*x].name.clone(),
                                Size::Field(x, k) => match &ps[*x].kind {
                                    Kind::Buf { leaves, .. } => format!("{}.{}", ps[*x].name, leaves[*k].name),
                                    _ => "?".into(),
                                },
                            })
                            .collect();
                        if *k != 1 || w.is_empty() {
                            w.push(k.to_string());
                        }
                        w.join(" x ")
                    })
                    .collect();
                let l = l.join(" + ");
                let n = if *null { ", or is NULL" } else { "" };
                let ways = leaves.iter().filter(|l| l.to.is_some()).count();
                v.push(if *linked && ways == 1 {
                    format!("{} is a list that ends, or NULL", p.name)
                } else if *linked {
                    format!("{} is a tree without loops or shared parts, or NULL", p.name)
                } else if l == "1" {
                    format!("{} points to one element{n}", p.name)
                } else {
                    format!("{} holds {l} elements{n}", p.name)
                });
                for f in leaves.iter().filter(|f| f.ty.is_ptr() && f.to.is_none()) {
                    v.push(format!("{}.{} is NULL", p.name, f.name));
                }
                let mut done = vec![];
                for f in leaves.iter().filter(|f| !f.ty.is_ptr() && (f.lo, f.hi) != bounds(&f.ty)) {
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
