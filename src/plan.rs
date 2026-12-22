//! Decides, before any Rust is written, what every C pointer really is:
//! a slice, a reference, a position inside a slice, or an owned `Vec`.
//! A pointer that is none of these sends the function to the `unsafe` tier.

use crate::cast::*;
use crate::contract::{parse_len, Len, Size};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Root {
    Var(DeclId),
    /// An array that lives inside something else, such as `s->items`.
    Place,
    /// `&x`
    Addr,
    Heap,
    Null,
    Str,
    Bits,
    Many,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ptr {
    /// A parameter; `slice` if it is indexed or moved, otherwise one element.
    Param { slice: bool, moved: bool, nullable: bool },
    /// A local pointer that always points into the same thing: becomes an index.
    Cursor(DeclId),
    /// Memory from `malloc`: becomes a `Vec`.
    Owner { moved: bool },
    /// A row of a constant table: stays a reference.
    Row,
}

/// What a returned pointer really is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetPtr {
    /// The rest of a buffer that was passed in.
    Rest(DeclId),
    /// A text that is written in the program.
    Text,
    /// New memory, now owned by the caller.
    Made,
}

#[derive(Clone, Debug, Default)]
pub struct FnPlan {
    /// Why this function needs `unsafe`, if it does.
    pub raw: Option<Refusal>,
    pub ptrs: HashMap<DeclId, Ptr>,
    /// Everything written to, directly or through a pointer.
    pub written: HashSet<DeclId>,
    pub addr_taken: HashSet<DeclId>,
    /// How many leading statements hold `if (p == NULL) return ...;` checks.
    pub guards: usize,
    /// For a function that returns a pointer: what it is, and whether it may be NULL.
    pub ret: Option<(RetPtr, bool)>,
}

pub fn strip(e: &Expr) -> &Expr {
    match &e.k {
        Ek::Cast(CastKind::PtrSame, x) => strip(x),
        _ => e,
    }
}

pub fn root(e: &Expr) -> Root {
    match &strip(e).k {
        Ek::Var(id, _) => Root::Var(*id),
        Ek::Cast(CastKind::Decay, a) => match &a.k {
            Ek::Var(id, _) => Root::Var(*id),
            Ek::Str(_) => Root::Str,
            _ => Root::Place,
        },
        Ek::Cast(CastKind::Null, _) => Root::Null,
        Ek::Cast(CastKind::PtrBits, a) => match root(a) {
            Root::Heap => Root::Heap,
            Root::Null => Root::Null,
            _ => Root::Bits,
        },
        Ek::Bin(BinOp::Add | BinOp::Sub, a, b) => root(if a.ty.is_ptr() { a } else { b }),
        Ek::Bin(BinOp::Comma, _, b) => root(b),
        Ek::IncDec { e, .. } => root(e),
        Ek::Assign(l, _) | Ek::OpAssign { l, .. } => root(l),
        Ek::Cond(_, a, b) => {
            let (a, b) = (root(a), root(b));
            if a == b {
                a
            } else {
                Root::Many
            }
        }
        Ek::Un(UnOp::Addr, x) => match &x.k {
            Ek::Index(b, _) => root(b),
            Ek::Un(UnOp::Deref, p) => root(p),
            _ => Root::Addr,
        },
        Ek::Call(f, _) if f == "malloc" || f == "calloc" => Root::Heap,
        _ => Root::Many,
    }
}

/// The variable that owns the memory an lvalue refers to.
pub fn owner(e: &Expr) -> Option<DeclId> {
    match &e.k {
        Ek::Var(id, _) => Some(*id),
        Ek::Index(b, _) | Ek::Un(UnOp::Deref, b) | Ek::Member { base: b, arrow: true, .. } => ptr_owner(b),
        Ek::Member { base, .. } => owner(base),
        _ => None,
    }
}

pub fn ptr_owner(e: &Expr) -> Option<DeclId> {
    match &strip(e).k {
        Ek::Cast(CastKind::Decay, a) => owner(a),
        Ek::Cast(CastKind::PtrBits, a) => ptr_owner(a),
        Ek::Un(UnOp::Addr, x) => owner(x),
        Ek::Bin(BinOp::Add | BinOp::Sub, a, b) => ptr_owner(if a.ty.is_ptr() { a } else { b }),
        Ek::Cond(_, a, _) => ptr_owner(a),
        _ => match root(e) {
            Root::Var(id) => Some(id),
            _ => None,
        },
    }
}

/// `p == NULL`, `!p` (true) or `p != NULL`, `p` (false).
pub fn null_test(e: &Expr) -> Option<(&Expr, bool)> {
    match &e.k {
        Ek::Un(UnOp::LNot, p) => {
            if p.ty.is_ptr() {
                Some((strip(p), true))
            } else {
                null_test(p).map(|(p, b)| (p, !b))
            }
        }
        Ek::Bin(op @ (BinOp::Eq | BinOp::Ne), a, b) if a.ty.is_ptr() => {
            let eq = *op == BinOp::Eq;
            if root(b) == Root::Null {
                Some((strip(a), eq))
            } else if root(a) == Root::Null {
                Some((strip(b), eq))
            } else {
                None
            }
        }
        Ek::Cast(CastKind::ToBool, p) if p.ty.is_ptr() => Some((strip(p), false)),
        _ if e.ty.is_ptr() => Some((strip(e), false)),
        _ => None,
    }
}

/// `a || b || c` as a list.
pub fn or_list(e: &Expr) -> Vec<&Expr> {
    match &e.k {
        Ek::Bin(BinOp::LOr, a, b) => [or_list(a), or_list(b)].concat(),
        _ => vec![e],
    }
}

/// `if (p == NULL || ...) return <constant>;`
pub fn guard(s: &Stmt) -> Option<(Vec<&Expr>, Option<&Expr>)> {
    let Sk::If(c, then, None) = &s.k else { return None };
    let ret = match &then.k {
        Sk::Return(e) => e,
        Sk::Block(b) => match b.as_slice() {
            [Stmt { k: Sk::Return(e), .. }] => e,
            _ => return None,
        },
        _ => return None,
    };
    let mut plain = true;
    if let Some(e) = ret {
        walk_expr(e, &mut |e| {
            plain &= matches!(
                e.k,
                Ek::Int(_)
                    | Ek::Char(_)
                    | Ek::Un(UnOp::Neg, _)
                    | Ek::Cast(CastKind::Int | CastKind::Null | CastKind::PtrBits, _)
            )
        });
    }
    let parts = or_list(c);
    let any = parts.iter().any(|p| matches!(null_test(p), Some((_, true))));
    (plain && any).then_some((parts, ret.as_ref()))
}

pub fn mentions(e: &Expr, id: DeclId) -> bool {
    let mut hit = false;
    walk_expr(e, &mut |e| hit |= matches!(&e.k, Ek::Var(v, _) if *v == id));
    hit
}

pub fn walk_fn<'a>(f: &'a Function, g: &mut dyn FnMut(&'a Expr)) {
    f.body.iter().for_each(|s| walk_stmt(s, g));
}

pub fn locals(f: &Function) -> Vec<&Var> {
    let mut v = vec![];
    f.body.iter().for_each(|s| {
        walk_stmts(s, &mut |s| {
            if let Sk::Decl(d) = &s.k {
                v.extend(d.iter())
            }
        })
    });
    v
}

/// Library calls the translator knows, with the argument (if any) they write to.
pub fn library(name: &str) -> Option<Option<usize>> {
    Some(match name {
        "malloc" | "calloc" | "realloc" | "free" | "strlen" | "abs" | "assert" | "strcmp" | "memcmp" => None,
        "memset" | "memcpy" | "memmove" => Some(0),
        "_rotl" | "_rotr" | "_lrotl" | "_lrotr" | "_rotl64" | "_rotr64" => None,
        _ if exact_math(name).is_some() || bit_trick(name).is_some() => None,
        _ => return None,
    })
}

/// Compiler built-ins on whole numbers: the Rust method, the bits it looks at, and whether the
/// answer is an `int` rather than the same type.
pub fn bit_trick(name: &str) -> Option<(&'static str, u8, bool)> {
    Some(match name {
        "__builtin_clz" | "__builtin_clzl" => ("leading_zeros", 32, true),
        "__builtin_clzll" => ("leading_zeros", 64, true),
        "__builtin_ctz" | "__builtin_ctzl" => ("trailing_zeros", 32, true),
        "__builtin_ctzll" => ("trailing_zeros", 64, true),
        "__builtin_popcount" | "__builtin_popcountl" => ("count_ones", 32, true),
        "__builtin_popcountll" => ("count_ones", 64, true),
        "__builtin_bswap16" | "_byteswap_ushort" => ("swap_bytes", 16, false),
        "__builtin_bswap32" | "_byteswap_ulong" => ("swap_bytes", 32, false),
        "__builtin_bswap64" | "_byteswap_uint64" => ("swap_bytes", 64, false),
        _ => return None,
    })
}

/// Math functions whose result is fixed to the last bit, as Rust methods.
/// Others, such as `sin`, may round differently from one library to the next.
pub fn exact_math(name: &str) -> Option<(&'static str, u8)> {
    let (name, bits) = match name.strip_suffix('f') {
        Some(n) => (n, 32),
        None => (name, 64),
    };
    Some(match name {
        "sqrt" => ("sqrt", bits),
        "fabs" => ("abs", bits),
        "floor" => ("floor", bits),
        "ceil" => ("ceil", bits),
        "trunc" => ("trunc", bits),
        _ => return None,
    })
}

/// Is this exactly `t = *a; *a = *b; *b = t;`?
pub fn is_swap(f: &Function) -> bool {
    let [a, b] = f.params.as_slice() else { return false };
    let (Ty::Ptr(x), Ty::Ptr(y)) = (&a.ty, &b.ty) else { return false };
    let deref =
        |e: &Expr, id: DeclId| matches!(&e.k, Ek::Un(UnOp::Deref, p) if matches!(strip(p).k, Ek::Var(v, _) if v == id));
    let assign = |s: &Stmt, l: &dyn Fn(&Expr) -> bool, r: &dyn Fn(&Expr) -> bool| matches!(&s.k, Sk::Expr(Expr { k: Ek::Assign(p, q), .. }) if l(p) && r(q));
    let [d, s1, s2] = f.body.as_slice() else { return false };
    let Sk::Decl(v) = &d.k else { return false };
    let [t] = v.as_slice() else { return false };
    let is_t = |e: &Expr| matches!(e.k, Ek::Var(v, _) if v == t.id);
    x == y
        && t.ty == **x
        && t.init.as_ref().is_some_and(|e| deref(e, a.id))
        && assign(s1, &|e| deref(e, a.id), &|e| deref(e, b.id))
        && assign(s2, &|e| deref(e, b.id), &is_t)
}

/// Plans every function, repeating until calls between them agree.
/// `forced`: functions already known to need raw pointers, and why.
pub fn plan(p: &Program, forced: &BTreeMap<String, Refusal>) -> BTreeMap<String, FnPlan> {
    let first = |f: &Function| FnPlan { raw: forced.get(&f.name).cloned(), ..Default::default() };
    let mut plans: BTreeMap<String, FnPlan> = p.functions.iter().map(|f| (f.name.clone(), first(f))).collect();
    loop {
        let mut changed = false;
        for f in &p.functions {
            let new = plan_fn(f, p, &plans);
            let old = &plans[&f.name];
            if new.raw.is_some() != old.raw.is_some()
                || new.ptrs != old.ptrs
                || new.written != old.written
                || new.ret != old.ret
            {
                changed = true;
                plans.insert(f.name.clone(), new);
            }
        }
        if !changed {
            return plans;
        }
    }
}

fn plan_fn(f: &Function, prog: &Program, plans: &BTreeMap<String, FnPlan>) -> FnPlan {
    let mut out = FnPlan::default();
    let mut raw: Option<Refusal> = plans[&f.name].raw.clone();
    let mut need = |line: u32, why: String| {
        raw.get_or_insert(Refusal { line, why });
    };

    // Leading null checks.
    let mut nullable = HashSet::new();
    for (at, s) in f.body.iter().enumerate() {
        if let Sk::Decl(v) = &s.k {
            // Plain declarations may stand before the checks, if they do not use a pointer.
            let mut plain = true;
            v.iter().filter_map(|v| v.init.as_ref()).for_each(|e| walk_expr(e, &mut |e| plain &= !e.ty.is_ptr()));
            if plain && v.iter().all(|v| !v.ty.is_ptr()) {
                continue;
            }
        }
        let Some((parts, _)) = guard(s) else { break };
        let tested: Vec<_> = parts.iter().filter_map(|p| null_test(p)).collect();
        let param = |e: &Expr| matches!(&e.k, Ek::Var(id, _) if f.params.iter().any(|p| p.id == *id));
        if !tested.iter().all(|(e, null)| *null && param(e)) {
            break;
        }
        for (e, _) in tested {
            if let Ek::Var(id, _) = &e.k {
                nullable.insert(*id);
            }
        }
        out.guards = at + 1;
    }

    // Where every pointer variable gets its value from.
    let locals = locals(f);
    let is_param = |id: DeclId| f.params.iter().any(|p| p.id == id);
    let mut sources: HashMap<DeclId, Vec<(Root, u32)>> = HashMap::new();
    let mut moved = HashSet::new();
    for v in &locals {
        if let (Ty::Ptr(_), Some(e)) = (&v.ty, &v.init) {
            sources.entry(v.id).or_default().push((root(e), v.line));
        }
    }
    let mut writes: Vec<&Expr> = vec![];
    walk_fn(f, &mut |e| match &e.k {
        Ek::Assign(l, r) => {
            if let (true, Ek::Var(id, _)) = (l.ty.is_ptr(), &l.k) {
                let r = root(r);
                if r == Root::Var(*id) {
                    moved.insert(*id);
                } else {
                    sources.entry(*id).or_default().push((r, e.line));
                }
            }
            writes.push(l);
        }
        Ek::OpAssign { l, .. } | Ek::IncDec { e: l, .. } => {
            if let (true, Ek::Var(id, _)) = (l.ty.is_ptr(), &l.k) {
                moved.insert(*id);
            }
            writes.push(l);
        }
        Ek::Un(UnOp::Addr, x) => {
            if let Ek::Var(id, _) = &x.k {
                out.addr_taken.insert(*id);
            }
        }
        _ => {}
    });
    for p in f.params.iter().filter(|p| p.ty.is_ptr()) {
        if let Some((_, line)) = sources.get(&p.id).and_then(|s| s.first()) {
            need(*line, format!("the pointer `{}` is pointed at something else", p.name));
        }
        out.ptrs.insert(
            p.id,
            Ptr::Param { slice: false, moved: moved.contains(&p.id), nullable: nullable.contains(&p.id) },
        );
    }
    for v in locals.iter().filter(|v| v.ty.is_ptr()) {
        let src = sources.get(&v.id).cloned().unwrap_or_default();
        let first = src.first().copied().unwrap_or((Root::Many, v.line));
        if src.iter().any(|s| s.0 != first.0) {
            need(v.line, format!("the pointer `{}` moves between different buffers", v.name));
            continue;
        }
        match first.0 {
            Root::Heap if src.len() == 1 => {
                out.ptrs.insert(v.id, Ptr::Owner { moved: moved.contains(&v.id) });
            }
            Root::Var(r) => {
                out.ptrs.insert(v.id, Ptr::Cursor(r));
            }
            Root::Place if src.len() == 1 && !moved.contains(&v.id) && row(f, v, prog) => {
                out.ptrs.insert(v.id, Ptr::Row);
            }
            Root::Bits => need(first.1, format!("`{}` looks at the same bytes as a different type", v.name)),
            _ => need(first.1, format!("the pointer `{}` has no single buffer to belong to", v.name)),
        }
    }

    // One element or many?
    let mut many: HashSet<DeclId> = moved.iter().copied().filter(|m| is_param(*m)).collect();
    many.extend(out.ptrs.values().filter_map(|p| if let Ptr::Cursor(r) = p { Some(*r) } else { None }));
    let mut fixed_calls: Vec<(&Expr, &FnPlan, usize)> = vec![];
    let mut single_use = HashSet::new();
    walk_fn(f, &mut |e| match &e.k {
        Ek::Un(UnOp::Deref, p) | Ek::Member { base: p, arrow: true, .. } => {
            if let Ek::Var(..) = &strip(p).k {
                single_use.insert(strip(p) as *const Expr);
            }
        }
        Ek::Call(name, args) => {
            if let (Some(pl), Some(cf)) = (plans.get(name), prog.functions.iter().find(|x| &x.name == name)) {
                for (i, a) in args.iter().enumerate().filter(|a| a.1.ty.is_ptr()) {
                    fixed_calls.push((a, pl, i));
                    let id = cf.params[i].id;
                    if let Some(Ptr::Param { slice: false, .. }) = pl.ptrs.get(&id) {
                        single_use.insert(strip(a) as *const Expr);
                    }
                }
            }
        }
        _ => {
            if let Some((p, _)) = null_test(e) {
                if !std::ptr::eq(p, strip(e)) {
                    single_use.insert(p as *const Expr);
                }
            }
        }
    });
    walk_fn(f, &mut |e| {
        if let Ek::Var(id, _) = &e.k {
            if e.ty.is_ptr() && !single_use.contains(&(e as *const Expr)) {
                many.insert(*id);
            }
        }
    });
    for (id, p) in out.ptrs.iter_mut() {
        if let Ptr::Param { slice, .. } = p {
            *slice = many.contains(id);
        }
    }

    // What gets written, following cursors back to the buffer they walk over.
    let mut written: HashSet<DeclId> = writes.iter().filter_map(|l| owner(l)).collect();
    walk_fn(f, &mut |e| {
        if let Ek::Call(name, args) = &e.k {
            let target = |i: usize| match library(name) {
                Some(w) => w == Some(i),
                None => match (plans.get(name), prog.functions.iter().find(|x| &x.name == name)) {
                    (Some(pl), Some(cf)) => cf.params.get(i).is_some_and(|p| pl.written.contains(&p.id)),
                    _ => false,
                },
            };
            for (i, a) in args.iter().enumerate() {
                if a.ty.is_ptr() && target(i) {
                    written.extend(ptr_owner(a));
                }
            }
        }
    });
    let mut todo: Vec<DeclId> = written.iter().copied().collect();
    while let Some(id) = todo.pop() {
        if let Some(Ptr::Cursor(r)) = out.ptrs.get(&id) {
            // Moving the cursor alone would not write; being a little too generous only costs a `mut`.
            let only_moved = !writes.iter().any(|l| !matches!(l.k, Ek::Var(..)) && owner(l) == Some(id))
                && !calls_write(f, id, plans, prog);
            if !only_moved && written.insert(*r) {
                todo.push(*r);
            }
        }
    }
    // A parameter that is only moved is not written through.
    for p in f.params.iter().filter(|p| p.ty.is_ptr()) {
        let through = writes.iter().any(|l| !matches!(l.k, Ek::Var(..)) && resolves(l, p.id, &out))
            || locals
                .iter()
                .chain(f.params.iter().collect::<Vec<_>>().iter())
                .any(|v| base(v.id, &out) == p.id && calls_write(f, v.id, plans, prog));
        if !through {
            written.remove(&p.id);
        }
    }
    out.written = written;

    if f.ret.is_ptr() {
        out.ret = returned(f, &out);
        match out.ret {
            Some((RetPtr::Rest(id), _)) => {
                if f.params.iter().find(|p| p.id == id).is_some_and(|p| p.ty != f.ret) {
                    need(f.line, "it returns a buffer as a different type".into());
                }
            }
            Some(_) => {}
            None => need(f.line, "it returns a pointer that has no single origin".into()),
        }
    }

    // Calling an `unsafe` helper is fine, but being called from one with pointers is not.
    for g in &prog.functions {
        if plans[&g.name].raw.is_some() && g.name != f.name {
            walk_fn(g, &mut |e| {
                if let Ek::Call(n, args) = &e.k {
                    let back = f.ret.is_ptr() && !matches!(out.ret, Some((RetPtr::Text | RetPtr::Rest(_), _)));
                    let lent = lends(f, &out).is_some() && apart(args, f, &out, g);
                    if n == &f.name && (back || (args.iter().any(|a| a.ty.is_ptr()) && !lent)) {
                        need(f.line, format!("it shares raw pointers with `{}`", g.name));
                    }
                }
            });
        }
    }
    // Two pointers into one buffer, one of them written: Rust forbids it, except for a swap.
    walk_fn(f, &mut |e| {
        let Ek::Call(name, args) = &e.k else { return };
        let (Some(pl), Some(cf)) = (plans.get(name), prog.functions.iter().find(|x| &x.name == name)) else { return };
        if is_swap(cf) {
            return;
        }
        let ptrs: Vec<_> = args
            .iter()
            .zip(&cf.params)
            .filter(|(a, _)| a.ty.is_ptr())
            .filter_map(|(a, p)| Some((base(ptr_owner(a)?, &out), pl.written.contains(&p.id))))
            .collect();
        for (i, x) in ptrs.iter().enumerate() {
            if ptrs[..i].iter().any(|y| y.0 == x.0 && (x.1 || y.1)) {
                need(e.line, format!("`{name}` is given two pointers into the same buffer"));
            }
        }
    });
    walk_fn(f, &mut |e| {
        if let Ek::Cast(CastKind::PtrNumber, _) = &e.k {
            need(e.line, "a pointer is turned into a number, or back".into());
        }
        if let Ek::Cast(CastKind::PtrBits, a) = &e.k {
            let void = |t: &Ty| t.pointee() == Some(&Ty::Void);
            if !void(&e.ty) && !matches!(root(a), Root::Heap | Root::Null) {
                need(e.line, "a pointer is read as a different type".into());
            }
        }
    });
    walk_fn(f, &mut |e| match &e.k {
        Ek::Member { field, .. } if e.ty.is_ptr() => {
            need(e.line, format!("the pointer `{field}` lives inside a struct"))
        }
        Ek::Member { base, .. } => {
            let t = if base.ty.is_ptr() { base.ty.pointee().unwrap() } else { &base.ty };
            if matches!(t, Ty::Struct(s) if prog.structs.iter().any(|d| &d.name == s && d.union)) {
                need(e.line, "a union: only the program knows which part of it is in use".into());
            }
        }
        Ek::Var(id, name) if prog.globals.iter().any(|g| g.id == *id) => {
            need(e.line, format!("the global variable `{name}` can change at any time"))
        }
        _ => {}
    });
    for v in f.params.iter().chain(locals.iter().copied()) {
        if v.ty.pointee().is_some_and(|t| t.is_ptr()) {
            need(v.line, format!("`{}` leads to other pointers", v.name));
        }
    }
    for p in &f.params {
        if let Ty::Ptr(t) = &p.ty {
            if **t == Ty::Void {
                need(p.line, format!("`{}` is a `void *`: the type of its data is not known", p.name));
            }
        }
    }
    out.raw = raw;
    out
}

/// Is this pointer set once, to a row of a constant table?
fn row(f: &Function, v: &Var, prog: &Program) -> bool {
    let is = |e: &Expr| match &strip(e).k {
        Ek::Cast(CastKind::Decay, a) => owner(a).is_some_and(|id| prog.consts.iter().any(|c| c.id == id)),
        _ => false,
    };
    let mut ok = v.init.as_ref().is_none_or(is);
    walk_fn(f, &mut |e| {
        if let Ek::Assign(l, r) = &e.k {
            ok &= !matches!(&l.k, Ek::Var(id, _) if *id == v.id) || is(r);
        }
    });
    ok
}

/// Follows every `return` of a function that returns a pointer.
fn returned(f: &Function, plan: &FnPlan) -> Option<(RetPtr, bool)> {
    // `if (!p) return NULL;` after `p = malloc(...)` cannot happen to a `Vec`.
    fn go<'a>(s: &'a Stmt, plan: &FnPlan, out: &mut Vec<&'a Expr>) {
        match &s.k {
            Sk::Return(Some(e)) => out.push(e),
            Sk::If(c, a, b) => {
                let made = matches!(null_test(c), Some((Expr { k: Ek::Var(id, _), .. }, true))
                    if matches!(plan.ptrs.get(id), Some(Ptr::Owner { .. })));
                if !made {
                    go(a, plan, out);
                }
                b.iter().for_each(|b| go(b, plan, out));
            }
            Sk::Block(b) => b.iter().for_each(|s| go(s, plan, out)),
            Sk::While(_, b) | Sk::DoWhile(b, _) | Sk::For { body: b, .. } => go(b, plan, out),
            Sk::Switch(_, c) => c.iter().flat_map(|c| &c.body).for_each(|s| go(s, plan, out)),
            _ => {}
        }
    }
    let mut all = vec![];
    f.body.iter().for_each(|s| go(s, plan, &mut all));
    let (mut kind, mut null) = (None, false);
    let mut at = 0;
    while at < all.len() {
        let e = all[at];
        at += 1;
        if let Ek::Cond(_, a, b) = &strip(e).k {
            all.extend([&**a, &**b]);
            continue;
        }
        let k = match root(e) {
            Root::Null => {
                null = true;
                continue;
            }
            Root::Str => RetPtr::Text,
            Root::Var(id) => match plan.ptrs.get(&base(id, plan)) {
                Some(Ptr::Param { .. }) => RetPtr::Rest(base(id, plan)),
                Some(Ptr::Owner { moved: false }) if matches!(strip(e).k, Ek::Var(..)) => RetPtr::Made,
                _ => return None,
            },
            _ => return None,
        };
        if kind.is_some_and(|old| old != k) {
            return None;
        }
        kind = Some(k);
    }
    kind.map(|k| (k, null))
}

/// The buffer a pointer variable finally points into.
pub fn base(mut id: DeclId, p: &FnPlan) -> DeclId {
    for _ in 0..64 {
        match p.ptrs.get(&id) {
            Some(Ptr::Cursor(r)) => id = *r,
            _ => break,
        }
    }
    id
}

fn resolves(l: &Expr, id: DeclId, p: &FnPlan) -> bool {
    owner(l).is_some_and(|o| base(o, p) == id)
}

fn calls_write(f: &Function, id: DeclId, plans: &BTreeMap<String, FnPlan>, prog: &Program) -> bool {
    let mut hit = false;
    walk_fn(f, &mut |e| {
        if let Ek::Call(name, args) = &e.k {
            for (i, a) in args.iter().enumerate().filter(|a| a.1.ty.is_ptr()) {
                let w = match library(name) {
                    Some(w) => w == Some(i),
                    None => prog
                        .functions
                        .iter()
                        .find(|x| &x.name == name)
                        .is_some_and(|cf| cf.params.get(i).is_some_and(|p| plans[name].written.contains(&p.id))),
                };
                hit |= w && ptr_owner(a) == Some(id);
            }
        }
    });
    hit
}

/// How `unsafe` code can hand its memory to a safe function.
#[derive(Clone, Debug, PartialEq)]
pub enum Lend {
    One,
    Many(Len),
    /// Up to and including the 0 at the end.
    Text,
}

/// The way to pass each parameter from `unsafe` code, or nothing if a length is not known for
/// certain. A guess is not good enough here, because a slice that is too long is a bug.
pub fn lends(f: &Function, pl: &FnPlan) -> Option<Vec<Option<Lend>>> {
    let names: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
    let words = |n: &str| f.words.split_whitespace().filter_map(|w| w.strip_prefix(n)).collect::<Vec<_>>();
    f.params
        .iter()
        .map(|p| {
            if !p.ty.is_ptr() {
                return Some(None);
            }
            let Some(Ptr::Param { slice, .. }) = pl.ptrs.get(&p.id) else { return None };
            if !slice {
                return Some(Some(Lend::One));
            }
            if f.longer.contains(&p.name) {
                return None;
            }
            let w = words(&p.name);
            if let Some(n) = w.iter().find_map(|w| w.strip_prefix('[')?.strip_suffix(']')) {
                let n = parse_len(n, &names, &[])?;
                let plain = n.0.iter().flat_map(|t| &t.1).all(|s| matches!(s, Size::Param(_)));
                return plain.then_some(Some(Lend::Many(n)));
            }
            w.contains(&":str").then_some(Some(Lend::Text))
        })
        .collect()
}

/// Do the pointers in this call lead to different memory, wherever the function writes?
fn apart(args: &[Expr], f: &Function, pl: &FnPlan, caller: &Function) -> bool {
    // The variable, then the fields: `ctx->buffer` and `ctx->key` are apart, `p` and `q->x` may not be.
    fn path(e: &Expr) -> Option<(DeclId, Vec<String>)> {
        match &strip(e).k {
            Ek::Var(id, _) => Some((*id, vec![])),
            Ek::Cast(CastKind::Decay | CastKind::PtrBits, a) => path(a),
            Ek::Bin(BinOp::Add | BinOp::Sub, a, b) => path(if a.ty.is_ptr() { a } else { b }),
            Ek::Un(UnOp::Addr | UnOp::Deref, x) | Ek::Index(x, _) if !x.ty.is_ptr() || is_name(x) => path(x),
            Ek::Member { base, field, .. } if !base.ty.is_ptr() || is_name(base) => {
                let mut p = path(base)?;
                p.1.push(field.clone());
                Some(p)
            }
            _ => None,
        }
    }
    fn is_name(e: &Expr) -> bool {
        matches!(strip(e).k, Ek::Var(..) | Ek::Cast(CastKind::Decay, _))
    }
    // A parameter, or a variable that is not a pointer itself.
    let own = |id: DeclId| {
        caller.params.iter().any(|p| p.id == id) || locals(caller).iter().any(|v| v.id == id && !v.ty.is_ptr())
    };
    let all: Vec<_> = args.iter().zip(&f.params).filter(|(a, _)| a.ty.is_ptr() && root(a) != Root::Null).collect();
    all.iter().enumerate().all(|(i, (a, p))| {
        all[..i].iter().all(|(b, q)| {
            if !pl.written.contains(&p.id) && !pl.written.contains(&q.id)
                || root(a) == Root::Str
                || root(b) == Root::Str
            {
                return true;
            }
            let (Some(x), Some(y)) = (path(a), path(b)) else { return false };
            if x.0 != y.0 {
                return own(x.0) && own(y.0);
            }
            x.1.iter().zip(&y.1).any(|(f, g)| f != g)
        })
    })
}

/// Does a number from the caller decide how far the function reaches into `p`? Then the 64 of
/// `char p[64]` says little: some functions fill as many blocks of 64 as they are told to.
fn reaches(f: &Function, p: &Var, all: &[Function]) -> bool {
    // Everything that such a number has a say in.
    let mut told: HashSet<DeclId> = f.params.iter().filter(|p| p.ty.int().is_some()).map(|p| p.id).collect();
    let by = |e: &Expr, told: &HashSet<DeclId>| {
        let mut hit = false;
        walk_expr(e, &mut |e| hit |= matches!(&e.k, Ek::Var(v, _) if told.contains(v)));
        hit
    };
    // What a loop changes, if its end depends on such a number.
    let looped = |s: &Stmt, told: &HashSet<DeclId>| -> Vec<DeclId> {
        let (mut tests, mut changed) = (vec![], vec![]);
        walk_stmts(s, &mut |s| match &s.k {
            Sk::If(c, ..) | Sk::While(c, _) | Sk::DoWhile(_, c) | Sk::For { cond: Some(c), .. } => tests.push(c),
            _ => {}
        });
        walk_stmt(s, &mut |e| match &e.k {
            Ek::IncDec { e: l, .. } | Ek::Assign(l, _) | Ek::OpAssign { l, .. } => {
                if let Ek::Var(id, _) = &l.k {
                    changed.push(*id);
                }
            }
            _ => {}
        });
        if tests.iter().any(|c| by(c, told)) {
            changed
        } else {
            vec![]
        }
    };
    loop {
        let before = told.len();
        for v in locals(f) {
            if v.init.as_ref().is_some_and(|e| by(e, &told)) {
                told.insert(v.id);
            }
        }
        walk_fn(f, &mut |e| {
            if let Ek::Assign(l, r) | Ek::OpAssign { l, r, .. } = &e.k {
                if let (Ek::Var(id, _), true) = (&l.k, by(r, &told)) {
                    told.insert(*id);
                }
            }
        });
        for s in &f.body {
            walk_stmts(s, &mut |s| {
                if matches!(s.k, Sk::While(..) | Sk::DoWhile(..) | Sk::For { .. }) {
                    told.extend(looped(s, &told.clone()));
                }
            });
        }
        if told.len() == before {
            break;
        }
    }
    // `p` and the pointers made from it.
    let mut same = HashSet::from([p.id]);
    loop {
        let before = same.len();
        for v in locals(f).into_iter().filter(|v| v.ty.is_ptr()) {
            if v.init.as_ref().is_some_and(|e| ptr_owner(e).is_some_and(|o| same.contains(&o))) {
                same.insert(v.id);
            }
        }
        walk_fn(f, &mut |e| {
            if let Ek::Assign(l, r) = &e.k {
                if let (Ek::Var(id, _), true) = (&l.k, l.ty.is_ptr() && ptr_owner(r).is_some_and(|o| same.contains(&o)))
                {
                    same.insert(*id);
                }
            }
        });
        if same.len() == before {
            break;
        }
    }
    let ours = |e: &Expr| ptr_owner(e).is_some_and(|o| same.contains(&o));
    let mut hit = same.iter().any(|id| told.contains(id));
    walk_fn(f, &mut |e| match &e.k {
        Ek::Index(b, i) => hit |= ours(b) && by(i, &told),
        Ek::Bin(BinOp::Add | BinOp::Sub, a, b) if e.ty.is_ptr() => {
            let (a, b) = if a.ty.is_ptr() { (a, b) } else { (b, a) };
            hit |= ours(a) && by(b, &told);
        }
        Ek::Call(name, args) => {
            let number = |a: &Expr| !a.ty.is_ptr() && by(a, &told);
            let g = all.iter().find(|g| &g.name == name);
            for (j, _) in args.iter().enumerate().filter(|(_, a)| a.ty.is_ptr() && ours(a)) {
                hit |= match g.and_then(|g| Some((g, g.params.get(j)?))) {
                    // It has a fixed size there too, or a length made of other arguments.
                    Some((g, q)) => {
                        let size = g.words.split_whitespace();
                        let size = size.filter_map(|w| w.strip_prefix(q.name.as_str())?.strip_prefix('[')).next();
                        let fixed = size.is_some_and(|s| s.trim_end_matches(']').parse::<i128>().is_ok());
                        g.longer.contains(&q.name) || !fixed && args.iter().any(number)
                    }
                    None => args.iter().any(number),
                };
            }
        }
        _ => {}
    });
    hit
}

/// Finds lengths that the code itself shows: every use is at a fixed place, as in `p[0]` to `p[3]`.
pub fn measure(p: &mut Program) {
    fn konst(e: &Expr) -> Option<i128> {
        match &e.k {
            Ek::Int(n) => Some(*n),
            Ek::Cast(_, x) => konst(x),
            Ek::Bin(op, a, b) => {
                let (a, b) = (konst(a)?, konst(b)?);
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Sub => a.checked_sub(b),
                    _ => None,
                }
            }
            _ => None,
        }
        .filter(|n| (0..=1 << 16).contains(n))
    }
    // The elements a pointer expression skips, if it is this variable plus something fixed.
    fn from(e: &Expr, ids: &HashSet<DeclId>) -> Option<i128> {
        match &strip(e).k {
            Ek::Var(id, _) if ids.contains(id) => Some(0),
            Ek::Cast(CastKind::PtrBits, x) => from(x, ids).filter(|n| *n == 0 || e.ty.pointee() == Some(&Ty::Void)),
            Ek::Un(UnOp::Addr, x) => match &x.k {
                Ek::Index(b, i) => Some(from(b, ids)? + konst(i)?),
                _ => None,
            },
            Ek::Bin(BinOp::Add, a, b) if a.ty.is_ptr() => Some(from(a, ids)? + konst(b)?),
            _ => None,
        }
    }
    let known = |f: &Function, i: usize| -> Option<i128> {
        let name = &f.params.get(i)?.name;
        f.words
            .split_whitespace()
            .find_map(|w| w.strip_prefix(name.as_str())?.strip_prefix('[')?.strip_suffix(']'))?
            .parse()
            .ok()
    };
    // `longer` starts empty and grows until nothing changes. A note above the function wins.
    let declared: Vec<Vec<String>> = p.functions.iter_mut().map(|f| std::mem::take(&mut f.longer)).collect();
    loop {
        let mut more = vec![];
        for (k, f) in p.functions.iter().enumerate() {
            for v in f.params.iter().filter(|v| declared[k].contains(&v.name) && !f.longer.contains(&v.name)) {
                let sizes = f.words.split_whitespace().filter_map(|w| w.strip_prefix(v.name.as_str()));
                if sizes.filter(|w| w.starts_with('[')).count() == 1 && reaches(f, v, &p.functions) {
                    more.push((k, v.name.clone()));
                }
            }
        }
        if more.is_empty() {
            break;
        }
        more.into_iter().for_each(|(k, n)| p.functions[k].longer.push(n));
    }
    for _ in 0..8 {
        let mut found = vec![];
        for (k, f) in p.functions.iter().enumerate() {
            for v in &f.params {
                let struct_or_void = matches!(v.ty.pointee(), None | Some(Ty::Struct(_) | Ty::Void | Ty::Ptr(_)));
                let told = f
                    .words
                    .split_whitespace()
                    .any(|w| w.strip_prefix(v.name.as_str()).is_some_and(|w| w.starts_with(['[', ':'])));
                if struct_or_void || told {
                    continue;
                }
                let mut ids = HashSet::from([v.id]);
                for l in locals(f) {
                    if l.init.as_ref().is_some_and(|e| matches!(&strip(e).k, Ek::Var(id, _) if *id == v.id)) {
                        ids.insert(l.id);
                    }
                }
                let (mut uses, mut fixed, mut most) = (0, ids.len() - 1, 0);
                walk_fn(f, &mut |e| match &e.k {
                    Ek::Var(id, _) if ids.contains(id) => uses += 1,
                    Ek::Index(b, i) => {
                        if let (Some(a), Some(n)) = (from(b, &ids), konst(i)) {
                            fixed += 1;
                            most = most.max(a + n + 1);
                        }
                    }
                    Ek::Un(UnOp::Deref, b) => {
                        if let Some(a) = from(b, &ids) {
                            fixed += 1;
                            most = most.max(a + 1);
                        }
                    }
                    Ek::Un(UnOp::Addr, x) if matches!(x.k, Ek::Index(..)) && from(e, &ids).is_some() => fixed -= 1,
                    Ek::Call(name, args) => {
                        let g = p.functions.iter().find(|g| &g.name == name);
                        for (j, a) in args.iter().enumerate() {
                            if let (Some(at), Some(n)) = (from(a, &ids), g.and_then(|g| known(g, j))) {
                                fixed += 1;
                                most = most.max(at + n);
                            }
                        }
                    }
                    _ => {}
                });
                if uses == fixed && most > 0 {
                    found.push((k, format!(" {}[{most}]", v.name)));
                }
            }
        }
        if found.is_empty() {
            break;
        }
        for (k, w) in found {
            p.functions[k].words += &w;
        }
    }
}
