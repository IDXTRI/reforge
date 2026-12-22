//! Decides, before any Rust is written, what every C pointer really is:
//! a slice, a reference, a position inside a slice, or an owned `Vec`.
//! A pointer that is none of these sends the function to the `unsafe` tier.

use crate::cast::*;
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
            plain &= matches!(e.k, Ek::Int(_) | Ek::Char(_) | Ek::Un(UnOp::Neg, _) | Ek::Cast(CastKind::Int, _))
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
        "malloc" | "calloc" | "free" | "strlen" | "abs" => None,
        "memset" | "memcpy" | "memmove" => Some(0),
        _ if exact_math(name).is_some() => None,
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
pub fn plan(p: &Program) -> BTreeMap<String, FnPlan> {
    let mut plans: BTreeMap<String, FnPlan> = p.functions.iter().map(|f| (f.name.clone(), FnPlan::default())).collect();
    loop {
        let mut changed = false;
        for f in &p.functions {
            let new = plan_fn(f, p, &plans);
            let old = &plans[&f.name];
            if new.raw.is_some() != old.raw.is_some() || new.ptrs != old.ptrs || new.written != old.written {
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

    // Calling an `unsafe` helper is fine, but being called from one with pointers is not.
    for g in &prog.functions {
        if plans[&g.name].raw.is_some() && g.name != f.name {
            walk_fn(g, &mut |e| {
                if let Ek::Call(n, args) = &e.k {
                    if n == &f.name && args.iter().any(|a| a.ty.is_ptr()) {
                        need(f.line, format!("it is given raw pointers by `{}`", g.name));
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
        if let Ek::Cast(CastKind::PtrBits, a) = &e.k {
            let void = |t: &Ty| t.pointee() == Some(&Ty::Void);
            if !void(&e.ty) && !matches!(root(a), Root::Heap | Root::Null) {
                need(e.line, "a pointer is read as a different type".into());
            }
        }
    });
    walk_fn(f, &mut |e| {
        if let (Ek::Member { field, .. }, true) = (&e.k, e.ty.is_ptr()) {
            need(e.line, format!("the pointer `{field}` lives inside a struct"));
        }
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
