//! Writes the Rust. Everything it cannot express exactly is a `Refusal`.

use crate::cast::*;
use crate::plan::*;
use crate::rir::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

type R<T> = Result<T, Refusal>;
type V = (RE, RT);

#[derive(Debug)]
pub struct Done {
    pub name: String,
    pub rust: RFn,
}

#[derive(Debug, Default)]
pub struct Output {
    /// Structs and constants shared by all functions.
    pub prelude: String,
    pub done: Vec<Done>,
    pub refused: Vec<Refused>,
    pub plans: BTreeMap<String, FnPlan>,
}

/// Safe Rust where it fits, raw pointers where it does not, a refusal where neither does.
pub fn translate(p: &Program) -> Output {
    translate_with(p, BTreeMap::new())
}

/// `raw`: functions that are known not to fit the safe tier.
pub fn translate_with(p: &Program, mut raw: BTreeMap<String, Refusal>) -> Output {
    let points = |f: &Function| {
        let mut any = f.ret.is_ptr() || f.params.iter().any(|v| v.ty.is_ptr());
        walk_fn(f, &mut |e| any |= e.ty.is_ptr());
        any
    };
    loop {
        let o = translate_once(p, &raw);
        let before = raw.len();
        for f in p.functions.iter().filter(|f| points(f)) {
            if let (Some(r), true) =
                (o.refused.iter().find(|r| r.name == f.name), o.plans.get(&f.name).is_some_and(|p| p.raw.is_none()))
            {
                raw.entry(f.name.clone()).or_insert(r.refusal.clone());
            }
        }
        if raw.len() == before {
            return o;
        }
    }
}

fn translate_once(p: &Program, forced: &BTreeMap<String, Refusal>) -> Output {
    let plans = plan(p, forced);
    let mut out = Output { refused: p.refused.clone(), ..Default::default() };
    let mut used = HashSet::new();
    for f in &p.functions {
        let cx = Tr::new(f, p, &plans);
        match cx.function() {
            Ok(rust) => {
                used.extend(cx.used.borrow().iter().cloned());
                out.done.push(Done { name: f.name.clone(), rust })
            }
            Err(mut refusal) => {
                if let Some(r) = &plans[&f.name].raw {
                    if r.why != refusal.why {
                        refusal = Refusal { line: r.line, why: format!("{} (and then: {})", r.why, refusal.why) };
                    }
                }
                out.refused.push(Refused {
                    name: f.name.clone(),
                    line: f.line,
                    file: f.file.clone(),
                    text: f.text.clone(),
                    refusal,
                })
            }
        }
    }
    // A function that needs a refused function is refused too.
    loop {
        let bad = out.done.iter().position(|d| {
            let f = p.functions.iter().find(|f| f.name == d.name).unwrap();
            callees(f).iter().any(|c| out.refused.iter().any(|r| &r.name == c))
        });
        let Some(i) = bad else { break };
        let d = out.done.remove(i);
        let f = p.functions.iter().find(|f| f.name == d.name).unwrap();
        let c = callees(f).into_iter().find(|c| out.refused.iter().any(|r| &r.name == c)).unwrap();
        out.refused.push(Refused {
            name: f.name.clone(),
            line: f.line,
            file: f.file.clone(),
            text: f.text.clone(),
            refusal: Refusal { line: f.line, why: format!("it calls `{c}`, which was refused") },
        });
    }
    out.refused.sort_by_key(|r| r.line);
    out.plans = plans;
    out.prelude = prelude(p, &used);
    out
}

pub fn callees(f: &Function) -> Vec<String> {
    let mut v = vec![];
    walk_fn(f, &mut |e| {
        if let Ek::Call(n, _) = &e.k {
            if n != &f.name && !v.contains(n) {
                v.push(n.clone())
            }
        }
    });
    v
}

pub fn struct_name(s: &str) -> String {
    s.split('_')
        .map(|w| {
            let mut c = w.chars();
            c.next().map(|x| x.to_uppercase().collect::<String>() + c.as_str()).unwrap_or_default()
        })
        .collect()
}

pub fn safe_name(s: &str) -> String {
    const WORDS: &[&str] = &[
        "as", "async", "await", "box", "crate", "dyn", "enum", "extern", "fn", "impl", "in", "let", "loop", "match",
        "mod", "move", "mut", "pub", "ref", "self", "Self", "super", "trait", "type", "unsafe", "use", "where",
        "abstract", "become", "final", "macro", "override", "priv", "try", "typeof", "unsized", "virtual", "yield",
        "true", "false", "gen", "Some", "None", "Vec", "Option", "drop",
    ];
    if WORDS.contains(&s) {
        format!("{s}_")
    } else {
        s.to_string()
    }
}

pub fn rt(t: &Ty) -> RT {
    match t {
        Ty::Void => RT::Unit,
        Ty::Bool => RT::Bool,
        Ty::Int(i) => RT::Int(*i),
        Ty::Float(b) => RT::Float(*b),
        Ty::Ptr(t) if **t == Ty::Void => RT::Raw(Box::new(RT::Int(IntTy::new(8, false)))),
        Ty::Ptr(t) => RT::Raw(Box::new(rt(t))),
        Ty::Array(t, n) => RT::Array(Box::new(rt(t)), *n),
        Ty::Struct(s) => RT::Struct(struct_name(s)),
    }
}

fn zero(t: &Ty, structs: &[StructDef]) -> RE {
    match t {
        Ty::Bool => RE::Bool(false),
        Ty::Int(i) => RE::Lit(0, *i),
        Ty::Float(b) => RE::Flt(0.0, *b),
        Ty::Ptr(_) => RE::Code("std::ptr::null_mut()".into()),
        Ty::Array(t, n) => RE::Repeat(Box::new(zero(t, structs)), *n),
        Ty::Struct(s) => {
            let d = structs.iter().find(|d| &d.name == s).unwrap();
            if holds_union(t, structs) {
                return RE::Call(format!("std::mem::zeroed::<{}>", rt(t).show()), vec![]);
            }
            RE::Struct(struct_name(s), d.fields.iter().map(|f| (safe_name(&f.name), zero(&f.ty, structs))).collect())
        }
        _ => RE::Code("()".into()),
    }
}

fn holds_union(t: &Ty, structs: &[StructDef]) -> bool {
    match t {
        Ty::Array(t, _) => holds_union(t, structs),
        Ty::Struct(s) => structs
            .iter()
            .find(|d| &d.name == s)
            .is_some_and(|d| d.union || d.fields.iter().any(|f| holds_union(&f.ty, structs))),
        _ => false,
    }
}

/// The three C functions that hand out memory. The names are the C library's.
pub const HEAP: &str = "extern \"C\" {
    pub fn malloc(size: usize) -> *mut u8;
    pub fn calloc(count: usize, size: usize) -> *mut u8;
    pub fn realloc(old: *mut u8, size: usize) -> *mut u8;
    pub fn free(memory: *mut u8);
}

";

fn prelude(p: &Program, used: &HashSet<String>) -> String {
    let mut o = String::from(if used.contains("#heap") { HEAP } else { "" });
    let mut wanted: HashSet<String> = used.iter().filter(|u| *u != "#heap").cloned().collect();
    // Structs inside structs.
    loop {
        let n = wanted.len();
        let have = wanted.clone();
        for d in p.structs.iter().filter(|d| have.contains(&d.name)) {
            for f in &d.fields {
                let mut t = &f.ty;
                while let Ty::Array(e, _) | Ty::Ptr(e) = t {
                    t = e
                }
                if let Ty::Struct(s) = t {
                    wanted.insert(s.clone());
                }
            }
        }
        if wanted.len() == n {
            break;
        }
    }
    let mut hidden: Vec<&String> =
        wanted.iter().filter(|w| p.structs.iter().all(|d| d.name != **w || d.bad.is_some())).collect();
    hidden.retain(|w| !p.consts.iter().chain(&p.globals).any(|c| c.name == **w));
    hidden.sort();
    for h in hidden {
        o += "/// Only ever passed around by pointer.\n#[derive(Clone, Copy, Debug, PartialEq)]\n#[repr(C)]\n";
        o += &format!("pub struct {} {{\n    _hidden: [u8; 0],\n}}\n\n", struct_name(h));
    }
    for d in p.structs.iter().filter(|d| wanted.contains(&d.name) && d.bad.is_none()) {
        let mixed = holds_union(&Ty::Struct(d.name.clone()), &p.structs);
        o += if mixed { "#[derive(Clone, Copy)]" } else { "#[derive(Clone, Copy, Debug, PartialEq)]" };
        o += &format!("\n#[repr(C)]\npub {} {} {{\n", if d.union { "union" } else { "struct" }, struct_name(&d.name));
        for f in &d.fields {
            o += &format!("    pub {}: {},\n", safe_name(&f.name), rt(&f.ty).show());
        }
        o += "}\n\n";
    }
    let none = BTreeMap::new();
    let all = p.consts.iter().map(|c| (c, true)).chain(p.globals.iter().map(|g| (g, false)));
    for (c, fixed) in all.filter(|c| wanted.contains(&c.0.name)) {
        let dummy = Function {
            name: String::new(),
            ret: Ty::Void,
            params: vec![],
            body: vec![],
            line: 0,
            file: String::new(),
            text: String::new(),
            words: String::new(),
            longer: vec![],
        };
        let cx = Tr::blank(&dummy, p, &none);
        let value = match &c.init {
            Some(e) => cx.init(e, &c.ty),
            None if holds_union(&c.ty, &p.structs) => Ok(RE::Code("unsafe { std::mem::zeroed() }".into())),
            None => Ok(zero(&c.ty, &p.structs)),
        };
        if let Ok(e) = value {
            // A table needs one fixed place in memory, or pointers into it would go stale.
            let word = match c.ty {
                _ if !fixed => "pub static mut",
                Ty::Array(..) => "static",
                _ => "const",
            };
            o += &format!("{word} {}: {} = {};\n\n", c.name.to_uppercase(), rt(&c.ty).show(), e.show(true));
        }
    }
    o
}

struct Loop {
    /// Label of the block to leave on `continue`, when a step must still run.
    cont: Option<String>,
    brk: Option<String>,
    used: bool,
    /// A `switch`: `break` leaves it, `continue` does not know about it.
    switch: bool,
}

struct Tr<'a> {
    f: &'a Function,
    p: &'a Program,
    plans: &'a BTreeMap<String, FnPlan>,
    plan: FnPlan,
    names: HashMap<DeclId, String>,
    /// Names of the position variables of moved parameters.
    pos: HashMap<DeclId, String>,
    /// How often each local is assigned (a loop counts as many times).
    assigned: HashMap<DeclId, u32>,
    /// `for i in a..b` variables: `i + 1` cannot overflow.
    ranged: RefCell<HashSet<DeclId>>,
    /// Variables whose declaration moved into their loops.
    in_loop: HashSet<DeclId>,
    loops: RefCell<Vec<Loop>>,
    labels: RefCell<u32>,
    used: RefCell<HashSet<String>>,
}

enum Pv {
    /// `buf[off]`; `one` when it is a reference to a single element.
    Safe {
        buf: RE,
        off: Option<RE>,
        one: bool,
        is_ref: bool,
        id: Option<DeclId>,
    },
    /// `&x` for a plain variable or field.
    Addr(RE),
    Raw(RE),
}

fn no<T>(line: u32, why: impl Into<String>) -> R<T> {
    Err(Refusal { line, why: why.into() })
}

/// Converts a value to another number type, exactly as C does.
fn coerce((e, t): V, want: &RT) -> RE {
    if &t == want {
        return e;
    }
    match (&e, &t, want) {
        (RE::Lit(v, _), _, RT::Int(w)) => RE::Lit(w.wrap(*v), *w),
        (RE::Lit(v, _), _, RT::Bool) => RE::Bool(*v != 0),
        (RE::Bool(b), _, RT::Int(w)) => RE::Lit(*b as i128, *w),
        (RE::Lit(v, _), _, RT::Float(b)) if v.abs() <= 1 << 24 => RE::Flt(*v as f64, *b),
        (RE::Flt(v, _), _, RT::Float(64)) => RE::Flt(*v, 64),
        (RE::Flt(v, _), _, RT::Float(_)) => RE::Flt(*v as f32 as f64, 32),
        (_, RT::Float(b), RT::Bool) => {
            let b = *b;
            RE::FCmp(BinOp::Ne, Box::new(e), Box::new(RE::Flt(0.0, b)))
        }
        (_, RT::Bool, RT::Float(_)) => e.cast(RT::Int(IntTy::I32)).cast(want.clone()),
        (_, RT::Int(i), RT::Bool) => {
            let i = *i;
            RE::bin(BinOp::Ne, e, RE::Lit(0, i))
        }
        // `(b as i32) as u8` for a bool needs only one step.
        (RE::Cast(inner, ..), _, RT::Int(_)) if is_boolish(inner) => RE::Cast(inner.clone(), want.clone(), None),
        (_, RT::Int(from), _) => {
            let from = *from;
            RE::Cast(Box::new(e), want.clone(), Some(from))
        }
        _ => e.cast(want.clone()),
    }
}

fn is_boolish(e: &RE) -> bool {
    match e {
        RE::Bin(o, ..) => o.is_cmp() || matches!(o, BinOp::LAnd | BinOp::LOr),
        RE::Bool(_) | RE::FCmp(..) => true,
        _ => false,
    }
}

fn negate(e: RE) -> RE {
    use BinOp::*;
    match e {
        RE::Bool(b) => RE::Bool(!b),
        RE::Not(e) => *e,
        RE::Block(s, t) => RE::Block(s, Box::new(negate(*t))),
        RE::Bin(o, a, b) if o.is_cmp() => {
            let o = match o {
                Lt => Ge,
                Le => Gt,
                Gt => Le,
                Ge => Lt,
                Eq => Ne,
                _ => Eq,
            };
            RE::Bin(o, a, b)
        }
        RE::FCmp(Eq, a, b) => RE::FCmp(Ne, a, b),
        RE::FCmp(Ne, a, b) => RE::FCmp(Eq, a, b),
        e => RE::Not(Box::new(e)),
    }
}

fn wrapping(op: BinOp) -> Option<&'static str> {
    Some(match op {
        BinOp::Add => "wrapping_add",
        BinOp::Sub => "wrapping_sub",
        BinOp::Mul => "wrapping_mul",
        _ => return None,
    })
}

fn fold(op: BinOp, a: i128, b: i128, t: IntTy) -> Option<i128> {
    use BinOp::*;
    let v = match op {
        Add => a + b,
        Sub => a - b,
        Mul => a.checked_mul(b)?,
        Div if b != 0 => a / b,
        Rem if b != 0 => a % b,
        Shl if (0..t.bits as i128).contains(&b) && a >= 0 => a << b,
        Shr if (0..t.bits as i128).contains(&b) => a >> b,
        And => a & b,
        Or => a | b,
        Xor => a ^ b,
        _ => return None,
    };
    if t.signed {
        t.fits(v).then_some(v)
    } else {
        Some(t.wrap(v))
    }
}

impl<'a> Tr<'a> {
    fn blank(f: &'a Function, p: &'a Program, plans: &'a BTreeMap<String, FnPlan>) -> Self {
        Tr {
            f,
            p,
            plans,
            plan: FnPlan::default(),
            names: HashMap::new(),
            pos: HashMap::new(),
            assigned: HashMap::new(),
            ranged: Default::default(),
            in_loop: HashSet::new(),
            loops: Default::default(),
            labels: Default::default(),
            used: Default::default(),
        }
    }

    fn new(f: &'a Function, p: &'a Program, plans: &'a BTreeMap<String, FnPlan>) -> Self {
        let mut t = Tr::blank(f, p, plans);
        t.plan = plans[&f.name].clone();
        let mut taken: HashSet<String> = p.functions.iter().map(|f| f.name.clone()).collect();
        let all: Vec<&Var> = f.params.iter().chain(locals(f)).collect();
        for v in &all {
            let mut n = safe_name(&v.name);
            // Shadowing is fine for plain numbers, but a buffer must keep one name.
            let clash = all.iter().any(|w| {
                w.id != v.id
                    && w.name == v.name
                    && (w.ty.int().is_none() || v.ty.int().is_none() || t.plan.addr_taken.contains(&v.id))
            });
            if p.functions.iter().any(|f| f.name == n) || (clash && taken.contains(&n)) {
                let mut k = 2;
                while taken.contains(&format!("{n}{k}")) {
                    k += 1;
                }
                n = format!("{n}{k}");
            }
            taken.insert(n.clone());
            t.names.insert(v.id, n);
        }
        for v in &all {
            if let Some(Ptr::Param { moved: true, .. } | Ptr::Owner { moved: true }) = t.plan.ptrs.get(&v.id) {
                let mut n = format!("{}_at", t.names[&v.id].trim_end_matches('_'));
                while taken.contains(&n) {
                    n.push('_');
                }
                taken.insert(n.clone());
                t.pos.insert(v.id, n);
            }
        }
        fn count(s: &Stmt, weight: u32, out: &mut HashMap<DeclId, u32>) {
            let mut hit = |e: &Expr, w: u32| {
                walk_expr(e, &mut |e| {
                    if let Ek::Assign(l, _) | Ek::OpAssign { l, .. } | Ek::IncDec { e: l, .. } = &e.k {
                        if let Some(id) = owner(l) {
                            *out.entry(id).or_default() += w;
                        }
                    }
                })
            };
            match &s.k {
                Sk::Expr(e) | Sk::Return(Some(e)) => hit(e, weight),
                Sk::Decl(v) => v.iter().filter_map(|v| v.init.as_ref()).for_each(|e| hit(e, weight)),
                Sk::Block(b) => b.iter().for_each(|s| count(s, weight, out)),
                Sk::If(c, a, b) => {
                    hit(c, weight);
                    count(a, weight, out);
                    b.iter().for_each(|b| count(b, weight, out));
                }
                Sk::While(c, b) | Sk::DoWhile(b, c) => {
                    hit(c, 2);
                    count(b, 2, out);
                }
                Sk::For { init, cond, inc, body } => {
                    cond.iter().chain(inc).for_each(|e| hit(e, 2));
                    init.iter().for_each(|s| count(s, weight, out));
                    count(body, 2, out);
                }
                Sk::Switch(c, cs) => {
                    hit(c, weight);
                    cs.iter().flat_map(|c| &c.body).for_each(|s| count(s, weight, out));
                }
                _ => {}
            }
        }
        f.body.iter().for_each(|s| count(s, 1, &mut t.assigned));
        t.in_loop = t.loop_only();
        t
    }

    /// Old C declares `int i;` at the top. If every use sits in a `for` that starts by
    /// setting it, the declaration can move into the loop.
    fn loop_only(&self) -> HashSet<DeclId> {
        let mut out = HashSet::new();
        for v in locals(self.f) {
            if v.init.is_some() || v.ty.int().is_none() || self.plan.addr_taken.contains(&v.id) {
                continue;
            }
            let (mut total, mut inside) = (0, 0);
            walk_fn(self.f, &mut |e| total += matches!(&e.k, Ek::Var(i, _) if *i == v.id) as i32);
            fn find(s: &Stmt, id: DeclId, inside: &mut i32) {
                let mut mine = false;
                if let Sk::For { init: Some(i), .. } = &s.k {
                    if let Sk::Expr(Expr { k: Ek::Assign(l, r), .. }) = &i.k {
                        mine = matches!(&l.k, Ek::Var(x, _) if *x == id) && !mentions(r, id);
                    }
                }
                if mine {
                    walk_stmt(s, &mut |e| *inside += matches!(&e.k, Ek::Var(i, _) if *i == id) as i32);
                    return;
                }
                match &s.k {
                    Sk::Block(b) => b.iter().for_each(|s| find(s, id, inside)),
                    Sk::If(_, a, b) => {
                        find(a, id, inside);
                        b.iter().for_each(|b| find(b, id, inside));
                    }
                    Sk::While(_, b) | Sk::DoWhile(b, _) | Sk::For { body: b, .. } => find(b, id, inside),
                    Sk::Switch(_, c) => c.iter().flat_map(|c| &c.body).for_each(|s| find(s, id, inside)),
                    _ => {}
                }
            }
            self.f.body.iter().for_each(|s| find(s, v.id, &mut inside));
            if total > 0 && total == inside {
                out.insert(v.id);
            }
        }
        out
    }

    fn raw(&self) -> bool {
        self.plan.raw.is_some()
    }
    fn name(&self, id: DeclId) -> String {
        self.names.get(&id).cloned().unwrap_or_else(|| "?".into())
    }
    fn label(&self, s: &str) -> String {
        let mut n = self.labels.borrow_mut();
        *n += 1;
        if *n == 1 {
            s.to_string()
        } else {
            format!("{s}{n}")
        }
    }
    fn note(&self, t: &Ty) {
        match t {
            Ty::Struct(s) => {
                self.used.borrow_mut().insert(s.clone());
            }
            Ty::Array(t, _) | Ty::Ptr(t) => self.note(t),
            _ => {}
        }
    }

    fn function(&self) -> R<RFn> {
        let mut params = vec![];
        let mut body = vec![];
        for p in &self.f.params {
            self.note(&p.ty);
            let (ty, mutable) = match (&p.ty, self.plan.ptrs.get(&p.id)) {
                (Ty::Ptr(t), Some(Ptr::Param { slice, nullable, .. })) if !self.raw() => {
                    let w = self.plan.written.contains(&p.id);
                    let t = Box::new(rt(t));
                    let r = if *slice { RT::Slice(t, w) } else { RT::Ref(t, w) };
                    (if *nullable { RT::Opt(Box::new(r)) } else { r }, false)
                }
                _ => (rt(&p.ty), self.assigned.contains_key(&p.id) || (self.plan.addr_taken.contains(&p.id))),
            };
            params.push(RParam { name: self.name(p.id), ty, mutable });
        }
        self.note(&self.f.ret);
        let mut lends = None;
        let ret = match self.plan.ret {
            Some((kind, null)) if !self.raw() => {
                let elem = Box::new(self.f.ret.pointee().map(rt).unwrap());
                let t = match kind {
                    RetPtr::Text => RT::Text,
                    RetPtr::Made => RT::Vec(elem),
                    RetPtr::Rest(id) => {
                        lends = self.f.params.iter().position(|p| p.id == id);
                        RT::Slice(elem, self.plan.written.contains(&id))
                    }
                };
                if null {
                    RT::Opt(Box::new(t))
                } else {
                    t
                }
            }
            _ => rt(&self.f.ret),
        };
        let skip = if self.raw() { 0 } else { self.plan.guards };
        for s in &self.f.body[..skip] {
            let Some((parts, ret)) = guard(s) else {
                self.stmt(s, &mut body)?;
                continue;
            };
            let els = vec![RS::Return(ret.map(|e| self.result(e)).transpose()?)];
            for p in parts {
                match null_test(p) {
                    Some((Expr { k: Ek::Var(id, _), .. }, _)) => {
                        body.push(RS::LetElse { name: self.name(*id), els: els.clone() })
                    }
                    _ => body.push(RS::If(self.cond(p)?, els.clone(), None)),
                }
            }
        }
        if !self.raw() {
            for p in &self.f.params {
                if let Some(n) = self.pos.get(&p.id) {
                    body.push(RS::Let {
                        mutable: true,
                        name: n.clone(),
                        ty: Some(RT::Int(IntTy::USIZE)),
                        init: Some(RE::usize(0)),
                    });
                }
            }
        }
        for s in &self.f.body[skip..] {
            self.stmt(s, &mut body)?;
        }
        settle(&mut body);
        for p in params.iter_mut().filter(|p| p.mutable) {
            // Struct parameters change through their fields; numbers only by name.
            p.mutable = matches!(p.ty, RT::Struct(_)) || body.iter().map(|s| sets(s, &p.name)).sum::<u32>() > 0;
        }
        tidy_tail(&mut body);
        Ok(RFn { name: safe_name(&self.f.name), params, ret, body, is_unsafe: self.raw(), lends })
    }

    /// The value of a `return`.
    fn result(&self, e: &Expr) -> R<RE> {
        if !self.f.ret.is_ptr() {
            return self.typed(e, &self.f.ret);
        }
        if self.raw() {
            return self.raw_ptr(e);
        }
        let Some((kind, null)) = self.plan.ret else { return no(e.line, "returning this pointer") };
        if let Ek::Cond(c, a, b) = &strip(e).k {
            return Ok(RE::If(Box::new(self.cond(c)?), Box::new(self.result(a)?), Box::new(self.result(b)?)));
        }
        if root(e) == Root::Null {
            return Ok(RE::var("None"));
        }
        let v = match (kind, self.ptr(e)?) {
            (RetPtr::Made | RetPtr::Text, Pv::Safe { buf, off: None, .. }) => buf,
            (RetPtr::Rest(_), Pv::Safe { buf, off: None, one: false, .. }) => buf,
            (RetPtr::Rest(id), Pv::Safe { buf, off: Some(o), one: false, .. }) => {
                let rest = buf.index(RE::Range(Some(Box::new(o)), None, false));
                RE::Ref(self.plan.written.contains(&id), Box::new(rest))
            }
            _ => return no(e.line, "returning this pointer"),
        };
        Ok(if null { RE::Call("Some".into(), vec![v]) } else { v })
    }

    // ------------------------------------------------------------ statements

    fn stmts(&self, v: &[Stmt]) -> R<Vec<RS>> {
        let mut out = vec![];
        for s in v {
            self.stmt(s, &mut out)?;
        }
        settle(&mut out);
        Ok(out)
    }

    fn inner(&self, s: &Stmt) -> R<Vec<RS>> {
        match &s.k {
            Sk::Block(b) => self.stmts(b),
            _ => self.stmts(std::slice::from_ref(s)),
        }
    }

    fn stmt(&self, s: &Stmt, out: &mut Vec<RS>) -> R<()> {
        match &s.k {
            Sk::Empty => {}
            Sk::Block(b) => out.push(RS::Block(self.stmts(b)?)),
            Sk::Expr(e) => self.effect(e, out)?,
            Sk::Decl(v) => {
                for v in v {
                    self.decl(v, out)?
                }
            }
            Sk::Return(None) => out.push(RS::Return(None)),
            Sk::Return(Some(e)) if self.f.ret.is_ptr() => out.push(RS::Return(Some(self.result(e)?))),
            Sk::Return(Some(e)) => {
                let mut h = self.hoist(&[e]);
                let v = coerce(self.val_h(e, &h)?, &rt(&self.f.ret));
                out.extend(self.steps(&h, true)?);
                // `x++` on a local has no effect after `return`.
                h.retain(|m| !matches!(m.place.k, Ek::Var(id, _) if !self.global(id)));
                let after = self.steps(&h, false)?;
                if after.is_empty() {
                    out.push(RS::Return(Some(v)));
                } else {
                    let n = self.label("result");
                    out.push(RS::Let { mutable: false, name: n.clone(), ty: Some(rt(&self.f.ret)), init: Some(v) });
                    out.extend(after);
                    out.push(RS::Return(Some(RE::Var(n))));
                }
            }
            Sk::If(c, a, b) => {
                let h = self.hoist(&[c]);
                let mut c = self.with(&h, || self.cond(c))?;
                out.extend(self.steps(&h, true)?);
                let after = self.steps(&h, false)?;
                if !after.is_empty() {
                    let n = self.label("test");
                    out.push(RS::Let { mutable: false, name: n.clone(), ty: None, init: Some(c) });
                    out.extend(after);
                    c = RE::Var(n);
                }
                match c {
                    RE::Bool(false) if b.is_none() => {
                        out.push(RS::Comment("C checked here that malloc worked; a Vec is never null.".into()))
                    }
                    c => {
                        let b = b.as_ref().map(|b| self.inner(b)).transpose()?;
                        out.push(RS::If(c, self.inner(a)?, b))
                    }
                }
            }
            Sk::While(c, b) => {
                if let Some(id) = self.countdown(c, b, s.line) {
                    self.enter(None, None);
                    let body = self.inner(b)?;
                    self.loops.borrow_mut().pop();
                    let iter = RE::Range(
                        Some(Box::new(RE::Lit(0, IntTy::I32))),
                        Some(Box::new(RE::Var(self.name(id)))),
                        false,
                    );
                    out.push(RS::For { label: None, var: "_".into(), iter, body });
                    return Ok(());
                }
                self.enter(None, None);
                let body = self.inner(b)?;
                self.loops.borrow_mut().pop();
                match self.cond(c)? {
                    RE::Bool(true) => out.push(RS::Loop(None, body)),
                    c => out.push(RS::While(None, c, body)),
                }
            }
            Sk::DoWhile(b, c) => {
                let (body, label) = self.stepped(b)?;
                let mut body = body;
                let c = self.cond(c)?;
                if c != RE::Bool(true) {
                    body.push(RS::If(negate(c), vec![RS::Break(None)], None));
                }
                out.push(RS::Loop(label, body));
            }
            Sk::For { init, cond, inc, body } => {
                self.for_loop(init.as_deref(), cond.as_ref(), inc.as_ref(), body, out)?
            }
            Sk::Switch(c, cases) => self.switch(c, cases, s.line, out)?,
            Sk::Break => {
                let mut l = self.loops.borrow_mut();
                match l.last_mut() {
                    Some(l) => {
                        l.used |= l.brk.is_some();
                        out.push(RS::Break(l.brk.clone()))
                    }
                    None => return no(s.line, "a `break` in the middle of a `switch` case"),
                }
            }
            Sk::Continue => {
                let mut l = self.loops.borrow_mut();
                let l = l.iter_mut().rfind(|l| !l.switch).unwrap();
                match &l.cont {
                    Some(c) => {
                        l.used = true;
                        out.push(RS::Break(Some(c.clone())))
                    }
                    None => out.push(RS::Continue(None)),
                }
            }
        }
        Ok(())
    }

    /// `while (n--)` where nothing else ever looks at `n` again: a loop that runs `n` times.
    fn countdown(&self, c: &Expr, body: &Stmt, line: u32) -> Option<DeclId> {
        let Ek::IncDec { pre: false, inc: false, e } = &narrow(c).k else { return None };
        let Ek::Var(id, _) = &e.k else { return None };
        if !e.ty.int()?.size && e.ty.int()?.signed
            || self.plan.addr_taken.contains(id)
            || !self.loops.borrow().is_empty()
        {
            return None;
        }
        let mut again = false;
        walk_stmt(body, &mut |e| again |= matches!(&e.k, Ek::Var(v, _) if v == id));
        walk_fn(self.f, &mut |e| again |= e.line > line && matches!(&e.k, Ek::Var(v, _) if v == id));
        (!again).then_some(*id)
    }

    fn enter(&self, cont: Option<String>, brk: Option<String>) {
        self.loops.borrow_mut().push(Loop { cont, brk, used: false, switch: false });
    }

    /// A loop body after which more code must run, even on `continue`.
    fn stepped(&self, b: &Stmt) -> R<(Vec<RS>, Option<String>)> {
        fn has_continue(s: &Stmt) -> bool {
            match &s.k {
                Sk::Continue => true,
                Sk::Block(b) => b.iter().any(has_continue),
                Sk::If(_, a, b) => has_continue(a) || b.as_ref().is_some_and(|b| has_continue(b)),
                Sk::Switch(_, c) => c.iter().flat_map(|c| &c.body).any(has_continue),
                _ => false,
            }
        }
        if !has_continue(b) {
            self.enter(None, None);
            let body = self.inner(b)?;
            self.loops.borrow_mut().pop();
            return Ok((body, None));
        }
        let (step, all) = (self.label("step"), self.label("all"));
        self.enter(Some(step.clone()), Some(all.clone()));
        let body = self.inner(b)?;
        self.loops.borrow_mut().pop();
        Ok((vec![RS::Labeled(step, body)], Some(all)))
    }

    fn switch(&self, c: &Expr, cases: &[Case], line: u32, out: &mut Vec<RS>) -> R<()> {
        // `switch (c)` on a character: match on `u8`, so the patterns can be `b'x'`.
        let small = narrow(c);
        let ascii = small.ty.int().is_some_and(|i| i.bits == 8)
            && cases.iter().flat_map(|c| &c.labels).all(|l| const_of(l).is_some_and(|v| (0..128).contains(&v)));
        let t = if ascii { IntTy::new(8, false) } else { c.ty.int().unwrap_or(IntTy::I32) };
        let v = coerce(self.val(if ascii { small } else { c })?, &RT::Int(t));
        let mut bodies: Vec<Vec<Stmt>> = vec![];
        let (mut falls, mut early) = (false, false);
        for (i, c) in cases.iter().enumerate() {
            // `{ ...; break; }` counts as ending in a break.
            let mut body: Vec<Stmt> = c.body.clone();
            if let [Stmt { k: Sk::Block(b), .. }] = body.as_slice() {
                body = b.clone();
            }
            body.retain(|s| !matches!(s.k, Sk::Empty));
            let ends = |s: &Stmt| matches!(s.k, Sk::Break | Sk::Return(_) | Sk::Continue) || leaves(s);
            falls |= !body.last().is_some_and(ends) && i + 1 != cases.len();
            early |= body.iter().rev().skip(1).any(own_break)
                || body.last().is_some_and(|s| !matches!(s.k, Sk::Break) && own_break(s));
            bodies.push(body);
        }
        let mut patterns = vec![];
        for c in cases {
            let mut labels = vec![];
            for l in &c.labels {
                let Some(v) = self.constant(l) else { return no(line, "a `case` that is not a constant") };
                let mut chars = false;
                walk_expr(l, &mut |e| chars |= matches!(e.k, Ek::Char(32..=126 | 9 | 10 | 13)));
                labels.push(if ascii && chars { RE::Byte(v as u8) } else { RE::Lit(t.wrap(v), t) });
            }
            patterns.push(labels);
        }
        let end = if falls || early { self.label("switch") } else { String::new() };
        if falls {
            // One labelled block per case. Jumping out of block `i` lands on the code of case `i`,
            // and running past its end reaches the next case, exactly as in C.
            let marks: Vec<String> = cases.iter().map(|_| self.label("case")).collect();
            let jump = |l: &String| vec![RS::Break(Some(l.clone()))];
            let mut arms = vec![];
            let mut default = jump(&end);
            for ((c, p), m) in cases.iter().zip(patterns).zip(&marks) {
                if c.default {
                    default = jump(m);
                } else {
                    arms.push((p, jump(m)));
                }
            }
            arms.push((vec![], default));
            let mut code = vec![RS::Match(v, arms)];
            self.loops.borrow_mut().push(Loop { cont: None, brk: Some(end.clone()), used: false, switch: true });
            for (body, m) in bodies.iter().zip(marks) {
                code = vec![RS::Labeled(m, code)];
                code.extend(self.stmts(body)?);
            }
            self.loops.borrow_mut().pop();
            out.push(RS::Labeled(end, code));
            return Ok(());
        }
        let mut arms = vec![];
        let mut default = None;
        if early {
            self.loops.borrow_mut().push(Loop { cont: None, brk: Some(end.clone()), used: false, switch: true });
        }
        for ((c, labels), mut body) in cases.iter().zip(patterns).zip(bodies) {
            if matches!(body.last(), Some(Stmt { k: Sk::Break, .. })) {
                body.pop();
            }
            let b = self.stmts(&body)?;
            if c.default {
                default = Some(b);
            } else {
                arms.push((labels, b));
            }
        }
        arms.push((vec![], default.unwrap_or_default()));
        if early {
            self.loops.borrow_mut().pop();
            out.push(RS::Labeled(end, vec![RS::Match(v, arms)]));
        } else {
            out.push(RS::Match(v, arms));
        }
        Ok(())
    }

    fn for_loop(
        &self,
        init: Option<&Stmt>,
        cond: Option<&Expr>,
        inc: Option<&Expr>,
        body: &Stmt,
        out: &mut Vec<RS>,
    ) -> R<()> {
        if let (Some(i), Some(c), Some(n)) = (init, cond, inc) {
            if let Some(r) = self.range_loop(i, c, n, body)? {
                out.push(r);
                return Ok(());
            }
        }
        let mut pre = vec![];
        let mut scoped = false;
        if let Some(i) = init {
            match &i.k {
                Sk::Expr(Expr { k: Ek::Assign(l, r), .. }) if matches!(&l.k, Ek::Var(id, _) if self.in_loop.contains(id)) =>
                {
                    let Ek::Var(id, _) = &l.k else { unreachable!() };
                    pre.push(RS::Let {
                        mutable: self.assigned.get(id).copied().unwrap_or(0) > 1,
                        name: self.name(*id),
                        ty: Some(rt(&l.ty)),
                        init: Some(self.typed(r, &l.ty)?),
                    });
                }
                Sk::Decl(v) => {
                    let all: Vec<_> = self.f.params.iter().chain(locals(self.f)).collect();
                    scoped = v.iter().any(|v| all.iter().any(|w| w.id != v.id && w.name == v.name));
                    self.stmt(i, &mut pre)?;
                }
                _ => self.stmt(i, &mut pre)?,
            }
        }
        let (mut b, label) = self.stepped(body)?;
        if let Some(n) = inc {
            self.effect(n, &mut b)?;
        }
        let c = match cond {
            Some(c) => self.cond(c)?,
            None => RE::Bool(true),
        };
        pre.push(if c == RE::Bool(true) { RS::Loop(label, b) } else { RS::While(label, c, b) });
        if scoped {
            out.push(RS::Block(pre))
        } else {
            out.extend(pre)
        }
        Ok(())
    }

    /// `for (i = a; i < b; i++)` as `for i in a..b`, only when that is exactly the same.
    fn range_loop(&self, init: &Stmt, cond: &Expr, inc: &Expr, body: &Stmt) -> R<Option<RS>> {
        let (id, ty, start) = match &init.k {
            Sk::Decl(v) if v.len() == 1 => match &v[0].init {
                Some(e) => (v[0].id, &v[0].ty, e),
                None => return Ok(None),
            },
            Sk::Expr(Expr { k: Ek::Assign(l, r), .. }) => match &l.k {
                Ek::Var(id, _) if self.in_loop.contains(id) => (*id, &l.ty, &**r),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let Some(it) = ty.int() else { return Ok(None) };
        if self.plan.addr_taken.contains(&id) || mentions(start, id) {
            return Ok(None);
        }
        let is_i = |e: &Expr| matches!(&e.k, Ek::Var(v, _) if *v == id);
        let Ek::Bin(op, l, bound) = &cond.k else { return Ok(None) };
        if !is_i(l) || !is_int(&rt(&bound.ty)) {
            return Ok(None);
        }
        let step = match &inc.k {
            Ek::IncDec { inc, e, .. } if is_i(e) => {
                if *inc {
                    1
                } else {
                    -1
                }
            }
            Ek::OpAssign { op: BinOp::Add, l, r, .. } if is_i(l) && it.signed => match const_of(r) {
                Some(v) if v > 1 && v < 1 << 16 => v,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        // Nothing in the body may touch the counter or the bound.
        let mut ok = true;
        let mut writes = vec![];
        let mut through = false;
        walk_stmt(body, &mut |e| match &e.k {
            Ek::Assign(l, _) | Ek::OpAssign { l, .. } | Ek::IncDec { e: l, .. } => {
                through |= !matches!(l.k, Ek::Var(..));
                writes.extend(owner(l));
            }
            Ek::Call(..) => through = true,
            _ => {}
        });
        ok &= !writes.contains(&id);
        walk_expr(bound, &mut |e| match &e.k {
            Ek::Var(v, _) => ok &= *v != id && !writes.contains(v) && !(through && self.plan.addr_taken.contains(v)),
            Ek::Member { .. } | Ek::Index(..) | Ek::Un(UnOp::Deref, _) => ok &= !through,
            Ek::Call(..) | Ek::Assign(..) | Ek::OpAssign { .. } | Ek::IncDec { .. } => ok = false,
            _ => {}
        });
        if !ok {
            return Ok(None);
        }
        let b = Box::new;
        let (start_e, bound_e) = (self.typed(start, ty)?, self.typed(bound, ty)?);
        let iter = match (op, step > 0) {
            (BinOp::Lt, true) => RE::Range(Some(b(start_e)), Some(b(bound_e)), false),
            (BinOp::Le, true) if it.signed => match const_of(bound) {
                _ if step > 1 => return Ok(None),
                _ => RE::Range(Some(b(start_e)), Some(b(bound_e)), true),
            },
            (BinOp::Gt, false) => {
                let low = match bound_e {
                    RE::Lit(v, t) if t.fits(v + 1) => RE::Lit(v + 1, t),
                    _ => return Ok(None),
                };
                RE::Range(Some(b(low)), Some(b(start_e)), true).method("rev", vec![])
            }
            (BinOp::Ge, false) if it.signed => match start_e {
                RE::Bin(BinOp::Sub, x, one) if matches!(*one, RE::Lit(1, _)) => {
                    RE::Range(Some(b(bound_e)), Some(x), false).method("rev", vec![])
                }
                s => RE::Range(Some(b(bound_e)), Some(b(s)), true).method("rev", vec![]),
            },
            _ => return Ok(None),
        };
        let iter = if step > 1 { iter.method("step_by", vec![RE::usize(step)]) } else { iter };
        if step > 0 && *op == BinOp::Lt {
            self.ranged.borrow_mut().insert(id);
        }
        self.enter(None, None);
        let r = self.inner(body);
        self.loops.borrow_mut().pop();
        self.ranged.borrow_mut().remove(&id);
        let mut used = false;
        walk_stmt(body, &mut |e| used |= is_i(e));
        let n = self.name(id);
        Ok(Some(RS::For { label: None, var: if used { n } else { format!("_{n}") }, iter, body: r? }))
    }

    fn decl(&self, v: &Var, out: &mut Vec<RS>) -> R<()> {
        if self.in_loop.contains(&v.id) {
            return Ok(());
        }
        self.note(&v.ty);
        let name = self.name(v.id);
        let times = self.assigned.get(&v.id).copied().unwrap_or(0);
        let mut lent = false;
        if self.raw() && matches!(v.ty, Ty::Array(..)) {
            let mut direct = HashSet::new();
            walk_fn(self.f, &mut |e| {
                if let Ek::Index(b, _) = &e.k {
                    direct.insert(&**b as *const Expr);
                }
                if let Ek::Cast(CastKind::Decay, a) = &e.k {
                    lent |= matches!(&a.k, Ek::Var(id, _) if *id == v.id) && !direct.contains(&(e as *const Expr));
                }
            });
        }
        let touched = lent || times > 0 || self.plan.written.contains(&v.id) || self.plan.addr_taken.contains(&v.id);
        if v.ty.is_ptr() && !self.raw() {
            match self.plan.ptrs.get(&v.id) {
                Some(Ptr::Cursor(_)) => {
                    let init = v.init.as_ref().map(|e| self.position(e, v.id)).transpose()?;
                    let mutable = if init.is_some() { times > 0 } else { times > 1 };
                    out.push(RS::Let { mutable, name, ty: Some(RT::Int(IntTy::USIZE)), init });
                }
                Some(Ptr::Owner { .. }) => {
                    let elem = v.ty.pointee().unwrap();
                    self.note(elem);
                    let init = v.init.as_ref().map(|e| self.alloc(e, elem)).transpose()?;
                    let mutable = self.plan.written.contains(&v.id);
                    out.push(RS::Let { mutable, name, ty: Some(RT::Vec(Box::new(rt(elem)))), init });
                    if let Some(n) = self.pos.get(&v.id) {
                        out.push(RS::Let {
                            mutable: true,
                            name: n.clone(),
                            ty: Some(RT::Int(IntTy::USIZE)),
                            init: Some(RE::usize(0)),
                        });
                    }
                }
                Some(Ptr::Row) => {
                    let init = v.init.as_ref().map(|e| self.row(e)).transpose()?;
                    out.push(RS::Let { mutable: false, name, ty: None, init });
                }
                _ => return no(v.line, format!("the pointer `{}` could not be followed", v.name)),
            }
            return Ok(());
        }
        if v.ty.is_ptr() {
            let init = v.init.as_ref().map(|e| self.raw_ptr(e)).transpose()?;
            // Writing through the pointer does not change the pointer.
            let mut moves = 0;
            walk_fn(self.f, &mut |e| {
                if let Ek::Assign(l, _) | Ek::OpAssign { l, .. } | Ek::IncDec { e: l, .. } = &e.k {
                    moves += matches!(&l.k, Ek::Var(id, _) if *id == v.id) as u32;
                }
            });
            let mutable = moves > 0;
            out.push(RS::Let { mutable, name, ty: Some(rt(&v.ty)), init });
            return Ok(());
        }
        let (init, mutable) = match (&v.init, &v.ty) {
            (Some(e), t) => (Some(self.init(e, t)?), touched),
            // C leaves these unset. Reading them unset is a bug the tester looks for in the C.
            (None, Ty::Array(..) | Ty::Struct(_)) => (Some(zero(&v.ty, &self.p.structs)), touched),
            (None, _) if self.plan.addr_taken.contains(&v.id) => (Some(zero(&v.ty, &self.p.structs)), true),
            (None, _) => (None, times > 1),
        };
        // `return`-style hoisting of `x = *p++`.
        let mut after = vec![];
        let init = match &v.init {
            Some(e) if v.ty.int().is_some() || v.ty.is_float() => {
                let h = self.hoist(&[e]);
                out.extend(self.steps(&h, true)?);
                after = self.steps(&h, false)?;
                Some(coerce(self.val_h(e, &h)?, &rt(&v.ty)))
            }
            _ => init,
        };
        out.push(RS::Let { mutable, name, ty: Some(rt(&v.ty)), init });
        out.extend(after);
        Ok(())
    }

    fn row(&self, e: &Expr) -> R<RE> {
        match &strip(e).k {
            Ek::Cast(CastKind::Decay, a) => Ok(RE::Ref(false, Box::new(self.place(a)?))),
            _ => no(e.line, "this pointer into a table"),
        }
    }

    fn init(&self, e: &Expr, t: &Ty) -> R<RE> {
        if t.is_ptr() {
            // A blank function is the setting for constants, which have no code around them.
            return match (&e.k, root(e)) {
                (Ek::Zero, _) | (_, Root::Null) => Ok(zero(t, &self.p.structs)),
                _ if self.raw() => self.raw_ptr(e),
                _ => no(e.line, "a pointer inside a constant"),
            };
        }
        if let (Ek::Init(_), Ty::Struct(s)) = (&e.k, t) {
            if self.p.structs.iter().any(|d| &d.name == s && d.union) {
                return no(e.line, "a starting value for a union");
            }
        }
        match (&e.k, t) {
            (Ek::Zero, _) => Ok(zero(t, &self.p.structs)),
            (Ek::Str(s), Ty::Array(el, n)) => {
                let i = el.int().filter(|i| i.bits == 8);
                let Some(i) = i else { return no(e.line, "a wide string") };
                let mut v: Vec<RE> = s.iter().map(|b| RE::Lit(i.wrap(*b as i128), i)).collect();
                v.resize(*n, RE::Lit(0, i));
                Ok(RE::Array(v))
            }
            (Ek::Init(v), Ty::Array(el, n)) => {
                if *n > 4096 {
                    return no(e.line, "a very long initialiser");
                }
                let mut out = v.iter().map(|x| self.init(x, el)).collect::<R<Vec<_>>>()?;
                let z = zero(el, &self.p.structs);
                out.resize(*n, z.clone());
                Ok(if out.iter().all(|x| *x == z) { RE::Repeat(Box::new(z), *n) } else { RE::Array(out) })
            }
            (Ek::Init(v), Ty::Struct(s)) => {
                let d = self.p.structs.iter().find(|d| &d.name == s).unwrap();
                let mut f = vec![];
                for (i, fd) in d.fields.iter().enumerate() {
                    let x = match v.get(i) {
                        Some(x) => self.init(x, &fd.ty)?,
                        None => zero(&fd.ty, &self.p.structs),
                    };
                    f.push((safe_name(&fd.name), x));
                }
                Ok(RE::Struct(struct_name(s), f))
            }
            (Ek::Init(v), _) if v.len() == 1 => self.init(&v[0], t),
            _ => self.typed(e, t),
        }
    }

    /// `x++` that can wait until the end of the statement, and `++x` that can go before
    /// it, because nothing else in the statement uses `x`.
    fn hoist<'e>(&self, es: &[&'e Expr]) -> Vec<Moved<'e>> {
        let mut found = vec![];
        fn go<'e>(e: &'e Expr, out: &mut Vec<Moved<'e>>) {
            match &e.k {
                Ek::IncDec { pre, inc, e: x } => {
                    if let Some(key) = key(x) {
                        out.push(Moved { key, place: x, inc: *inc, pre: *pre })
                    }
                }
                // Only parts that always run.
                Ek::Cond(c, ..) => go(c, out),
                Ek::Bin(BinOp::LAnd | BinOp::LOr, a, _) => go(a, out),
                // A nested assignment or comma writes its own steps.
                Ek::Bin(BinOp::Comma, ..) | Ek::Assign(..) | Ek::OpAssign { .. } => {}
                Ek::Un(_, a) | Ek::Cast(_, a) | Ek::Member { base: a, .. } => go(a, out),
                Ek::Bin(_, a, b) | Ek::Index(a, b) => {
                    go(a, out);
                    go(b, out);
                }
                Ek::Call(_, v) => v.iter().for_each(|x| go(x, out)),
                _ => {}
            }
        }
        es.iter().for_each(|e| go(e, &mut found));
        found.retain(|m| {
            let (mut same, mut call) = (0, false);
            for e in es {
                walk_expr(e, &mut |e| match (&e.k, &m.place.k) {
                    (Ek::Var(v, _), Ek::Var(w, _)) => same += (v == w) as i32,
                    (Ek::Member { field: v, .. }, Ek::Member { field: w, .. }) => same += (v == w) as i32,
                    (Ek::Call(..), _) => call = true,
                    _ => {}
                });
            }
            same == 1
                && match &m.place.k {
                    Ek::Var(id, _) => !self.plan.addr_taken.contains(id) && !(call && self.global(*id)),
                    _ => !call && !self.raw(),
                }
        });
        found
    }

    fn global(&self, id: DeclId) -> bool {
        self.p.globals.iter().any(|g| g.id == id)
    }

    fn steps(&self, h: &[Moved], pre: bool) -> R<Vec<RS>> {
        let mut out = vec![];
        for m in h.iter().filter(|m| m.pre == pre) {
            out.extend(self.step(m.place, m.inc)?);
        }
        Ok(out)
    }

    /// `x++` or `x--` as statements.
    fn step(&self, e: &Expr, inc: bool) -> R<Vec<RS>> {
        let op = if inc { BinOp::Add } else { BinOp::Sub };
        if e.ty.is_ptr() {
            return self.move_ptr(e, op, RE::usize(1), e.line);
        }
        if let Ty::Float(b) = e.ty {
            let (mut pre, p) = self.stable(self.place(e)?);
            pre.push(RS::OpAssign(op, p, RE::Flt(1.0, b)));
            return Ok(pre);
        }
        let Some(t) = e.ty.int() else { return no(e.line, "`++` on something that is not a number") };
        let (mut pre, p) = self.stable(self.place(e)?);
        let one = RE::Lit(1, t);
        pre.push(if t.signed && t.bits >= 32 {
            RS::OpAssign(op, p, one)
        } else {
            RS::Assign(p.clone(), p.method(wrapping(op).unwrap(), vec![one]))
        });
        Ok(pre)
    }

    /// A place that can be read and written without running its index twice.
    fn stable(&self, p: RE) -> (Vec<RS>, RE) {
        if p.pure() {
            return (vec![], p);
        }
        match p {
            RE::Index(a, i) if a.pure() => {
                let n = self.label("k");
                let l = RS::Let { mutable: false, name: n.clone(), ty: Some(RT::Int(IntTy::USIZE)), init: Some(*i) };
                (vec![l], RE::Index(a, Box::new(RE::Var(n))))
            }
            p => (vec![], p),
        }
    }

    fn move_ptr(&self, p: &Expr, op: BinOp, by: RE, line: u32) -> R<Vec<RS>> {
        if self.raw() {
            let n = self.place(p)?;
            if !n.pure() {
                return no(line, "moving a pointer in a place that itself has side effects");
            }
            let m = if op == BinOp::Add { "add" } else { "sub" };
            return Ok(vec![RS::Assign(n.clone(), n.method(m, vec![by]))]);
        }
        let Ek::Var(id, _) = &p.k else { return no(line, "a stored pointer that moves") };
        Ok(vec![RS::OpAssign(op, self.pos_var(*id, line)?, by)])
    }

    fn pos_var(&self, id: DeclId, line: u32) -> R<RE> {
        match (self.plan.ptrs.get(&id), self.pos.get(&id)) {
            (Some(Ptr::Cursor(_)), _) => Ok(RE::Var(self.name(id))),
            (_, Some(n)) => Ok(RE::Var(n.clone())),
            _ => no(line, "a pointer that moves in a way this tool cannot follow"),
        }
    }

    /// An expression used only for what it does.
    fn effect(&self, e: &Expr, out: &mut Vec<RS>) -> R<()> {
        match &e.k {
            Ek::Cast(CastKind::ToVoid, x) if matches!(x.k, Ek::Call(..) | Ek::Cast(CastKind::ToVoid, _)) => {
                self.effect(x, out)?
            }
            Ek::Cast(CastKind::ToVoid, x) if x.ty.is_ptr() => {}
            Ek::Cast(CastKind::ToVoid, x) => {
                let (v, _) = self.val(x)?;
                if !v.pure() {
                    out.push(RS::Expr(v))
                }
            }
            Ek::Bin(BinOp::Comma, a, b) => {
                self.effect(a, out)?;
                self.effect(b, out)?;
            }
            Ek::IncDec { inc, e, .. } => {
                let h = self.hoist(&[e]);
                let s = self.with(&h, || self.step(e, *inc))?;
                out.extend(self.steps(&h, true)?);
                out.extend(s);
                out.extend(self.steps(&h, false)?);
            }
            Ek::Assign(l, r) => {
                if l.ty.is_ptr() {
                    return self.assign_ptr(l, r, e.line, out);
                }
                if let Ek::Assign(..) = &r.k {
                    // `a = b = c`
                    self.effect(r, out)?;
                    let Ek::Assign(m, _) = &r.k else { unreachable!() };
                    let (v, p) = (self.val(m)?, self.place(l)?);
                    if !v.0.pure() || l.ty.is_ptr() {
                        return no(e.line, "this chain of assignments");
                    }
                    out.push(RS::Assign(p, coerce(v, &rt(&l.ty))));
                    return Ok(());
                }
                let h = self.hoist(&[l, r]);
                let v = coerce(self.val_h(r, &h)?, &rt(&l.ty));
                let p = self.with(&h, || self.place(l))?;
                out.extend(self.steps(&h, true)?);
                // `x = x + y` reads better as `x += y`.
                match v {
                    RE::Bin(op, a, b)
                        if *a == p && p.pure() && !op.is_cmp() && !matches!(op, BinOp::LAnd | BinOp::LOr) =>
                    {
                        out.push(RS::OpAssign(op, p, *b))
                    }
                    v => out.push(RS::Assign(p, v)),
                }
                out.extend(self.steps(&h, false)?);
            }
            Ek::OpAssign { op, l, r, comp } => {
                if l.ty.is_ptr() {
                    let (n, t) = self.val(r)?;
                    let RT::Int(i) = t else { return no(e.line, "this pointer step") };
                    let by = match (&n, self.raw()) {
                        (_, true) => {
                            let v = self.place(l)?;
                            if !v.pure() {
                                return no(e.line, "moving a pointer in a place that itself has side effects");
                            }
                            let n = coerce((n, RT::Int(i)), &RT::Int(IntTy::ISIZE));
                            let n = if *op == BinOp::Sub { RE::Neg(Box::new(n)) } else { n };
                            out.push(RS::Assign(v.clone(), v.method("offset", vec![n])));
                            return Ok(());
                        }
                        (RE::Lit(v, _), _) if *v >= 0 => RE::usize(*v),
                        _ if !i.signed => coerce((n, RT::Int(i)), &RT::Int(IntTy::USIZE)),
                        _ => {
                            let Ek::Var(id, _) = &l.k else { return no(e.line, "a stored pointer that moves") };
                            let p = self.pos_var(*id, e.line)?;
                            out.push(RS::Assign(p.clone(), signed_move(p, n, *op)));
                            return Ok(());
                        }
                    };
                    out.extend(self.move_ptr(l, *op, by, e.line)?);
                    return Ok(());
                }
                let h = self.hoist(&[l, r]);
                let rv = self.val_h(r, &h)?;
                let place = self.with(&h, || self.place(l))?;
                let (pre, p) = self.stable(place);
                out.extend(self.steps(&h, true)?);
                if !p.pure() {
                    return no(e.line, "an update of a place that itself has side effects");
                }
                out.extend(pre);
                if comp.is_float() {
                    let (lt, ct) = (rt(&l.ty), rt(comp));
                    let rv = coerce(rv, &ct);
                    out.push(if lt == ct {
                        RS::OpAssign(*op, p, rv)
                    } else {
                        let wide = coerce((p.clone(), lt.clone()), &ct);
                        RS::Assign(p, coerce((RE::bin(*op, wide, rv), ct), &lt))
                    });
                    out.extend(self.steps(&h, false)?);
                    return Ok(());
                }
                let (Some(lt), Some(ct)) = (l.ty.int(), comp.int()) else {
                    return no(e.line, "this kind of update");
                };
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                let rv = if shift { shift_amount(rv) } else { coerce(rv, &RT::Int(ct)) };
                if lt.same_repr(ct) {
                    let rv = if shift || lt == ct { rv } else { coerce((rv, RT::Int(ct)), &RT::Int(lt)) };
                    match (ct.signed, wrapping(*op)) {
                        (false, Some(w)) => out.push(RS::Assign(p.clone(), p.method(w, vec![rv]))),
                        _ => out.push(RS::OpAssign(*op, p, rv)),
                    }
                } else {
                    let wide = p.clone().cast(RT::Int(ct));
                    let v = self.arith(*op, wide, rv, ct);
                    out.push(RS::Assign(p, coerce((v, RT::Int(ct)), &rt(&l.ty))));
                }
                out.extend(self.steps(&h, false)?);
            }
            Ek::Call(name, args) if name == "assert" && !self.plans.contains_key(name) => {
                out.push(RS::Expr(RE::Call("assert!".into(), vec![self.cond(&args[0])?])));
            }
            Ek::Call(name, args) => {
                if let Some(s) = self.library_stmt(name, args, e.line)? {
                    out.push(s);
                    return Ok(());
                }
                let h = self.hoist(&[e]);
                let v = self.val_h(e, &h)?;
                out.extend(self.steps(&h, true)?);
                out.push(RS::Expr(v.0));
                out.extend(self.steps(&h, false)?);
            }
            Ek::Cond(c, a, b) => {
                let (mut x, mut y) = (vec![], vec![]);
                self.effect(a, &mut x)?;
                self.effect(b, &mut y)?;
                out.push(RS::If(self.cond(c)?, x, Some(y)));
            }
            Ek::Cast(_, x) => self.effect(x, out)?,
            _ => {
                let (v, _) = self.val(e)?;
                if !v.pure() {
                    out.push(RS::Expr(v))
                }
            }
        }
        Ok(())
    }

    fn assign_ptr(&self, l: &Expr, r: &Expr, line: u32, out: &mut Vec<RS>) -> R<()> {
        if self.raw() {
            let (r, l) = (self.raw_ptr(r)?, self.place(l)?);
            out.push(RS::Assign(l, r));
            return Ok(());
        }
        let Ek::Var(id, _) = &l.k else { return no(line, "storing a pointer") };
        match self.plan.ptrs.get(id) {
            Some(Ptr::Row) => out.push(RS::Assign(RE::Var(self.name(*id)), self.row(r)?)),
            Some(Ptr::Owner { .. }) if root(r) == Root::Heap => {
                let v = self.alloc(r, l.ty.pointee().unwrap())?;
                out.push(RS::Assign(RE::Var(self.name(*id)), v));
            }
            _ => {
                let v = self.position(r, *id)?;
                out.push(RS::Assign(self.pos_var(*id, line)?, v));
            }
        }
        Ok(())
    }

    fn library_stmt(&self, name: &str, args: &[Expr], line: u32) -> R<Option<RS>> {
        fn bare(e: &Expr) -> &Expr {
            match &e.k {
                Ek::Cast(CastKind::PtrBits | CastKind::PtrSame, x) => bare(x),
                _ => e,
            }
        }
        let known = matches!(name, "free" | "memset" | "memcpy" | "memmove") && !self.plans.contains_key(name);
        if !known {
            return Ok(None);
        }
        if self.raw() {
            let bytes = RT::Raw(Box::new(RT::Int(IntTy::new(8, false))));
            if name == "free" {
                self.used.borrow_mut().insert("#heap".into());
                let p = self.raw_ptr(bare(&args[0]))?.cast(bytes);
                return Ok(Some(RS::Expr(RE::Call("free".into(), vec![p]))));
            }
            let to = self.raw_ptr(bare(&args[0]))?.cast(bytes.clone());
            let n = coerce(self.val(&args[2])?, &RT::Int(IntTy::USIZE));
            return Ok(Some(RS::Expr(if name == "memset" {
                let v = coerce(self.val(&args[1])?, &RT::Int(IntTy::new(8, false)));
                RE::Call("std::ptr::write_bytes".into(), vec![to, v, n])
            } else {
                let from = self.raw_ptr(bare(&args[1]))?.cast(bytes);
                let f = if name == "memcpy" { "std::ptr::copy_nonoverlapping" } else { "std::ptr::copy" };
                RE::Call(f.into(), vec![from, to, n])
            })));
        }
        if name == "free" {
            let Ek::Var(id, _) = &bare(&args[0]).k else { return no(line, "freeing something that is not a variable") };
            return match self.plan.ptrs.get(id) {
                Some(Ptr::Owner { moved: false }) => {
                    Ok(Some(RS::Expr(RE::Call("drop".into(), vec![RE::Var(self.name(*id))]))))
                }
                _ => no(line, "freeing memory this function did not allocate"),
            };
        }
        let part = |e: &Expr, n: &RE| -> R<RE> {
            match self.ptr(bare(e))? {
                Pv::Safe { buf, off, one: false, .. } => {
                    let r = match off {
                        None => RE::Range(None, Some(Box::new(n.clone())), false),
                        Some(o) => RE::Range(
                            Some(Box::new(o.clone())),
                            Some(Box::new(RE::bin(BinOp::Add, o, n.clone()))),
                            false,
                        ),
                    };
                    Ok(buf.index(r))
                }
                _ => no(line, format!("this use of `{name}`")),
            }
        };
        let dst = bare(&args[0]);
        let elem = dst.ty.pointee().cloned().unwrap_or(Ty::Void);
        let n = self.count(&args[2], &elem)?;
        if !n.pure() {
            return no(line, format!("a side effect in the size given to `{name}`"));
        }
        if name == "memset" {
            let Some(i) = elem.int() else { return no(line, "`memset` on something that is not numbers") };
            let v = match const_of(&args[1]) {
                Some(0) => RE::Lit(0, i),
                _ if i.bits == 8 => coerce(self.val(&args[1])?, &RT::Int(i)),
                _ => return no(line, "`memset` with a value other than 0 on wide numbers"),
            };
            return Ok(Some(RS::Expr(part(dst, &n)?.method("fill", vec![v]))));
        }
        let src = bare(&args[1]);
        if src.ty.pointee() != Some(&elem) {
            return no(line, "`memcpy` between different types");
        }
        let (a, b) = (ptr_owner(dst), ptr_owner(src));
        if a.map(|a| base(a, &self.plan)) == b.map(|b| base(b, &self.plan)) {
            if let (true, Pv::Safe { buf, off: d, one: false, .. }, Pv::Safe { off: s, one: false, .. }) =
                (name == "memmove" && a.is_some(), self.ptr(dst)?, self.ptr(src)?)
            {
                let (d, s) = (d.unwrap_or(RE::usize(0)), s.unwrap_or(RE::usize(0)));
                let end = if s == RE::usize(0) { n } else { RE::bin(BinOp::Add, s.clone(), n) };
                let from = RE::Range(Some(Box::new(s)), Some(Box::new(end)), false);
                return Ok(Some(RS::Expr(buf.method("copy_within", vec![from, d]))));
            }
            return no(line, "`memcpy` inside one buffer");
        }
        let s = RE::Ref(false, Box::new(part(src, &n)?));
        Ok(Some(RS::Expr(part(dst, &n)?.method("copy_from_slice", vec![s]))))
    }

    /// A size in bytes, as a number of elements.
    fn count(&self, e: &Expr, elem: &Ty) -> R<RE> {
        let Some((size, _)) = layout(elem, &self.p.structs) else { return no(e.line, "a size of unknown type") };
        let usize_ = RT::Int(IntTy::USIZE);
        if let Some(v) = self.constant(e) {
            return if v % size as i128 == 0 {
                Ok(RE::usize(v / size as i128))
            } else {
                no(e.line, "a size that is not a whole number of elements")
            };
        }
        fn uncast(e: &Expr) -> &Expr {
            match &e.k {
                Ek::Cast(CastKind::Int, x)
                    if matches!(x.k, Ek::Bin(..)) && e.ty.int().is_some_and(|i| i.bits == 64) =>
                {
                    if x.ty.int().is_some_and(|i| i.bits == 64) {
                        uncast(x)
                    } else {
                        e
                    }
                }
                _ => e,
            }
        }
        if let Ek::Bin(BinOp::Mul, a, b) = &uncast(e).k {
            for (n, s) in [(a, b), (b, a)] {
                if self.constant(s) == Some(size as i128) {
                    return Ok(coerce(self.val(n)?, &usize_));
                }
            }
        }
        if size == 1 {
            return Ok(coerce(self.val(e)?, &usize_));
        }
        no(e.line, "a size that is not written as `count * sizeof(type)`")
    }

    fn constant(&self, e: &Expr) -> Option<i128> {
        match &e.k {
            Ek::SizeOf(t) => layout(t, &self.p.structs).map(|l| l.0 as i128),
            Ek::Cast(CastKind::Int, x) => Some(e.ty.int()?.wrap(self.constant(x)?)),
            Ek::Bin(op, a, b) => fold(*op, self.constant(a)?, self.constant(b)?, e.ty.int()?),
            _ => const_of(e),
        }
    }

    fn alloc(&self, e: &Expr, elem: &Ty) -> R<RE> {
        match &strip(e).k {
            Ek::Cast(CastKind::PtrBits, x) => self.alloc(x, elem),
            Ek::Call(f, args) => {
                let z = Box::new(zero(elem, &self.p.structs));
                let n = if f == "malloc" {
                    self.count(&args[0], elem)?
                } else {
                    let size = layout(elem, &self.p.structs).map(|l| l.0 as i128);
                    if self.constant(&args[1]) != size {
                        return no(e.line, "`calloc` with a size that is not the element's size");
                    }
                    coerce(self.val(&args[0])?, &RT::Int(IntTy::USIZE))
                };
                Ok(RE::VecRepeat(z, Box::new(n)))
            }
            _ => no(e.line, "this allocation"),
        }
    }

    // ------------------------------------------------------------ pointers

    /// Where inside its buffer the pointer `e` points, for the cursor or moved pointer `to`.
    fn position(&self, e: &Expr, to: DeclId) -> R<RE> {
        match self.ptr(e)? {
            Pv::Safe { off, id: Some(id), .. } if id == base(to, &self.plan) => Ok(off.unwrap_or(RE::usize(0))),
            _ => no(e.line, "a pointer that changes buffers"),
        }
    }

    fn ptr(&self, e: &Expr) -> R<Pv> {
        if self.raw() {
            return Ok(Pv::Raw(self.raw_ptr(e)?));
        }
        let e = strip(e);
        match &e.k {
            Ek::Var(id, _) => {
                let b = base(*id, &self.plan);
                let buf = RE::Var(self.name(b));
                match self.plan.ptrs.get(id) {
                    Some(Ptr::Cursor(_)) => {
                        let is_ref = matches!(self.plan.ptrs.get(&b), Some(Ptr::Param { .. }));
                        Ok(Pv::Safe { buf, off: Some(RE::Var(self.name(*id))), one: false, is_ref, id: Some(b) })
                    }
                    Some(Ptr::Param { slice, .. }) => {
                        let off = self.pos.get(id).map(|n| RE::Var(n.clone()));
                        Ok(Pv::Safe { buf, off, one: !slice, is_ref: true, id: Some(b) })
                    }
                    Some(Ptr::Owner { .. }) => {
                        let off = self.pos.get(id).map(|n| RE::Var(n.clone()));
                        Ok(Pv::Safe { buf, off, one: false, is_ref: false, id: Some(b) })
                    }
                    Some(Ptr::Row) => Ok(Pv::Safe { buf, off: None, one: false, is_ref: true, id: Some(b) }),
                    None => no(e.line, "a pointer this tool cannot follow"),
                }
            }
            Ek::Cast(CastKind::Decay, a) => match &a.k {
                Ek::Str(s) => Ok(Pv::Safe { buf: byte_string(s), off: None, one: false, is_ref: true, id: None }),
                _ => {
                    let id = if let Ek::Var(id, _) = &a.k { Some(*id) } else { None };
                    let buf = self.place(a)?;
                    if !buf.pure() {
                        return no(e.line, "a side effect inside an array's address");
                    }
                    Ok(Pv::Safe { buf, off: None, one: false, is_ref: false, id })
                }
            },
            Ek::Bin(op @ (BinOp::Add | BinOp::Sub), a, b) => {
                let (p, n) = if a.ty.is_ptr() { (a, b) } else { (b, a) };
                self.offset(self.ptr(p)?, n, *op, e.line)
            }
            Ek::Un(UnOp::Addr, x) => match &x.k {
                Ek::Index(b, i) => self.offset(self.ptr(b)?, i, BinOp::Add, e.line),
                Ek::Un(UnOp::Deref, p) => self.ptr(p),
                _ => Ok(Pv::Addr(self.place(x)?)),
            },
            Ek::IncDec { pre, inc, e: x } => {
                let Ek::Var(id, _) = &x.k else { return no(e.line, "a stored pointer that moves") };
                let Pv::Safe { buf, off, one, is_ref, id: b } = self.ptr(x)? else { unreachable!() };
                if self.hoisted(x) {
                    return Ok(Pv::Safe { buf, off, one, is_ref, id: b });
                }
                let at = self.pos_var(*id, e.line)?;
                let op = if *inc { BinOp::Add } else { BinOp::Sub };
                let step = RS::OpAssign(op, at.clone(), RE::usize(1));
                let off = if *pre {
                    RE::Block(vec![step], Box::new(at))
                } else {
                    let n = self.label("at");
                    let keep = RS::Let { mutable: false, name: n.clone(), ty: None, init: Some(at) };
                    RE::Block(vec![keep, step], Box::new(RE::Var(n)))
                };
                Ok(Pv::Safe { buf, off: Some(off), one, is_ref, id: b })
            }
            Ek::Cond(c, a, b) => match (self.ptr(a)?, self.ptr(b)?) {
                (Pv::Safe { buf, off: x, is_ref, id, .. }, Pv::Safe { off: y, id: id2, .. })
                    if id.is_some() && id == id2 =>
                {
                    let z = |o: Option<RE>| Box::new(o.unwrap_or(RE::usize(0)));
                    let off = RE::If(Box::new(self.cond(c)?), z(x), z(y));
                    Ok(Pv::Safe { buf, off: Some(off), one: false, is_ref, id })
                }
                _ => no(e.line, "a pointer that may belong to two buffers"),
            },
            _ => no(e.line, "a pointer this tool cannot follow"),
        }
    }

    fn offset(&self, p: Pv, n: &Expr, op: BinOp, line: u32) -> R<Pv> {
        let Pv::Safe { buf, off, one, is_ref, id } = p else { return no(line, "moving the address of a single value") };
        if one {
            return no(line, "moving a pointer to one element");
        }
        Ok(Pv::Safe { off: Some(self.add_off(off, n, op)?), buf, one, is_ref, id })
    }

    fn add_off(&self, off: Option<RE>, n: &Expr, op: BinOp) -> R<RE> {
        // `a[n - 1]`: if `n` is 0 the C reads outside the array, so stopping is right.
        if let (None, Ek::Bin(BinOp::Sub, x, y), BinOp::Add) = (&off, &n.k, op) {
            if n.ty.int().is_some_and(|i| !i.signed && i.bits == 64) {
                let u = RT::Int(IntTy::USIZE);
                return Ok(RE::bin(BinOp::Sub, coerce(self.val(x)?, &u), coerce(self.val(y)?, &u)));
            }
        }
        let (v, t) = self.val(n)?;
        let RT::Int(i) = t else { return no(n.line, "this index") };
        let usize_ = RT::Int(IntTy::USIZE);
        let Some(o) = off else {
            return Ok(match (op, &v) {
                (BinOp::Sub, _) => signed_move(RE::usize(0), v, op),
                (_, RE::Lit(k, _)) if *k < 0 => return no(n.line, "a constant index before the start of a buffer"),
                _ => coerce((v, t), &usize_),
            });
        };
        Ok(match &v {
            RE::Lit(0, _) => o,
            RE::Lit(k, _) => {
                let up = (*k > 0) == (op == BinOp::Add);
                RE::bin(if up { BinOp::Add } else { BinOp::Sub }, o, RE::usize(k.abs()))
            }
            _ if !i.signed => RE::Bin(op, Box::new(o), Box::new(coerce((v, t), &usize_))),
            _ => signed_move(o, v, op),
        })
    }

    fn raw_ptr(&self, e: &Expr) -> R<RE> {
        Ok(match &e.k {
            Ek::Cast(CastKind::PtrSame, x) => self.raw_ptr(x)?,
            Ek::Cast(CastKind::PtrBits, x) => {
                let p = self.raw_ptr(x)?;
                p.cast(rt(&e.ty))
            }
            Ek::Cast(CastKind::PtrNumber, x) => coerce(self.val(x)?, &RT::Int(IntTy::USIZE)).cast(rt(&e.ty)),
            Ek::Cast(CastKind::Null, _) => RE::Code("std::ptr::null_mut()".into()),
            Ek::Cast(CastKind::Decay, a) => {
                if let Ek::Str(s) = &a.k {
                    let p = byte_string(s).method("as_ptr", vec![]).method("cast_mut", vec![]);
                    let signed = e.ty.pointee().and_then(|t| t.int()).is_some_and(|i| i.signed);
                    return Ok(if signed { p.method("cast::<i8>", vec![]) } else { p });
                }
                let p = self.place(a)?;
                if owner(a).is_some_and(|id| !self.names.contains_key(&id)) {
                    return Ok(p.method("as_ptr", vec![]).method("cast_mut", vec![]));
                }
                p.method("as_mut_ptr", vec![])
            }
            Ek::Var(id, _) => RE::Var(self.name(*id)),
            Ek::Member { .. } | Ek::Index(..) | Ek::Un(UnOp::Deref, _) => self.place(e)?,
            Ek::Un(UnOp::Addr, x) => match &x.k {
                Ek::Index(b, i) if b.ty.is_ptr() => self.raw_move(b, i, BinOp::Add)?,
                Ek::Un(UnOp::Deref, p) => self.raw_ptr(p)?,
                _ => RE::Call("std::ptr::addr_of_mut!".into(), vec![self.place(x)?]),
            },
            Ek::Bin(op @ (BinOp::Add | BinOp::Sub), a, b) => {
                if a.ty.is_ptr() {
                    self.raw_move(a, b, *op)?
                } else {
                    self.raw_move(b, a, *op)?
                }
            }
            Ek::Cond(c, a, b) => {
                RE::If(Box::new(self.cond(c)?), Box::new(self.raw_ptr(a)?), Box::new(self.raw_ptr(b)?))
            }
            Ek::IncDec { pre, inc, e: x } => {
                let v = self.place(x)?;
                if !v.pure() {
                    return no(e.line, "`++` on a place that itself has side effects");
                }
                if self.hoisted(x) {
                    return Ok(v);
                }
                let s = self.step(x, *inc)?;
                if *pre {
                    RE::Block(s, Box::new(v))
                } else {
                    let n = self.label("at");
                    let mut b = vec![RS::Let { mutable: false, name: n.clone(), ty: None, init: Some(v) }];
                    b.extend(s);
                    RE::Block(b, Box::new(RE::Var(n)))
                }
            }
            Ek::Call(f, args)
                if matches!(f.as_str(), "malloc" | "calloc" | "realloc") && !self.plans.contains_key(f) =>
            {
                self.used.borrow_mut().insert("#heap".into());
                let size = RT::Int(IntTy::USIZE);
                let mut v = vec![];
                for a in args {
                    v.push(if a.ty.is_ptr() { self.raw_ptr(a)? } else { coerce(self.val(a)?, &size) });
                }
                RE::Call(f.clone(), v)
            }
            Ek::Call(f, args) => {
                let v = self.call(f, args, e)?.0;
                match self.plans.get(f).and_then(|p| p.ret.filter(|_| p.raw.is_none())) {
                    None => v,
                    Some((RetPtr::Text, null)) => {
                        let signed = e.ty.pointee().and_then(|t| t.int()).is_some_and(|i| i.signed);
                        let to = if signed { ".cast::<i8>()" } else { "" };
                        if null {
                            let f = RE::Code(format!("|s| s.as_ptr().cast_mut(){to}"));
                            v.method("map_or", vec![RE::Code("std::ptr::null_mut()".into()), f])
                        } else {
                            v.method(&format!("as_ptr().cast_mut{}", if signed { "().cast::<i8>" } else { "" }), vec![])
                        }
                    }
                    Some((RetPtr::Rest(id), null)) => {
                        let m = self.plans[f].written.contains(&id);
                        let get = if m { "as_mut_ptr()" } else { "as_ptr().cast_mut()" };
                        if null {
                            let f = RE::Code(format!("|s| s.{get}"));
                            v.method("map_or", vec![RE::Code("std::ptr::null_mut()".into()), f])
                        } else {
                            v.method(get.trim_end_matches("()"), vec![])
                        }
                    }
                    Some(_) => return no(e.line, format!("the pointer that `{f}` returns")),
                }
            }
            Ek::Assign(l, r) => {
                let p = self.place(l)?;
                if !p.pure() {
                    return no(e.line, "an assignment used as a value, to a place with side effects");
                }
                let mut s = vec![];
                self.assign_ptr(l, r, e.line, &mut s)?;
                RE::Block(s, Box::new(p))
            }
            Ek::Bin(BinOp::Comma, a, b) => {
                let mut s = vec![];
                self.effect(a, &mut s)?;
                RE::Block(s, Box::new(self.raw_ptr(b)?))
            }
            _ => return no(e.line, "this pointer expression"),
        })
    }

    fn raw_move(&self, p: &Expr, n: &Expr, op: BinOp) -> R<RE> {
        let v = coerce(self.val(n)?, &RT::Int(IntTy::ISIZE));
        let v = match (op, v) {
            (BinOp::Add, v) => v,
            (_, RE::Lit(k, t)) => RE::Lit(-k, t),
            (_, v) => RE::Neg(Box::new(v)),
        };
        let p = self.raw_ptr(p)?;
        Ok(p.method("offset", vec![v]))
    }

    /// The Rust place for a C lvalue.
    fn place(&self, e: &Expr) -> R<RE> {
        self.note(&e.ty);
        match &e.k {
            Ek::Var(id, n) => {
                if self.names.contains_key(id) {
                    return Ok(RE::Var(self.name(*id)));
                }
                self.used.borrow_mut().insert(n.clone());
                Ok(RE::Var(n.to_uppercase()))
            }
            Ek::Index(b, i) => {
                // An array that is right here can be indexed directly, in both tiers.
                if let (true, Ek::Cast(CastKind::Decay, a)) = (self.raw(), &b.k) {
                    if !matches!(a.k, Ek::Str(_)) {
                        let i = self.add_off(None, i, BinOp::Add)?;
                        return Ok(self.place(a)?.index(i));
                    }
                }
                if self.raw() {
                    return Ok(RE::Deref(Box::new(self.raw_move(b, i, BinOp::Add)?)));
                }
                match self.ptr(b)? {
                    Pv::Safe { buf, off, one: false, .. } => {
                        let i = self.add_off(off, i, BinOp::Add)?;
                        Ok(buf.index(i))
                    }
                    _ => no(e.line, "indexing a single value"),
                }
            }
            Ek::Un(UnOp::Deref, p) => match self.ptr(p)? {
                Pv::Raw(p) => Ok(RE::Deref(Box::new(p))),
                Pv::Safe { buf, one: true, .. } => Ok(RE::Deref(Box::new(buf))),
                Pv::Safe { buf, off, .. } => Ok(buf.index(off.unwrap_or(RE::usize(0)))),
                Pv::Addr(p) => Ok(p),
            },
            Ek::Member { base, field, arrow } => {
                let b = if *arrow {
                    match self.ptr(base)? {
                        Pv::Raw(p) => RE::Deref(Box::new(p)),
                        Pv::Safe { buf, one: true, .. } => buf,
                        Pv::Safe { buf, off, .. } => buf.index(off.unwrap_or(RE::usize(0))),
                        Pv::Addr(p) => p,
                    }
                } else {
                    self.place(base)?
                };
                Ok(RE::Field(Box::new(b), safe_name(field)))
            }
            _ => no(e.line, "assigning to this expression"),
        }
    }

    // ------------------------------------------------------------ values

    fn typed(&self, e: &Expr, t: &Ty) -> R<RE> {
        Ok(coerce(self.val(e)?, &rt(t)))
    }

    fn hoisted(&self, e: &Expr) -> bool {
        key(e).is_some_and(|k| HOISTED.with(|h| h.borrow().contains(&k)))
    }
    fn with<T>(&self, h: &[Moved], f: impl FnOnce() -> R<T>) -> R<T> {
        let old = HOISTED.with(|c| c.replace(h.iter().map(|x| x.key.clone()).collect()));
        let r = f();
        HOISTED.with(|c| c.replace(old));
        r
    }
    fn val_h(&self, e: &Expr, h: &[Moved]) -> R<V> {
        self.with(h, || self.val(e))
    }

    /// A C condition as a Rust `bool`.
    fn cond(&self, e: &Expr) -> R<RE> {
        if let Some((p, is_null)) = null_test(e) {
            if self.raw() {
                let t = self.raw_ptr(p)?.method("is_null", vec![]);
                return Ok(if is_null { t } else { negate(t) });
            }
            if let Ek::Var(id, _) = &p.k {
                if let Some(Ptr::Owner { moved: false }) = self.plan.ptrs.get(id) {
                    return Ok(RE::Bool(!is_null));
                }
            }
            return no(e.line, "a null check in the middle of a function");
        }
        match &e.k {
            Ek::Un(UnOp::LNot, x) => Ok(negate(self.cond(x)?)),
            Ek::Cast(CastKind::ToBool, x) => self.cond(x),
            Ek::Bin(op @ (BinOp::LAnd | BinOp::LOr), a, b) => {
                let (a, b) = (self.cond(a)?, self.cond(b)?);
                Ok(match (op, a, b) {
                    (BinOp::LOr, RE::Bool(false), x) | (BinOp::LAnd, RE::Bool(true), x) => x,
                    (BinOp::LOr, x, RE::Bool(false)) | (BinOp::LAnd, x, RE::Bool(true)) => x,
                    (_, a, b) => RE::Bin(*op, Box::new(a), Box::new(b)),
                })
            }
            // Widening does not change whether a number is zero.
            _ => Ok(coerce(self.val(narrow(e))?, &RT::Bool)),
        }
    }

    fn arith(&self, op: BinOp, l: RE, r: RE, t: IntTy) -> RE {
        if let (RE::Lit(a, _), RE::Lit(b, _)) = (&l, &r) {
            if let Some(v) = fold(op, *a, *b, t) {
                return RE::Lit(v, t);
            }
        }
        match (t.signed, wrapping(op)) {
            (false, Some(w)) => match l {
                RE::Block(s, tail) => RE::Block(s, Box::new(tail.method(w, vec![r]))),
                l => l.method(w, vec![r]),
            },
            _ => RE::bin(op, l, r),
        }
    }

    fn val(&self, e: &Expr) -> R<V> {
        let int = |e: &Expr| e.ty.int().ok_or_else(|| Refusal { line: e.line, why: "this kind of value".into() });
        Ok(match &e.k {
            Ek::Int(v) => (RE::Lit(*v, int(e)?), rt(&e.ty)),
            Ek::Float(v) => (coerce((RE::Flt(*v, 64), RT::Float(64)), &rt(&e.ty)), rt(&e.ty)),
            Ek::Char(v) => {
                let t = int(e)?;
                if (32..127).contains(v) || *v == 9 || *v == 10 || *v == 13 {
                    (RE::Byte(*v as u8).cast(RT::Int(t)), RT::Int(t))
                } else {
                    (RE::Lit(*v, t), RT::Int(t))
                }
            }
            Ek::SizeOf(t) => match layout(t, &self.p.structs) {
                Some((n, _)) => (RE::usize(n as i128), RT::Int(IntTy::USIZE)),
                None => return no(e.line, "`sizeof` of this type"),
            },
            Ek::Var(..) | Ek::Index(..) | Ek::Member { .. } | Ek::Un(UnOp::Deref, _) => {
                if e.ty.is_ptr() {
                    return no(e.line, "a pointer used as a value");
                }
                let p = self.place(e)?;
                // Byte strings are `u8`, C's are `char`.
                if matches!(&p, RE::Index(b, _) if matches!(&**b, RE::Code(_))) {
                    let u8_ = RT::Int(IntTy::new(8, false));
                    return Ok((coerce((p, u8_), &rt(&e.ty)), rt(&e.ty)));
                }
                (p, rt(&e.ty))
            }
            Ek::Un(UnOp::Neg, x) if e.ty.is_float() => match self.typed(x, &e.ty)? {
                RE::Flt(v, b) => (RE::Flt(-v, b), rt(&e.ty)),
                x => (RE::Neg(Box::new(x)), rt(&e.ty)),
            },
            Ek::Un(UnOp::Neg, x) => {
                let t = int(e)?;
                match self.typed(x, &e.ty)? {
                    RE::Lit(v, _) if !t.signed || t.fits(-v) => (RE::Lit(t.wrap(-v), t), RT::Int(t)),
                    x if t.signed => (RE::Neg(Box::new(x)), RT::Int(t)),
                    x => (x.method("wrapping_neg", vec![]), RT::Int(t)),
                }
            }
            Ek::Un(UnOp::Not, x) => {
                let t = int(e)?;
                match self.typed(x, &e.ty)? {
                    RE::Lit(v, _) => (RE::Lit(t.wrap(!v), t), RT::Int(t)),
                    x => (RE::Not(Box::new(x)), RT::Int(t)),
                }
            }
            Ek::Un(UnOp::LNot, _) | Ek::Bin(BinOp::LAnd | BinOp::LOr, ..) | Ek::Cast(CastKind::ToBool, _) => {
                (self.cond(e)?, RT::Bool)
            }
            Ek::Un(UnOp::Addr, _) => return no(e.line, "an address used as a value"),
            Ek::Bin(BinOp::Comma, a, b) => {
                let mut s = vec![];
                self.effect(a, &mut s)?;
                let (v, t) = self.val(b)?;
                (if s.is_empty() { v } else { RE::Block(s, Box::new(v)) }, t)
            }
            Ek::Bin(op, a, b) if op.is_cmp() => (self.compare(*op, a, b, e.line)?, RT::Bool),
            Ek::Bin(BinOp::Sub, a, b) if a.ty.is_ptr() && b.ty.is_ptr() => {
                let is = RT::Int(IntTy::ISIZE);
                if self.raw() {
                    return Ok((self.raw_ptr(a)?.method("offset_from", vec![self.raw_ptr(b)?]), is));
                }
                let (x, y) = self.same_buffer(a, b, e.line)?;
                let u = RT::Int(IntTy::USIZE);
                if matches!(y, RE::Lit(0, _)) {
                    return Ok((x, u));
                }
                (RE::bin(BinOp::Sub, coerce((x, u.clone()), &is), coerce((y, u), &is)), is)
            }
            Ek::Bin(op, a, b) if e.ty.is_float() => {
                (RE::bin(*op, self.typed(a, &e.ty)?, self.typed(b, &e.ty)?), rt(&e.ty))
            }
            Ek::Bin(op, a, b) => {
                let t = int(e)?;
                if matches!(op, BinOp::Shl | BinOp::Shr) {
                    let l = coerce(self.val(a)?, &RT::Int(t));
                    let r = shift_amount(self.val(b)?);
                    return Ok((self.arith(*op, l, r, t), RT::Int(t)));
                }
                let (l, r) = (self.val(a)?, self.val(b)?);
                // `usize` and `u64` hold the same numbers; prefer the one already in use.
                let t = match (&l.1, &r.1) {
                    (RT::Int(x), _) if x.size && x.same_repr(t) => *x,
                    (_, RT::Int(x)) if x.size && x.same_repr(t) => *x,
                    _ => t,
                };
                let next = *op == BinOp::Add
                    && !t.signed
                    && matches!(r.0, RE::Lit(1, _))
                    && matches!(&a.k, Ek::Var(id, _) if self.ranged.borrow().contains(id));
                let (l, r) = (coerce(l, &RT::Int(t)), coerce(r, &RT::Int(t)));
                (if next { RE::bin(*op, l, r) } else { self.arith(*op, l, r, t) }, RT::Int(t))
            }
            Ek::Cond(c, a, b) => {
                if e.ty == Ty::Void {
                    return no(e.line, "`? :` without a value");
                }
                let t = rt(&e.ty);
                let (a, b) = (coerce(self.val(a)?, &t), coerce(self.val(b)?, &t));
                (RE::If(Box::new(self.cond(c)?), Box::new(a), Box::new(b)), t)
            }
            Ek::Cast(CastKind::PtrNumber, x) if self.raw() => {
                let us = RT::Int(IntTy::USIZE);
                (coerce((self.raw_ptr(x)?.cast(us.clone()), us), &rt(&e.ty)), rt(&e.ty))
            }
            Ek::Cast(CastKind::Int | CastKind::Float, x) => (coerce(self.val(x)?, &rt(&e.ty)), rt(&e.ty)),
            Ek::Cast(..) => return no(e.line, "this conversion"),
            Ek::IncDec { pre, inc, e: x } => {
                if x.ty.is_ptr() {
                    return no(e.line, "a pointer used as a value");
                }
                let (mut pre_s, p) = self.stable(self.place(x)?);
                let t = rt(&x.ty);
                if self.hoisted(x) {
                    return Ok((p, t));
                }
                if !p.pure() || !pre_s.is_empty() {
                    return no(e.line, "`++` on a place that itself has side effects");
                }
                let step = self.step(x, *inc)?;
                if *pre {
                    (RE::Block(step, Box::new(p)), t)
                } else {
                    let n = self.label("old");
                    pre_s.push(RS::Let { mutable: false, name: n.clone(), ty: Some(t.clone()), init: Some(p) });
                    pre_s.extend(step);
                    (RE::Block(pre_s, Box::new(RE::Var(n))), t)
                }
            }
            Ek::Assign(l, _) | Ek::OpAssign { l, .. } => {
                if l.ty.is_ptr() {
                    return no(e.line, "a pointer assignment used as a value");
                }
                // The statement form may move `++` to its end, so the place must not contain one.
                let p = self.place(l)?;
                if !p.pure() {
                    return no(e.line, "an assignment used as a value, to a place with side effects");
                }
                let mut s = vec![];
                self.effect(e, &mut s)?;
                (RE::Block(s, Box::new(p)), rt(&l.ty))
            }
            Ek::Call(f, args) => self.call(f, args, e)?,
            Ek::Init(_) | Ek::Zero | Ek::Str(_) => (self.init(e, &e.ty)?, rt(&e.ty)),
        })
    }

    fn same_buffer(&self, a: &Expr, b: &Expr, line: u32) -> R<(RE, RE)> {
        match (self.ptr(a)?, self.ptr(b)?) {
            (Pv::Safe { off: x, id: Some(i), .. }, Pv::Safe { off: y, id: Some(j), .. }) if i == j => {
                Ok((x.unwrap_or(RE::usize(0)), y.unwrap_or(RE::usize(0))))
            }
            _ => no(line, "comparing pointers to different buffers"),
        }
    }

    fn compare(&self, op: BinOp, a: &Expr, b: &Expr, line: u32) -> R<RE> {
        if a.ty.is_ptr() {
            if null_test(&Expr { k: Ek::Bin(op, Box::new(a.clone()), Box::new(b.clone())), ty: Ty::Bool, line })
                .is_some()
            {
                return self.cond(&Expr {
                    k: Ek::Bin(op, Box::new(a.clone()), Box::new(b.clone())),
                    ty: Ty::Bool,
                    line,
                });
            }
            let (x, y) = if self.raw() { (self.raw_ptr(a)?, self.raw_ptr(b)?) } else { self.same_buffer(a, b, line)? };
            return Ok(RE::bin(op, x, y));
        }
        if a.ty.is_float() {
            let (l, r) = (self.typed(a, &a.ty)?, self.typed(b, &a.ty)?);
            return Ok(RE::FCmp(op, Box::new(l), Box::new(r)));
        }
        // Compare in the narrow type when widening changes nothing: `c >= b'a'`, not `c as i32 >= 97`.
        let (x, y) = (narrow(a), narrow(b));
        let common = match (self.constant(a), self.constant(b), x.ty.int(), y.ty.int()) {
            (None, Some(v), Some(t), _) if t.fits(v) => Some(t),
            (Some(v), None, _, Some(t)) if t.fits(v) => Some(t),
            (None, None, Some(s), Some(t)) if s.same_repr(t) => Some(if t.size { t } else { s }),
            _ => None,
        };
        let (l, r) = match common {
            Some(t) => {
                let t = RT::Int(t);
                let one = |e: &Expr, n: &Expr| -> R<RE> {
                    Ok(coerce(self.val(if self.constant(e).is_some() { e } else { n })?, &t))
                };
                let fix = |v: RE| match v {
                    // `b'a' as i32 as i8` is just `b'a' as i8`.
                    RE::Cast(i, t, from) => match *i {
                        RE::Cast(j, ..) if matches!(*j, RE::Byte(_)) => tight(RE::Cast(j, t, None)),
                        i => tight(RE::Cast(Box::new(i), t, from)),
                    },
                    v => v,
                };
                (fix(one(a, x)?), fix(one(b, y)?))
            }
            None => {
                let (l, r) = (self.val(a)?, self.val(b)?);
                let t = match (&l.1, &r.1) {
                    (RT::Int(s), RT::Int(t)) if s.same_repr(*t) => RT::Int(if t.size { *t } else { *s }),
                    (RT::Bool, RT::Bool) => RT::Bool,
                    (RT::Bool, t @ RT::Int(_)) | (t @ RT::Int(_), RT::Bool) => t.clone(),
                    _ => return no(line, "this comparison"),
                };
                (coerce(l, &t), coerce(r, &t))
            }
        };
        Ok(RE::bin(op, l, r))
    }

    fn call(&self, f: &str, args: &[Expr], e: &Expr) -> R<V> {
        let Some(pl) = self.plans.get(f) else {
            if let Some((m, bits, int)) = bit_trick(f) {
                let t = Ty::Int(IntTy::new(bits, false));
                let v = self.typed(&args[0], &t)?;
                // For 0 the C has no answer, and neither do we.
                let v = if m.ends_with("zeros") {
                    let set = RE::Call(format!("std::num::NonZeroU{bits}::new"), vec![v]);
                    set.method("unwrap", vec![]).method(m, vec![])
                } else {
                    v.method(m, vec![])
                };
                let got = if int { RT::Int(IntTy::new(32, false)) } else { rt(&t) };
                return Ok((coerce((v, got), &rt(&e.ty)), rt(&e.ty)));
            }
            if let Some((m, bits)) = exact_math(f) {
                let t = Ty::Float(bits);
                return Ok((self.typed(&args[0], &t)?.method(m, vec![]), rt(&t)));
            }
            return match f {
                "strlen" if self.raw() => {
                    let p = self.raw_ptr(&args[0])?.cast(RT::Raw(Box::new(RT::Int(IntTy::new(8, true)))));
                    let s = RE::Call("std::ffi::CStr::from_ptr".into(), vec![p]);
                    Ok((s.method("to_bytes", vec![]).method("len", vec![]), RT::Int(IntTy::USIZE)))
                }
                "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" | "exp" | "log" | "log10" | "pow" => {
                    no(e.line, format!("`{f}`, whose last digit depends on the math library"))
                }
                "strcmp" if self.raw() => {
                    let text = |a: &Expr| {
                        let p = self.raw_ptr(a)?.cast(RT::Raw(Box::new(RT::Int(IntTy::new(8, true)))));
                        Ok(RE::Call("std::ffi::CStr::from_ptr".into(), vec![p]))
                    };
                    let b = text(&args[1])?;
                    let c = text(&args[0])?.method("cmp", vec![b]);
                    Ok((c.cast(RT::Int(IntTy::I32)), RT::Int(IntTy::I32)))
                }
                "memcmp" if self.raw() => {
                    let n = coerce(self.val(&args[2])?, &RT::Int(IntTy::USIZE));
                    if !n.pure() {
                        return no(e.line, "a side effect inside a length");
                    }
                    let bytes = |a: &Expr| {
                        let p = self.raw_ptr(a)?.cast(RT::Raw(Box::new(RT::Int(IntTy::new(8, false)))));
                        Ok(RE::Call("std::slice::from_raw_parts".into(), vec![p, n.clone()]))
                    };
                    let b = bytes(&args[1])?;
                    let c = bytes(&args[0])?.method("cmp", vec![b]);
                    Ok((c.cast(RT::Int(IntTy::I32)), RT::Int(IntTy::I32)))
                }
                "_rotl" | "_rotr" | "_lrotl" | "_lrotr" | "_rotl64" | "_rotr64" => {
                    let t = Ty::Int(IntTy::new(if f.ends_with("64") { 64 } else { 32 }, false));
                    let by = coerce(self.val(&args[1])?, &RT::Int(IntTy::new(32, false)));
                    let way = if f.contains("rotl") { "rotate_left" } else { "rotate_right" };
                    Ok((self.typed(&args[0], &t)?.method(way, vec![by]), rt(&t)))
                }
                "abs" => {
                    Ok((coerce(self.val(&args[0])?, &RT::Int(IntTy::I32)).method("abs", vec![]), RT::Int(IntTy::I32)))
                }
                "strlen" if !self.raw() => match self.ptr(&args[0])? {
                    Pv::Safe { buf, off, one: false, .. } => {
                        let s = match off {
                            None => buf,
                            Some(o) => buf.index(RE::Range(Some(Box::new(o)), None, false)),
                        };
                        let find = s.method("iter", vec![]).method("position", vec![RE::Code("|&c| c == 0".into())]);
                        Ok((find.method("unwrap", vec![]), RT::Int(IntTy::USIZE)))
                    }
                    _ => no(e.line, "`strlen` of a single character"),
                },
                _ if library(f).is_some() => no(e.line, format!("this use of `{f}`")),
                _ if self.p.refused.iter().any(|r| r.name == f) => {
                    no(e.line, format!("it calls `{f}`, which was refused"))
                }
                _ => no(e.line, format!("it calls `{f}`, whose source is not in this file")),
            };
        };
        let cf = self.p.functions.iter().find(|x| x.name == f).unwrap();
        // The classic swap, on two places in one buffer.
        if is_swap(cf) && !self.raw() && pl.raw.is_none() {
            if let (Pv::Safe { buf, off: x, id: Some(i), one: false, .. }, Pv::Safe { off: y, id: Some(j), .. }) =
                (self.ptr(&args[0])?, self.ptr(&args[1])?)
            {
                if i == j {
                    let z = |o: Option<RE>| o.unwrap_or(RE::usize(0));
                    return Ok((buf.method("swap", vec![z(x), z(y)]), RT::Unit));
                }
            }
        }
        let lent = if self.raw() && pl.raw.is_none() { lends(cf, pl) } else { None };
        let mut out = vec![];
        for (i, (a, p)) in args.iter().zip(&cf.params).enumerate() {
            if !a.ty.is_ptr() {
                out.push(self.typed(a, &p.ty)?);
                continue;
            }
            if pl.raw.is_some() {
                out.push(self.to_raw(a)?);
                continue;
            }
            let Some(Ptr::Param { slice, nullable, .. }) = pl.ptrs.get(&p.id) else {
                return no(a.line, "this pointer argument");
            };
            let m = pl.written.contains(&p.id);
            if root(a) == Root::Null {
                if !nullable {
                    return no(a.line, "passing NULL to a function that does not check for it");
                }
                out.push(RE::var("None"));
                continue;
            }
            if let Some(Some(how)) = lent.as_ref().map(|l| &l[i]) {
                out.push(self.lend(a, p, how, args, cf, (m, *nullable))?);
                continue;
            }
            let r = |e| RE::Ref(m, Box::new(e));
            let v = match (self.ptr(a)?, slice) {
                (Pv::Safe { buf, off: None, is_ref: true, one, .. }, _) if one != *slice => buf,
                (Pv::Safe { buf, off: None, one: false, .. }, true) => r(buf),
                (Pv::Safe { buf, off: Some(o), .. }, true) => r(buf.index(RE::Range(Some(Box::new(o)), None, false))),
                (Pv::Safe { buf, off, one: false, .. }, false) => r(buf.index(off.unwrap_or(RE::usize(0)))),
                (Pv::Safe { buf, one: true, .. }, true) => {
                    RE::Call(format!("std::slice::from_{}", if m { "mut" } else { "ref" }), vec![buf])
                }
                (Pv::Addr(x), false) => r(x),
                (Pv::Addr(x), true) => {
                    RE::Call(format!("std::slice::from_{}", if m { "mut" } else { "ref" }), vec![r(x)])
                }
                _ => return no(a.line, "this pointer argument"),
            };
            out.push(if *nullable { RE::Call("Some".into(), vec![v]) } else { v });
        }
        let c = RE::Call(safe_name(f), out);
        let c = if pl.raw.is_some() && !self.raw() { RE::Unsafe(Box::new(c)) } else { c };
        self.note(&cf.ret);
        Ok((c, rt(&cf.ret)))
    }

    /// A reference or slice for a call from `unsafe` code into a safe function.
    fn lend(&self, a: &Expr, p: &Var, how: &Lend, args: &[Expr], cf: &Function, kind: (bool, bool)) -> R<RE> {
        let (m, nullable) = kind;
        let some = |v: RE| if nullable { RE::Call("Some".into(), vec![v]) } else { v };
        // A whole local array needs no pointer at all.
        if let (Ek::Cast(CastKind::Decay, x), Lend::Many(n)) = (&strip(a).k, how) {
            if let (Ek::Var(id, _), Ty::Array(_, size), [(k, vars)]) = (&x.k, &x.ty, n.0.as_slice()) {
                if vars.is_empty() && *k <= *size as i128 && !self.global(*id) && strip(a).ty == p.ty {
                    return Ok(some(RE::Ref(m, Box::new(self.place(x)?))));
                }
            }
        }
        if let (Ek::Un(UnOp::Addr, x), Lend::One) = (&strip(a).k, how) {
            if matches!(x.k, Ek::Var(id, _) if !self.global(id)) {
                return Ok(some(RE::Ref(m, Box::new(self.place(x)?))));
            }
        }
        let mut v = self.raw_ptr(a)?;
        if a.ty != p.ty {
            v = v.cast(rt(&p.ty));
        }
        if let (Lend::One, true) = (how, nullable) {
            return Ok(v.method(if m { "as_mut" } else { "as_ref" }, vec![]));
        }
        if *how == Lend::One {
            return Ok(RE::Ref(m, Box::new(RE::Deref(Box::new(v)))));
        }
        let mut before = vec![];
        if !v.pure() {
            let n = self.label("lent");
            before.push(RS::Let { mutable: false, name: n.clone(), ty: None, init: Some(v) });
            v = RE::Var(n);
        }
        let us = RT::Int(IntTy::USIZE);
        let size = match how {
            Lend::Many(n) => {
                let mut sum: Option<RE> = None;
                for (k, vars) in &n.0 {
                    let mut product = (*k != 1 || vars.is_empty()).then(|| RE::usize(*k));
                    for s in vars {
                        let crate::contract::Size::Param(i) = s else { return no(a.line, "this length") };
                        let e = self.typed(&args[*i], &cf.params[*i].ty)?;
                        if !e.pure() {
                            return no(a.line, "a side effect inside a length");
                        }
                        // C treats a negative count as nothing to do.
                        let signed = cf.params[*i].ty.int().is_some_and(|t| t.signed);
                        let e = if signed && !matches!(e, RE::Lit(..)) {
                            e.method("max", vec![RE::Lit(0, cf.params[*i].ty.int().unwrap())])
                        } else {
                            e
                        };
                        let e = coerce((e, rt(&cf.params[*i].ty)), &us);
                        product = Some(match product {
                            None => e,
                            Some(p) => RE::Bin(BinOp::Mul, Box::new(p), Box::new(e)),
                        });
                    }
                    let p = product.unwrap();
                    sum = Some(match sum {
                        None => p,
                        Some(s) => RE::Bin(BinOp::Add, Box::new(s), Box::new(p)),
                    });
                }
                sum.unwrap_or(RE::usize(0))
            }
            _ => {
                let chars = v.clone().cast(RT::Raw(Box::new(RT::Int(IntTy::new(8, true)))));
                let s = RE::Call("std::ffi::CStr::from_ptr".into(), vec![chars]);
                s.method("to_bytes_with_nul", vec![]).method("len", vec![])
            }
        };
        let null = v.clone().method("is_null", vec![]);
        let slice = RE::Call(format!("std::slice::from_raw_parts{}", if m { "_mut" } else { "" }), vec![v, size]);
        let slice = if nullable {
            RE::If(Box::new(null), Box::new(RE::var("None")), Box::new(RE::Call("Some".into(), vec![slice])))
        } else {
            slice
        };
        Ok(if before.is_empty() { slice } else { RE::Block(before, Box::new(slice)) })
    }

    /// A raw pointer for a call from safe code into an `unsafe` helper.
    fn to_raw(&self, a: &Expr) -> R<RE> {
        if self.raw() {
            return self.raw_ptr(a);
        }
        if let Ek::Cast(CastKind::PtrBits, x) = &strip(a).k {
            return Ok(self.to_raw(x)?.cast(rt(&a.ty)));
        }
        let written = ptr_owner(a).is_some_and(|id| self.plan.written.contains(&base(id, &self.plan)));
        match self.ptr(a)? {
            Pv::Safe { buf, off, one: false, id: Some(id), .. } if self.names.contains_key(&id) => {
                let p = if written {
                    buf.method("as_mut_ptr", vec![])
                } else {
                    buf.method("as_ptr", vec![]).method("cast_mut", vec![])
                };
                Ok(match off {
                    None => p,
                    Some(o) => p.method("add", vec![o]),
                })
            }
            Pv::Addr(x) => Ok(RE::Call("std::ptr::addr_of_mut!".into(), vec![x])),
            Pv::Safe { buf, one: true, .. } if written => Ok(RE::Call("std::ptr::from_mut".into(), vec![buf])),
            Pv::Safe { buf, one: true, .. } => {
                Ok(RE::Call("std::ptr::from_ref".into(), vec![buf]).method("cast_mut", vec![]))
            }
            _ => no(a.line, "handing this pointer to an `unsafe` helper"),
        }
    }
}

thread_local! {
    /// Variables whose `++` was moved to the end of the current statement.
    static HOISTED: RefCell<HashSet<String>> = RefCell::default();
}

/// `b"text\0"`
fn byte_string(s: &[u8]) -> RE {
    let mut t = String::from("b\"");
    s.iter().for_each(|b| t += &std::ascii::escape_default(*b).to_string());
    RE::Code(t + "\\0\"")
}

fn is_int(t: &RT) -> bool {
    matches!(t, RT::Int(_))
}

/// `b'\n' as u8` is just `b'\n'`.
fn tight(e: RE) -> RE {
    match e {
        RE::Cast(i, RT::Int(t), _) if matches!(*i, RE::Byte(_)) && t.bits == 8 && !t.signed => *i,
        e => e,
    }
}

fn shift_amount((e, t): V) -> RE {
    if t == RT::Bool {
        coerce((e, t), &RT::Int(IntTy::I32))
    } else {
        e
    }
}

fn signed_move(at: RE, by: RE, op: BinOp) -> RE {
    let is = RT::Int(IntTy::ISIZE);
    let wide = |e: RE| match e {
        RE::Lit(v, _) => RE::Lit(v, IntTy::ISIZE),
        e => e.cast(is.clone()),
    };
    RE::bin(op, wide(at), wide(by)).cast(RT::Int(IntTy::USIZE))
}

pub fn const_of(e: &Expr) -> Option<i128> {
    match &e.k {
        Ek::Int(v) | Ek::Char(v) => Some(*v),
        Ek::Un(UnOp::Neg, x) => {
            let (v, t) = (const_of(x)?, e.ty.int()?);
            (!t.signed || t.fits(-v)).then(|| t.wrap(-v))
        }
        Ek::Cast(CastKind::Int, x) => Some(e.ty.int()?.wrap(const_of(x)?)),
        _ => None,
    }
}

/// The value before conversions that only made it wider.
fn narrow(e: &Expr) -> &Expr {
    if let Ek::Cast(CastKind::Int, x) = &e.k {
        if let (Some(w), Some(n)) = (e.ty.int(), x.ty.int()) {
            if w.min() <= n.min() && w.max() >= n.max() {
                return narrow(x);
            }
        }
    }
    e
}

/// One `++` or `--` taken out of a statement.
struct Moved<'e> {
    key: String,
    place: &'e Expr,
    inc: bool,
    pre: bool,
}

/// A name for simple places: a variable, or a field of one.
fn key(e: &Expr) -> Option<String> {
    match &e.k {
        Ek::Var(id, _) => Some(format!("#{id}")),
        Ek::Member { base, field, .. } if e.ty.int().is_some() => match &strip(base).k {
            Ek::Var(id, _) => Some(format!("#{id}.{field}")),
            _ => None,
        },
        _ => None,
    }
}

/// Does this statement always leave the `switch`?
fn leaves(s: &Stmt) -> bool {
    match &s.k {
        Sk::Return(_) | Sk::Continue => true,
        Sk::Block(b) => b.last().is_some_and(leaves),
        Sk::If(_, a, Some(b)) => leaves(a) && leaves(b),
        _ => false,
    }
}

/// A `break` that would leave the surrounding `switch`.
fn own_break(s: &Stmt) -> bool {
    match &s.k {
        Sk::Break => true,
        Sk::Block(b) => b.iter().any(own_break),
        Sk::If(_, a, b) => own_break(a) || b.as_ref().is_some_and(|b| own_break(b)),
        _ => false,
    }
}

/// Moves `let x;` down to the place that first sets `x`, the way Rust is written.
fn settle(b: &mut Vec<RS>) {
    let mut i = 0;
    while i < b.len() {
        let RS::Let { name, init: None, .. } = &b[i] else {
            i += 1;
            continue;
        };
        let name = name.clone();
        let users: Vec<usize> = (i + 1..b.len()).filter(|j| uses(&b[*j], &name)).collect();
        let Some(&first) = users.first() else {
            i += 1;
            continue;
        };
        let RS::Let { ty, mutable: was, .. } = b[i].clone() else { unreachable!() };
        let number = matches!(ty, Some(RT::Int(_) | RT::Bool | RT::Float(_)));
        match &b[first] {
            RS::Assign(RE::Var(n), v) if *n == name && !text_uses(&v.show(false), &name) => {
                let init = Some(v.clone());
                let later = b[first + 1..].iter().map(|s| sets(s, &name)).sum::<u32>() > 0;
                let mutable = if number { later } else { was };
                b[first] = RS::Let { mutable, name, ty, init };
                b.remove(i);
            }
            // Used in one loop or block only, which always sets it before reading it.
            _ if users.len() == 1 => {
                let head_ok = match &b[first] {
                    RS::While(_, c, _) => !text_uses(&c.show(false), &name),
                    RS::For { iter, .. } => !text_uses(&iter.show(false), &name),
                    RS::Loop(..) | RS::Block(_) => true,
                    _ => false,
                };
                let keep = b[i].clone();
                let inner = match &mut b[first] {
                    RS::While(_, _, x) | RS::For { body: x, .. } | RS::Loop(_, x) | RS::Block(x) if head_ok => x,
                    _ => {
                        i += 1;
                        continue;
                    }
                };
                let sets_first = inner.iter().find(|s| uses(s, &name)).is_some_and(
                    |s| matches!(s, RS::Assign(RE::Var(n), v) if *n == name && !text_uses(&v.show(false), &name)),
                );
                if !sets_first {
                    i += 1;
                    continue;
                }
                inner.insert(0, keep);
                settle(inner);
                b.remove(i);
            }
            _ => i += 1,
        }
    }
}

fn text_uses(text: &str, name: &str) -> bool {
    text.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == name)
}

fn uses(s: &RS, name: &str) -> bool {
    let mut t = String::new();
    s.print(&mut t);
    text_uses(&t, name)
}

/// How often a statement sets `name` (anything uncertain counts).
fn sets(s: &RS, name: &str) -> u32 {
    let mut t = String::new();
    s.print(&mut t);
    let mut n = 0;
    for (at, _) in t.match_indices(name) {
        let before = t[..at].chars().last();
        let rest = &t[at + name.len()..];
        let word = !before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.')
            && !rest.starts_with(|c: char| c.is_alphanumeric() || c == '_');
        if !word {
            continue;
        }
        let r = rest.trim_start();
        let assign = (r.starts_with('=') && !r.starts_with("==") && !r.starts_with("=>"))
            || ["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="].iter().any(|o| r.starts_with(o));
        if assign || t[..at].ends_with("&mut ") || t[..at].ends_with("addr_of_mut!(") {
            n += 1;
        }
    }
    n
}
