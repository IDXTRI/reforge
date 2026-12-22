//! The Rust we write: a small tree, a printer that never leaves a number's
//! type to chance, and `mutants`, which plants believable mistakes in it.

use crate::cast::{BinOp, IntTy};
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub enum RT {
    Unit,
    Bool,
    Int(IntTy),
    Float(u8),
    Array(Box<RT>, usize),
    Struct(String),
    Vec(Box<RT>),
    Slice(Box<RT>, bool),
    Ref(Box<RT>, bool),
    Raw(Box<RT>),
    Opt(Box<RT>),
    /// `&'static [u8]`
    Text,
}

impl RT {
    pub fn show(&self) -> String {
        let m = |m: &bool| if *m { "mut " } else { "" };
        match self {
            RT::Unit => "()".into(),
            RT::Bool => "bool".into(),
            RT::Int(i) => i.rust().into(),
            RT::Float(b) => format!("f{b}"),
            RT::Array(t, n) => format!("[{}; {n}]", t.show()),
            RT::Struct(s) => s.clone(),
            RT::Vec(t) => format!("Vec<{}>", t.show()),
            RT::Slice(t, x) => format!("&{}[{}]", m(x), t.show()),
            RT::Ref(t, x) => format!("&{}{}", m(x), t.show()),
            RT::Raw(t) => format!("*mut {}", t.show()),
            RT::Opt(t) => format!("Option<{}>", t.show()),
            RT::Text => "&'static [u8]".into(),
        }
    }
}

impl RE {
    /// Nothing but decimal constants, which leaves open whether they are f32 or f64.
    fn only_decimals(&self) -> bool {
        match self {
            RE::Flt(v, _) => v.is_finite(),
            RE::Neg(a) => a.only_decimals(),
            RE::Bin(_, a, b) | RE::If(_, a, b) => a.only_decimals() && b.only_decimals(),
            _ => false,
        }
    }
    fn with_type(&self) -> RE {
        match self {
            RE::Flt(v, b) => RE::Code(format!("({}_f{b})", RE::Flt(*v, 64).show(true))),
            RE::Neg(a) => RE::Neg(Box::new(a.with_type())),
            RE::Bin(o, a, b) => RE::Bin(*o, Box::new(a.with_type()), b.clone()),
            RE::If(c, a, b) => RE::If(c.clone(), Box::new(a.with_type()), b.clone()),
            other => other.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum RE {
    Lit(i128, IntTy),
    Flt(f64, u8),
    /// A character constant, printed as `b'a'`; its value always fits `u8`.
    Byte(u8),
    Bool(bool),
    Var(String),
    /// Ready-made code that binds as tightly as a method call.
    Code(String),
    Neg(Box<RE>),
    Not(Box<RE>),
    Deref(Box<RE>),
    Ref(bool, Box<RE>),
    Bin(BinOp, Box<RE>, Box<RE>),
    /// A comparison of floating-point numbers: `!(a < b)` is not `a >= b` when one is NaN.
    FCmp(BinOp, Box<RE>, Box<RE>),
    Method(Box<RE>, String, Vec<RE>),
    Call(String, Vec<RE>),
    /// The number type it came from, when known, helps to plant realistic mistakes.
    Cast(Box<RE>, RT, Option<IntTy>),
    Index(Box<RE>, Box<RE>),
    Range(Option<Box<RE>>, Option<Box<RE>>, bool),
    Field(Box<RE>, String),
    If(Box<RE>, Box<RE>, Box<RE>),
    Block(Vec<RS>, Box<RE>),
    Unsafe(Box<RE>),
    Array(Vec<RE>),
    Repeat(Box<RE>, usize),
    VecRepeat(Box<RE>, Box<RE>),
    Struct(String, Vec<(String, RE)>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum RS {
    Let {
        mutable: bool,
        name: String,
        ty: Option<RT>,
        init: Option<RE>,
    },
    LetElse {
        name: String,
        els: Vec<RS>,
    },
    Assign(RE, RE),
    OpAssign(BinOp, RE, RE),
    Expr(RE),
    If(RE, Vec<RS>, Option<Vec<RS>>),
    While(Option<String>, RE, Vec<RS>),
    Loop(Option<String>, Vec<RS>),
    For {
        label: Option<String>,
        var: String,
        iter: RE,
        body: Vec<RS>,
    },
    Labeled(String, Vec<RS>),
    /// An empty pattern list is `_`.
    Match(RE, Vec<(Vec<RE>, Vec<RS>)>),
    Break(Option<String>),
    Continue(Option<String>),
    Return(Option<RE>),
    Tail(RE),
    Block(Vec<RS>),
    Comment(String),
}

#[derive(Clone, Debug)]
pub struct RParam {
    pub name: String,
    pub ty: RT,
    pub mutable: bool,
}

#[derive(Clone, Debug)]
pub struct RFn {
    pub name: String,
    pub params: Vec<RParam>,
    pub ret: RT,
    pub body: Vec<RS>,
    pub is_unsafe: bool,
    /// The parameter whose memory the result borrows.
    pub lends: Option<usize>,
}

fn op_str(o: BinOp) -> &'static str {
    use BinOp::*;
    match o {
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        Rem => "%",
        Shl => "<<",
        Shr => ">>",
        And => "&",
        Or => "|",
        Xor => "^",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
        Eq => "==",
        Ne => "!=",
        LAnd => "&&",
        LOr => "||",
        Comma => ",",
    }
}

fn op_prec(o: BinOp) -> u8 {
    use BinOp::*;
    match o {
        Mul | Div | Rem => 16,
        Add | Sub => 15,
        Shl | Shr => 14,
        And => 13,
        Xor => 12,
        Or => 11,
        Lt | Le | Gt | Ge | Eq | Ne => 10,
        LAnd => 9,
        LOr => 8,
        Comma => 0,
    }
}

impl RE {
    pub fn var(s: impl Into<String>) -> RE {
        RE::Var(s.into())
    }
    pub fn usize(v: i128) -> RE {
        RE::Lit(v, IntTy::USIZE)
    }
    pub fn bin(op: BinOp, l: RE, r: RE) -> RE {
        // `{ s; x } op y` reads better, and means the same, as `{ s; x op y }`.
        if let RE::Block(s, tail) = l {
            return RE::Block(s, Box::new(RE::bin(op, *tail, r)));
        }
        RE::Bin(op, Box::new(l), Box::new(r))
    }
    pub fn method(self, name: &str, args: Vec<RE>) -> RE {
        RE::Method(Box::new(self), name.into(), args)
    }
    pub fn cast(self, t: RT) -> RE {
        RE::Cast(Box::new(self), t, None)
    }
    pub fn index(self, i: RE) -> RE {
        RE::Index(Box::new(self), Box::new(i))
    }

    fn prec(&self) -> u8 {
        match self {
            RE::Lit(v, _) if *v < 0 => 18,
            RE::Flt(v, _) if v.is_sign_negative() => 18,
            RE::Neg(_) | RE::Not(_) | RE::Deref(_) | RE::Ref(..) => 18,
            RE::Cast(..) => 17,
            RE::Bin(o, ..) | RE::FCmp(o, ..) => op_prec(*o),
            RE::Range(..) => 5,
            RE::If(..) | RE::Block(..) | RE::Unsafe(_) => 1,
            _ => 20,
        }
    }

    /// Does this expression fix its own number type, or would rustc have to guess?
    fn anchored(&self) -> bool {
        match self {
            RE::Lit(..) | RE::Flt(..) => false,
            RE::Neg(a) | RE::Not(a) => a.anchored(),
            RE::Bin(o, a, b) => match o {
                BinOp::Shl | BinOp::Shr => a.anchored(),
                _ => a.anchored() || b.anchored(),
            },
            RE::If(_, a, b) => a.anchored() || b.anchored(),
            RE::Block(_, t) | RE::Unsafe(t) => t.anchored(),
            _ => true,
        }
    }

    fn ends_with_cast(&self) -> bool {
        match self {
            RE::Cast(..) => true,
            RE::Bin(_, _, b) | RE::FCmp(_, _, b) => b.ends_with_cast(),
            RE::Neg(a) | RE::Not(a) | RE::Deref(a) | RE::Ref(_, a) => a.ends_with_cast(),
            _ => false,
        }
    }

    fn at(&self, min: u8, typed: bool) -> String {
        let s = self.show(typed);
        if self.prec() < min {
            format!("({s})")
        } else {
            s
        }
    }

    /// `typed`: the surrounding code already tells rustc this expression's type.
    pub fn show(&self, typed: bool) -> String {
        match self {
            RE::Lit(v, t) => {
                let body = if *v >= 65536 && (*v as u128).count_ones() > 3 && !t.signed {
                    format!("0x{v:x}")
                } else {
                    v.to_string()
                };
                if typed || *t == IntTy::I32 {
                    body
                } else {
                    format!("{body}{}", t.rust())
                }
            }
            RE::Flt(v, bits) => {
                let body = match (v.is_finite(), bits) {
                    (false, _) if v.is_nan() => return format!("f{bits}::NAN"),
                    (false, _) if *v > 0.0 => return format!("f{bits}::INFINITY"),
                    (false, _) => return format!("f{bits}::NEG_INFINITY"),
                    (_, 32) => format!("{:?}", *v as f32),
                    _ => format!("{v:?}"),
                };
                if typed || *bits == 64 {
                    body
                } else {
                    body + "f32"
                }
            }
            RE::FCmp(o, a, b) => RE::Bin(*o, a.clone(), b.clone()).show(typed),
            RE::Byte(b) => format!("b'{}'", std::ascii::escape_default(*b)),
            RE::Bool(b) => b.to_string(),
            RE::Var(s) | RE::Code(s) => s.clone(),
            RE::Neg(a) => format!("-{}", a.at(18, typed)),
            RE::Not(a) => format!("!{}", a.at(18, typed)),
            RE::Deref(a) => format!("*{}", a.at(18, true)),
            RE::Ref(m, a) => format!("&{}{}", if *m { "mut " } else { "" }, a.at(18, typed)),
            RE::Bin(o, a, b) => {
                let p = op_prec(*o);
                let (ta, tb) = match o {
                    BinOp::Shl | BinOp::Shr => (typed, true),
                    _ if o.is_cmp() => (b.anchored(), a.anchored()),
                    BinOp::LAnd | BinOp::LOr => (true, true),
                    _ => (typed || b.anchored(), typed || a.anchored()),
                };
                let lmin = if o.is_cmp() { p + 1 } else { p };
                let mut l = a.at(lmin, ta);
                if matches!(o, BinOp::Lt | BinOp::Shl) && a.prec() >= lmin && a.ends_with_cast() {
                    l = format!("({l})");
                }
                let mut r = b.at(p + 1, tb);
                // Spell out what few people remember: `(a << 8) | (b >> 8)`, `(a && b) || c`.
                let mixed = |x: &RE| match (o, x) {
                    (BinOp::And | BinOp::Or | BinOp::Xor | BinOp::LOr, RE::Bin(i, ..)) => {
                        i != o && op_prec(*i) > p && !(i.is_cmp() || (*o == BinOp::LOr && *i != BinOp::LAnd))
                    }
                    (BinOp::Shl | BinOp::Shr, RE::Bin(..)) => op_prec(BinOp::Shl) < x.prec(),
                    _ => false,
                };
                if mixed(a) && !l.starts_with('(') {
                    l = format!("({l})");
                }
                if mixed(b) {
                    r = format!("({r})");
                }
                format!("{l} {} {r}", op_str(*o))
            }
            RE::Method(r, m, args) => {
                let r = match &**r {
                    // The same for `(2.0 / 0.1).sqrt()`.
                    RE::Bin(..) | RE::Neg(_) | RE::If(..) if r.only_decimals() => r.with_type().at(20, false),
                    // `5.pow()` is ambiguous even when 5 can only be an i32.
                    RE::Lit(v, t) if *v < 0 => format!("({v}{})", t.rust()),
                    RE::Lit(v, t) => format!("{v}{}", t.rust()),
                    RE::Flt(v, b) if v.is_finite() => format!("({}_f{b})", RE::Flt(*v, 64).show(true)),
                    r => r.at(20, false),
                };
                format!("{r}.{m}({})", list(args))
            }
            RE::Call(f, args) => format!("{f}({})", list(args)),
            RE::Cast(a, t, _) => format!("{} as {}", a.at(17, false), t.show()),
            RE::Index(a, i) => format!("{}[{}]", a.at(20, true), i.show(true)),
            RE::Range(a, b, inclusive) => {
                let f = |x: &Option<Box<RE>>, t| x.as_ref().map(|x| x.at(6, t)).unwrap_or_default();
                let anch = |x: &Option<Box<RE>>| x.as_ref().is_some_and(|x| x.anchored());
                let (ta, tb) = (typed || anch(b), typed || anch(a));
                format!("{}{}{}", f(a, ta), if *inclusive { "..=" } else { ".." }, f(b, tb))
            }
            RE::Field(a, f) => format!("{}.{f}", a.at(20, true)),
            RE::If(c, a, b) => {
                let (ta, tb) = (typed || b.anchored(), typed || a.anchored());
                format!("if {} {{ {} }} else {{ {} }}", c.show(true), a.show(ta), b.show(tb))
            }
            RE::Block(s, t) => {
                let mut o = String::from("{ ");
                s.iter().for_each(|s| s.print(&mut o));
                write!(o, "{} }}", t.show(typed)).unwrap();
                o
            }
            RE::Unsafe(a) => format!("unsafe {{ {} }}", a.show(typed)),
            RE::Array(v) => format!("[{}]", list(v)),
            RE::Repeat(v, n) => format!("[{}; {n}]", v.show(typed)),
            RE::VecRepeat(v, n) => format!("vec![{}; {}]", v.show(true), n.show(true)),
            RE::Struct(n, f) => {
                let f: Vec<_> = f.iter().map(|(n, e)| format!("{n}: {}", e.show(true))).collect();
                format!("{n} {{ {} }}", f.join(", "))
            }
        }
    }

    /// No assignment, call or block inside: safe to evaluate twice.
    pub fn pure(&self) -> bool {
        match self {
            RE::Block(..) | RE::Call(..) | RE::Unsafe(_) | RE::VecRepeat(..) => false,
            RE::Neg(a) | RE::Not(a) | RE::Deref(a) | RE::Ref(_, a) | RE::Cast(a, ..) | RE::Field(a, _) => a.pure(),
            RE::Bin(_, a, b) | RE::FCmp(_, a, b) | RE::Index(a, b) => a.pure() && b.pure(),
            RE::Method(a, _, v) => a.pure() && v.iter().all(|x| x.pure()),
            RE::If(a, b, c) => a.pure() && b.pure() && c.pure(),
            _ => true,
        }
    }
}

fn list(v: &[RE]) -> String {
    v.iter().map(|e| e.show(true)).collect::<Vec<_>>().join(", ")
}

fn body(o: &mut String, v: &[RS]) {
    o.push_str("{\n");
    v.iter().for_each(|s| s.print(o));
    o.push('}');
}

fn lab(l: &Option<String>) -> String {
    l.as_ref().map(|l| format!("'{l}: ")).unwrap_or_default()
}

impl RS {
    pub fn print(&self, o: &mut String) {
        match self {
            RS::Let { mutable, name, ty, init } => {
                write!(o, "let {}{name}", if *mutable { "mut " } else { "" }).unwrap();
                // Leave the type out where the value already says it.
                let clear = init.as_ref().is_some_and(|e| {
                    e.anchored() && !matches!(e, RE::Array(_) | RE::Repeat(..) | RE::VecRepeat(..) | RE::Bool(_))
                });
                if let Some(t) = ty.as_ref().filter(|_| !clear) {
                    write!(o, ": {}", t.show()).unwrap();
                }
                if let Some(e) = init {
                    write!(o, " = {}", e.show(ty.is_some() && !clear)).unwrap();
                }
                o.push_str(";\n");
            }
            RS::LetElse { name, els } => {
                write!(o, "let Some({name}) = {name} else ").unwrap();
                body(o, els);
                o.push_str(";\n");
            }
            RS::Assign(a, b) => writeln!(o, "{} = {};", a.show(true), b.show(true)).unwrap(),
            RS::OpAssign(op, a, b) => writeln!(o, "{} {}= {};", a.show(true), op_str(*op), b.show(true)).unwrap(),
            RS::Expr(e) => writeln!(o, "{};", e.show(false)).unwrap(),
            RS::If(c, a, b) => {
                write!(o, "if {} ", c.show(true)).unwrap();
                body(o, a);
                match b.as_deref() {
                    Some([only @ RS::If(..)]) => {
                        o.push_str(" else ");
                        only.print(o);
                    }
                    Some(b) => {
                        o.push_str(" else ");
                        body(o, b);
                        o.push('\n');
                    }
                    None => o.push('\n'),
                }
            }
            RS::While(l, c, b) => {
                write!(o, "{}while {} ", lab(l), c.show(true)).unwrap();
                body(o, b);
                o.push('\n');
            }
            RS::Loop(l, b) => {
                write!(o, "{}loop ", lab(l)).unwrap();
                body(o, b);
                o.push('\n');
            }
            RS::For { label, var, iter, body: b } => {
                write!(o, "{}for {var} in {} ", lab(label), iter.show(false)).unwrap();
                body(o, b);
                o.push('\n');
            }
            RS::Labeled(l, b) => {
                write!(o, "'{l}: ").unwrap();
                body(o, b);
                o.push('\n');
            }
            RS::Match(e, arms) => {
                writeln!(o, "match {} {{", e.show(true)).unwrap();
                for (p, b) in arms {
                    let p: Vec<_> = p.iter().map(|p| p.show(true)).collect();
                    write!(o, "{} => ", if p.is_empty() { "_".into() } else { p.join(" | ") }).unwrap();
                    body(o, b);
                    o.push('\n');
                }
                o.push_str("}\n");
            }
            RS::Break(l) => writeln!(o, "break{};", l.as_ref().map(|l| format!(" '{l}")).unwrap_or_default()).unwrap(),
            RS::Continue(l) => {
                writeln!(o, "continue{};", l.as_ref().map(|l| format!(" '{l}")).unwrap_or_default()).unwrap()
            }
            RS::Return(None) => o.push_str("return;\n"),
            RS::Return(Some(e)) => writeln!(o, "return {};", e.show(true)).unwrap(),
            RS::Tail(e) => writeln!(o, "{}", e.show(true)).unwrap(),
            RS::Block(b) => {
                body(o, b);
                o.push('\n');
            }
            RS::Comment(c) => writeln!(o, "// {c}").unwrap(),
        }
    }
}

/// Turns a final `return x;` into plain `x`, also inside a final `if`/`match`.
pub fn tidy_tail(b: &mut Vec<RS>) {
    fn ends(b: &[RS]) -> bool {
        match b.last() {
            Some(RS::Return(Some(_))) => true,
            Some(RS::If(_, a, Some(b))) => ends(a) && ends(b),
            Some(RS::Match(_, arms)) => arms.iter().all(|a| ends(&a.1)),
            _ => false,
        }
    }
    if !ends(b) {
        if matches!(b.last(), Some(RS::Return(None))) {
            b.pop();
        }
        return;
    }
    match b.pop().unwrap() {
        RS::Return(Some(e)) => b.push(RS::Tail(e)),
        RS::If(c, mut x, Some(mut y)) => {
            tidy_tail(&mut x);
            tidy_tail(&mut y);
            b.push(RS::If(c, x, Some(y)));
        }
        RS::Match(e, mut arms) => {
            arms.iter_mut().for_each(|a| tidy_tail(&mut a.1));
            b.push(RS::Match(e, arms));
        }
        _ => unreachable!(),
    }
}

impl RFn {
    pub fn signature(&self) -> String {
        // Rust asks for a name only if there is more than one place the result could come from.
        let refs = self.params.iter().filter(|p| p.ty.show().contains('&')).count();
        let lent = self.lends.filter(|_| refs > 1);
        let named = |t: &RT, yes: bool| if yes { t.show().replacen('&', "&'a ", 1) } else { t.show() };
        let p: Vec<_> = self
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                format!("{}{}: {}", if p.mutable { "mut " } else { "" }, p.name, named(&p.ty, lent == Some(i)))
            })
            .collect();
        let ret =
            if self.ret == RT::Unit { String::new() } else { format!(" -> {}", named(&self.ret, lent.is_some())) };
        let life = if lent.is_some() { "<'a>" } else { "" };
        format!("pub {}fn {}{life}({}){ret}", if self.is_unsafe { "unsafe " } else { "" }, self.name, p.join(", "))
    }
    pub fn print(&self) -> String {
        let mut o = self.signature() + " ";
        body(&mut o, &self.body);
        o.push('\n');
        o
    }
}

// ---------------------------------------------------------------- mistakes

/// Something that can be swapped for a plausible mistake.
enum Site<'a> {
    E(&'a mut RE),
    S(&'a mut RS),
}

fn visit_e(e: &mut RE, f: &mut dyn FnMut(Site)) {
    f(Site::E(e));
    match e {
        RE::Neg(a) | RE::Not(a) | RE::Deref(a) | RE::Ref(_, a) | RE::Cast(a, ..) | RE::Field(a, _) | RE::Unsafe(a) => {
            visit_e(a, f)
        }
        RE::Bin(_, a, b) | RE::FCmp(_, a, b) | RE::Index(a, b) | RE::VecRepeat(a, b) => {
            visit_e(a, f);
            visit_e(b, f);
        }
        RE::Method(a, _, v) => {
            visit_e(a, f);
            v.iter_mut().for_each(|x| visit_e(x, f));
        }
        RE::Call(_, v) | RE::Array(v) => v.iter_mut().for_each(|x| visit_e(x, f)),
        RE::Range(a, b, _) => a.iter_mut().chain(b.iter_mut()).for_each(|x| visit_e(x, f)),
        RE::If(a, b, c) => [a, b, c].into_iter().for_each(|x| visit_e(x, f)),
        RE::Block(s, t) => {
            s.iter_mut().for_each(|s| visit_s(s, f));
            visit_e(t, f);
        }
        RE::Struct(_, v) => v.iter_mut().for_each(|x| visit_e(&mut x.1, f)),
        _ => {}
    }
}

fn visit_s(s: &mut RS, f: &mut dyn FnMut(Site)) {
    f(Site::S(s));
    match s {
        RS::Let { init: Some(e), .. } | RS::Expr(e) | RS::Return(Some(e)) | RS::Tail(e) => visit_e(e, f),
        RS::LetElse { els: b, .. } | RS::Loop(_, b) | RS::Labeled(_, b) | RS::Block(b) => {
            b.iter_mut().for_each(|s| visit_s(s, f))
        }
        RS::Assign(a, b) | RS::OpAssign(_, a, b) => {
            visit_e(a, f);
            visit_e(b, f);
        }
        RS::If(c, a, b) => {
            visit_e(c, f);
            a.iter_mut().chain(b.iter_mut().flatten()).for_each(|s| visit_s(s, f));
        }
        RS::While(_, c, b) => {
            visit_e(c, f);
            b.iter_mut().for_each(|s| visit_s(s, f));
        }
        RS::For { iter, body, .. } => {
            visit_e(iter, f);
            body.iter_mut().for_each(|s| visit_s(s, f));
        }
        RS::Match(e, arms) => {
            visit_e(e, f);
            arms.iter_mut().flat_map(|a| &mut a.1).for_each(|s| visit_s(s, f));
        }
        _ => {}
    }
}

fn wrong_op(o: BinOp) -> Option<BinOp> {
    use BinOp::*;
    Some(match o {
        Add => Sub,
        Sub => Add,
        Mul => Add,
        Div => Mul,
        Rem => Div,
        Shl => Shr,
        Shr => Shl,
        And => Or,
        Or => And,
        Xor => Or,
        Lt => Le,
        Le => Lt,
        Gt => Ge,
        Ge => Gt,
        Eq => Ne,
        Ne => Eq,
        LAnd => LOr,
        LOr => LAnd,
        Comma => return None,
    })
}

/// The wrong versions of one node, with a description of each.
fn wrong(site: &Site) -> Vec<(String, Result<RE, RS>)> {
    let mut out = vec![];
    match site {
        Site::E(e) => match &**e {
            RE::Bin(o, a, b) => {
                if let Some(w) = wrong_op(*o) {
                    out.push((
                        format!("`{}` became `{}`", op_str(*o), op_str(w)),
                        Ok(RE::Bin(w, a.clone(), b.clone())),
                    ));
                }
            }
            RE::FCmp(o, a, b) => {
                if let Some(w) = wrong_op(*o) {
                    let new = RE::FCmp(w, a.clone(), b.clone());
                    out.push((format!("`{}` became `{}`", op_str(*o), op_str(w)), Ok(new)));
                }
            }
            RE::Flt(v, b) if v.is_finite() => {
                let new = RE::Flt(v + 1.0, *b);
                out.push((format!("`{}` became `{}`", e.show(true), new.show(true)), Ok(new)));
            }
            RE::Method(a, m, v) => {
                let w: &[&str] = match m.as_str() {
                    "wrapping_add" => &["wrapping_sub", "saturating_add"],
                    "wrapping_sub" => &["wrapping_add", "saturating_sub"],
                    "wrapping_mul" => &["wrapping_add", "saturating_mul"],
                    _ => &[],
                };
                for w in w {
                    out.push((format!("`{m}` became `{w}`"), Ok(RE::Method(a.clone(), (*w).into(), v.clone()))));
                }
            }
            RE::Lit(v, t) if t.fits(v + 1) => out.push((format!("`{v}` became `{}`", v + 1), Ok(RE::Lit(v + 1, *t)))),
            RE::Cast(a, RT::Int(t), Some(from)) if t.bits > 8 && !matches!(**a, RE::Byte(_)) => {
                // `char` taken for `unsigned char` (or the reverse), or a number cut to 8 bits.
                let small = IntTy::new(8, if from.bits == 8 { !from.signed } else { from.signed });
                out.push((
                    format!("a value was read as `{}` on the way to `{}`", small.rust(), t.rust()),
                    Ok(RE::Cast(Box::new(RE::Cast(a.clone(), RT::Int(small), None)), RT::Int(*t), None)),
                ));
            }
            RE::Range(a, b, i) if b.is_some() => {
                let d = if *i { "`..=` became `..`" } else { "`..` became `..=`" };
                out.push((d.into(), Ok(RE::Range(a.clone(), b.clone(), !*i))));
            }
            _ => {}
        },
        Site::S(s) => match &**s {
            RS::OpAssign(o, a, b) => {
                if let Some(w) = wrong_op(*o) {
                    out.push((
                        format!("`{}=` became `{}=`", op_str(*o), op_str(w)),
                        Err(RS::OpAssign(w, a.clone(), b.clone())),
                    ));
                }
                out.push((format!("`{} {}= ...` was lost", a.show(true), op_str(*o)), Err(RS::Comment("lost".into()))));
            }
            RS::Assign(a, _) => {
                out.push((format!("`{} = ...` was lost", a.show(true)), Err(RS::Comment("lost".into()))))
            }
            _ => {}
        },
    }
    out
}

/// Every single-mistake version of `f`.
pub fn mutants(f: &RFn) -> Vec<(String, RFn)> {
    let mut plans = vec![];
    let mut n = 0;
    let mut scan = f.clone();
    scan.body.iter_mut().for_each(|s| {
        visit_s(s, &mut |site| {
            plans.extend(wrong(&site).into_iter().map(|(d, w)| (n, d, w)));
            n += 1;
        })
    });
    plans
        .into_iter()
        .map(|(at, what, with)| {
            let mut m = f.clone();
            let mut i = 0;
            m.body.iter_mut().for_each(|s| {
                visit_s(s, &mut |site| {
                    if i == at {
                        match (site, &with) {
                            (Site::E(e), Ok(w)) => *e = w.clone(),
                            (Site::S(s), Err(w)) => *s = w.clone(),
                            _ => {}
                        }
                    }
                    i += 1;
                })
            });
            (what, m)
        })
        .collect()
}
