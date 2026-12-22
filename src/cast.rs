//! The C program as the rest of the tool sees it: a small typed tree.
//! Every implicit conversion C performs is an explicit `Cast` node here.

use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct IntTy {
    pub bits: u8,
    pub signed: bool,
    /// `size_t` / `ptrdiff_t`: same bits as a 64-bit integer, but `usize` / `isize` in Rust.
    pub size: bool,
}

impl IntTy {
    pub const fn new(bits: u8, signed: bool) -> Self {
        IntTy { bits, signed, size: false }
    }
    pub const I32: IntTy = IntTy::new(32, true);
    pub const USIZE: IntTy = IntTy { bits: 64, signed: false, size: true };
    pub const ISIZE: IntTy = IntTy { bits: 64, signed: true, size: true };

    pub fn min(self) -> i128 {
        if self.signed {
            -(1i128 << (self.bits - 1))
        } else {
            0
        }
    }
    pub fn max(self) -> i128 {
        if self.signed {
            (1i128 << (self.bits - 1)) - 1
        } else {
            (1i128 << self.bits) - 1
        }
    }
    pub fn fits(self, v: i128) -> bool {
        v >= self.min() && v <= self.max()
    }
    /// Value after conversion to this type (keep the low bits, then read them back).
    pub fn wrap(self, v: i128) -> i128 {
        let m = (1i128 << self.bits) - 1;
        let u = v & m;
        if self.signed && u >> (self.bits - 1) & 1 == 1 {
            u - (1i128 << self.bits)
        } else {
            u
        }
    }
    pub fn same_repr(self, o: IntTy) -> bool {
        self.bits == o.bits && self.signed == o.signed
    }
    pub fn rust(self) -> &'static str {
        match (self.size, self.bits, self.signed) {
            (true, _, false) => "usize",
            (true, _, true) => "isize",
            (_, 8, true) => "i8",
            (_, 8, false) => "u8",
            (_, 16, true) => "i16",
            (_, 16, false) => "u16",
            (_, 32, true) => "i32",
            (_, 32, false) => "u32",
            (_, _, true) => "i64",
            (_, _, false) => "u64",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ty {
    Void,
    Bool,
    Int(IntTy),
    /// 32 or 64 bits.
    Float(u8),
    Ptr(Box<Ty>),
    Array(Box<Ty>, usize),
    Struct(String),
}

impl Ty {
    pub fn int(&self) -> Option<IntTy> {
        if let Ty::Int(i) = self {
            Some(*i)
        } else {
            None
        }
    }
    pub fn is_float(&self) -> bool {
        matches!(self, Ty::Float(_))
    }
    pub fn is_ptr(&self) -> bool {
        matches!(self, Ty::Ptr(_))
    }
    pub fn pointee(&self) -> Option<&Ty> {
        match self {
            Ty::Ptr(t) | Ty::Array(t, _) => Some(t),
            _ => None,
        }
    }
}

pub type DeclId = u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    And,
    Or,
    Xor,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    LAnd,
    LOr,
    Comma,
}

impl BinOp {
    pub fn is_cmp(self) -> bool {
        use BinOp::*;
        matches!(self, Lt | Le | Gt | Ge | Eq | Ne)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    LNot,
    Deref,
    Addr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    Int,
    /// From or to a floating-point number.
    Float,
    ToBool,
    Decay,
    Null,
    PtrBits,
    PtrSame,
    /// A pointer into a number, or back.
    PtrNumber,
    ToVoid,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub k: Ek,
    pub ty: Ty,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub enum Ek {
    Int(i128),
    Float(f64),
    Char(i128),
    Str(Vec<u8>),
    Var(DeclId, String),
    Un(UnOp, Box<Expr>),
    IncDec {
        pre: bool,
        inc: bool,
        e: Box<Expr>,
    },
    Bin(BinOp, Box<Expr>, Box<Expr>),
    Assign(Box<Expr>, Box<Expr>),
    /// `l op= r`, computed in type `comp`, then converted back.
    OpAssign {
        op: BinOp,
        l: Box<Expr>,
        r: Box<Expr>,
        comp: Ty,
    },
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Member {
        base: Box<Expr>,
        field: String,
        arrow: bool,
    },
    Call(String, Vec<Expr>),
    Cast(CastKind, Box<Expr>),
    SizeOf(Ty),
    Init(Vec<Expr>),
    /// Implicit zero for elements left out of an initialiser list.
    Zero,
}

#[derive(Clone, Debug)]
pub struct Var {
    pub id: DeclId,
    pub name: String,
    pub ty: Ty,
    pub init: Option<Expr>,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub k: Sk,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub enum Sk {
    Expr(Expr),
    Decl(Vec<Var>),
    Block(Vec<Stmt>),
    If(Expr, Box<Stmt>, Option<Box<Stmt>>),
    While(Expr, Box<Stmt>),
    DoWhile(Box<Stmt>, Expr),
    For { init: Option<Box<Stmt>>, cond: Option<Expr>, inc: Option<Expr>, body: Box<Stmt> },
    Switch(Expr, Vec<Case>),
    Break,
    Continue,
    Return(Option<Expr>),
    Empty,
}

#[derive(Clone, Debug)]
pub struct Case {
    pub labels: Vec<Expr>,
    pub default: bool,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub ret: Ty,
    pub params: Vec<Var>,
    pub body: Vec<Stmt>,
    pub line: u32,
    /// The header it stands in; empty for the main file.
    pub file: String,
    /// Source text, exactly as written.
    pub text: String,
    /// The `reforge:` words in the comment above it.
    pub words: String,
    /// Parameters whose length is only known from the declaration, as in `int a[16]`. C does not
    /// hold a caller to it, so `plan::measure` leaves only those here that may be longer.
    pub longer: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Field {
    pub name: String,
    pub ty: Ty,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<Field>,
    pub union: bool,
    /// Why this struct cannot be used by the translator, if it cannot.
    pub bad: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Refusal {
    pub line: u32,
    pub why: String,
}

#[derive(Clone, Debug)]
pub struct Refused {
    pub name: String,
    pub line: u32,
    pub file: String,
    pub text: String,
    pub refusal: Refusal,
}

#[derive(Debug, Default)]
pub struct Program {
    /// What to call it, when it is more than one file.
    pub title: Option<String>,
    pub structs: Vec<StructDef>,
    pub consts: Vec<Var>,
    /// File-level variables that may change.
    pub globals: Vec<Var>,
    /// Those of them that live inside a function, where the tester cannot reach them.
    pub hidden: Vec<DeclId>,
    /// The text of every file that was read, except the main one.
    pub headers: String,
    pub functions: Vec<Function>,
    pub refused: Vec<Refused>,
}

/// Size and alignment, following the Windows x64 C rules.
pub fn layout(t: &Ty, structs: &[StructDef]) -> Option<(usize, usize)> {
    Some(match t {
        Ty::Void => return None,
        Ty::Bool => (1, 1),
        Ty::Int(i) => (i.bits as usize / 8, i.bits as usize / 8),
        Ty::Float(b) => (*b as usize / 8, *b as usize / 8),
        Ty::Ptr(_) => (8, 8),
        Ty::Array(e, n) => {
            let (s, a) = layout(e, structs)?;
            (s * n, a)
        }
        Ty::Struct(name) => {
            let d = structs.iter().find(|s| &s.name == name)?;
            let (mut off, mut al) = (0usize, 1usize);
            for f in &d.fields {
                let (s, a) = layout(&f.ty, structs)?;
                off = off.div_ceil(a) * a + s;
                al = al.max(a);
            }
            if d.union {
                off = d.fields.iter().filter_map(|f| layout(&f.ty, structs)).map(|l| l.0).max()?;
            }
            (off.div_ceil(al) * al, al)
        }
    })
}

/// Visit every expression below `e`, `e` included.
pub fn walk_expr<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    f(e);
    match &e.k {
        Ek::Un(_, a) | Ek::IncDec { e: a, .. } | Ek::Cast(_, a) | Ek::Member { base: a, .. } => walk_expr(a, f),
        Ek::Bin(_, a, b) | Ek::Assign(a, b) | Ek::OpAssign { l: a, r: b, .. } | Ek::Index(a, b) => {
            walk_expr(a, f);
            walk_expr(b, f);
        }
        Ek::Cond(a, b, c) => {
            walk_expr(a, f);
            walk_expr(b, f);
            walk_expr(c, f);
        }
        Ek::Call(_, v) | Ek::Init(v) => v.iter().for_each(|x| walk_expr(x, f)),
        _ => {}
    }
}

/// Visit every expression inside a statement.
pub fn walk_stmt<'a>(s: &'a Stmt, f: &mut dyn FnMut(&'a Expr)) {
    match &s.k {
        Sk::Expr(e) => walk_expr(e, f),
        Sk::Decl(v) => v.iter().filter_map(|v| v.init.as_ref()).for_each(|e| walk_expr(e, f)),
        Sk::Block(b) => b.iter().for_each(|s| walk_stmt(s, f)),
        Sk::If(c, a, b) => {
            walk_expr(c, f);
            walk_stmt(a, f);
            if let Some(b) = b {
                walk_stmt(b, f)
            }
        }
        Sk::While(c, b) | Sk::DoWhile(b, c) => {
            walk_expr(c, f);
            walk_stmt(b, f);
        }
        Sk::For { init, cond, inc, body } => {
            if let Some(i) = init {
                walk_stmt(i, f)
            }
            cond.iter().chain(inc.iter()).for_each(|e| walk_expr(e, f));
            walk_stmt(body, f);
        }
        Sk::Switch(c, cases) => {
            walk_expr(c, f);
            for c in cases {
                c.labels.iter().for_each(|e| walk_expr(e, f));
                c.body.iter().for_each(|s| walk_stmt(s, f));
            }
        }
        Sk::Return(Some(e)) => walk_expr(e, f),
        _ => {}
    }
}

/// Visit every statement below `s`, `s` included.
pub fn walk_stmts<'a>(s: &'a Stmt, f: &mut dyn FnMut(&'a Stmt)) {
    f(s);
    match &s.k {
        Sk::Block(b) => b.iter().for_each(|s| walk_stmts(s, f)),
        Sk::If(_, a, b) => {
            walk_stmts(a, f);
            if let Some(b) = b {
                walk_stmts(b, f)
            }
        }
        Sk::While(_, b) | Sk::DoWhile(b, _) => walk_stmts(b, f),
        Sk::For { init, body, .. } => {
            if let Some(i) = init {
                walk_stmts(i, f)
            }
            walk_stmts(body, f);
        }
        Sk::Switch(_, cases) => cases.iter().flat_map(|c| &c.body).for_each(|s| walk_stmts(s, f)),
        _ => {}
    }
}

/// Changes every expression inside a statement, the inner ones first.
pub fn change_stmt(s: &mut Stmt, f: &mut dyn FnMut(&mut Expr)) {
    match &mut s.k {
        Sk::Expr(e) | Sk::Return(Some(e)) => change_expr(e, f),
        Sk::Decl(v) => v.iter_mut().filter_map(|v| v.init.as_mut()).for_each(|e| change_expr(e, f)),
        Sk::Block(b) => b.iter_mut().for_each(|s| change_stmt(s, f)),
        Sk::If(c, a, b) => {
            change_expr(c, f);
            change_stmt(a, f);
            b.iter_mut().for_each(|b| change_stmt(b, f));
        }
        Sk::While(c, b) | Sk::DoWhile(b, c) => {
            change_expr(c, f);
            change_stmt(b, f);
        }
        Sk::For { init, cond, inc, body } => {
            init.iter_mut().for_each(|i| change_stmt(i, f));
            cond.iter_mut().chain(inc.iter_mut()).for_each(|e| change_expr(e, f));
            change_stmt(body, f);
        }
        Sk::Switch(c, cases) => {
            change_expr(c, f);
            cases.iter_mut().flat_map(|c| &mut c.body).for_each(|s| change_stmt(s, f));
        }
        _ => {}
    }
}

fn change_expr(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    match &mut e.k {
        Ek::Un(_, a) | Ek::IncDec { e: a, .. } | Ek::Cast(_, a) | Ek::Member { base: a, .. } => change_expr(a, f),
        Ek::Bin(_, a, b) | Ek::Assign(a, b) | Ek::OpAssign { l: a, r: b, .. } | Ek::Index(a, b) => {
            change_expr(a, f);
            change_expr(b, f);
        }
        Ek::Cond(a, b, c) => [a, b, c].into_iter().for_each(|x| change_expr(x, f)),
        Ek::Call(_, v) | Ek::Init(v) => v.iter_mut().for_each(|x| change_expr(x, f)),
        _ => {}
    }
    f(e);
}
