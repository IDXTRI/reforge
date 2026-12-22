//! Reads C through clang's own syntax tree, so types, macros and implicit
//! conversions are clang's, not guesses. Anything this file does not know is a
//! refusal for that one function, never a silent skip.

use crate::cast::*;
use crate::toolchain::Tools;
use serde_json::Value;
use std::collections::HashMap;
use std::path::Path;

type R<T> = Result<T, Refusal>;

struct Cx<'a> {
    src: &'a str,
    line_starts: Vec<usize>,
    typedefs: HashMap<String, String>,
    enum_consts: HashMap<u64, i128>,
    enums: Vec<String>,
    /// Ids of file-level variables that may change, with their names.
    globals: HashMap<u64, String>,
    consts: Vec<u64>,
    structs: Vec<StructDef>,
    at: u32,
}

pub fn read(tools: &Tools, path: &Path) -> Result<Program, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let src = String::from_utf8(bytes).map_err(|_| format!("{} is not UTF-8 text", path.display()))?;
    let out = std::process::Command::new(&tools.clang)
        .args(["-fsyntax-only", "-w", "-Wunsequenced", "-std=c11", "-Xclang", "-ast-dump=json"])
        .arg(path)
        .output()
        .map_err(|e| format!("cannot run clang: {e}"))?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!("the C code does not compile:\n{stderr}"));
    }
    let unsequenced: Vec<u32> = stderr
        .lines()
        .filter(|l| l.contains("[-Wunsequenced]"))
        .filter_map(|l| l.split(".c:").nth(1)?.split(':').next()?.parse().ok())
        .collect();
    let mut de = serde_json::Deserializer::from_slice(&out.stdout);
    de.disable_recursion_limit();
    let tree: Value = serde::Deserialize::deserialize(&mut de).map_err(|e| format!("cannot read clang's tree: {e}"))?;

    let mut line_starts = vec![0];
    line_starts.extend(src.bytes().enumerate().filter(|(_, b)| *b == b'\n').map(|(i, _)| i + 1));
    let mut cx = Cx {
        src: &src,
        line_starts,
        typedefs: HashMap::new(),
        enum_consts: HashMap::new(),
        enums: vec![],
        globals: HashMap::new(),
        consts: vec![],
        structs: vec![],
        at: 0,
    };
    let mut prog = Program::default();
    let mut nameless: HashMap<u64, usize> = HashMap::new();
    for d in kids(&tree) {
        let main = offset(&d["loc"]).is_some() && !from_header(&d["loc"]);
        match kind(d) {
            "TypedefDecl" => {
                let name = text(&d["name"]).to_string();
                let q = text(&d["type"]["qualType"]).to_string();
                if let Some(ix) = find_tag(d).and_then(|id| nameless.remove(&id)) {
                    cx.structs[ix].name = name.clone();
                    cx.typedefs.insert(name.clone(), format!("struct {name}"));
                } else {
                    cx.typedefs.insert(name, q);
                }
            }
            "RecordDecl" if main && d["completeDefinition"].as_bool() == Some(true) => {
                let mut def = StructDef { name: text(&d["name"]).into(), ..Default::default() };
                if text(&d["tagUsed"]) != "struct" {
                    def.bad = Some("a union".into());
                }
                for f in kids(d) {
                    match kind(f) {
                        "FieldDecl" => {
                            if f["isBitfield"].as_bool() == Some(true) {
                                def.bad = Some("bit-fields".into());
                            }
                            if text(&f["type"]["qualType"]).contains('*') {
                                def.bad = Some("a pointer inside a struct, as in a linked list".into());
                                continue;
                            }
                            match cx.ty(&f["type"]) {
                                Ok(t) => def.fields.push(Field { name: text(&f["name"]).into(), ty: t }),
                                Err(e) => def.bad = Some(e.why),
                            }
                        }
                        k if k.ends_with("Attr") => def.bad = Some("a struct with layout attributes".into()),
                        "RecordDecl" => def.bad = Some("a nested struct definition".into()),
                        _ => {}
                    }
                }
                if def.name.is_empty() {
                    nameless.insert(id(d), cx.structs.len());
                }
                cx.structs.push(def);
            }
            "EnumDecl" => {
                cx.enums.push(text(&d["name"]).into());
                let mut next = 0i128;
                for c in kids(d).filter(|c| kind(c) == "EnumConstantDecl") {
                    if let Some(v) = kids(c).next().and_then(|e| text(&e["value"]).parse::<i128>().ok()) {
                        next = v;
                    }
                    cx.enum_consts.insert(id(c), next);
                    next += 1;
                }
            }
            "VarDecl" if main => {
                let q = text(&d["type"]["qualType"]);
                let name = text(&d["name"]).to_string();
                let is_const = q.split_whitespace().any(|w| w == "const") && !q.contains('*');
                let var = if is_const { cx.var(d).ok().filter(|v| v.init.is_some()) } else { None };
                match var {
                    Some(v) => {
                        cx.consts.push(v.id);
                        prog.consts.push(v);
                    }
                    None => {
                        cx.globals.insert(id(d), name);
                    }
                }
            }
            "FunctionDecl" if main => {
                let Some(body) = kids(d).find(|k| kind(k) == "CompoundStmt") else { continue };
                let name = text(&d["name"]).to_string();
                let (b, e) = cx.span(d);
                let (line, end_line) = (cx.line(b), cx.line(e.saturating_sub(1)));
                let text_ = src.get(b..e).unwrap_or("").replace("\r\n", "\n");
                let bad = unsequenced.iter().find(|l| (line..=end_line).contains(l));
                let f = match bad {
                    Some(l) => Err(Refusal {
                        line: *l,
                        why: "changes a variable twice in one expression, which C leaves undefined".into(),
                    }),
                    None => cx.function(d, body, name.clone(), text_.clone(), line),
                };
                match f {
                    Ok(f) => prog.functions.push(f),
                    Err(refusal) => prog.refused.push(Refused { name, line, text: text_, refusal }),
                }
            }
            _ => {}
        }
    }
    prog.structs = cx.structs;
    prog.source = src.clone();
    Ok(prog)
}

fn kind(v: &Value) -> &str {
    text(&v["kind"])
}
fn text(v: &Value) -> &str {
    v.as_str().unwrap_or("")
}
fn kids(v: &Value) -> impl Iterator<Item = &Value> {
    v["inner"].as_array().into_iter().flatten()
}
fn id(v: &Value) -> u64 {
    u64::from_str_radix(text(&v["id"]).trim_start_matches("0x"), 16).unwrap_or(0)
}
fn place(loc: &Value) -> &Value {
    if loc["expansionLoc"].is_object() {
        &loc["expansionLoc"]
    } else {
        loc
    }
}
fn offset(loc: &Value) -> Option<usize> {
    place(loc)["offset"].as_u64().map(|x| x as usize)
}
fn from_header(loc: &Value) -> bool {
    place(loc)["includedFrom"].is_object()
}
fn find_tag(v: &Value) -> Option<u64> {
    for k in kids(v) {
        for key in ["ownedTagDecl", "decl"] {
            if k[key].is_object() {
                return Some(id(&k[key]));
            }
        }
        if let Some(x) = find_tag(k) {
            return Some(x);
        }
    }
    None
}
impl Cx<'_> {
    fn line(&self, off: usize) -> u32 {
        self.line_starts.partition_point(|s| *s <= off) as u32
    }
    fn span(&self, d: &Value) -> (usize, usize) {
        let b = offset(&d["range"]["begin"]).unwrap_or(0);
        let end = place(&d["range"]["end"]);
        let e = end["offset"].as_u64().unwrap_or(0) as usize + end["tokLen"].as_u64().unwrap_or(0) as usize;
        (b, e.min(self.src.len()).max(b))
    }
    fn no<T>(&self, why: impl Into<String>) -> R<T> {
        Err(Refusal { line: self.at, why: why.into() })
    }
    fn mark(&mut self, v: &Value) {
        if let Some(o) = offset(&v["range"]["begin"]) {
            self.at = self.line(o);
        }
    }

    fn ty(&self, t: &Value) -> R<Ty> {
        self.ty_str(text(&t["qualType"]))
    }

    fn ty_str(&self, s: &str) -> R<Ty> {
        let mut s = s.trim();
        if s.contains("volatile") {
            return self.no("volatile data");
        }
        if s.contains("(*)(") || s.contains(") (") {
            return self.no("function pointers");
        }
        let mut dims = vec![];
        while s.ends_with(']') {
            let o = s.rfind('[').unwrap();
            let Ok(n) = s[o + 1..s.len() - 1].trim().parse::<usize>() else {
                return self.no("an array whose size is not a constant");
            };
            dims.push(n);
            s = s[..o].trim_end();
        }
        let wrap = |t: Ty| dims.iter().fold(t, |t, n| Ty::Array(Box::new(t), *n));
        if let Some(inner) = s.strip_suffix("(*)") {
            return Ok(Ty::Ptr(Box::new(wrap(self.ty_str(inner)?))));
        }
        for q in ["const", "restrict", "__restrict"] {
            if let Some(r) = s.strip_suffix(q) {
                if r.ends_with([' ', '*']) {
                    return Ok(wrap(self.ty_str(r)?));
                }
            }
        }
        if let Some(inner) = s.strip_suffix('*') {
            return Ok(wrap(Ty::Ptr(Box::new(self.ty_str(inner)?))));
        }
        let words: Vec<&str> = s.split_whitespace().filter(|w| *w != "const").collect();
        let int = |b, s| Ty::Int(IntTy::new(b, s));
        let t = match words.as_slice() {
            ["void"] => Ty::Void,
            ["_Bool"] | ["bool"] => Ty::Bool,
            ["size_t"] | ["uintptr_t"] => Ty::Int(IntTy::USIZE),
            ["ptrdiff_t"] | ["intptr_t"] => Ty::Int(IntTy::ISIZE),
            ["char"] | ["signed", "char"] => int(8, true),
            ["unsigned", "char"] => int(8, false),
            ["short"] => int(16, true),
            ["unsigned", "short"] => int(16, false),
            ["int"] | ["long"] => int(32, true),
            ["unsigned", "int"] | ["unsigned", "long"] => int(32, false),
            ["long", "long"] | ["__int64"] => int(64, true),
            ["unsigned", "long", "long"] => int(64, false),
            ["float"] | ["double"] | ["long", "double"] => return self.no("floating-point numbers"),
            ["enum", ..] => int(32, true),
            ["union", ..] => return self.no("a union"),
            ["struct", name] => return self.struct_ty(name).map(wrap),
            [name] => match self.typedefs.get(*name) {
                Some(t) if t != name => self.ty_str(&t.clone())?,
                _ if self.structs.iter().any(|d| d.name == *name) => self.struct_ty(name)?,
                _ => return self.no(format!("the type `{name}`")),
            },
            _ => return self.no(format!("the type `{s}`")),
        };
        Ok(wrap(t))
    }

    fn struct_ty(&self, name: &str) -> R<Ty> {
        match self.structs.iter().find(|d| d.name == name) {
            Some(StructDef { bad: Some(why), .. }) => self.no(why.clone()),
            Some(_) => Ok(Ty::Struct(name.into())),
            None => self.no(format!("`struct {name}`, whose contents are not in this file")),
        }
    }

    fn function(&mut self, d: &Value, body: &Value, name: String, text_: String, line: u32) -> R<Function> {
        self.at = line;
        if d["variadic"].as_bool() == Some(true) {
            return self.no("a variable number of arguments");
        }
        let q = text(&d["type"]["qualType"]);
        let ret = self.ty_str(q.split('(').next().unwrap_or(""))?;
        if ret.is_ptr() {
            return self.no("returning a pointer: who owns the memory is not written down in C");
        }
        let mut params = vec![];
        for p in kids(d).filter(|k| kind(k) == "ParmVarDecl") {
            let v = self.var(p)?;
            if v.name.is_empty() {
                return self.no("a parameter without a name");
            }
            params.push(v);
        }
        let body = self.block(body)?;
        Ok(Function { name, ret, params, body, line, text: text_ })
    }

    fn var(&mut self, d: &Value) -> R<Var> {
        self.mark(d);
        let init = match kids(d).find(|k| !kind(k).ends_with("Attr") && !kind(k).ends_with("Comment")) {
            Some(e) if d["init"].is_string() => Some(self.expr(e)?),
            _ => None,
        };
        Ok(Var { id: id(d), name: text(&d["name"]).into(), ty: self.ty(&d["type"])?, init, line: self.at })
    }

    fn block(&mut self, s: &Value) -> R<Vec<Stmt>> {
        kids(s).map(|s| self.stmt(s)).collect()
    }

    fn stmt(&mut self, s: &Value) -> R<Stmt> {
        self.mark(s);
        let line = self.at;
        let ks: Vec<&Value> = kids(s).collect();
        let k = match kind(s) {
            "CompoundStmt" => Sk::Block(self.block(s)?),
            "NullStmt" => Sk::Empty,
            "BreakStmt" => Sk::Break,
            "ContinueStmt" => Sk::Continue,
            "ReturnStmt" => Sk::Return(ks.first().map(|e| self.expr(e)).transpose()?),
            "DeclStmt" => {
                let mut v = vec![];
                for d in ks {
                    if kind(d) != "VarDecl" {
                        return self.no("a type declared inside a function");
                    }
                    let sc = text(&d["storageClass"]);
                    if sc == "static" || sc == "extern" {
                        return self.no(format!("a `{sc}` variable inside a function"));
                    }
                    v.push(self.var(d)?);
                }
                Sk::Decl(v)
            }
            "IfStmt" => {
                if s["hasVar"].as_bool() == Some(true) || s["hasInit"].as_bool() == Some(true) {
                    return self.no("a declaration inside `if (...)`");
                }
                let c = self.expr(ks[0])?;
                let a = Box::new(self.stmt(ks[1])?);
                let b = ks.get(2).map(|e| self.stmt(e)).transpose()?.map(Box::new);
                Sk::If(c, a, b)
            }
            "WhileStmt" => Sk::While(self.expr(ks[0])?, Box::new(self.stmt(ks[1])?)),
            "DoStmt" => Sk::DoWhile(Box::new(self.stmt(ks[0])?), self.expr(ks[1])?),
            "ForStmt" => {
                // clang always lists five slots: init, condition variable, condition, step, body.
                let some = |v: &Value| v.is_object() && !kind(v).is_empty();
                if ks.len() != 5 || some(ks[1]) {
                    return self.no("this shape of `for` loop");
                }
                let init = if some(ks[0]) { Some(Box::new(self.stmt(ks[0])?)) } else { None };
                let cond = if some(ks[2]) { Some(self.expr(ks[2])?) } else { None };
                let inc = if some(ks[3]) { Some(self.expr(ks[3])?) } else { None };
                Sk::For { init, cond, inc, body: Box::new(self.stmt(ks[4])?) }
            }
            "SwitchStmt" => self.switch(&ks)?,
            "GotoStmt" | "LabelStmt" | "IndirectGotoStmt" => return self.no("`goto`"),
            "GCCAsmStmt" | "MSAsmStmt" => return self.no("inline assembly"),
            _ => Sk::Expr(self.expr(s)?),
        };
        Ok(Stmt { k, line })
    }

    fn switch(&mut self, ks: &[&Value]) -> R<Sk> {
        let c = self.expr(ks[0])?;
        if ks.len() != 2 || kind(ks[1]) != "CompoundStmt" {
            return self.no("this shape of `switch`");
        }
        let mut cases: Vec<Case> = vec![];
        for s in kids(ks[1]) {
            self.mark(s);
            let mut s = s;
            let mut fresh = true;
            while matches!(kind(s), "CaseStmt" | "DefaultStmt") {
                if fresh && !cases.last().is_some_and(|c| c.body.is_empty()) {
                    cases.push(Case { labels: vec![], default: false, body: vec![] });
                }
                fresh = false;
                let sub: Vec<&Value> = kids(s).collect();
                let cur = cases.last_mut().unwrap();
                if kind(s) == "DefaultStmt" {
                    cur.default = true;
                    s = sub[0];
                } else {
                    if sub.len() != 2 {
                        return self.no("a range in a `case`");
                    }
                    let l = self.expr(sub[0])?;
                    cases.last_mut().unwrap().labels.push(l);
                    s = sub[1];
                }
            }
            let st = self.stmt(s)?;
            match cases.last_mut() {
                Some(c) => c.body.push(st),
                None => return self.no("code before the first `case`"),
            }
        }
        Ok(Sk::Switch(c, cases))
    }

    fn expr(&mut self, e: &Value) -> R<Expr> {
        self.mark(e);
        let line = self.at;
        let ks: Vec<&Value> = kids(e).collect();
        let b = |x: Expr| Box::new(x);
        let k = match kind(e) {
            "ParenExpr" | "ConstantExpr" | "FullExpr" => return self.expr(ks[0]),
            "IntegerLiteral" => Ek::Int(text(&e["value"]).parse().or_else(|_| self.no("this number"))?),
            "CharacterLiteral" => Ek::Char(e["value"].as_i64().unwrap_or(0) as i128),
            "StringLiteral" => Ek::Str(self.string(text(&e["value"]))?),
            "ImplicitValueInitExpr" => Ek::Zero,
            "FloatingLiteral" => return self.no("floating-point numbers"),
            "DeclRefExpr" => {
                let r = &e["referencedDecl"];
                let rid = id(r);
                let name = text(&r["name"]).to_string();
                if kind(r) == "EnumConstantDecl" {
                    match self.enum_consts.get(&rid) {
                        Some(v) => Ek::Int(*v),
                        None => return self.no(format!("the constant `{name}`")),
                    }
                } else if kind(r) == "FunctionDecl" {
                    return self.no("a function used as a value");
                } else if self.globals.contains_key(&rid) {
                    return self
                        .no(format!("the global variable `{name}`, which can change behind the function's back"));
                } else {
                    Ek::Var(rid, name)
                }
            }
            "ImplicitCastExpr" | "CStyleCastExpr" => {
                let x = self.expr(ks.last().unwrap())?;
                self.at = line;
                let ck = match text(&e["castKind"]) {
                    "LValueToRValue" => return Ok(x),
                    "NoOp" if x.ty.is_ptr() => CastKind::PtrSame,
                    "NoOp" => return Ok(x),
                    "IntegralCast" => CastKind::Int,
                    "IntegralToBoolean" | "PointerToBoolean" => CastKind::ToBool,
                    "ArrayToPointerDecay" => CastKind::Decay,
                    "NullToPointer" => CastKind::Null,
                    "BitCast" => CastKind::PtrBits,
                    "ToVoid" => CastKind::ToVoid,
                    "IntegralToPointer" | "PointerToIntegral" => {
                        return self.no("turning a pointer into a number or back")
                    }
                    other => return self.no(format!("the conversion {other}")),
                };
                Ek::Cast(ck, b(x))
            }
            "UnaryOperator" => {
                let op = text(&e["opcode"]);
                let x = self.expr(ks[0])?;
                match op {
                    "+" => return Ok(x),
                    "-" => Ek::Un(UnOp::Neg, b(x)),
                    "~" => Ek::Un(UnOp::Not, b(x)),
                    "!" => Ek::Un(UnOp::LNot, b(x)),
                    "*" => Ek::Un(UnOp::Deref, b(x)),
                    "&" => Ek::Un(UnOp::Addr, b(x)),
                    "++" | "--" => Ek::IncDec { pre: e["isPostfix"].as_bool() != Some(true), inc: op == "++", e: b(x) },
                    _ => return self.no(format!("the operator `{op}`")),
                }
            }
            "BinaryOperator" => {
                let l = self.expr(ks[0])?;
                let r = self.expr(ks[1])?;
                match text(&e["opcode"]) {
                    "=" => Ek::Assign(b(l), b(r)),
                    op => Ek::Bin(self.op(op)?, b(l), b(r)),
                }
            }
            "CompoundAssignOperator" => {
                let l = self.expr(ks[0])?;
                let r = self.expr(ks[1])?;
                let op = self.op(text(&e["opcode"]).trim_end_matches('='))?;
                Ek::OpAssign { op, l: b(l), r: b(r), comp: self.ty(&e["computeResultType"])? }
            }
            "ConditionalOperator" => Ek::Cond(b(self.expr(ks[0])?), b(self.expr(ks[1])?), b(self.expr(ks[2])?)),
            "ArraySubscriptExpr" => {
                let (x, y) = (self.expr(ks[0])?, self.expr(ks[1])?);
                if x.ty.is_ptr() {
                    Ek::Index(b(x), b(y))
                } else {
                    Ek::Index(b(y), b(x))
                }
            }
            "MemberExpr" => Ek::Member {
                base: b(self.expr(ks[0])?),
                field: text(&e["name"]).into(),
                arrow: e["isArrow"].as_bool() == Some(true),
            },
            "CallExpr" => {
                let mut f = ks[0];
                while matches!(kind(f), "ImplicitCastExpr" | "ParenExpr") {
                    f = kids(f).next().unwrap();
                }
                if kind(f) != "DeclRefExpr" || kind(&f["referencedDecl"]) != "FunctionDecl" {
                    return self.no("a call through a pointer");
                }
                let args = ks[1..].iter().map(|a| self.expr(a)).collect::<R<Vec<_>>>()?;
                Ek::Call(text(&f["referencedDecl"]["name"]).into(), args)
            }
            "UnaryExprOrTypeTraitExpr" => {
                if text(&e["name"]) != "sizeof" {
                    return self.no(format!("`{}`", text(&e["name"])));
                }
                let t = if e["argType"].is_object() { self.ty(&e["argType"])? } else { self.expr(ks[0])?.ty };
                Ek::SizeOf(t)
            }
            "InitListExpr" => {
                let list: Vec<&Value> = match e["array_filler"].as_array() {
                    Some(a) => a.iter().skip(1).collect(),
                    None => ks,
                };
                Ek::Init(list.into_iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?)
            }
            "CompoundLiteralExpr" => return self.no("a compound literal"),
            "StmtExpr" => return self.no("a statement used as an expression"),
            other => return self.no(format!("this C construct ({other})")),
        };
        self.at = line;
        Ok(Expr { k, ty: self.ty(&e["type"])?, line })
    }

    fn op(&self, s: &str) -> R<BinOp> {
        use BinOp::*;
        Ok(match s {
            "+" => Add,
            "-" => Sub,
            "*" => Mul,
            "/" => Div,
            "%" => Rem,
            "<<" => Shl,
            ">>" => Shr,
            "&" => And,
            "|" => Or,
            "^" => Xor,
            "<" => Lt,
            "<=" => Le,
            ">" => Gt,
            ">=" => Ge,
            "==" => Eq,
            "!=" => Ne,
            "&&" => LAnd,
            "||" => LOr,
            "," => Comma,
            _ => return self.no(format!("the operator `{s}`")),
        })
    }

    fn string(&self, lit: &str) -> R<Vec<u8>> {
        let Some(s) = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            return self.no("a wide or prefixed string");
        };
        let b = s.as_bytes();
        let (mut out, mut i) = (vec![], 0);
        while i < b.len() {
            if b[i] != b'\\' {
                out.push(b[i]);
                i += 1;
                continue;
            }
            i += 1;
            let c = b[i];
            i += 1;
            out.push(match c {
                b'n' => b'\n',
                b't' => b'\t',
                b'r' => b'\r',
                b'a' => 7,
                b'b' => 8,
                b'f' => 12,
                b'v' => 11,
                b'\\' | b'"' | b'\'' | b'?' => c,
                b'0'..=b'7' => {
                    let mut v = (c - b'0') as u32;
                    let mut n = 1;
                    while n < 3 && i < b.len() && (b'0'..=b'7').contains(&b[i]) {
                        v = v * 8 + (b[i] - b'0') as u32;
                        i += 1;
                        n += 1;
                    }
                    v as u8
                }
                b'x' => {
                    let mut v = 0u32;
                    while i < b.len() && b[i].is_ascii_hexdigit() {
                        v = v << 4 | (b[i] as char).to_digit(16).unwrap();
                        i += 1;
                    }
                    v as u8
                }
                _ => return self.no("an unusual escape in a string"),
            });
        }
        Ok(out)
    }
}
