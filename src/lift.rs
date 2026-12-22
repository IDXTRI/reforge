//! From machine code (x86-64, inside a small exe) to expressions, variables and blocks.
//! Anything outside the known instructions is an error for that one function.

use iced_x86::{ConditionCode, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub type Var = usize;
/// Registers are 0..16; these hold what a compare or a division saw.
const FA: Var = 16;
const FB: Var = 17;
const T0: Var = 18;
const T1: Var = 19;
const REGS: usize = 20;
const RAX: Var = 0;
/// rcx, rdx, r8, r9: where Windows puts the first four arguments.
pub const ARGS: [Var; 4] = [1, 2, 8, 9];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Sar,
    Udiv,
    Urem,
    Sdiv,
    Srem,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cc {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl Cc {
    pub fn not(self) -> Cc {
        use Cc::*;
        match self {
            Eq => Ne,
            Ne => Eq,
            Ult => Uge,
            Ule => Ugt,
            Ugt => Ule,
            Uge => Ult,
            Slt => Sge,
            Sle => Sgt,
            Sgt => Sle,
            Sge => Slt,
        }
    }
    pub fn signed(self) -> bool {
        matches!(self, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge)
    }
}

/// A value; the `u8`s are widths in bits.
#[derive(Clone, Debug, PartialEq)]
pub enum X {
    K(u64, u8),
    V(Var),
    Bin(Op, u8, Box<X>, Box<X>),
    Ext(bool, u8, u8, Box<X>),
    Trunc(u8, Box<X>),
    Load(u8, Box<X>),
    Cmp(Cc, u8, Box<X>, Box<X>),
    Both(Box<X>, Box<X>),
    Either(Box<X>, Box<X>),
    Sel(u8, Box<X>, Box<X>, Box<X>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum St {
    Set(Var, X),
    Store(u8, X, X),
}

#[derive(Clone, Debug, PartialEq)]
pub enum End {
    Ret(Option<X>),
    Jump(usize),
    Branch(X, usize, usize),
}

#[derive(Clone, Debug)]
pub struct Block {
    pub code: Vec<St>,
    pub end: End,
}

#[derive(Clone, Debug)]
pub struct Lifted {
    pub blocks: Vec<Block>,
    /// Width of each variable in bits.
    pub width: Vec<u8>,
    /// The variable that holds each argument on entry.
    pub args: Vec<Option<Var>>,
    pub ret: Option<u8>,
    pub hints: Vec<i128>,
    /// Registers read before anything was put in them.
    stray: Vec<Var>,
}

type R<T> = Result<T, String>;

// ---------------------------------------------------------------- the exe

pub struct Exe {
    bytes: Vec<u8>,
    sections: Vec<(u32, u32, u32)>,
    pub entry: u32,
}

impl Exe {
    pub fn read(path: &std::path::Path) -> R<Exe> {
        let bytes = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let u16_ = |at: usize| bytes.get(at..at + 2).map(|b| u16::from_le_bytes([b[0], b[1]]));
        let u32_ = |at: usize| bytes.get(at..at + 4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
        let parse = || -> Option<Exe> {
            let pe = u32_(0x3c)? as usize;
            if bytes.get(..2)? != b"MZ" || bytes.get(pe..pe + 4)? != b"PE\0\0" || u16_(pe + 4)? != 0x8664 {
                return None;
            }
            let (n, opt) = (u16_(pe + 6)? as usize, u16_(pe + 20)? as usize);
            let mut sections = vec![];
            for i in 0..n {
                let s = pe + 24 + opt + i * 40;
                if u32_(s + 36)? & 0x2000_0000 != 0 {
                    sections.push((u32_(s + 12)?, u32_(s + 8)?.min(u32_(s + 16)?), u32_(s + 20)?));
                }
            }
            Some(Exe { entry: u32_(pe + 24 + 16)?, sections, bytes: vec![] })
        };
        let e = parse().ok_or(format!("{} is not a 64-bit Windows exe", path.display()))?;
        Ok(Exe { bytes, ..e })
    }

    fn code(&self, rva: u32) -> Option<&[u8]> {
        let (va, size, raw) = self.sections.iter().find(|s| rva >= s.0 && rva < s.0 + s.1)?;
        self.bytes.get((raw + rva - va) as usize..(raw + size) as usize)
    }

    /// The instructions of the function at `rva`, following its branches.
    fn function(&self, rva: u32) -> R<BTreeMap<u32, Instruction>> {
        let mut out = BTreeMap::new();
        let mut todo = vec![rva];
        while let Some(at) = todo.pop() {
            if out.contains_key(&at) {
                continue;
            }
            let code = self.code(at).ok_or("it jumps outside the code")?;
            let mut d = Decoder::with_ip(64, code, at as u64, DecoderOptions::NONE);
            for i in d.iter() {
                if out.contains_key(&(i.ip() as u32)) {
                    break;
                }
                if i.is_invalid() || out.len() > 2000 {
                    return Err("bytes that are not code".into());
                }
                out.insert(i.ip() as u32, i);
                match i.flow_control() {
                    FlowControl::Next | FlowControl::Call => {}
                    FlowControl::Return => break,
                    FlowControl::ConditionalBranch => todo.push(i.near_branch_target() as u32),
                    FlowControl::UnconditionalBranch => {
                        todo.push(i.near_branch_target() as u32);
                        break;
                    }
                    _ => return Err(format!("the instruction `{}`", text(&i))),
                }
            }
        }
        Ok(out)
    }

    /// The machine code as text, with padding left out.
    pub fn listing(&self, rva: u32, all: &[u32]) -> String {
        let ins = match self.function(rva) {
            Ok(i) => i,
            Err(e) => return format!("; {e}"),
        };
        let jump = |i: &Instruction| {
            matches!(
                i.flow_control(),
                FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch | FlowControl::Call
            )
            .then(|| i.near_branch_target() as u32)
            .filter(|t| *t != 0)
        };
        let targets: BTreeSet<u32> = ins.values().filter_map(jump).collect();
        let mut out = String::new();
        for i in ins.values().filter(|i| i.mnemonic() != Mnemonic::Nop) {
            if targets.contains(&(i.ip() as u32)) && i.ip() as u32 != rva {
                out += &format!("loc_{:x}:\n", i.ip());
            }
            out += &match jump(i) {
                Some(t) => {
                    let what = if all.contains(&t) { "f" } else { "loc" };
                    format!("    {} {what}_{t:x}\n", text(i).split(' ').next().unwrap_or(""))
                }
                None => format!("    {}\n", text(i)),
            };
        }
        out.trim_end().into()
    }

    /// Every function reachable through direct calls from the start of the program.
    pub fn functions(&self) -> Vec<u32> {
        let mut found = BTreeSet::from([self.entry]);
        let mut todo = vec![self.entry];
        while let Some(f) = todo.pop() {
            for i in self.function(f).unwrap_or_default().values() {
                if i.mnemonic() == Mnemonic::Call && i.op0_kind() == OpKind::NearBranch64 {
                    let t = i.near_branch_target() as u32;
                    if found.insert(t) {
                        todo.push(t);
                    }
                }
            }
        }
        found.into_iter().collect()
    }
}

fn text(i: &Instruction) -> String {
    use iced_x86::{Formatter, IntelFormatter};
    let mut f = IntelFormatter::new();
    f.options_mut().set_space_after_operand_separator(true);
    f.options_mut().set_hex_prefix("0x");
    f.options_mut().set_hex_suffix("");
    f.options_mut().set_branch_leading_zeros(false);
    let mut s = String::new();
    f.format(i, &mut s);
    s
}

// ---------------------------------------------------------------- one instruction

pub fn k(v: u64, w: u8) -> X {
    X::K(if w == 64 { v } else { v & ((1u64 << w) - 1) }, w)
}
fn b(x: X) -> Box<X> {
    Box::new(x)
}
fn bin(o: Op, w: u8, x: X, y: X) -> X {
    X::Bin(o, w, b(x), b(y))
}

#[derive(Clone, Copy)]
enum Flags {
    None,
    /// From comparing FA with FB.
    Cmp(u8),
    /// From a result in FA, with no carry and no overflow.
    Logic(u8),
    /// From a result in FA; only zero and sign are known.
    Result(u8),
    /// From an addition: result in FA, first operand in FB.
    Add(u8),
}

struct Lift {
    code: Vec<St>,
    flags: Flags,
    /// What rdx holds, as far as a division cares.
    high: High,
    pushed: Vec<Var>,
    hints: Vec<i128>,
}

#[derive(PartialEq, Clone, Copy)]
enum High {
    Unknown,
    Zero,
    Sign,
}

fn reg(r: Register) -> R<(Var, u8)> {
    use Register::*;
    if matches!(r, AH | BH | CH | DH) || !r.is_gpr() {
        return Err(format!("the register {r:?}"));
    }
    let n = match r.full_register() {
        RAX => 0,
        RCX => 1,
        RDX => 2,
        RBX => 3,
        RSP => return Err("local variables on the stack".into()),
        RBP => 5,
        RSI => 6,
        RDI => 7,
        R8 => 8,
        R9 => 9,
        R10 => 10,
        R11 => 11,
        R12 => 12,
        R13 => 13,
        R14 => 14,
        _ => 15,
    };
    Ok((n, r.size() as u8 * 8))
}

fn read(r: Register) -> R<X> {
    let (v, w) = reg(r)?;
    Ok(if w == 64 { X::V(v) } else { X::Trunc(w, b(X::V(v))) })
}

fn address(i: &Instruction) -> R<X> {
    if i.is_ip_rel_memory_operand() || (i.memory_base() == Register::None && i.memory_index() == Register::None) {
        return Err("it reads a table or a global stored in the exe".into());
    }
    if i.segment_prefix() != Register::None {
        return Err("a segment register".into());
    }
    let mut a = k(i.memory_displacement64(), 64);
    if i.memory_index() != Register::None {
        let s = i.memory_index_scale() as u64;
        a = bin(Op::Add, 64, bin(Op::Mul, 64, read(i.memory_index())?, k(s, 64)), a);
    }
    if i.memory_base() != Register::None {
        a = bin(Op::Add, 64, read(i.memory_base())?, a);
    }
    Ok(a)
}

impl Lift {
    fn width(&self, i: &Instruction, n: u32) -> R<u8> {
        Ok(match i.op_kind(n) {
            OpKind::Register => reg(i.op_register(n))?.1,
            OpKind::Memory => (i.memory_size().size() * 8) as u8,
            _ => 0,
        })
    }
    fn get(&mut self, i: &Instruction, n: u32, w: u8) -> R<X> {
        Ok(match i.op_kind(n) {
            OpKind::Register => read(i.op_register(n))?,
            OpKind::Memory => X::Load((i.memory_size().size() * 8) as u8, b(address(i)?)),
            _ => {
                let v = i.immediate(n);
                let s = if w < 64 { ((v << (64 - w)) as i64 >> (64 - w)) as i128 } else { v as i64 as i128 };
                self.hints.push(s);
                k(v, w)
            }
        })
    }
    fn set(&mut self, v: Var, w: u8, x: X) {
        if v == 2 {
            self.high = if matches!(&x, X::K(0, _)) { High::Zero } else { High::Unknown };
        }
        let x = match w {
            64 => x,
            32 => X::Ext(false, 32, 64, b(x)),
            _ => bin(Op::Or, 64, bin(Op::And, 64, X::V(v), k(!((1u64 << w) - 1), 64)), X::Ext(false, w, 64, b(x))),
        };
        self.code.push(St::Set(v, x));
    }
    fn put(&mut self, i: &Instruction, w: u8, x: X) -> R<()> {
        match i.op_kind(0) {
            OpKind::Register => {
                let (v, _) = reg(i.op_register(0))?;
                self.set(v, w, x);
            }
            OpKind::Memory => {
                let a = address(i)?;
                self.code.push(St::Store(w, a, x));
            }
            _ => return Err(format!("the instruction `{}`", text(i))),
        }
        Ok(())
    }
    /// Remembers a value the flags will be read from later.
    fn keep(&mut self, v: Var, x: X, w: u8) {
        self.code.push(St::Set(v, if w == 64 { x } else { X::Ext(false, w, 64, b(x)) }));
    }

    fn cond(&self, c: ConditionCode) -> R<X> {
        use ConditionCode as C;
        let at = |v: Var, w: u8| if w == 64 { X::V(v) } else { X::Trunc(w, b(X::V(v))) };
        let cmp = |cc, w, x, y| X::Cmp(cc, w, b(x), b(y));
        let zero = |cc, w: u8| cmp(cc, w, at(FA, w), k(0, w));
        let no = || Err("a condition this tool does not know".to_string());
        Ok(match (self.flags, c) {
            (Flags::Cmp(w), c) => {
                let cc = match c {
                    C::e => Cc::Eq,
                    C::ne => Cc::Ne,
                    C::b => Cc::Ult,
                    C::ae => Cc::Uge,
                    C::be => Cc::Ule,
                    C::a => Cc::Ugt,
                    C::l => Cc::Slt,
                    C::ge => Cc::Sge,
                    C::le => Cc::Sle,
                    C::g => Cc::Sgt,
                    C::s | C::ns => {
                        let d = bin(Op::Sub, w, at(FA, w), at(FB, w));
                        return Ok(cmp(if c == C::s { Cc::Slt } else { Cc::Sge }, w, d, k(0, w)));
                    }
                    _ => return no(),
                };
                cmp(cc, w, at(FA, w), at(FB, w))
            }
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w), C::e) => zero(Cc::Eq, w),
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w), C::ne) => zero(Cc::Ne, w),
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w), C::s) => zero(Cc::Slt, w),
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w), C::ns) => zero(Cc::Sge, w),
            (Flags::Logic(w), C::l) => zero(Cc::Slt, w),
            (Flags::Logic(w), C::ge) => zero(Cc::Sge, w),
            (Flags::Logic(w), C::le) => zero(Cc::Sle, w),
            (Flags::Logic(w), C::g) => zero(Cc::Sgt, w),
            (Flags::Logic(w), C::a) => zero(Cc::Ne, w),
            (Flags::Logic(w), C::be) => zero(Cc::Eq, w),
            (Flags::Add(w), C::b) => cmp(Cc::Ult, w, at(FA, w), at(FB, w)),
            (Flags::Add(w), C::ae) => cmp(Cc::Uge, w, at(FA, w), at(FB, w)),
            _ => return no(),
        })
    }

    fn step(&mut self, i: &Instruction) -> R<()> {
        use Mnemonic as M;
        let w = if i.op_count() > 0 { self.width(i, 0).unwrap_or(0) } else { 0 };
        let same = i.op_count() == 2
            && i.op_kind(0) == OpKind::Register
            && i.op_kind(1) == OpKind::Register
            && i.op_register(0) == i.op_register(1);
        let m = i.mnemonic();
        if i.has_lock_prefix() || i.has_rep_prefix() && m != M::Ret || i.has_repne_prefix() {
            return Err(format!("the instruction `{}`", text(i)));
        }
        match m {
            M::Nop | M::Ret | M::Jmp => {}
            M::Push => {
                if !self.code.is_empty() {
                    return Err("saving a register in the middle of the function".into());
                }
                self.pushed.push(reg(i.op_register(0))?.0);
            }
            M::Mov => {
                let x = self.get(i, 1, w)?;
                self.put(i, w, x)?;
            }
            M::Movzx | M::Movsx | M::Movsxd => {
                let from = self.width(i, 1)?;
                let x = self.get(i, 1, from)?;
                let x = if from == w { x } else { X::Ext(m != M::Movzx, from, w, b(x)) };
                self.put(i, w, x)?;
            }
            M::Lea => {
                let a = address(i)?;
                self.put(i, w, if w == 64 { a } else { X::Trunc(w, b(a)) })?;
            }
            M::Xor | M::Sub if same => {
                self.put(i, w, k(0, w))?;
                self.keep(FA, k(0, w), w);
                self.flags = Flags::Logic(w);
            }
            M::Add | M::Sub | M::And | M::Or | M::Xor => {
                let (x, y) = (self.get(i, 0, w)?, self.get(i, 1, w)?);
                let op = match m {
                    M::Add => Op::Add,
                    M::Sub => Op::Sub,
                    M::And => Op::And,
                    M::Or => Op::Or,
                    _ => Op::Xor,
                };
                let r = bin(op, w, x.clone(), y.clone());
                match m {
                    M::Sub => {
                        self.keep(FA, x, w);
                        self.keep(FB, y, w);
                        self.flags = Flags::Cmp(w);
                    }
                    M::Add => {
                        self.keep(FB, x, w);
                        self.keep(FA, r.clone(), w);
                        self.flags = Flags::Add(w);
                    }
                    _ => {
                        self.keep(FA, r.clone(), w);
                        self.flags = Flags::Logic(w);
                    }
                }
                self.put(i, w, r)?;
            }
            M::Inc | M::Dec | M::Neg | M::Not => {
                let x = self.get(i, 0, w)?;
                let r = match m {
                    M::Inc => bin(Op::Add, w, x, k(1, w)),
                    M::Dec => bin(Op::Sub, w, x, k(1, w)),
                    M::Neg => bin(Op::Sub, w, k(0, w), x),
                    _ => bin(Op::Xor, w, x, k(u64::MAX, w)),
                };
                if m != M::Not {
                    self.keep(FA, r.clone(), w);
                    self.flags = Flags::Result(w);
                }
                self.put(i, w, r)?;
            }
            M::Cmp => {
                let (x, y) = (self.get(i, 0, w)?, self.get(i, 1, w)?);
                self.keep(FA, x, w);
                self.keep(FB, y, w);
                self.flags = Flags::Cmp(w);
            }
            M::Test => {
                let (x, y) = (self.get(i, 0, w)?, self.get(i, 1, w)?);
                let r = if x == y { x } else { bin(Op::And, w, x, y) };
                self.keep(FA, r, w);
                self.flags = Flags::Logic(w);
            }
            M::Shl | M::Sal | M::Shr | M::Sar | M::Rol | M::Ror => {
                let x = self.get(i, 0, w)?;
                let mask = if w == 64 { 63 } else { 31 };
                let n = match i.op_kind(1) {
                    OpKind::Register => bin(Op::And, 32, X::Ext(false, 8, 32, b(self.get(i, 1, 8)?)), k(mask, 32)),
                    _ => k(i.immediate(1) & mask, 32),
                };
                let X::K(c, _) = n else {
                    if w < 32 || matches!(m, M::Rol | M::Ror) {
                        return Err("a shift by a changing number of bits on a small value".into());
                    }
                    self.flags = Flags::None;
                    let op = if m == M::Sar {
                        Op::Sar
                    } else if m == M::Shr {
                        Op::Shr
                    } else {
                        Op::Shl
                    };
                    let r = bin(op, w, x, n);
                    return self.put(i, w, r);
                };
                if c == 0 || c >= w as u64 {
                    return Err(format!("the instruction `{}`", text(i)));
                }
                let r = match m {
                    M::Shl | M::Sal => bin(Op::Shl, w, x, k(c, 32)),
                    M::Shr => bin(Op::Shr, w, x, k(c, 32)),
                    M::Sar => bin(Op::Sar, w, x, k(c, 32)),
                    _ => {
                        let l = if m == M::Rol { c } else { w as u64 - c };
                        bin(Op::Or, w, bin(Op::Shl, w, x.clone(), k(l, 32)), bin(Op::Shr, w, x, k(w as u64 - l, 32)))
                    }
                };
                if matches!(m, M::Rol | M::Ror) {
                    self.flags = Flags::None;
                } else {
                    self.keep(FA, r.clone(), w);
                    self.flags = Flags::Result(w);
                }
                self.put(i, w, r)?;
            }
            M::Imul if i.op_count() >= 2 => {
                let (x, y) = if i.op_count() == 3 {
                    (self.get(i, 1, w)?, self.get(i, 2, w)?)
                } else {
                    (self.get(i, 0, w)?, self.get(i, 1, w)?)
                };
                self.flags = Flags::None;
                self.put(i, w, bin(Op::Mul, w, x, y))?;
            }
            M::Cwde => self.set(RAX, 32, X::Ext(true, 16, 32, b(X::Trunc(16, b(X::V(RAX)))))),
            M::Cdqe => self.set(RAX, 64, X::Ext(true, 32, 64, b(X::Trunc(32, b(X::V(RAX)))))),
            M::Cdq => {
                let hi = bin(Op::Sar, 32, X::Trunc(32, b(X::V(RAX))), k(31, 32));
                self.set(2, 32, hi);
                self.high = High::Sign;
            }
            M::Div | M::Idiv => {
                let want = if m == M::Div { High::Zero } else { High::Sign };
                if self.high != want || w < 32 || (w == 64 && m == M::Idiv) {
                    return Err("a division of a double-width number".into());
                }
                let y = self.get(i, 0, w)?;
                let x = if w == 64 { X::V(RAX) } else { X::Trunc(w, b(X::V(RAX))) };
                self.keep(T0, x, w);
                self.keep(T1, y, w);
                let at = |v: Var| if w == 64 { X::V(v) } else { X::Trunc(w, b(X::V(v))) };
                let (d, r) = if m == M::Div { (Op::Udiv, Op::Urem) } else { (Op::Sdiv, Op::Srem) };
                self.set(RAX, w, bin(d, w, at(T0), at(T1)));
                self.set(2, w, bin(r, w, at(T0), at(T1)));
                self.flags = Flags::None;
            }
            _ if i.condition_code() != ConditionCode::None && i.flow_control() == FlowControl::Next => {
                let c = self.cond(i.condition_code())?;
                if w == 8 && i.op_count() == 1 {
                    self.put(i, 8, X::Sel(8, b(c), b(k(1, 8)), b(k(0, 8))))?;
                } else {
                    let (x, y) = (self.get(i, 1, w)?, self.get(i, 0, w)?);
                    if matches!(x, X::Load(..)) {
                        return Err("a conditional read from memory".into());
                    }
                    self.put(i, w, X::Sel(w, b(c), b(x), b(y)))?;
                }
            }
            M::Call => return Err("it calls another function".into()),
            _ if i.flow_control() == FlowControl::ConditionalBranch => {}
            _ => return Err(format!("the instruction `{}`", text(i))),
        }
        Ok(())
    }
}

// ---------------------------------------------------------------- the function

pub fn lift(exe: &Exe, rva: u32, all: &[u32]) -> R<Lifted> {
    let ins = exe.function(rva)?;
    let mut leaders = BTreeSet::from([rva]);
    for i in ins.values() {
        if matches!(i.flow_control(), FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch) {
            let t = i.near_branch_target() as u32;
            if t != rva && all.contains(&t) {
                return Err("it ends by jumping into another function".into());
            }
            leaders.insert(t);
            leaders.insert(i.next_ip() as u32);
        }
    }
    leaders.retain(|l| ins.contains_key(l));
    let order: Vec<u32> = leaders.iter().copied().collect();
    let index =
        |a: u32| order.iter().position(|x| *x == a).ok_or("a jump into the middle of an instruction".to_string());
    let mut blocks = vec![];
    let mut hints = vec![];
    let mut saved: Vec<Var> = vec![];
    for &start in &order {
        let mut l = Lift { code: vec![], flags: Flags::None, high: High::Unknown, pushed: vec![], hints: vec![] };
        let mut at = start;
        let mut pops = vec![];
        let end = loop {
            let i = ins.get(&at).ok_or("code that runs off the end")?;
            if i.mnemonic() == Mnemonic::Pop {
                pops.push(reg(i.op_register(0))?.0);
            } else {
                if !pops.is_empty() && i.mnemonic() != Mnemonic::Ret {
                    return Err("restoring a register in the middle of the function".into());
                }
                l.step(i)?;
            }
            let next = i.next_ip() as u32;
            match i.flow_control() {
                FlowControl::Return => break End::Ret(Some(X::V(RAX))),
                FlowControl::UnconditionalBranch => break End::Jump(index(i.near_branch_target() as u32)?),
                FlowControl::ConditionalBranch => {
                    let c = l.cond(i.condition_code())?;
                    break End::Branch(c, index(i.near_branch_target() as u32)?, index(next)?);
                }
                _ if leaders.contains(&next) => break End::Jump(index(next)?),
                _ => at = next,
            }
        };
        if start == rva {
            saved = l.pushed.clone();
        } else if !l.pushed.is_empty() {
            return Err("saving a register in the middle of the function".into());
        }
        if matches!(end, End::Ret(_)) && !pops.iter().rev().eq(saved.iter()) {
            return Err("saved registers that are not restored in order".into());
        }
        hints.extend(l.hints);
        blocks.push(Block { code: l.code, end });
    }
    // The entry must come first, and nothing may jump back to it by number.
    let first = index(rva)?;
    if first != 0 {
        return Err("code before its own start".into());
    }
    hints.sort();
    hints.dedup();
    let mut f = Lifted { blocks, width: vec![64; REGS], args: vec![None; 4], ret: None, hints, stray: vec![] };
    f.split()?;
    f.polish();
    // Writing one byte of a register keeps the rest of it, so such reads often vanish.
    let (_, uses) = f.counts();
    if f.stray.iter().any(|v| uses.contains_key(v)) {
        return Err("it uses a register nobody set".into());
    }
    Ok(f)
}

// ---------------------------------------------------------------- walking

pub fn visit(x: &X, f: &mut dyn FnMut(&X)) {
    f(x);
    match x {
        X::Bin(_, _, a, c) | X::Cmp(_, _, a, c) | X::Both(a, c) | X::Either(a, c) => {
            visit(a, f);
            visit(c, f);
        }
        X::Ext(_, _, _, a) | X::Trunc(_, a) | X::Load(_, a) => visit(a, f),
        X::Sel(_, a, c, d) => {
            visit(a, f);
            visit(c, f);
            visit(d, f);
        }
        _ => {}
    }
}

/// Rebuilds an expression from the leaves up.
fn map(x: X, f: &mut dyn FnMut(X) -> X) -> X {
    let mut m = |x: Box<X>| b(map(*x, f));
    let y = match x {
        X::Bin(o, w, a, c) => X::Bin(o, w, m(a), m(c)),
        X::Cmp(o, w, a, c) => X::Cmp(o, w, m(a), m(c)),
        X::Both(a, c) => X::Both(m(a), m(c)),
        X::Either(a, c) => X::Either(m(a), m(c)),
        X::Ext(s, a, c, x) => X::Ext(s, a, c, m(x)),
        X::Trunc(w, x) => X::Trunc(w, m(x)),
        X::Load(w, x) => X::Load(w, m(x)),
        X::Sel(w, a, c, d) => X::Sel(w, m(a), m(c), m(d)),
        x => x,
    };
    f(y)
}

pub fn vars(x: &X) -> Vec<Var> {
    let mut v = vec![];
    visit(x, &mut |x| {
        if let X::V(i) = x {
            v.push(*i)
        }
    });
    v
}

fn loads(x: &X) -> bool {
    let mut l = false;
    visit(x, &mut |x| l |= matches!(x, X::Load(..)));
    l
}

impl St {
    pub fn exprs(&self) -> Vec<&X> {
        match self {
            St::Set(_, x) => vec![x],
            St::Store(_, a, x) => vec![a, x],
        }
    }
    fn exprs_mut(&mut self) -> Vec<&mut X> {
        match self {
            St::Set(_, x) => vec![x],
            St::Store(_, a, x) => vec![a, x],
        }
    }
}

impl End {
    pub fn expr(&self) -> Option<&X> {
        match self {
            End::Ret(x) => x.as_ref(),
            End::Branch(x, ..) => Some(x),
            End::Jump(_) => None,
        }
    }
    fn expr_mut(&mut self) -> Option<&mut X> {
        match self {
            End::Ret(x) => x.as_mut(),
            End::Branch(x, ..) => Some(x),
            End::Jump(_) => None,
        }
    }
    pub fn next(&self) -> Vec<usize> {
        match self {
            End::Ret(_) => vec![],
            End::Jump(a) => vec![*a],
            End::Branch(_, a, c) => vec![*a, *c],
        }
    }
}

impl Lifted {
    fn each(&mut self, f: &mut dyn FnMut(X) -> X) {
        for bl in &mut self.blocks {
            for x in bl.code.iter_mut().flat_map(|s| s.exprs_mut()).chain(bl.end.expr_mut()) {
                *x = map(std::mem::replace(x, X::K(0, 64)), f);
            }
        }
    }

    /// Drops assignments nobody reads.
    fn sweep(&mut self) {
        loop {
            let n = self.blocks.len();
            let mut live: Vec<HashSet<Var>> = vec![HashSet::new(); n];
            loop {
                let mut changed = false;
                for i in (0..n).rev() {
                    let bl = &self.blocks[i];
                    let mut l: HashSet<Var> = bl.end.next().iter().flat_map(|s| live[*s].clone()).collect();
                    l.extend(bl.end.expr().map(vars).unwrap_or_default());
                    for s in bl.code.iter().rev() {
                        if let St::Set(v, _) = s {
                            if !l.remove(v) {
                                continue;
                            }
                        }
                        l.extend(s.exprs().into_iter().flat_map(vars));
                    }
                    if l != live[i] {
                        live[i] = l;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            let mut dropped = false;
            for i in 0..n {
                let mut l: HashSet<Var> = self.blocks[i].end.next().iter().flat_map(|s| live[*s].clone()).collect();
                l.extend(self.blocks[i].end.expr().map(vars).unwrap_or_default());
                let mut keep = vec![];
                for s in self.blocks[i].code.drain(..).rev() {
                    if let St::Set(v, _) = &s {
                        if !l.remove(v) {
                            dropped = true;
                            continue;
                        }
                    }
                    l.extend(s.exprs().into_iter().flat_map(vars));
                    keep.push(s);
                }
                keep.reverse();
                self.blocks[i].code = keep;
            }
            if !dropped {
                return;
            }
        }
    }

    #[allow(clippy::needless_range_loop)]
    /// Splits each register into the separate variables that lived in it.
    fn split(&mut self) -> R<()> {
        for round in 0..2 {
            self.sweep();
            // Definitions: 0..REGS stand for "whatever was there on entry".
            let mut defs: Vec<Var> = (0..REGS).collect();
            let mut ids: HashMap<(usize, usize), usize> = HashMap::new();
            for (i, bl) in self.blocks.iter().enumerate() {
                for (j, s) in bl.code.iter().enumerate() {
                    if let St::Set(v, _) = s {
                        ids.insert((i, j), defs.len());
                        defs.push(*v);
                    }
                }
            }
            let n = self.blocks.len();
            let mut ins: Vec<Vec<BTreeSet<usize>>> = vec![vec![BTreeSet::new(); REGS]; n];
            (0..REGS).for_each(|v| {
                ins[0][v].insert(v);
            });
            let mut again = true;
            while again {
                again = false;
                for i in 0..n {
                    let mut out = ins[i].clone();
                    for (j, s) in self.blocks[i].code.iter().enumerate() {
                        if let St::Set(v, _) = s {
                            out[*v] = BTreeSet::from([ids[&(i, j)]]);
                        }
                    }
                    for s in self.blocks[i].end.next() {
                        for v in 0..REGS {
                            let before = ins[s][v].len();
                            ins[s][v].extend(out[v].iter().copied());
                            again |= ins[s][v].len() != before;
                        }
                    }
                }
            }
            // Is rax set on every way out? If not, the function returns nothing.
            if round == 0 {
                let mut nothing = false;
                for i in 0..n {
                    if !matches!(self.blocks[i].end, End::Ret(_)) {
                        continue;
                    }
                    let set = self.blocks[i].code.iter().any(|s| matches!(s, St::Set(RAX, _)));
                    nothing |= !set && ins[i][RAX].contains(&RAX);
                }
                if nothing {
                    for bl in &mut self.blocks {
                        if let End::Ret(x) = &mut bl.end {
                            *x = None;
                        }
                    }
                }
                self.ret = if nothing { None } else { Some(64) };
                continue;
            }
            // Definitions that share a use are one variable.
            let mut up: Vec<usize> = (0..defs.len()).collect();
            fn find(up: &mut [usize], mut a: usize) -> usize {
                while up[a] != a {
                    up[a] = up[up[a]];
                    a = up[a];
                }
                a
            }
            for pass in 0..2 {
                for i in 0..n {
                    let mut now = ins[i].clone();
                    let rename = |x: &mut X, now: &Vec<BTreeSet<usize>>, up: &mut Vec<usize>| {
                        if pass == 0 {
                            for v in vars(x) {
                                let mut it = now[v].iter().copied();
                                let first = it.next().unwrap_or(v);
                                for d in it {
                                    let (a, c) = (find(up, first), find(up, d));
                                    up[a.max(c)] = a.min(c);
                                }
                            }
                        } else {
                            *x = map(x.clone(), &mut |x| match x {
                                X::V(v) => X::V(find(up, now[v].iter().next().copied().unwrap_or(v))),
                                x => x,
                            });
                        }
                    };
                    for j in 0..self.blocks[i].code.len() {
                        for x in self.blocks[i].code[j].exprs_mut() {
                            rename(x, &now, &mut up);
                        }
                        if let St::Set(v, _) = &mut self.blocks[i].code[j] {
                            let d = ids[&(i, j)];
                            now[*v] = BTreeSet::from([d]);
                            if pass == 1 {
                                *v = find(&mut up, d);
                            }
                        }
                    }
                    if let Some(x) = self.blocks[i].end.expr_mut() {
                        rename(x, &now, &mut up);
                    }
                }
            }
            self.width = vec![64; defs.len()];
            let mut used = HashSet::new();
            for bl in &self.blocks {
                used.extend(bl.code.iter().flat_map(|s| s.exprs()).chain(bl.end.expr()).flat_map(vars));
            }
            for r in 0..REGS {
                let v = find(&mut up, r);
                if v == r && used.contains(&v) {
                    match ARGS.iter().position(|a| *a == r) {
                        Some(k) => self.args[k] = Some(v),
                        None => self.stray.push(v),
                    }
                }
            }
        }
        Ok(())
    }

    fn counts(&self) -> (HashMap<Var, usize>, HashMap<Var, usize>) {
        let (mut defs, mut uses) = (HashMap::new(), HashMap::new());
        for bl in &self.blocks {
            for s in &bl.code {
                if let St::Set(v, _) = s {
                    *defs.entry(*v).or_default() += 1;
                }
            }
            for v in bl.code.iter().flat_map(|s| s.exprs()).chain(bl.end.expr()).flat_map(vars) {
                *uses.entry(v).or_default() += 1;
            }
        }
        for v in self.args.iter().flatten() {
            *defs.entry(*v).or_default() += 1;
        }
        (defs, uses)
    }

    /// Folds, narrows and inlines until nothing changes.
    fn polish(&mut self) {
        for _ in 0..40 {
            let before = format!("{:?}", self.blocks);
            let width = self.width.clone();
            self.each(&mut |x| simplify(x, &width));
            self.inline();
            self.narrow();
            let width = self.width.clone();
            self.each(&mut |x| simplify(x, &width));
            self.sweep();
            if format!("{:?}", self.blocks) == before {
                break;
            }
        }
        // An argument that is no longer read is still an argument; one after the last used is not.
        while matches!(self.args.last(), Some(None)) {
            self.args.pop();
        }
    }

    fn inline(&mut self) {
        // Constants and copies of untouched arguments may go anywhere.
        let (defs, _) = self.counts();
        let steady: Vec<Var> = self.args.iter().flatten().copied().filter(|a| defs[a] == 1).collect();
        let mut everywhere: HashMap<Var, X> = HashMap::new();
        for bl in &self.blocks {
            for s in &bl.code {
                if let St::Set(v, x) = s {
                    let v_ = vars(x);
                    let small = !loads(x) && size(x) <= 3;
                    if defs[v] == 1 && small && v_.iter().all(|u| steady.contains(u)) {
                        everywhere.insert(*v, x.clone());
                    }
                }
            }
        }
        // One round at a time: replacements may mention each other.
        if let Some((v, x)) = everywhere.into_iter().min_by_key(|e| e.0) {
            self.each(&mut |y| if y == X::V(v) { x.clone() } else { y });
            self.sweep();
            return;
        }
        for i in 0..self.blocks.len() {
            let mut j = 0;
            while j < self.blocks[i].code.len() {
                if self.try_inline(i, j) {
                    self.blocks[i].code.remove(j);
                } else {
                    j += 1;
                }
            }
        }
    }

    /// Moves the value set at `code[j]` into its reader, when that changes nothing.
    fn try_inline(&mut self, i: usize, j: usize) -> bool {
        let St::Set(v, x) = self.blocks[i].code[j].clone() else { return false };
        let (defs, uses) = self.counts();
        if defs[&v] != 1 || self.args.contains(&Some(v)) {
            return false;
        }
        let total = uses.get(&v).copied().unwrap_or(0);
        let reads = vars(&x);
        let memory = loads(&x);
        let bl = &self.blocks[i];
        let mut seen = 0;
        let mut broken = false;
        let count = |xs: Vec<&X>| xs.into_iter().flat_map(vars).filter(|u| *u == v).count();
        for s in &bl.code[j + 1..] {
            let n = count(s.exprs());
            if n > 0 && broken {
                return false;
            }
            seen += n;
            match s {
                St::Set(u, _) => broken |= reads.contains(u),
                St::Store(..) => broken |= memory,
            }
        }
        let n = count(bl.end.expr().into_iter().collect());
        if n > 0 && broken {
            return false;
        }
        seen += n;
        if seen != total || (total > 1 && size(&x) > 2) || (total > 1 && memory) {
            return false;
        }
        let mut put = |y: X| if y == X::V(v) { x.clone() } else { y };
        let bl = &mut self.blocks[i];
        for y in bl.code[j + 1..].iter_mut().flat_map(|s| s.exprs_mut()).chain(bl.end.expr_mut()) {
            *y = map(y.clone(), &mut put);
        }
        true
    }

    /// Gives every variable the smallest width that still holds what is read from it.
    fn narrow(&mut self) {
        let n = self.width.len();
        let mut need = vec![0u8; n];
        fn go(x: &X, need: &mut [u8], width: &[u8]) {
            match x {
                X::Trunc(w, a) => match &**a {
                    X::V(v) => need[*v] = need[*v].max(*w),
                    a => go(a, need, width),
                },
                X::V(v) => need[*v] = need[*v].max(width[*v]),
                X::Bin(_, _, a, c) | X::Cmp(_, _, a, c) | X::Both(a, c) | X::Either(a, c) => {
                    go(a, need, width);
                    go(c, need, width);
                }
                X::Ext(_, _, _, a) | X::Load(_, a) => go(a, need, width),
                X::Sel(_, a, c, d) => {
                    go(a, need, width);
                    go(c, need, width);
                    go(d, need, width);
                }
                X::K(..) => {}
            }
        }
        // A result whose high half is always zero is a 32-bit result.
        let mut ret_small = self.ret == Some(64);
        let mut fits = vec![0u8; n];
        for v in self.args.iter().flatten() {
            fits[*v] = 64;
        }
        fn bits(x: &X) -> u8 {
            match x {
                X::Ext(false, w, 64, _) => (*w).max(32),
                X::K(v, 64) if *v <= u32::MAX as u64 => 32,
                X::Sel(64, _, a, c) => bits(a).max(bits(c)),
                _ => 64,
            }
        }
        for bl in &self.blocks {
            for s in &bl.code {
                if let St::Set(v, x) = s {
                    fits[*v] = fits[*v].max(bits(x));
                }
            }
        }
        for bl in &self.blocks {
            if let End::Ret(Some(x)) = &bl.end {
                ret_small &= match x {
                    X::V(v) => self.width[*v] == 64 && fits[*v] == 32,
                    x => bits(x) == 32,
                };
            }
        }
        if ret_small {
            self.ret = Some(32);
            for bl in &mut self.blocks {
                if let End::Ret(Some(x)) = &mut bl.end {
                    *x = X::Trunc(32, b(x.clone()));
                }
            }
        }
        for bl in &self.blocks {
            bl.code.iter().flat_map(|s| s.exprs()).chain(bl.end.expr()).for_each(|x| go(x, &mut need, &self.width));
        }
        for v in 0..n {
            let to = if need[v] > 0 && need[v] < self.width[v] {
                need[v]
            } else if self.width[v] == 64 && fits[v] == 32 {
                32
            } else {
                continue;
            };
            let old = self.width[v];
            self.width[v] = to;
            self.each(&mut |x| if x == X::V(v) { X::Ext(false, to, old, b(x)) } else { x });
            for bl in &mut self.blocks {
                for s in &mut bl.code {
                    if let St::Set(u, x) = s {
                        if *u == v {
                            *x = X::Trunc(to, b(x.clone()));
                        }
                    }
                }
            }
            let width = self.width.clone();
            self.each(&mut |x| simplify(x, &width));
        }
    }
}

fn size(x: &X) -> usize {
    let mut n = 0;
    visit(x, &mut |_| n += 1);
    n
}

pub fn width_of(x: &X, width: &[u8]) -> u8 {
    match x {
        X::K(_, w) | X::Bin(_, w, ..) | X::Trunc(w, _) | X::Load(w, _) | X::Sel(w, ..) => *w,
        X::Ext(_, _, w, _) => *w,
        X::V(v) => width[*v],
        X::Cmp(..) | X::Both(..) | X::Either(..) => 1,
    }
}

fn sext(v: u64, w: u8) -> i64 {
    ((v << (64 - w)) as i64) >> (64 - w)
}

/// One step of tidying; children are already tidy.
fn simplify(x: X, width: &[u8]) -> X {
    use Op::*;
    let s = |x: X| simplify(x, width);
    match x {
        X::Trunc(w, a) => match *a {
            a if width_of(&a, width) == w => a,
            X::K(v, _) => k(v, w),
            X::Trunc(_, a) => s(X::Trunc(w, a)),
            X::Ext(sg, from, _, a) => match from.cmp(&w) {
                std::cmp::Ordering::Equal => *a,
                std::cmp::Ordering::Greater => s(X::Trunc(w, a)),
                std::cmp::Ordering::Less => X::Ext(sg, from, w, a),
            },
            X::Bin(o @ (Add | Sub | Mul | And | Or | Xor), _, a, c) => {
                let (a, c) = (s(X::Trunc(w, a)), s(X::Trunc(w, c)));
                s(bin(o, w, a, c))
            }
            X::Bin(Shl, _, a, c) if matches!(*c, X::K(n, _) if n < w as u64) => {
                let a = s(X::Trunc(w, a));
                s(X::Bin(Shl, w, b(a), c))
            }
            X::Sel(_, c, a, d) => {
                let (a, d) = (s(X::Trunc(w, a)), s(X::Trunc(w, d)));
                s(X::Sel(w, c, b(a), b(d)))
            }
            a => X::Trunc(w, b(a)),
        },
        X::Ext(sg, from, to, a) => match *a {
            X::K(v, _) => k(if sg { sext(v, from) as u64 } else { v }, to),
            X::Ext(s2, f2, _, a) if s2 == sg || !s2 => X::Ext(s2, f2, to, a),
            X::Sel(_, c, x, y) if matches!((&*x, &*y), (X::K(..), X::K(..))) => {
                let (x, y) = (s(X::Ext(sg, from, to, x)), s(X::Ext(sg, from, to, y)));
                X::Sel(to, c, b(x), b(y))
            }
            a => X::Ext(sg, from, to, b(a)),
        },
        X::Bin(o, w, a, c) => fold(o, w, *a, *c, width),
        X::Cmp(cc, w, a, c) => compare(cc, w, *a, *c),
        X::Sel(_, c, a, d) if a == d => {
            let _ = c;
            *a
        }
        // `(c ? 1 : 0) != 0`
        x => x,
    }
}

fn fold(o: Op, w: u8, a: X, c: X, width: &[u8]) -> X {
    use Op::*;
    let s = |x: X| simplify(x, width);
    if let (X::K(x, _), X::K(y, _)) = (&a, &c) {
        let (x, y) = (*x, *y);
        let v = match o {
            Add => x.wrapping_add(y),
            Sub => x.wrapping_sub(y),
            Mul => x.wrapping_mul(y),
            And => x & y,
            Or => x | y,
            Xor => x ^ y,
            Shl => x << (y & 63),
            Shr => x >> (y & 63),
            Sar => (sext(x, w) >> (y & 63)) as u64,
            _ => return bin(o, w, a, c),
        };
        return k(v, w);
    }
    // Constants go right.
    if matches!(o, Add | Mul | And | Or | Xor) && matches!(a, X::K(..)) {
        return fold(o, w, c, a, width);
    }
    let all = k(u64::MAX, w);
    match (o, a, c) {
        (Add | Sub | Or | Xor | Shl | Shr | Sar, a, X::K(0, _)) => a,
        (Mul, _, X::K(0, _)) | (And, _, X::K(0, _)) => k(0, w),
        (Mul, a, X::K(1, _)) => a,
        (And, a, c) if c == all => a,
        // Small negative constants read better as subtraction.
        (Add, a, X::K(v, _)) if sext(v, w) < 0 && sext(v, w) > -(1 << 20) => {
            fold(Sub, w, a, k(sext(v, w).unsigned_abs(), w), width)
        }
        // (a + 1) + 2, (a - 1) + 2 ...
        (Add | Sub, X::Bin(i @ (Add | Sub), _, a, m), X::K(n, _)) if matches!(*m, X::K(..)) => {
            let X::K(m, _) = *m else { unreachable!() };
            let m = if i == Add { m } else { m.wrapping_neg() };
            let n = if o == Add { n } else { n.wrapping_neg() };
            fold(Add, w, *a, k(m.wrapping_add(n), w), width)
        }
        // a + (b + 1)  ->  (a + b) + 1
        (Add, a, X::Bin(i @ (Add | Sub), _, x, m)) if matches!(*m, X::K(..)) => {
            let l = fold(Add, w, a, *x, width);
            fold(i, w, l, *m, width)
        }
        // x * 32 - x  ->  x * 31, and friends
        (Sub, X::Bin(Shl, _, x, n), c) if *x == c && matches!(*n, X::K(..)) => {
            let X::K(n, _) = *n else { unreachable!() };
            bin(Mul, w, c, k((1u64 << n) - 1, w))
        }
        (Add, X::Bin(Mul, _, x, n), c) if *x == c && matches!(*n, X::K(..)) => {
            let X::K(n, _) = *n else { unreachable!() };
            bin(Mul, w, c, k(n + 1, w))
        }
        (Shl, X::Bin(Mul, _, x, m), X::K(n, _)) if matches!(*m, X::K(..)) => {
            let X::K(m, _) = *m else { unreachable!() };
            bin(Mul, w, *x, k(m << n, w))
        }
        // The compiler's trick for dividing by a constant, undone only when the rule
        // below shows that it gives the exact quotient for every 32-bit number.
        (Shr, X::Bin(Mul, 64, x, m), X::K(n, _))
            if matches!((&*x, &*m), (X::Ext(false, 32, 64, _), X::K(..))) && n >= 32 =>
        {
            let (X::Ext(_, _, _, x), X::K(m, _)) = (*x, *m) else { unreachable!() };
            let (m, p) = (m as u128, 1u128 << n);
            let d = p.div_ceil(m);
            let extra = m * d - p;
            if m < 1 << 32 && d > 1 && d < 1 << 32 && extra <= 1u128 << (n - 32) {
                X::Ext(false, 32, 64, b(bin(Udiv, 32, *x, k(d as u64, 32))))
            } else {
                bin(Shr, w, bin(Mul, 64, X::Ext(false, 32, 64, x), k(m as u64, 64)), k(n, 32))
            }
        }
        // (old & ~0xff) | byte, when only the byte matters, is handled by Trunc.
        (And, X::Bin(And, _, a, m), X::K(n, _)) if matches!(*m, X::K(..)) => {
            let X::K(m, _) = *m else { unreachable!() };
            s(bin(And, w, *a, k(m & n, w)))
        }
        // A zero-extended byte has nothing above it, and a byte's upper part has nothing in it.
        (And, X::Ext(false, from, to, a), X::K(m, _)) if from < 64 && m & ((1u64 << from) - 1) == 0 => {
            let _ = (a, to);
            k(0, w)
        }
        (Or, a, c) if a == c => a,
        (Or, X::K(0, _), c) => c,
        (o, a, c) => bin(o, w, a, c),
    }
}

fn compare(cc: Cc, w: u8, a: X, c: X) -> X {
    match (cc, a, c) {
        (cc, X::K(v, z), c) if !matches!(c, X::K(..)) => {
            let turned = match cc {
                Cc::Ult => Cc::Ugt,
                Cc::Ule => Cc::Uge,
                Cc::Ugt => Cc::Ult,
                Cc::Uge => Cc::Ule,
                Cc::Slt => Cc::Sgt,
                Cc::Sle => Cc::Sge,
                Cc::Sgt => Cc::Slt,
                Cc::Sge => Cc::Sle,
                c => c,
            };
            compare(turned, w, c, X::K(v, z))
        }
        // Comparing widened values is comparing the values.
        (cc, X::Ext(false, f, _, a), X::K(v, _)) if !cc.signed() && f < 64 && v < 1 << f => compare(cc, f, *a, k(v, f)),
        (cc, X::Ext(false, f, _, a), X::Ext(false, g, _, c)) if f == g && !cc.signed() => compare(cc, f, *a, *c),
        (Cc::Ne, X::Sel(_, q, x, y), X::K(0, _)) if matches!((&*x, &*y), (X::K(1, _), X::K(0, _))) => *q,
        // (c - 'a') <= 25 unsigned  ->  c >= 'a' && c <= 'z'
        (cc @ (Cc::Ule | Cc::Ugt | Cc::Ult | Cc::Uge), X::Bin(Op::Sub, _, x, lo), X::K(n, _))
            if matches!((&*x, &*lo), (X::V(_), X::K(..))) =>
        {
            let X::K(l, _) = *lo else { unreachable!() };
            let top = match cc {
                Cc::Ule | Cc::Ugt => Some(n),
                _ => n.checked_sub(1),
            }
            .and_then(|t| t.checked_add(l))
            .filter(|t| w == 64 || *t < 1 << w);
            let Some(top) = top else {
                return X::Cmp(cc, w, b(bin(Op::Sub, w, *x, k(l, w))), b(k(n, w)));
            };
            let cmp = |cc, v| X::Cmp(cc, w, x.clone(), b(k(v, w)));
            if matches!(cc, Cc::Ule | Cc::Ult) {
                X::Both(b(cmp(Cc::Uge, l)), b(cmp(Cc::Ule, top)))
            } else {
                X::Either(b(cmp(Cc::Ult, l)), b(cmp(Cc::Ugt, top)))
            }
        }
        (cc, a, c) => X::Cmp(cc, w, b(a), b(c)),
    }
}

// ---------------------------------------------------------------- planted mistakes

/// Every way a recovery could go wrong by one small step, for testing the tester.
fn wrong(x: &X) -> Vec<(String, X)> {
    use Op::*;
    let mut v = vec![];
    match x {
        X::Cmp(c, w, a, d) => {
            let near = match c {
                Cc::Eq => Cc::Ne,
                Cc::Ne => Cc::Eq,
                Cc::Ult => Cc::Ule,
                Cc::Ule => Cc::Ult,
                Cc::Ugt => Cc::Uge,
                Cc::Uge => Cc::Ugt,
                Cc::Slt => Cc::Sle,
                Cc::Sle => Cc::Slt,
                Cc::Sgt => Cc::Sge,
                Cc::Sge => Cc::Sgt,
            };
            let sign = match c {
                Cc::Ult => Cc::Slt,
                Cc::Ule => Cc::Sle,
                Cc::Ugt => Cc::Sgt,
                Cc::Uge => Cc::Sge,
                Cc::Slt => Cc::Ult,
                Cc::Sle => Cc::Ule,
                Cc::Sgt => Cc::Ugt,
                Cc::Sge => Cc::Uge,
                c => *c,
            };
            v.push((format!("condition {c:?} became {near:?}"), X::Cmp(near, *w, a.clone(), d.clone())));
            if sign != *c {
                v.push((format!("condition {c:?} became {sign:?}"), X::Cmp(sign, *w, a.clone(), d.clone())));
            }
        }
        X::Bin(o, w, a, d) => {
            let to = match o {
                Add => Sub,
                Sub => Add,
                Mul => Add,
                And => Or,
                Or => And,
                Xor => Or,
                Shl => Shr,
                Shr => Sar,
                Sar => Shr,
                Udiv => Urem,
                Urem => Udiv,
                Sdiv => Srem,
                Srem => Sdiv,
            };
            v.push((format!("operation {o:?} became {to:?}"), X::Bin(to, *w, a.clone(), d.clone())));
        }
        X::K(n, w) => v.push((format!("constant {n} became {}", n.wrapping_add(1)), k(n.wrapping_add(1), *w))),
        X::Ext(s, f, t, a) => v.push((
            format!(
                "{} widening became {}",
                if *s { "signed" } else { "unsigned" },
                if *s { "unsigned" } else { "signed" }
            ),
            X::Ext(!s, *f, *t, a.clone()),
        )),
        X::Sel(w, c, a, d) => {
            v.push(("the two choices were swapped".into(), X::Sel(*w, c.clone(), d.clone(), a.clone())))
        }
        X::Both(a, d) => v.push(("both became either".into(), X::Either(a.clone(), d.clone()))),
        X::Either(a, d) => v.push(("either became both".into(), X::Both(a.clone(), d.clone()))),
        _ => {}
    }
    v
}

pub fn mutants(f: &Lifted) -> Vec<(String, Lifted)> {
    let mut out = vec![];
    for target in 0.. {
        let (mut n, mut what, mut g) = (0, None, f.clone());
        g.each(&mut |x| {
            for (w, y) in wrong(&x) {
                if n == target {
                    what = Some(w);
                    n += 1;
                    return y;
                }
                n += 1;
            }
            x
        });
        match what {
            Some(w) => out.push((w, g)),
            None => break,
        }
    }
    for (i, bl) in f.blocks.iter().enumerate() {
        for j in 0..bl.code.len() {
            if matches!(bl.code[j], St::Store(..)) {
                let mut g = f.clone();
                g.blocks[i].code.remove(j);
                out.push(("a write to memory was lost".into(), g));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `x * m >> n` may only become `x / d` when that is right for every 32-bit `x`.
    #[test]
    fn division_by_a_constant() {
        let mut seed = 7u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut turned = 0;
        for round in 0..20_000u64 {
            let d = if round < 2000 { round + 2 } else { next() % 100_000 + 2 };
            // A bigger shift would need a multiplier of more than 32 bits.
            let n = 32 + next() % (d.ilog2() as u64 + 1);
            // Half the time the right number, half the time one beside it.
            let m = ((1u128 << n).div_ceil(d as u128) as u64).wrapping_add(if round % 2 == 0 { 0 } else { next() % 5 });
            if m >> 32 != 0 {
                continue;
            }
            let x = X::Ext(false, 32, 64, b(X::V(0)));
            let r = fold(Op::Shr, 64, bin(Op::Mul, 64, x, k(m, 64)), k(n, 32), &[32]);
            let X::Ext(false, 32, 64, q) = r else { continue };
            let X::Bin(Op::Udiv, 32, _, by) = *q else { panic!("not a division") };
            let X::K(by, _) = *by else { panic!("not by a constant") };
            turned += 1;
            let top = u32::MAX as u64;
            let near = top / by * by;
            for x in [0, 1, by - 1, by, by + 1, near.saturating_sub(1), near, top - 1, top, next() & top, next() & top]
            {
                let x = x & top;
                assert_eq!((x * m) >> n, x / by, "x = {x}, m = {m}, n = {n}, d = {by}");
            }
        }
        assert!(turned > 1000, "only {turned} were tried");
    }

    #[test]
    fn opposite_conditions() {
        use Cc::*;
        for c in [Eq, Ne, Ult, Ule, Ugt, Uge, Slt, Sle, Sgt, Sge] {
            assert_eq!(c.not().not(), c);
            assert_ne!(c.not(), c);
        }
    }
}
