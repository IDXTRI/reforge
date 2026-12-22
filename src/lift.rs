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
/// What a call returned.
const T2: Var = 20;
/// The number a jump table is asked for.
const SW: Var = 21;
/// The 16-byte registers, as a low and a high half each.
const XMM: Var = 22;
/// Places on the stack get the numbers from here on.
const REGS: usize = XMM + 32;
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
    /// The high half of a 64-bit by 64-bit product.
    MulHi,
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
    /// The address of constant data in the exe.
    G(u32),
    /// What a call leaves in a register that it may use freely.
    Junk,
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
    /// The result, the function, its arguments.
    Call(Var, u32, Vec<X>),
    /// The rest is only right if this is 0, which has to show while tidying.
    Zero(X),
}

/// How to call a function that is already recovered.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Sig {
    pub name: String,
    /// Width of each argument; nothing for one that is never looked at.
    pub args: Vec<Option<u8>>,
    pub ret: Option<u8>,
    /// The C type of each argument, and for pointers the bytes per element.
    pub types: Vec<(String, Option<u8>)>,
    /// How many bytes behind each pointer it surely uses.
    pub reach: Vec<Option<i64>>,
}

/// Everything a function may refer to outside itself.
pub struct World<'a> {
    pub exe: &'a Exe,
    pub all: &'a [u32],
    /// Every address of constant data that the code mentions.
    pub data: BTreeSet<u32>,
    pub known: BTreeMap<u32, Sig>,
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
    /// Variables that stand for constant tables, and where those are.
    pub tables: Vec<(Var, u32)>,
    /// The variable for the memory on the stack, and its size.
    pub local: Option<(Var, u32)>,
    /// Registers read before anything was put in them.
    stray: Vec<Var>,
    /// Registers and stack places before they are split up.
    regs: usize,
    /// Arguments after the fourth: where on the stack, and which one.
    more: Vec<(Var, usize)>,
    /// Parts of registers that were never set count as 0.
    lenient: bool,
    /// Variables that hold such a part.
    dirty: HashSet<Var>,
}

type R<T> = Result<T, String>;

// ---------------------------------------------------------------- the exe

pub struct Exe {
    bytes: Vec<u8>,
    sections: Vec<(u32, u32, u32)>,
    /// Data: address, size, place in the file, may be written.
    data: Vec<(u32, u32, u32, bool)>,
    /// Where the exe holds full addresses, and what they lead to.
    pointers: BTreeMap<u32, u32>,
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
            let (mut sections, mut data) = (vec![], vec![]);
            for i in 0..n {
                let s = pe + 24 + opt + i * 40;
                let (flags, size) = (u32_(s + 36)?, u32_(s + 8)?.min(u32_(s + 16)?));
                if flags & 0x2000_0000 != 0 {
                    sections.push((u32_(s + 12)?, size, u32_(s + 20)?));
                } else {
                    data.push((u32_(s + 12)?, size, u32_(s + 20)?, flags & 0x8000_0000 != 0));
                }
            }
            Some(Exe { entry: u32_(pe + 24 + 16)?, sections, data, pointers: BTreeMap::new(), bytes: vec![] })
        };
        let e = parse().ok_or(format!("{} is not a 64-bit Windows exe", path.display()))?;
        let mut e = Exe { bytes, ..e };
        e.pointers = e.relocations().unwrap_or_default();
        Ok(e)
    }

    /// The list that Windows uses to move the exe names every full address in it.
    fn relocations(&self) -> Option<BTreeMap<u32, u32>> {
        let u32_ = |b: &[u8]| b.get(..4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
        let opt = u32_(self.bytes.get(0x3c..)?)? as usize + 24;
        let base = u32_(self.bytes.get(opt + 24..)?)? as u64 | (u32_(self.bytes.get(opt + 28..)?)? as u64) << 32;
        let (at, size) = (u32_(self.bytes.get(opt + 152..)?)?, u32_(self.bytes.get(opt + 156..)?)? as usize);
        let mut list = self.table(at)?.get(..size)?;
        let mut out = BTreeMap::new();
        while list.len() >= 8 {
            let (page, n) = (u32_(list)?, u32_(&list[4..])? as usize);
            for e in list.get(8..n)?.as_chunks::<2>().0.iter().map(|e| u16::from_le_bytes(*e)) {
                let from = page + (e & 0xfff) as u32;
                let s = self.data.iter().find(|s| from >= s.0 && from + 8 <= s.0 + s.1);
                // Kind 10 is a full 64-bit address.
                if let (10, Some(s)) = (e >> 12, s) {
                    let b = self.bytes.get((s.2 + from - s.0) as usize..)?;
                    let to = u32_(b)? as u64 | (u32_(&b[4..])? as u64) << 32;
                    out.insert(from, to.wrapping_sub(base) as u32);
                }
            }
            list = list.get(n.max(8)..)?;
        }
        Some(out)
    }

    /// Whether these bytes hold an address.
    pub fn has_pointer(&self, at: u32, size: u32) -> bool {
        self.pointers.range(at.saturating_sub(7)..at + size).next().is_some()
    }

    fn code(&self, rva: u32) -> Option<&[u8]> {
        let (va, size, raw) = self.sections.iter().find(|s| rva >= s.0 && rva < s.0 + s.1)?;
        self.bytes.get((raw + rva - va) as usize..(raw + size) as usize)
    }

    /// The constant data from here to the end of its section.
    pub fn table(&self, rva: u32) -> Option<&[u8]> {
        let (va, size, raw, _) = self.data.iter().find(|s| rva >= s.0 && rva < s.0 + s.1 && !s.3)?;
        self.bytes.get((raw + rva - va) as usize..(raw + size) as usize)
    }

    /// Every address of data that these functions mention.
    pub fn mentions(&self, all: &[u32]) -> BTreeSet<u32> {
        let ins = all.iter().flat_map(|f| self.function(*f, all).unwrap_or_default().into_values());
        ins.filter(|i| i.is_ip_rel_memory_operand()).map(|i| i.ip_rel_memory_address() as u32).collect()
    }

    /// The functions that this one calls.
    pub fn calls(&self, rva: u32, all: &[u32]) -> BTreeSet<u32> {
        let ins = self.function(rva, all).unwrap_or_default();
        let to = |i: &Instruction| match i.flow_control() {
            FlowControl::Call | FlowControl::UnconditionalBranch => Some(i.near_branch_target() as u32),
            _ => None,
        };
        let jump = |i: &Instruction| i.flow_control() == FlowControl::Call;
        ins.values().filter_map(|i| to(i).filter(|t| jump(i) || (*t != rva && all.contains(t)))).collect()
    }

    /// Where `jmp` through a table may go: the address of the instruction that reads the table,
    /// the register with the number, and the target for 0, 1, 2 ...
    fn switch(&self, seen: &BTreeMap<u32, Instruction>, at: u32) -> Option<(u32, Register, Vec<u32>)> {
        let near: Vec<&Instruction> = seen.range(..at).rev().take(24).map(|i| i.1).collect();
        let to = seen.get(&at)?.op0_register();
        let add = near.iter().find(|i| i.mnemonic() == Mnemonic::Add && i.op0_register() == to)?;
        let read = near.iter().find(|i| {
            i.mnemonic() == Mnemonic::Movsxd
                && i.op0_register() == to
                && i.memory_index_scale() == 4
                && i.ip() < add.ip()
        })?;
        let (base, index) = (read.memory_base(), read.memory_index());
        if add.op1_register() != base || read.memory_displacement64() != 0 {
            return None;
        }
        let lea = |i: &&Instruction| {
            i.mnemonic() == Mnemonic::Lea && i.op0_register() == base && i.is_ip_rel_memory_operand()
        };
        let table = seen.range(..at).rev().map(|i| i.1).find(lea)?.ip_rel_memory_address() as u32;
        // `cmp index, last` and `ja` guard the table.
        let ja = near.iter().position(|i| i.condition_code() == ConditionCode::a && i.is_jcc_short_or_near())?;
        let cmp = near[ja..].iter().find(|i| i.mnemonic() == Mnemonic::Cmp)?;
        let last = match cmp.op1_kind() {
            OpKind::Register | OpKind::Memory => return None,
            _ => cmp.immediate(1),
        };
        let bytes = self.table(table)?.get(..(last.min(1000) as usize + 1) * 4)?;
        let targets = bytes.as_chunks::<4>().0.iter().map(|b| table.wrapping_add(u32::from_le_bytes(*b)));
        let targets: Vec<u32> = targets.collect();
        (last < 1000 && targets.iter().all(|t| self.code(*t).is_some())).then_some((read.ip() as u32, index, targets))
    }

    /// The instructions of the function at `rva`, following its branches, but not into
    /// the other functions in `all`.
    fn function(&self, rva: u32, all: &[u32]) -> R<BTreeMap<u32, Instruction>> {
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
                        let t = i.near_branch_target() as u32;
                        if t == rva || !all.contains(&t) {
                            todo.push(t);
                        }
                        break;
                    }
                    FlowControl::IndirectBranch => {
                        let s = self.switch(&out, i.ip() as u32).ok_or("a jump to a computed address")?;
                        todo.extend(s.2);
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
        let ins = match self.function(rva, all) {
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

    /// Every function reachable from the start of the program: by a direct call, or because its
    /// address is taken or stored.
    pub fn functions(&self) -> Vec<u32> {
        let stored = self.pointers.values().copied().filter(|p| self.code(*p).is_some());
        let mut found: BTreeSet<u32> = stored.chain([self.entry]).collect();
        let mut todo: Vec<u32> = found.iter().copied().collect();
        while let Some(f) = todo.pop() {
            for i in self.function(f, &[]).unwrap_or_default().values() {
                let t = if i.mnemonic() == Mnemonic::Call && i.op0_kind() == OpKind::NearBranch64 {
                    i.near_branch_target() as u32
                } else if i.mnemonic() == Mnemonic::Lea && i.is_ip_rel_memory_operand() {
                    i.ip_rel_memory_address() as u32
                } else {
                    continue;
                };
                if self.code(t).is_some() && found.insert(t) {
                    todo.push(t);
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
    /// A result in FA, and the carry as 0 or 1 in FB.
    Carry(u8),
    /// Only the carry is known, as 0 or 1 in FB.
    Bit,
}

struct Lift<'a> {
    code: Vec<St>,
    flags: Flags,
    /// What rdx holds, as far as a division cares.
    high: High,
    hints: Vec<i128>,
    /// How far the stack has grown since the start of the function.
    frame: i64,
    /// Places on the stack that were used so far, counted from the start of the function.
    slots: &'a mut Vec<(i64, u8)>,
    /// The part of the stack that is treated as memory: where it starts, its size, its variable.
    local: Option<(i64, u32)>,
    /// Instructions that read a jump table, and the register that says which entry.
    reads: &'a BTreeMap<u32, Register>,
    world: &'a World<'a>,
}

#[derive(PartialEq, Clone, Copy)]
enum High {
    Unknown,
    Zero,
    /// The sign of a number of this width in rax.
    Sign(u8),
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
    // The second byte of a register, as an 8-bit division leaves its remainder.
    if let Some(v) = [Register::AH, Register::CH, Register::DH, Register::BH].iter().position(|h| *h == r) {
        return Ok(X::Trunc(8, b(bin(Op::Shr, 64, X::V(v), k(8, 32)))));
    }
    let (v, w) = reg(r)?;
    Ok(if w == 64 { X::V(v) } else { X::Trunc(w, b(X::V(v))) })
}

/// The variable for the memory on the stack, until the variables are split up.
const LOCAL: X = X::G(u32::MAX);

fn xmm(r: Register) -> Option<Var> {
    r.is_xmm().then(|| XMM + 2 * (r as usize - Register::XMM0 as usize))
}
/// One of the four 32-bit parts of two halves.
fn lane(v: &[X; 2], n: usize) -> X {
    X::Trunc(32, b(bin(Op::Shr, 64, v[n / 2].clone(), k(32 * (n as u64 & 1), 32))))
}
fn lanes(l: [X; 4]) -> [X; 2] {
    let [a, c, d, e] = l.map(|x| X::Ext(false, 32, 64, b(x)));
    let two = |lo, hi| bin(Op::Or, 64, bin(Op::Shl, 64, hi, k(32, 32)), lo);
    [two(a, c), two(d, e)]
}

fn address(i: &Instruction) -> R<X> {
    if i.is_ip_rel_memory_operand() {
        return Ok(X::G(i.ip_rel_memory_address() as u32));
    }
    if i.memory_base() == Register::None && i.memory_index() == Register::None {
        return Err("an address that is written into the code".into());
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

impl Lift<'_> {
    /// The address an instruction speaks of, `more` bytes further on.
    fn addr(&self, i: &Instruction, more: u64) -> R<X> {
        let a = match self.local {
            Some((from, size)) if i.memory_base() == Register::RSP => {
                let at = i.memory_displacement64() as i64 - self.frame - from;
                if at < 0 || at > size as i64 {
                    return Err("an address on the stack outside the local variables".into());
                }
                let mut a = bin(Op::Add, 64, LOCAL, k(at as u64, 64));
                if i.memory_index() != Register::None {
                    let s = k(i.memory_index_scale() as u64, 64);
                    a = bin(Op::Add, 64, bin(Op::Mul, 64, read(i.memory_index())?, s), a);
                }
                a
            }
            _ => address(i)?,
        };
        Ok(match a {
            X::G(at) if a != LOCAL => X::G(at + more as u32),
            a if more > 0 => bin(Op::Add, 64, a, k(more, 64)),
            a => a,
        })
    }
    fn load(&self, w: u8, a: X) -> X {
        // Constant data at a fixed place is a constant.
        if let X::G(at) = a {
            let n = w as u32 / 8;
            let v = self.world.exe.table(at).and_then(|t| t.get(..n as usize));
            if let Some(v) = v.filter(|_| !self.world.exe.has_pointer(at, n)) {
                return k(v.iter().rev().fold(0, |v, b| v << 8 | *b as u64), w);
            }
        }
        X::Load(w, b(a))
    }
    /// Whether this is a place on the stack that gets a variable of its own.
    fn alone(&self, i: &Instruction) -> bool {
        let at = i.memory_displacement64() as i64 - self.frame;
        i.memory_base() == Register::RSP
            && i.memory_index() == Register::None
            && self.local.is_none_or(|(from, size)| at < from || at >= from + size as i64)
    }
    /// Both halves of a 16-byte operand.
    fn halves(&self, i: &Instruction, n: u32) -> R<[X; 2]> {
        if let Some(v) = xmm(i.op_register(n)).filter(|_| i.op_kind(n) == OpKind::Register) {
            return Ok([X::V(v), X::V(v + 1)]);
        }
        if i.op_kind(n) != OpKind::Memory {
            return Err(format!("the instruction `{}`", text(i)));
        }
        if self.local.is_none() && i.memory_base() == Register::RSP {
            return Err("local variables on the stack".into());
        }
        let w = i.memory_size().size();
        Ok(match w {
            4 | 8 => [X::Ext(false, 8 * w as u8, 64, b(self.load(8 * w as u8, self.addr(i, 0)?))), k(0, 64)].map(|x| {
                if let X::Ext(_, 64, _, x) = x {
                    *x
                } else {
                    x
                }
            }),
            16 => [self.load(64, self.addr(i, 0)?), self.load(64, self.addr(i, 8)?)],
            _ => return Err(format!("the instruction `{}`", text(i))),
        })
    }
    /// The instructions on 16-byte registers that move, mix and add whole numbers.
    fn wide(&mut self, i: &Instruction) -> R<bool> {
        use Mnemonic as M;
        let m = i.mnemonic();
        let gpr = |n: u32| i.op_kind(n) == OpKind::Register && i.op_register(n).is_gpr();
        if matches!(m, M::Movd | M::Movq) && (gpr(0) || gpr(1)) {
            let w = if m == M::Movd { 32 } else { 64 };
            if gpr(0) {
                let [x, _] = self.halves(i, 1)?;
                self.put(i, w, if w == 64 { x } else { X::Trunc(32, b(x)) })?;
            } else {
                let x = self.get(i, 1, w)?;
                let v = xmm(i.op0_register()).ok_or("a register this tool does not know")?;
                self.code.push(St::Set(v, if w == 64 { x } else { X::Ext(false, 32, 64, b(x)) }));
                self.code.push(St::Set(v + 1, k(0, 64)));
            }
            return Ok(true);
        }
        if m == M::Pextrw && gpr(0) {
            let n = i.immediate(2) as usize & 7;
            let two = lane(&self.halves(i, 1)?, n / 2);
            let one = X::Trunc(16, b(bin(Op::Shr, 32, two, k(16 * (n as u64 & 1), 32))));
            self.put(i, 32, X::Ext(false, 16, 32, b(one)))?;
            return Ok(true);
        }
        let moves = matches!(
            m,
            M::Movups
                | M::Movaps
                | M::Movupd
                | M::Movapd
                | M::Movdqu
                | M::Movdqa
                | M::Movd
                | M::Movq
                | M::Movss
                | M::Movsd
        );
        if moves && i.op0_kind() == OpKind::Memory {
            let v = xmm(i.op1_register()).ok_or("a register this tool does not know")?;
            if self.local.is_none() && i.memory_base() == Register::RSP {
                return Err("local variables on the stack".into());
            }
            match i.memory_size().size() {
                4 => {
                    let a = self.addr(i, 0)?;
                    self.code.push(St::Store(32, a, X::Trunc(32, b(X::V(v)))));
                }
                n => {
                    let (a, c) = (self.addr(i, 0)?, self.addr(i, 8)?);
                    self.code.push(St::Store(64, a, X::V(v)));
                    if n == 16 {
                        self.code.push(St::Store(64, c, X::V(v + 1)));
                    }
                }
            }
            return Ok(true);
        }
        let Some(v) = xmm(i.op0_register()).filter(|_| i.op0_kind() == OpKind::Register) else { return Ok(false) };
        let same = i.op1_kind() == OpKind::Register && i.op0_register() == i.op1_register();
        let old = [X::V(v), X::V(v + 1)];
        let each = |x: [X; 2], y: [X; 2], f: &dyn Fn(X, X) -> X| {
            let ([a, c], [d, e]) = (x, y);
            [f(a, d), f(c, e)]
        };
        let four = |x: &[X; 2], y: &[X; 2], o: Op| lanes([0, 1, 2, 3].map(|n| bin(o, 32, lane(x, n), lane(y, n))));
        let new = match m {
            M::Movss | M::Movsd if i.op1_kind() == OpKind::Register => return Ok(false),
            _ if moves => self.halves(i, 1)?,
            M::Pxor | M::Xorps | M::Xorpd | M::Psubd | M::Psubq if same => [k(0, 64), k(0, 64)],
            M::Pcmpeqd if same => [k(u64::MAX, 64), k(u64::MAX, 64)],
            M::Pxor | M::Xorps | M::Xorpd => each(old, self.halves(i, 1)?, &|a, c| bin(Op::Xor, 64, a, c)),
            M::Por | M::Orps | M::Orpd => each(old, self.halves(i, 1)?, &|a, c| bin(Op::Or, 64, a, c)),
            M::Pand | M::Andps | M::Andpd => each(old, self.halves(i, 1)?, &|a, c| bin(Op::And, 64, a, c)),
            M::Paddq => each(old, self.halves(i, 1)?, &|a, c| bin(Op::Add, 64, a, c)),
            M::Psubq => each(old, self.halves(i, 1)?, &|a, c| bin(Op::Sub, 64, a, c)),
            M::Paddd => four(&old, &self.halves(i, 1)?, Op::Add),
            M::Psubd => four(&old, &self.halves(i, 1)?, Op::Sub),
            M::Pcmpeqd | M::Pcmpgtd => {
                let y = self.halves(i, 1)?;
                let cc = if m == M::Pcmpeqd { Cc::Eq } else { Cc::Sgt };
                let one = |n| {
                    let c = X::Cmp(cc, 32, b(lane(&old, n)), b(lane(&y, n)));
                    X::Sel(32, b(c), b(k(u64::MAX, 32)), b(k(0, 32)))
                };
                lanes([0, 1, 2, 3].map(one))
            }
            M::Pandn | M::Andnps => {
                each(old, self.halves(i, 1)?, &|a, c| bin(Op::And, 64, bin(Op::Xor, 64, a, k(u64::MAX, 64)), c))
            }
            M::Pmulld => four(&old, &self.halves(i, 1)?, Op::Mul),
            M::Pmuludq => each(old, self.halves(i, 1)?, &|a, c| {
                let low = |x: X| X::Ext(false, 32, 64, b(X::Trunc(32, b(x))));
                bin(Op::Mul, 64, low(a), low(c))
            }),
            M::Pshufd => {
                let (x, how) = (self.halves(i, 1)?, i.immediate(2) as usize);
                lanes([0, 1, 2, 3].map(|n| lane(&x, how >> (2 * n) & 3)))
            }
            M::Punpcklqdq | M::Movlhps | M::Unpcklpd => {
                let ([a, _], [c, _]) = (old, self.halves(i, 1)?);
                [a, c]
            }
            M::Punpckhqdq | M::Unpckhpd => {
                let ([_, a], [_, c]) = (old, self.halves(i, 1)?);
                [a, c]
            }
            M::Punpckldq | M::Unpcklps | M::Punpckhdq | M::Unpckhps => {
                let n = if matches!(m, M::Punpckldq | M::Unpcklps) { 0 } else { 2 };
                let y = self.halves(i, 1)?;
                lanes([lane(&old, n), lane(&y, n), lane(&old, n + 1), lane(&y, n + 1)])
            }
            M::Psrldq | M::Pslldq if i.immediate(1) == 8 => {
                let [lo, hi] = old;
                if m == M::Psrldq {
                    [hi, k(0, 64)]
                } else {
                    [k(0, 64), lo]
                }
            }
            M::Pslld | M::Psrld | M::Psrad if i.op1_kind() == OpKind::Immediate8 => {
                let n = k(i.immediate(1).min(31), 32);
                if i.immediate(1) > 31 && m != M::Psrad {
                    [k(0, 64), k(0, 64)]
                } else {
                    let op = if m == M::Pslld { Op::Shl } else { Op::Shr };
                    let op = if m == M::Psrad { Op::Sar } else { op };
                    lanes([0, 1, 2, 3].map(|l| bin(op, 32, lane(&old, l), n.clone())))
                }
            }
            M::Psllq | M::Psrlq if i.op1_kind() == OpKind::Immediate8 && i.immediate(1) < 64 => {
                let op = if m == M::Psllq { Op::Shl } else { Op::Shr };
                old.map(|x| bin(op, 64, x, k(i.immediate(1), 32)))
            }
            _ => return Ok(false),
        };
        // Both halves are read before either is written.
        let [lo, hi] = new;
        self.code.push(St::Set(T0, lo));
        self.code.push(St::Set(v + 1, hi));
        self.code.push(St::Set(v, X::V(T0)));
        Ok(true)
    }
    fn width(&self, i: &Instruction, n: u32) -> R<u8> {
        Ok(match i.op_kind(n) {
            OpKind::Register if i.op_register(n).is_gpr8() => 8,
            OpKind::Register if i.op_register(n).is_xmm() => 128,
            OpKind::Register => reg(i.op_register(n))?.1,
            OpKind::Memory => (i.memory_size().size() * 8) as u8,
            _ => 0,
        })
    }
    fn get(&mut self, i: &Instruction, n: u32, w: u8) -> R<X> {
        Ok(match i.op_kind(n) {
            OpKind::Register => read(i.op_register(n))?,
            OpKind::Memory if self.alone(i) => {
                let w = (i.memory_size().size() * 8) as u8;
                let v = self.slot(i.memory_displacement64() as i64 - self.frame, w);
                if w == 64 {
                    X::V(v)
                } else {
                    X::Trunc(w, b(X::V(v)))
                }
            }
            OpKind::Memory => self.load((i.memory_size().size() * 8) as u8, self.addr(i, 0)?),
            _ => {
                let v = i.immediate(n);
                let s = if w < 64 { ((v << (64 - w)) as i64 >> (64 - w)) as i128 } else { v as i64 as i128 };
                self.hints.push(s);
                k(v, w)
            }
        })
    }
    /// The variable for a place on the stack.
    fn slot(&mut self, at: i64, w: u8) -> Var {
        let n = self.slots.iter().position(|s| s.0 == at).unwrap_or_else(|| {
            self.slots.push((at, w));
            self.slots.len() - 1
        });
        self.slots[n].1 = self.slots[n].1.max(w);
        REGS + n
    }
    fn call(&mut self, to: u32, tail: bool) -> R<()> {
        let Some(sig) = self.world.known.get(&to) else {
            return Err(format!("it calls `f_{to:x}`, which could not be recovered"));
        };
        if tail && sig.args.len() > 4 {
            return Err("it ends by jumping into a function with more than four arguments".into());
        }
        let mut args = vec![];
        for (n, w) in sig.args.iter().enumerate() {
            let at = 8 * n as i64 - self.frame;
            if let (true, Some((from, size))) = (n >= ARGS.len(), self.local) {
                if at < from || at >= from + size as i64 {
                    return Err("a call whose arguments are not where they should be".into());
                }
                let a = bin(Op::Add, 64, LOCAL, k((at - from) as u64, 64));
                args.push(w.map_or(k(0, 32), |w| X::Load(w, b(a))));
                continue;
            }
            let v = match ARGS.get(n) {
                Some(r) => *r,
                None => self.slot(8 * n as i64 - self.frame, w.unwrap_or(32)),
            };
            args.push(match w {
                None => k(0, 32),
                Some(64) => X::V(v),
                Some(w) => X::Trunc(*w, b(X::V(v))),
            });
        }
        self.code.push(St::Call(T2, to, args));
        for v in [1, 2, 8, 9, 10, 11].into_iter().chain(XMM..XMM + 12) {
            self.code.push(St::Set(v, X::Junk));
        }
        self.code.push(St::Set(
            RAX,
            match sig.ret {
                None => X::Junk,
                Some(64) => X::V(T2),
                Some(32) => X::Ext(false, 32, 64, b(X::Trunc(32, b(X::V(T2))))),
                Some(w) => {
                    let rest = bin(Op::And, 64, X::Junk, k(!((1u64 << w) - 1), 64));
                    bin(Op::Or, 64, rest, X::Ext(false, w, 64, b(X::Trunc(w, b(X::V(T2))))))
                }
            },
        ));
        (self.flags, self.high) = (Flags::None, High::Unknown);
        Ok(())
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
            OpKind::Memory if self.alone(i) => {
                let v = self.slot(i.memory_displacement64() as i64 - self.frame, w);
                let x = match w {
                    64 => x,
                    _ => bin(
                        Op::Or,
                        64,
                        bin(Op::And, 64, X::V(v), k(!((1u64 << w) - 1), 64)),
                        X::Ext(false, w, 64, b(x)),
                    ),
                };
                self.code.push(St::Set(v, x));
            }
            OpKind::Memory => {
                let a = self.addr(i, 0)?;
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
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w) | Flags::Carry(w), C::e) => zero(Cc::Eq, w),
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w) | Flags::Carry(w), C::ne) => zero(Cc::Ne, w),
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w) | Flags::Carry(w), C::s) => zero(Cc::Slt, w),
            (Flags::Logic(w) | Flags::Result(w) | Flags::Add(w) | Flags::Carry(w), C::ns) => zero(Cc::Sge, w),
            (Flags::Logic(w), C::b) => zero(Cc::Ult, w),
            (Flags::Logic(w), C::ae) => zero(Cc::Uge, w),
            (Flags::Logic(w), C::l) => zero(Cc::Slt, w),
            (Flags::Logic(w), C::ge) => zero(Cc::Sge, w),
            (Flags::Logic(w), C::le) => zero(Cc::Sle, w),
            (Flags::Logic(w), C::g) => zero(Cc::Sgt, w),
            (Flags::Logic(w), C::a) => zero(Cc::Ne, w),
            (Flags::Logic(w), C::be) => zero(Cc::Eq, w),
            (Flags::Add(w), C::b) => cmp(Cc::Ult, w, at(FA, w), at(FB, w)),
            (Flags::Add(_) | Flags::Carry(_), C::be) => X::Either(b(self.cond(C::b)?), b(self.cond(C::e)?)),
            (Flags::Add(_) | Flags::Carry(_), C::a) => X::Both(b(self.cond(C::ae)?), b(self.cond(C::ne)?)),
            (Flags::Carry(_) | Flags::Bit, C::b) => cmp(Cc::Ne, 8, at(FB, 8), k(0, 8)),
            (Flags::Carry(_) | Flags::Bit, C::ae) => cmp(Cc::Eq, 8, at(FB, 8), k(0, 8)),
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
        if let Some(r) = self.reads.get(&(i.ip() as u32)) {
            // Which entry of the jump table: all that is needed of these instructions.
            let x = read(*r)?;
            self.code.push(St::Set(SW, x));
        }
        if self.wide(i)? {
            return Ok(());
        }
        match m {
            M::Nop | M::Ret | M::Jmp => {}
            M::Bt if i.op0_kind() == OpKind::Register => {
                let (x, n) = (self.get(i, 0, w)?, self.get(i, 1, w)?);
                let n = X::Trunc(8, b(bin(Op::And, w, n, k(w as u64 - 1, w))));
                let bit = bin(Op::And, w, bin(Op::Shr, w, x, n), k(1, w));
                self.keep(FB, X::Trunc(8, b(bit)), 8);
                self.flags = Flags::Bit;
            }
            M::Push => {
                let (v, w) = reg(i.op_register(0))?;
                self.frame += 8;
                let to = self.slot(-self.frame, w);
                self.code.push(St::Set(to, X::V(v)));
            }
            M::Pop => {
                let (v, w) = reg(i.op_register(0))?;
                let from = self.slot(-self.frame, w);
                self.frame -= 8;
                self.set(v, 64, X::V(from));
            }
            M::Add | M::Sub if i.op0_register() == Register::RSP && i.op_kind(1) != OpKind::Register => {
                let n = i.immediate(1) as i64;
                self.frame += if m == M::Sub { n } else { -n };
                self.flags = Flags::None;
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
                let a = self.addr(i, 0)?;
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
                if m == M::Neg {
                    let c = X::Cmp(Cc::Ne, w, b(r.clone()), b(k(0, w)));
                    self.keep(FB, X::Sel(8, b(c), b(k(1, 8)), b(k(0, 8))), 8);
                    self.keep(FA, r.clone(), w);
                    self.flags = Flags::Carry(w);
                } else if m != M::Not {
                    // These two leave the carry as it was; nothing here keeps track of that.
                    self.keep(FA, r.clone(), w);
                    self.flags = Flags::Result(w);
                }
                self.put(i, w, r)?;
            }
            M::Adc | M::Sbb => {
                let c = self.cond(ConditionCode::b)?;
                self.keep(T0, X::Sel(8, b(c), b(k(1, 8)), b(k(0, 8))), 8);
                let c = X::Trunc(8, b(X::V(T0)));
                let more = X::Cmp(Cc::Ne, 8, b(c.clone()), b(k(0, 8)));
                let c = if w == 8 { c } else { X::Ext(false, 8, w, b(c)) };
                let carry;
                if same && m == M::Sbb {
                    self.put(i, w, bin(Op::Sub, w, k(0, w), c))?;
                    carry = more;
                } else {
                    let (x, y) = (self.get(i, 0, w)?, self.get(i, 1, w)?);
                    let at = |v: Var| if w == 64 { X::V(v) } else { X::Trunc(w, b(X::V(v))) };
                    self.keep(T1, x, w);
                    let part = |cc, x, y| {
                        let same = X::Cmp(Cc::Eq, w, b(X::clone(&x)), b(X::clone(&y)));
                        X::Either(b(X::Cmp(cc, w, b(x), b(y))), b(X::Both(b(more), b(same))))
                    };
                    if m == M::Adc {
                        self.put(i, w, bin(Op::Add, w, bin(Op::Add, w, at(T1), y), c))?;
                        carry = part(Cc::Ult, self.get(i, 0, w)?, at(T1));
                    } else {
                        self.keep(FB, y, w);
                        self.put(i, w, bin(Op::Sub, w, bin(Op::Sub, w, at(T1), at(FB)), c))?;
                        carry = part(Cc::Ult, at(T1), at(FB));
                    }
                }
                self.keep(FB, X::Sel(8, b(carry), b(k(1, 8)), b(k(0, 8))), 8);
                let r = self.get(i, 0, w)?;
                self.keep(FA, r, w);
                self.flags = Flags::Carry(w);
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
                    self.flags = Flags::None;
                    if matches!(m, M::Rol | M::Ror) {
                        if w < 32 {
                            return Err("a rotation of a small value by a changing number of bits".into());
                        }
                        let back = bin(Op::And, 32, bin(Op::Sub, 32, k(0, 32), n.clone()), k(mask, 32));
                        let (l, r) = if m == M::Rol { (n, back) } else { (back, n) };
                        let v = bin(Op::Or, w, bin(Op::Shl, w, x.clone(), l), bin(Op::Shr, w, x, r));
                        return self.put(i, w, v);
                    }
                    if w < 32 {
                        // The processor counts up to 31 here too, so do it in 32 bits.
                        let op = if m == M::Shl || m == M::Sal { Op::Shl } else { Op::Sar };
                        let wide = X::Ext(m == M::Sar, w, 32, b(x));
                        let op = if m == M::Shr { Op::Shr } else { op };
                        return self.put(i, w, X::Trunc(w, b(bin(op, 32, wide, n))));
                    }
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
                self.high = High::Sign(32);
            }
            M::Cbw => self.set(RAX, 16, X::Ext(true, 8, 16, b(X::Trunc(8, b(X::V(RAX)))))),
            M::Cwd => {
                let hi = bin(Op::Sar, 16, X::Trunc(16, b(X::V(RAX))), k(15, 32));
                self.set(2, 16, hi);
                self.high = High::Sign(16);
            }
            M::Cqo => {
                self.set(2, 64, bin(Op::Sar, 64, X::V(RAX), k(63, 32)));
                self.high = High::Sign(64);
            }
            M::Mul | M::Imul if w == 8 => {
                let y = self.get(i, 0, 8)?;
                let up = |x: X| X::Ext(m == M::Imul, 8, 16, b(x));
                let p = bin(Op::Mul, 16, up(X::Trunc(8, b(X::V(RAX)))), up(y));
                self.flags = Flags::None;
                self.set(RAX, 16, p);
            }
            M::Mul | M::Imul => {
                let signed = m == M::Imul;
                let y = self.get(i, 0, w)?;
                let x = if w == 64 { X::V(RAX) } else { X::Trunc(w, b(X::V(RAX))) };
                self.flags = Flags::None;
                if w == 64 {
                    self.keep(T0, x, 64);
                    self.keep(T1, y, 64);
                    self.set(RAX, 64, bin(Op::Mul, 64, X::V(T0), X::V(T1)));
                    let mut high = bin(Op::MulHi, 64, X::V(T0), X::V(T1));
                    if signed {
                        // A negative number is 2^64 too large when read without its sign.
                        for (x, y) in [(T0, T1), (T1, T0)] {
                            let extra = bin(Op::And, 64, bin(Op::Sar, 64, X::V(x), k(63, 32)), X::V(y));
                            high = bin(Op::Sub, 64, high, extra);
                        }
                    }
                    self.set(2, 64, high);
                } else {
                    let up = |x: X| X::Ext(signed, w, 2 * w, b(x));
                    self.keep(T0, bin(Op::Mul, 2 * w, up(x), up(y)), 2 * w);
                    let p = if w == 32 { X::V(T0) } else { X::Trunc(32, b(X::V(T0))) };
                    self.set(RAX, w, X::Trunc(w, b(p.clone())));
                    self.set(2, w, X::Trunc(w, b(bin(Op::Shr, 2 * w, p, k(w as u64, 32)))));
                }
            }
            M::Div | M::Idiv => {
                let want = if m == M::Div { High::Zero } else { High::Sign(w) };
                let (d, r) = if m == M::Div { (Op::Udiv, Op::Urem) } else { (Op::Sdiv, Op::Srem) };
                let signed = m == M::Idiv;
                self.flags = Flags::None;
                if w == 8 {
                    // ax by 8 bits: the quotient goes to al and the remainder to ah.
                    let y = self.get(i, 0, 8)?;
                    self.keep(T0, X::Ext(signed, 16, 32, b(X::Trunc(16, b(X::V(RAX))))), 32);
                    self.keep(T1, X::Ext(signed, 8, 32, b(y)), 32);
                    let at = |v: Var| X::Trunc(32, b(X::V(v)));
                    let low = |o: Op| X::Ext(false, 8, 16, b(X::Trunc(8, b(bin(o, 32, at(T0), at(T1))))));
                    self.set(RAX, 16, bin(Op::Or, 16, bin(Op::Shl, 16, low(r), k(8, 32)), low(d)));
                    return Ok(());
                }
                if self.high != want && w < 64 {
                    // The dividend is rdx:rax. A quotient that does not fit stops the exe.
                    let part = |v: Var| X::Ext(false, w, 2 * w, b(X::Trunc(w, b(X::V(v)))));
                    let n = bin(Op::Or, 2 * w, bin(Op::Shl, 2 * w, part(2), k(w as u64, 32)), part(RAX));
                    let y = X::Ext(signed, w, 2 * w, b(self.get(i, 0, w)?));
                    self.keep(T0, n, 2 * w);
                    self.keep(T1, y, 2 * w);
                    let at = |v: Var| if w == 32 { X::V(v) } else { X::Trunc(32, b(X::V(v))) };
                    self.set(RAX, w, X::Trunc(w, b(bin(d, 2 * w, at(T0), at(T1)))));
                    self.set(2, w, X::Trunc(w, b(bin(r, 2 * w, at(T0), at(T1)))));
                    return Ok(());
                }
                if self.high != want {
                    if signed {
                        return Err("a division of a 128-bit number".into());
                    }
                    self.code.push(St::Zero(X::V(2)));
                }
                let y = self.get(i, 0, w)?;
                let x = if w == 64 { X::V(RAX) } else { X::Trunc(w, b(X::V(RAX))) };
                self.keep(T0, x, w);
                self.keep(T1, y, w);
                let at = |v: Var| if w == 64 { X::V(v) } else { X::Trunc(w, b(X::V(v))) };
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
                    self.put(i, w, X::Sel(w, b(c), b(x), b(y)))?;
                }
            }
            M::Call if i.op0_kind() == OpKind::NearBranch64 => self.call(i.near_branch_target() as u32, false)?,
            M::Call => return Err("a call through a pointer".into()),
            _ if i.flow_control() == FlowControl::ConditionalBranch => {}
            _ => return Err(format!("the instruction `{}`", text(i))),
        }
        Ok(())
    }
}

// ---------------------------------------------------------------- the function

pub fn lift(world: &World, rva: u32) -> R<Lifted> {
    // The simple reading first: every place on the stack is a variable of its own.
    let r = widths(world, rva, false);
    match &r {
        Err(e) if e == "local variables on the stack" || e == TWICE => widths(world, rva, true).or_else(|e| match e {
            e if e == "local variables on the stack" => r,
            e => Err(e),
        }),
        _ => r,
    }
}

fn widths(world: &World, rva: u32, memory: bool) -> R<Lifted> {
    let r = lift_as(world, rva, 64, true, memory);
    if !r.as_ref().is_err_and(|e| e == NOBODY) {
        return r;
    }
    // A function that returns a byte leaves anything it likes in the rest of rax.
    let small = |strict| lift_as(world, rva, 8, strict, memory).or_else(|_| lift_as(world, rva, 16, strict, memory));
    small(true).or_else(|_| lift_as(world, rva, 64, false, memory)).or_else(|_| small(false)).or(r)
}

const TWICE: &str = "a place on the stack that is used in two ways";

const NOBODY: &str = "it uses a register nobody set";

/// `ret` is how many bits of rax count as the result.
/// Without `strict`, parts of registers that were never set count as 0.
/// With `memory`, the local variables are one piece of memory.
fn lift_as(world: &World, rva: u32, ret: u8, strict: bool, memory: bool) -> R<Lifted> {
    let other = |t: u32| t != rva && world.all.contains(&t);
    let ins = world.exe.function(rva, world.all)?;
    let mut leaders = BTreeSet::from([rva]);
    for i in ins.values() {
        if matches!(i.flow_control(), FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch) {
            let t = i.near_branch_target() as u32;
            if !other(t) {
                leaders.insert(t);
            } else if i.flow_control() == FlowControl::ConditionalBranch {
                return Err("a condition that jumps into another function".into());
            }
            leaders.insert(i.next_ip() as u32);
        }
    }
    let mut reads = BTreeMap::new();
    let mut switches = BTreeMap::new();
    for i in ins.values().filter(|i| i.flow_control() == FlowControl::IndirectBranch) {
        let (at, r, to) = world.exe.switch(&ins, i.ip() as u32).ok_or("a jump to a computed address")?;
        leaders.extend(to.iter().copied().chain([i.next_ip() as u32]));
        reads.insert(at, r);
        switches.insert(i.ip() as u32, to);
    }
    // How often each block is entered; flags are carried into a block with one way in.
    let mut ways: HashMap<u32, usize> = HashMap::new();
    for i in ins.values() {
        let next = i.next_ip() as u32;
        let to = i.near_branch_target() as u32;
        match i.flow_control() {
            FlowControl::ConditionalBranch => [to, next].iter().for_each(|t| *ways.entry(*t).or_default() += 1),
            FlowControl::UnconditionalBranch => *ways.entry(to).or_default() += 1,
            FlowControl::Return => {}
            FlowControl::IndirectBranch => {
                switches[&(i.ip() as u32)].iter().for_each(|t| *ways.entry(*t).or_default() += 2)
            }
            _ => *ways.entry(next).or_default() += 1,
        }
    }
    // Pushes come first, then the room for local variables.
    let local = if memory {
        let mut pushed = 0;
        let mut room = 0;
        let rsp = |i: &Instruction| i.op0_register() == Register::RSP && i.op1_kind() != OpKind::Register;
        for i in ins.values() {
            match i.mnemonic() {
                Mnemonic::Push => pushed += 8,
                Mnemonic::Sub if rsp(i) => {
                    room = i.immediate(1);
                    break;
                }
                _ if i.flow_control() != FlowControl::Next => break,
                _ => {}
            }
        }
        if room == 0 || room > 1 << 16 {
            return Err("local variables on the stack".into());
        }
        Some((-(pushed + room as i64), room as u32))
    } else {
        None
    };
    leaders.retain(|l| ins.contains_key(l));
    let order: Vec<u32> = leaders.iter().copied().collect();
    let index =
        |a: u32| order.iter().position(|x| *x == a).ok_or("a jump into the middle of an instruction".to_string());
    // The entry must come first, and nothing may jump back to it by number.
    if index(rva)? != 0 {
        return Err("code before its own start".into());
    }
    let mut blocks: Vec<Option<Block>> = vec![None; order.len()];
    let mut frames: Vec<Option<i64>> = vec![None; order.len()];
    let mut flags = vec![Flags::None; order.len()];
    let mut extra: Vec<Block> = vec![];
    let mut hints = vec![];
    let mut slots = vec![];
    frames[0] = Some(0);
    let mut todo = vec![0];
    while let Some(n) = todo.pop() {
        let mut l = Lift {
            code: vec![],
            flags: flags[n],
            high: High::Unknown,
            hints: vec![],
            frame: frames[n].unwrap(),
            slots: &mut slots,
            local,
            reads: &reads,
            world,
        };
        let mut at = order[n];
        let end = loop {
            let i = ins.get(&at).ok_or("code that runs off the end")?;
            l.step(i)?;
            let next = i.next_ip() as u32;
            let to = i.near_branch_target() as u32;
            match i.flow_control() {
                FlowControl::UnconditionalBranch if other(to) => {
                    l.call(to, true)?;
                    break End::Ret(Some(X::V(RAX)));
                }
                FlowControl::Return => break End::Ret(Some(X::V(RAX))),
                FlowControl::IndirectBranch => {
                    // One question after the other: is it this target, or that one?
                    let mut groups: Vec<(usize, Vec<u64>)> = vec![];
                    for (n, t) in switches[&at].iter().enumerate() {
                        let t = index(*t)?;
                        match groups.iter_mut().find(|g| g.0 == t) {
                            Some(g) => g.1.push(n as u64),
                            None => groups.push((t, vec![n as u64])),
                        }
                    }
                    for (t, _) in &groups {
                        if frames[*t].is_none() {
                            frames[*t] = Some(l.frame);
                            todo.push(*t);
                        } else if frames[*t] != Some(l.frame) {
                            return Err("a stack whose size depends on the way taken".into());
                        }
                    }
                    let most = groups.iter().map(|g| g.1.len()).max().unwrap_or(0);
                    let last = groups.iter().position(|g| g.1.len() == most).ok_or("an empty jump table")?;
                    let mut end = End::Jump(groups.remove(last).0);
                    for (t, all) in groups.into_iter().rev() {
                        let next = match end {
                            End::Jump(t) => t,
                            end => {
                                extra.push(Block { code: vec![], end });
                                order.len() + extra.len() - 1
                            }
                        };
                        end = End::Branch(any_of(SW, &all), t, next);
                    }
                    break end;
                }
                FlowControl::UnconditionalBranch => break End::Jump(index(to)?),
                FlowControl::ConditionalBranch => {
                    let c = l.cond(i.condition_code())?;
                    break End::Branch(c, index(to)?, index(next)?);
                }
                _ if leaders.contains(&next) => break End::Jump(index(next)?),
                _ => at = next,
            }
        };
        if matches!(end, End::Ret(_)) && l.frame != 0 {
            return Err("a stack that is not put back".into());
        }
        for s in end.next().into_iter().filter(|s| *s < order.len()) {
            if ways.get(&order[s]) == Some(&1) {
                flags[s] = l.flags;
            }
            match frames[s] {
                None => {
                    frames[s] = Some(l.frame);
                    todo.push(s);
                }
                Some(f) if f != l.frame => return Err("a stack whose size depends on the way taken".into()),
                _ => {}
            }
        }
        hints.extend(l.hints);
        blocks[n] = Some(Block { code: l.code, end });
    }
    blocks.extend(extra.into_iter().map(Some));
    let blocks: Vec<Block> = blocks.into_iter().collect::<Option<_>>().ok_or("code that nothing leads to")?;
    let apart = |a: &(i64, u8), c: &(i64, u8)| a.0 == c.0 || a.0 + a.1 as i64 / 8 <= c.0 || c.0 + c.1 as i64 / 8 <= a.0;
    if slots.iter().any(|a| slots.iter().any(|c| !apart(a, c))) {
        return Err(TWICE.into());
    }
    hints.sort();
    hints.dedup();
    let regs = REGS + slots.len();
    let more = slots.iter().enumerate().filter(|s| s.1 .0 >= 0x28 && s.1 .0 % 8 == 0);
    let more: Vec<(Var, usize)> = more.map(|(n, s)| (REGS + n, s.0 as usize / 8 - 1)).collect();
    let args = vec![None; more.iter().map(|m| m.1 + 1).max().unwrap_or(4)];
    let mut f = Lifted {
        blocks,
        width: vec![64; regs],
        args,
        ret: None,
        hints,
        tables: vec![],
        local: None,
        stray: vec![],
        regs,
        more,
        lenient: !strict,
        dirty: HashSet::new(),
    };
    f.split()?;
    if ret < 64 && f.ret.is_some() {
        f.ret = Some(ret);
        for bl in &mut f.blocks {
            if let End::Ret(Some(x)) = &mut bl.end {
                *x = X::Trunc(ret, b(x.clone()));
            }
        }
    }
    let stray: HashSet<Var> = f.stray.iter().copied().collect();
    // Saving a register for the caller is no part of what the function does.
    for bl in &mut f.blocks {
        bl.code.retain(|s| !matches!(s, St::Store(64, _, X::V(v)) if stray.contains(v)));
    }
    if ret == 64 {
        f.clean()?;
    }
    f.polish();
    // Writing one byte of a register keeps the rest of it, so such reads often vanish.
    let (_, uses) = f.counts();
    if f.stray.iter().any(|v| uses.contains_key(v)) {
        return Err(NOBODY.into());
    }
    let mut junk = false;
    f.each(&mut |x| {
        junk |= x == X::Junk;
        x
    });
    if junk {
        return Err("it uses what a call left in a register".into());
    }
    for bl in &mut f.blocks {
        if bl.code.iter().any(|s| matches!(s, St::Zero(x) if !matches!(x, X::K(0, _)))) {
            return Err("a division of a 128-bit number".into());
        }
        bl.code.retain(|s| !matches!(s, St::Zero(_)));
    }
    if let Some((_, size)) = local {
        let v = f.width.len();
        let mut used = false;
        f.each(&mut |x| {
            let here = x == LOCAL;
            used |= here;
            if here {
                X::V(v)
            } else {
                x
            }
        });
        if used {
            f.width.push(64);
            f.local = Some((v, size));
        }
    }
    // From here on a table is a variable that nobody sets.
    let mut tables: Vec<(Var, u32)> = vec![];
    let first = f.width.len();
    f.each(&mut |x| {
        let X::G(at) = x else { return x };
        let n = tables.iter().position(|t| t.1 == at).unwrap_or_else(|| {
            tables.push((first + tables.len(), at));
            tables.len() - 1
        });
        X::V(tables[n].0)
    });
    if let Some(t) = tables.iter().find(|t| world.exe.table(t.1).is_none()) {
        return Err(format!("it uses a global variable of the exe (at {:x})", t.1));
    }
    f.width.resize(first + tables.len(), 64);
    f.tables = tables;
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
    /// The variable this puts something in.
    pub fn target(&self) -> Option<Var> {
        match self {
            St::Set(v, _) | St::Call(v, ..) => Some(*v),
            _ => None,
        }
    }
    pub fn exprs(&self) -> Vec<&X> {
        match self {
            St::Set(_, x) | St::Zero(x) => vec![x],
            St::Store(_, a, x) => vec![a, x],
            St::Call(_, _, a) => a.iter().collect(),
        }
    }
    fn exprs_mut(&mut self) -> Vec<&mut X> {
        match self {
            St::Set(_, x) | St::Zero(x) => vec![x],
            St::Store(_, a, x) => vec![a, x],
            St::Call(_, _, a) => a.iter_mut().collect(),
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

/// Whether a variable is one of these numbers, which are in order.
fn any_of(v: Var, all: &[u64]) -> X {
    let x = |cc, n: u64| X::Cmp(cc, 64, b(X::V(v)), b(k(n, 64)));
    let mut out: Option<X> = None;
    let mut i = 0;
    while i < all.len() {
        let mut j = i;
        while j + 1 < all.len() && all[j + 1] == all[j] + 1 {
            j += 1;
        }
        let one = match j - i {
            0 => x(Cc::Eq, all[i]),
            _ if all[i] == 0 => x(Cc::Ule, all[j]),
            _ => X::Both(b(x(Cc::Uge, all[i])), b(x(Cc::Ule, all[j]))),
        };
        out = Some(match out {
            None => one,
            Some(o) => X::Either(b(o), b(one)),
        });
        i = j + 1;
    }
    out.unwrap()
}

impl Lifted {
    /// Drops the result.
    pub fn no_result(&mut self) {
        self.ret = None;
        for bl in &mut self.blocks {
            if let End::Ret(x) = &mut bl.end {
                *x = None;
            }
        }
    }
    /// Nothing of a register part that was never set may reach the result.
    fn clean(&self) -> R<()> {
        let mut dirty = self.dirty.clone();
        fn touches(x: &X, dirty: &HashSet<Var>) -> bool {
            match x {
                X::V(v) => dirty.contains(v),
                X::Trunc(8, _) | X::Load(..) => false,
                X::Bin(_, _, a, c) | X::Cmp(_, _, a, c) | X::Both(a, c) | X::Either(a, c) => {
                    touches(a, dirty) || touches(c, dirty)
                }
                X::Ext(_, _, _, a) | X::Trunc(_, a) => touches(a, dirty),
                X::Sel(_, a, c, d) => touches(a, dirty) || touches(c, dirty) || touches(d, dirty),
                _ => false,
            }
        }
        loop {
            let n = dirty.len();
            for s in self.blocks.iter().flat_map(|b| &b.code) {
                if let St::Set(v, x) = s {
                    if touches(x, &dirty) {
                        dirty.insert(*v);
                    }
                }
            }
            if n == dirty.len() {
                break;
            }
        }
        let result = |b: &Block| matches!(&b.end, End::Ret(Some(x)) if touches(x, &dirty));
        if self.blocks.iter().any(result) {
            return Err(NOBODY.into());
        }
        Ok(())
    }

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
                        } else if let St::Call(v, ..) = s {
                            l.remove(v);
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
                    } else if let St::Call(v, ..) = &s {
                        l.remove(v);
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
        let regs = self.regs;
        for round in 0..2 {
            self.sweep();
            // Definitions: 0..regs stand for "whatever was there on entry".
            let mut defs: Vec<Var> = (0..regs).collect();
            let mut ids: HashMap<(usize, usize), usize> = HashMap::new();
            let mut junk: HashSet<usize> = HashSet::from([RAX]);
            for (i, bl) in self.blocks.iter().enumerate() {
                for (j, s) in bl.code.iter().enumerate() {
                    if let Some(v) = s.target() {
                        if matches!(s, St::Set(RAX, X::Junk)) {
                            junk.insert(defs.len());
                        }
                        ids.insert((i, j), defs.len());
                        defs.push(v);
                    }
                }
            }
            let n = self.blocks.len();
            let mut ins: Vec<Vec<BTreeSet<usize>>> = vec![vec![BTreeSet::new(); regs]; n];
            (0..regs).for_each(|v| {
                ins[0][v].insert(v);
            });
            let mut again = true;
            while again {
                again = false;
                for i in 0..n {
                    let mut out = ins[i].clone();
                    for (j, s) in self.blocks[i].code.iter().enumerate() {
                        if let Some(v) = s.target() {
                            out[v] = BTreeSet::from([ids[&(i, j)]]);
                        }
                    }
                    for s in self.blocks[i].end.next() {
                        for v in 0..regs {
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
                    let last = self.blocks[i].code.iter().rposition(|s| matches!(s, St::Set(RAX, _)));
                    nothing |= match last {
                        Some(j) => junk.contains(&ids[&(i, j)]),
                        None => ins[i][RAX].iter().any(|d| junk.contains(d)),
                    };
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
            let mut partial: Vec<(usize, usize)> = vec![];
            if self.lenient {
                let unset = |d: usize, blocks: &[Block]| {
                    let known = ARGS.contains(&d) || self.more.iter().any(|m| m.0 == d);
                    d < regs && !known
                        || ids.iter().any(|(at, n)| *n == d && matches!(blocks[at.0].code[at.1], St::Set(_, X::Junk)))
                };
                for i in 0..n {
                    let mut now = ins[i].clone();
                    for j in 0..self.blocks[i].code.len() {
                        let Some(v) = self.blocks[i].code[j].target() else { continue };
                        let open = now[v].iter().any(|d| unset(*d, &self.blocks));
                        if let St::Set(_, X::Bin(Op::Or, 64, old, _)) = &mut self.blocks[i].code[j] {
                            if open && matches!(&**old, X::Bin(Op::And, 64, a, _) if **a == X::V(v)) {
                                **old = k(0, 64);
                                partial.push((i, j));
                            }
                        }
                        now[v] = BTreeSet::from([ids[&(i, j)]]);
                    }
                }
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
                        if let St::Set(v, _) | St::Call(v, ..) = &mut self.blocks[i].code[j] {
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
            self.dirty = partial.iter().filter_map(|(i, j)| self.blocks[*i].code[*j].target()).collect();
            self.width = vec![64; defs.len()];
            let mut used = HashSet::new();
            for bl in &self.blocks {
                used.extend(bl.code.iter().flat_map(|s| s.exprs()).chain(bl.end.expr()).flat_map(vars));
            }
            for r in 0..regs {
                let v = find(&mut up, r);
                if v == r && used.contains(&v) {
                    match ARGS.iter().position(|a| *a == r) {
                        Some(k) => self.args[k] = Some(v),
                        None => match self.more.iter().find(|m| m.0 == r) {
                            Some(m) => self.args[m.1] = Some(v),
                            None => self.stray.push(v),
                        },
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
                if let Some(v) = s.target() {
                    *defs.entry(v).or_default() += 1;
                }
            }
            for v in bl.code.iter().flat_map(|s| s.exprs()).chain(bl.end.expr()).flat_map(vars) {
                *uses.entry(v).or_default() += 1;
            }
        }
        // An argument is set on entry; so is a register nobody set, to who knows what.
        for v in self.args.iter().flatten().chain(&self.stray) {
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
            self.divisions();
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

    /// Undoes the compiler's way of dividing signed numbers, and finds remainders.
    fn divisions(&mut self) {
        for i in 0..self.blocks.len() {
            // What each variable holds at this point, as long as nothing in it was changed.
            let mut now: HashMap<Var, X> = HashMap::new();
            let n = self.blocks[i].code.len();
            for j in 0..=n {
                let bl = &mut self.blocks[i];
                let all = if j < n { bl.code[j].exprs_mut() } else { bl.end.expr_mut().into_iter().collect() };
                for x in all {
                    *x = map(x.clone(), &mut |x| divided(&x, &now).unwrap_or(x));
                }
                let Some(s) = bl.code.get(j) else { break };
                if let Some(v) = s.target() {
                    now.retain(|u, x| *u != v && !vars(x).contains(&v));
                }
                match s {
                    St::Set(v, x) if !vars(x).contains(v) => drop(now.insert(*v, x.clone())),
                    St::Store(..) | St::Call(..) => now.retain(|_, x| !loads(x)),
                    _ => {}
                }
            }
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
                St::Call(u, ..) => broken |= memory || reads.contains(u),
                St::Zero(_) => {}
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
                X::K(..) | X::G(_) | X::Junk => {}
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
                match s {
                    St::Set(v, x) => fits[*v] = fits[*v].max(bits(x)),
                    St::Call(v, ..) => fits[*v] = 64,
                    _ => {}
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
        X::G(_) | X::Junk => 64,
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
            // A division that needs only its own width: `(uint32_t)((uint64_t)a / b)`.
            X::Bin(o @ (Udiv | Urem | Sdiv | Srem), _, a, c)
                if matches!((&*a, &*c), (X::Ext(p, f, ..), X::Ext(q, g, ..))
                    if *p == matches!(o, Sdiv | Srem) && p == q && *f == w && *g == w) =>
            {
                let (X::Ext(_, _, _, a), X::Ext(_, _, _, c)) = (*a, *c) else { unreachable!() };
                X::Bin(o, w, a, c)
            }
            // The second byte of two that were put together.
            X::Bin(Shr, z, a, c) if w == 8 && matches!(*c, X::K(8, _)) => match *a {
                X::Bin(Or, _, l, h) => {
                    let part = |x: Box<X>| s(X::Trunc(8, b(s(X::Bin(Shr, z, x, c.clone())))));
                    s(bin(Or, 8, part(l), part(h)))
                }
                X::Ext(_, 16, _, a) => s(X::Trunc(8, b(s(X::Bin(Shr, 16, a, c))))),
                X::Bin(Shl, _, a, n) if *n == *c => s(X::Trunc(8, a)),
                a => X::Trunc(8, b(X::Bin(Shr, z, b(a), c))),
            },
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
    if matches!(o, Add | Mul | MulHi | And | Or | Xor) && matches!(a, X::K(..)) {
        return fold(o, w, c, a, width);
    }
    let all = k(u64::MAX, w);
    match (o, a, c) {
        (Add | Sub | Or | Xor | Shl | Shr | Sar, a, X::K(0, _)) => a,
        (Mul, _, X::K(0, _)) | (And, _, X::K(0, _)) => k(0, w),
        (Mul, a, X::K(1, _)) => a,
        (And, a, c) if c == all => a,
        (Add, X::G(0), X::K(n, _)) => X::G(n as u32),
        (Shr, X::Ext(false, f, ..), X::K(n, _)) if n >= f as u64 => k(0, w),
        // rdx:rax after `cdq` is just rax with its sign.
        (Or, X::Bin(Shl, _, h, n), X::Ext(false, f, t, x))
            if matches!((&*h, &*n), (X::Ext(false, g, _, y), X::K(z, _)) if *g == f && *z == f as u64
                && matches!(&**y, X::Bin(Sar, _, y, q) if *y == x && matches!(**q, X::K(q, _) if q + 1 == f as u64))) =>
        {
            X::Ext(true, f, t, x)
        }
        // The same trick for 64-bit numbers.
        (Shr, X::Bin(MulHi, _, x, m), X::K(n, _)) if matches!(*m, X::K(..)) && n < 63 => {
            let X::K(m, _) = *m else { unreachable!() };
            let p = 1u128 << (64 + n);
            let d = p.div_ceil((m as u128).max(1));
            if d > 1 && d < 1 << 64 && d * m as u128 - p <= 1u128 << n {
                bin(Udiv, 64, *x, k(d as u64, 64))
            } else {
                bin(Shr, w, bin(MulHi, 64, *x, k(m, 64)), k(n, 32))
            }
        }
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
        (Add, a, X::Bin(Mul, _, x, n)) if a == *x && matches!(*n, X::K(..)) => {
            let X::K(n, _) = *n else { unreachable!() };
            bin(Mul, w, a, k(n.wrapping_add(1), w))
        }
        (Add, a, X::Bin(Sub, _, z, c)) if *z == k(0, w) => bin(Sub, w, a, *c),
        // x - x * 8  ->  x * -7, and (x * -7) + y  ->  y - x * 7
        (Sub, a, X::Bin(Mul, _, x, n)) if a == *x && matches!(*n, X::K(..)) => {
            let X::K(n, _) = *n else { unreachable!() };
            bin(Mul, w, a, k(1u64.wrapping_sub(n), w))
        }
        (Add, X::Bin(Mul, _, x, n), c) if matches!(*n, X::K(n, _) if sext(n, w) < 0 && sext(n, w) > -4096) => {
            let X::K(n, _) = *n else { unreachable!() };
            bin(Sub, w, c, bin(Mul, w, *x, k(n.wrapping_neg(), w)))
        }
        // (x + (x < 0 ? 3 : 0)) >> 2  ->  x / 4, in the ways compilers write it
        (Sar, X::Sel(_, q, x, y), X::K(n, _))
            if n < w as u64
                && *q == X::Cmp(Cc::Sge, w, x.clone(), b(k(0, w)))
                && *y == bin(Add, w, X::clone(&x), k((1u64 << n) - 1, w)) =>
        {
            bin(Sdiv, w, *x, k(1u64 << n, w))
        }
        (Sar, X::Bin(Add, _, x, y), X::K(1, _))
            if *y == bin(Shr, w, X::clone(&x), k(w as u64 - 1, 32))
                || *x == bin(Shr, w, X::clone(&y), k(w as u64 - 1, 32)) =>
        {
            let x = if matches!(&*y, X::Bin(Shr, _, a, _) if *a == x) { x } else { y };
            bin(Sdiv, w, *x, k(2, w))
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

/// `now` says what the variables hold.
fn divided(x: &X, now: &HashMap<Var, X>) -> Option<X> {
    use Op::*;
    let open = |x: &X| match x {
        X::V(v) => now.get(v).cloned().unwrap_or(x.clone()),
        x => x.clone(),
    };
    let num = |x: &X| if let X::K(v, _) = x { Some(*v) } else { None };
    match x {
        // a - a / b * b
        X::Bin(Sub, w, a, m) => {
            let X::Bin(Mul, _, q, d) = open(m) else { return None };
            match (open(&q), *d) {
                (X::Bin(o @ (Udiv | Sdiv), _, top, by), X::K(d, _)) if top == *a && num(&by) == Some(d) => {
                    let rem = if o == Udiv { Urem } else { Srem };
                    Some(bin(rem, *w, *top, k(d, *w)))
                }
                _ => None,
            }
        }
        // The same for unsigned numbers when the multiplier needs 33 bits:
        // ((x - q) >> 1) + q, moved right, where q is the high half of the product.
        X::Bin(Shr, 32, sum, n) => {
            let (X::Bin(Add, 32, a, c), Some(n)) = (open(sum), num(n)) else { return None };
            let try_ = |half: &X, q: &X| {
                let X::Bin(Shr, 32, rest, one) = open(half) else { return None };
                let X::Bin(Sub, 32, x, r) = open(&rest) else { return None };
                let X::Trunc(32, h) = open(q) else { return None };
                let X::Bin(Shr, 64, p, by) = open(&h) else { return None };
                let X::Bin(Mul, 64, y, m) = open(&p) else { return None };
                let (X::Ext(false, 32, 64, y), Some(m)) = (open(&y), num(&m)) else { return None };
                let fits =
                    num(&one) == Some(1) && num(&by) == Some(32) && *y == *x && (*r == *q || open(&r) == open(q));
                (fits && m >> 32 == 0 && n < 31).then_some((*x, m as u128 + (1 << 32)))
            };
            let (x, m) = try_(&a, &c).or_else(|| try_(&c, &a))?;
            let d = unsigned_divisor(m, 33 + n)?;
            Some(bin(Udiv, 32, x, k(d, 32)))
        }
        // The high half of a product, moved right, plus 1 when the number is negative.
        X::Bin(Add, 32, a, c) => signed_quotient(a, c, &open).or_else(|| signed_quotient(c, a, &open)),
        _ => None,
    }
}

/// `x * m >> p` is `x / d` for every 32-bit `x` when 0 <= m * d - 2^p <= 2^(p - 32).
fn unsigned_divisor(m: u128, p: u64) -> Option<u64> {
    let all = 1u128 << p;
    let d = all.div_ceil(m);
    (d > 1 && d < 1 << 32 && m * d - all <= all >> 32).then_some(d as u64)
}

fn signed_quotient(shifted: &X, sign: &X, open: &dyn Fn(&X) -> X) -> Option<X> {
    use Op::*;
    let (high, more) = match open(shifted) {
        X::Bin(Sar, 32, h, n) => (*h, if let X::K(n, _) = *n { n } else { return None }),
        h => (h, 0),
    };
    // `product >> 32` as a 32-bit number: gives the number and the multiplier.
    let half = |x: &X| -> Option<(X, i64)> {
        let X::Trunc(32, x) = open(x) else { return None };
        let X::Bin(Shr, 64, p, n) = open(&x) else { return None };
        product(&p, open).filter(|_| *n == k(32, 32))
    };
    let (x, m, same_sign) = match half(&high) {
        Some((x, m)) => {
            let (X::Trunc(32, s), top) = (open(sign), k(63, 32)) else { return None };
            let X::Bin(Shr, 64, p, n) = open(&s) else { return None };
            (x.clone(), m, *n == top && product(&p, open) == Some((x, m)))
        }
        // A multiplier above 2^31 is written as `m - 2^32`, and the number is added back.
        None => {
            let X::Bin(Add, 32, a, c) = open(&high) else { return None };
            let (one, other) = if let Some(h) = half(&a) { (h, *c) } else { (half(&c)?, *a) };
            let X::Bin(Shr, 32, s, n) = open(sign) else { return None };
            let good = other == one.0 && one.1 < 0 && *n == k(31, 32) && (*s == high || open(&s) == open(&high));
            (one.0, one.1 + (1 << 32), good)
        }
    };
    if !same_sign || m == 0 || more > 30 {
        return None;
    }
    // Right for every number of 32 bits when 0 < m * d - 2^p <= 2^(p - 31).
    let (size, p) = (m.unsigned_abs() as u128, 1u128 << (32 + more));
    let d = p.div_ceil(size);
    let extra = size * d - p;
    if !(2..1 << 31).contains(&d) || extra == 0 || extra > p >> 31 || size >> 32 != 0 {
        return None;
    }
    let q = bin(Sdiv, 32, x, k(d as u64, 32));
    Some(if m < 0 { bin(Sub, 32, k(0, 32), q) } else { q })
}

/// A sign-extended 32-bit number times a constant.
fn product(p: &X, open: &dyn Fn(&X) -> X) -> Option<(X, i64)> {
    let X::Bin(Op::Mul, 64, x, m) = open(p) else { return None };
    match (open(&x), *m) {
        // A variable that holds the widened number stands for it.
        (X::Ext(true, 32, 64, _), X::K(m, _)) if matches!(*x, X::V(_)) => Some((X::Trunc(32, x), m as i64)),
        (X::Ext(true, 32, 64, x), X::K(m, _)) => Some((*x, m as i64)),
        _ => None,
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
                Mul | MulHi => Add,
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
            if let St::Call(_, _, a) = &bl.code[j] {
                for n in 1..a.len() {
                    let mut g = f.clone();
                    if let St::Call(_, _, a) = &mut g.blocks[i].code[j] {
                        a.swap(n - 1, n);
                    }
                    out.push((format!("arguments {n} and {} of a call were swapped", n + 1), g));
                }
            }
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

    /// The same for signed numbers, where the rule is a different one.
    #[test]
    fn signed_division_by_a_constant() {
        let (mut turned, mut left) = (0, 0);
        for d in (2..3000i64).chain([10_000, 100_000, 1_000_000, 86_400, 146_097]) {
            for more in 0..12u64 {
                for nudge in 0..3i64 {
                    let m = ((1i128 << (32 + more)) / d as i128) as i64 + nudge;
                    if m >= 1 << 32 {
                        continue;
                    }
                    let small = if m >= 1 << 31 { m - (1 << 32) } else { m };
                    let x = X::V(0);
                    let p = bin(Op::Mul, 64, X::Ext(true, 32, 64, b(x.clone())), k(small as u64, 64));
                    let mut high = X::Trunc(32, b(bin(Op::Shr, 64, p.clone(), k(32, 32))));
                    let mut sign = X::Trunc(32, b(bin(Op::Shr, 64, p, k(63, 32))));
                    if small < 0 {
                        high = bin(Op::Add, 32, high, x);
                        sign = bin(Op::Shr, 32, high.clone(), k(31, 32));
                    }
                    let q = bin(Op::Add, 32, bin(Op::Sar, 32, high, k(more, 32)), sign);
                    let Some(X::Bin(Op::Sdiv, 32, _, by)) = divided(&q, &HashMap::new()) else {
                        left += 1;
                        continue;
                    };
                    let X::K(by, _) = *by else { panic!("not by a constant") };
                    turned += 1;
                    let by = by as i64;
                    let near = i32::MAX as i64 / by * by;
                    for x in [0, 1, by - 1, by, by + 1, near - 1, near, i32::MAX as i64, i32::MAX as i64 / 3] {
                        for x in [x, -x, -x - 1].into_iter().filter(|x| i32::try_from(*x).is_ok()) {
                            let machine = ((x * m) >> (32 + more)) + (x < 0) as i64;
                            assert_eq!(machine, x / by, "x = {x}, m = {m}, more = {more}, d = {by}");
                        }
                    }
                }
            }
        }
        assert!(turned > 2000 && left > 2000, "{turned} turned, {left} left");
    }

    #[test]
    fn division_with_a_33_bit_multiplier() {
        let mut turned = 0;
        for d in 2..20_000u64 {
            let more = d.ilog2() as u64;
            for nudge in 0..2 {
                let Some(m) = ((1u128 << (33 + more)).div_ceil(d as u128) as u64 + nudge).checked_sub(1 << 32) else {
                    continue;
                };
                if m >> 32 != 0 {
                    continue;
                }
                let x = X::V(0);
                let p = bin(Op::Mul, 64, X::Ext(false, 32, 64, b(x.clone())), k(m, 64));
                let q = X::Trunc(32, b(bin(Op::Shr, 64, p, k(32, 32))));
                let half = bin(Op::Shr, 32, bin(Op::Sub, 32, x, q.clone()), k(1, 32));
                let all = bin(Op::Shr, 32, bin(Op::Add, 32, half, q), k(more, 32));
                let Some(X::Bin(Op::Udiv, 32, _, by)) = divided(&all, &HashMap::new()) else { continue };
                let X::K(by, _) = *by else { panic!("not by a constant") };
                turned += 1;
                let near = u32::MAX as u64 / by * by;
                for x in [0, 1, by - 1, by, by + 1, near - 1, near, u32::MAX as u64, u32::MAX as u64 / 3] {
                    let q = (x * m) >> 32;
                    assert_eq!((((x - q) >> 1) + q) >> more, x / by, "x = {x}, m = {m}, more = {more}, d = {by}");
                }
            }
        }
        assert!(turned > 5000, "only {turned}");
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
