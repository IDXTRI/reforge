//! Runs an old and a new version of one function on many inputs and compares them.
//! This half lives in its own process (`reforge worker`), so a crash or an endless loop
//! in the code under test cannot take the tool down.

use crate::cast::{IntTy, Ty};
use crate::contract::{Kind, Param};
use serde::{Deserialize, Serialize};
use std::ffi::{c_char, c_void, CString};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Old {
    /// Three builds of the same C: checked, plain with branch counts, and optimised.
    Builds { checked: String, plain: String, fast: String, index: usize },
    /// Machine code inside an exe, at this offset, with the runtime from a helper DLL.
    Exe { path: String, rva: u32, runtime: String },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum New {
    /// Rust built with our wrapper; the function's exported name.
    Rust {
        dll: String,
        symbol: String,
    },
    /// C built the same way as `Old::Builds`.
    C {
        checked: String,
        plain: String,
        index: usize,
    },
    None,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Job {
    pub old: Old,
    pub new: New,
    pub params: Vec<Param>,
    pub ret: Ty,
    /// Numbers that appear in the code: good places to look for trouble.
    pub hints: Vec<i128>,
    pub seed: u64,
    pub cases: u32,
    pub millis: u64,
    /// How long one call of the new version may take.
    pub patience: u64,
    pub stop_at_first: bool,
    /// Do not show the new version inputs that the old one does not define.
    pub defined_only: bool,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Found {
    pub input: String,
    pub old: String,
    pub new: String,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Undefined {
    pub what: String,
    pub count: u32,
    pub input: String,
    /// What the new version did on such inputs.
    pub stopped: u32,
    pub returned: u32,
    pub message: String,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Outcome {
    pub tried: u32,
    pub agreed: u32,
    pub undefined: Vec<Undefined>,
    pub too_slow: u32,
    pub leaks: u32,
    pub leak_input: String,
    pub branches: u32,
    pub branches_hit: u32,
    pub differs: Option<Found>,
    pub error: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
enum Arg {
    Num(i128),
    Buf(Option<Vec<u8>>),
}
type Case = Vec<Arg>;

// ---------------------------------------------------------------- Windows

#[link(name = "kernel32")]
extern "system" {
    fn LoadLibraryExW(name: *const u16, file: *mut c_void, flags: u32) -> *mut c_void;
    fn GetProcAddress(lib: *mut c_void, name: *const c_char) -> *mut c_void;
    fn VirtualAlloc(at: *mut c_void, size: usize, kind: u32, protect: u32) -> *mut c_void;
    fn SetErrorMode(mode: u32) -> u32;
}

fn load(path: &str, flags: u32) -> Result<*mut c_void, String> {
    let w: Vec<u16> = path.replace('/', "\\").encode_utf16().chain([0]).collect();
    let h = unsafe { LoadLibraryExW(w.as_ptr(), std::ptr::null_mut(), flags) };
    if h.is_null() {
        Err(format!("cannot load {path}: {}", std::io::Error::last_os_error()))
    } else {
        Ok(h)
    }
}

fn symbol(lib: *mut c_void, name: &str) -> Result<*mut c_void, String> {
    let n = CString::new(name).unwrap();
    let p = unsafe { GetProcAddress(lib, n.as_ptr()) };
    if p.is_null() {
        Err(format!("{name} is missing from the test build"))
    } else {
        Ok(p)
    }
}

#[repr(C)]
#[derive(Default, Clone, Debug)]
struct Report {
    code: u32,
    trap: u32,
    addr: u64,
    heap: u32,
    write: u32,
    leaks: u32,
}
type Call = unsafe extern "C" fn(*mut c_void, *const u64, i64, i32, i32, *mut Report) -> u64;

struct Lib {
    call: Call,
    func: *mut c_void,
    lib: *mut c_void,
}

impl Lib {
    fn c(path: &str, index: usize) -> Result<Lib, String> {
        let lib = load(path, 0)?;
        unsafe {
            let table: extern "C" fn() -> *const *mut c_void = std::mem::transmute(symbol(lib, "rf_table")?);
            Ok(Lib {
                call: std::mem::transmute::<*mut c_void, Call>(symbol(lib, "rf_call")?),
                func: *table().add(index),
                lib,
            })
        }
    }
    fn branches(&self) -> (u32, u32) {
        let Ok(f) = symbol(self.lib, "rf_branches") else { return (0, 0) };
        let f: extern "C" fn(*mut c_void, *mut u32) -> u32 = unsafe { std::mem::transmute(f) };
        let mut hit = 0;
        (f(self.func, &mut hit), hit)
    }
    fn fresh(&self) -> bool {
        let Ok(f) = symbol(self.lib, "rf_fresh") else { return false };
        let f: extern "C" fn() -> u32 = unsafe { std::mem::transmute(f) };
        f() > 0
    }
}

const PAGE: usize = 4096;
const ROOM: usize = 16 * PAGE;
/// Reserved, never usable memory on each side of a buffer: more than any 32-bit index
/// into 8-byte elements can jump over. Reserving address space costs no real memory.
const MOAT: usize = 36 << 30;

/// One buffer argument, with memory that must not be touched on both sides.
struct Arena(*mut u8);

impl Arena {
    fn new() -> Arena {
        unsafe {
            let b = VirtualAlloc(std::ptr::null_mut(), ROOM + 2 * MOAT, 0x2000, 1) as *mut u8;
            assert!(!b.is_null(), "cannot reserve address space");
            let room = VirtualAlloc(b.add(MOAT) as _, ROOM, 0x1000, 4);
            assert!(!room.is_null(), "cannot get memory for a buffer");
            Arena(b)
        }
    }
    fn put(&self, data: &[u8], start: bool) -> *mut u8 {
        unsafe {
            let p = if start { self.0.add(MOAT) } else { self.0.add(MOAT + ROOM - data.len()) };
            std::ptr::copy_nonoverlapping(data.as_ptr(), p, data.len());
            p
        }
    }
    fn holds(&self, a: u64) -> bool {
        (self.0 as u64..self.0 as u64 + (ROOM + 2 * MOAT) as u64).contains(&a)
    }
}

/// What a call did: its result and everything it wrote.
#[derive(Clone, Debug, PartialEq)]
struct Seen {
    ret: Option<i128>,
    bufs: Vec<Vec<i128>>,
}

enum Ran {
    Fine(Seen, u32),
    Trap(String),
    Slow,
}

struct Rig {
    job: Job,
    checked: Lib,
    plain: Option<Lib>,
    fast: Option<Lib>,
    new: Option<Lib>,
    arenas: Vec<Arena>,
}

fn trap_name(n: u32) -> &'static str {
    match n {
        0 => "a sum that does not fit (signed overflow)",
        3 => "a division by zero, or one that does not fit",
        10 => "a value that is not valid for its type",
        11 => "the end of the function without a `return`",
        12 => "a product that does not fit (signed overflow)",
        13 => "a negation that does not fit (signed overflow)",
        18 => "an index outside the array",
        19 => "a pointer that moves outside its memory",
        20 => "a shift by too many bits, or out of the top",
        21 => "a difference that does not fit (signed overflow)",
        22 => "a NULL or badly aligned pointer",
        _ => "undefined behaviour",
    }
}

fn get(b: &[u8], at: usize, t: &Ty) -> i128 {
    match t {
        Ty::Int(i) => {
            let n = i.bits as usize / 8;
            let mut v = [0u8; 16];
            v[..n].copy_from_slice(&b[at..at + n]);
            i.wrap(i128::from_le_bytes(v))
        }
        _ => b[at] as i128,
    }
}

fn set(b: &mut [u8], at: usize, t: &Ty, v: i128) {
    let n = t.int().map_or(1, |i| i.bits as usize / 8);
    b[at..at + n].copy_from_slice(&v.to_le_bytes()[..n]);
}

impl Rig {
    fn length(&self, c: &Case, i: usize) -> usize {
        let Kind::Buf { len, size, .. } = &self.job.params[i].kind else { return 0 };
        let n: i128 = len
            .0
            .iter()
            .map(|(k, ps)| {
                k * ps
                    .iter()
                    .map(|p| match &c[*p] {
                        Arg::Num(v) => (*v).clamp(0, 1 << 20),
                        Arg::Buf(Some(b)) => b.len() as i128 - 1,
                        Arg::Buf(None) => 0,
                    })
                    .product::<i128>()
            })
            .sum();
        (n.max(0) as usize).min(ROOM / size)
    }

    /// Makes every buffer exactly as long as the contract says.
    fn fit(&self, c: &mut Case) {
        for i in 0..c.len() {
            if let Kind::Buf { size, .. } = self.job.params[i].kind {
                let n = self.length(c, i) * size;
                if let Arg::Buf(Some(b)) = &mut c[i] {
                    b.resize(n, 0);
                }
            }
        }
    }

    fn run(&self, lib: &Lib, c: &Case, start: bool, new: bool) -> Ran {
        let mut args = [0u64; 12];
        let mut lens = [0usize; 12];
        let mut ptrs = vec![std::ptr::null_mut(); c.len()];
        for (i, a) in c.iter().enumerate() {
            match a {
                Arg::Num(v) => args[i] = *v as u64,
                Arg::Buf(None) => {}
                Arg::Buf(Some(b)) => {
                    ptrs[i] = self.arenas[i].put(b, start);
                    args[i] = ptrs[i] as u64;
                    lens[i] = match &self.job.params[i].kind {
                        Kind::Buf { size, .. } => b.len() / size,
                        _ => b.len(),
                    };
                }
            }
        }
        let mut r = Report::default();
        let mut msg = [0u8; 400];
        let mut ret = 0u64;
        let fill = if start { 0x00 } else { 0xAA };
        let wrapped = new && matches!(self.job.new, New::Rust { .. });
        let v = unsafe {
            if wrapped {
                let mut a = [0u64; 12];
                a[0] = args.as_ptr() as u64;
                a[1] = lens.as_ptr() as u64;
                a[2] = &mut ret as *mut u64 as u64;
                a[3] = msg.as_mut_ptr() as u64;
                a[4] = msg.len() as u64;
                let said = (lib.call)(lib.func, a.as_ptr(), i64::MAX, 0, 0, &mut r);
                if r.code == 0 && said > 0 {
                    return Ran::Trap(String::from_utf8_lossy(&msg[..said as usize]).into_owned());
                }
                ret
            } else {
                (lib.call)(lib.func, args.as_ptr(), 3_000_000, start as i32, fill, &mut r)
            }
        };
        if r.code != 0 {
            return match r.code {
                0xE0000002 | 0xE0000004 => Ran::Slow,
                0xE0000001 => Ran::Trap("memory that is freed twice".into()),
                0xE0000003 => Ran::Trap("freeing something that did not come from malloc".into()),
                0xC00000FD => Ran::Trap("a call chain so deep that the stack runs out".into()),
                0xC0000094 | 0xC0000095 => Ran::Trap(trap_name(3).into()),
                0xC000001D => Ran::Trap(trap_name(r.trap).into()),
                0xC0000005 => Ran::Trap(self.touched(&r, &ptrs)),
                c => Ran::Trap(format!("a crash (code {c:08x})")),
            };
        }
        let out = match &self.job.ret {
            Ty::Void => None,
            Ty::Int(i) => Some(i.wrap(v as i128)),
            _ => Some((v & 0xff) as i128),
        };
        let mut bufs = vec![];
        for (i, a) in c.iter().enumerate() {
            let Arg::Buf(Some(b)) = a else { continue };
            let now = unsafe { std::slice::from_raw_parts(ptrs[i], b.len()) };
            bufs.push(self.values(i, now));
        }
        Ran::Fine(Seen { ret: out, bufs }, r.leaks)
    }

    fn values(&self, i: usize, b: &[u8]) -> Vec<i128> {
        match &self.job.params[i].kind {
            Kind::Buf { size, leaves, .. } => {
                b.chunks_exact(*size).flat_map(|e| leaves.iter().map(|l| get(e, l.at, &l.ty))).collect()
            }
            _ => b.iter().map(|x| *x as i128).collect(),
        }
    }

    fn touched(&self, r: &Report, ptrs: &[*mut u8]) -> String {
        let verb = if r.write == 1 { "writing" } else { "reading" };
        match r.heap {
            1 => return format!("{verb} past the end of memory from malloc"),
            2 => return format!("{verb} before the start of memory from malloc"),
            3 => return format!("{verb} memory that was already freed"),
            _ => {}
        }
        for (i, a) in self.arenas.iter().enumerate() {
            if a.holds(r.addr) && !ptrs[i].is_null() {
                let side = if r.addr < ptrs[i] as u64 { "before the start of" } else { "past the end of" };
                return format!("{verb} {side} `{}`", self.job.params[i].name);
            }
        }
        if r.addr < 65536 {
            return format!("{verb} through a NULL pointer");
        }
        format!("{verb} memory it does not own")
    }

    /// The old version's answer, or why this input proves nothing.
    fn old(&self, c: &Case) -> Ran {
        let first = self.run(&self.checked, c, false, false);
        let Ran::Fine(a, leaks) = &first else { return first };
        // Again with the buffers against the other wall and different leftovers in memory.
        let again = match &self.plain {
            Some(p) => self.run(p, c, true, false),
            None => self.run(&self.checked, c, true, false),
        };
        match again {
            Ran::Fine(b, _) if b == *a => {}
            Ran::Fine(..) => return Ran::Trap("using a variable or memory that was never set".into()),
            other => return other,
        }
        if let Some(f) = &self.fast {
            match self.run(f, c, false, false) {
                Ran::Fine(b, _) if b == *a => {}
                _ => return Ran::Trap("an answer that changes with the compiler's optimisation level".into()),
            }
        }
        Ran::Fine(a.clone(), *leaks)
    }

    // ------------------------------------------------------------ words

    fn num(&self, v: i128, t: &Ty, text: bool) -> String {
        match t {
            Ty::Bool => (v != 0).to_string(),
            Ty::Int(IntTy { bits: 8, .. }) if text && (32..127).contains(&v) => format!("'{}'", v as u8 as char),
            Ty::Int(i) if *i == IntTy::new(32, false) && v > 0xffff => format!("0x{v:x}"),
            _ => v.to_string(),
        }
    }

    fn words(&self, vals: &[i128], i: usize) -> String {
        match &self.job.params[i].kind {
            Kind::Text { .. } => {
                let b: Vec<u8> = vals.iter().take_while(|v| **v != 0).map(|v| *v as u8).collect();
                format!("\"{}\"", b.iter().map(|b| std::ascii::escape_default(*b).to_string()).collect::<String>())
            }
            Kind::Buf { leaves, .. } => {
                let one = |e: &[i128]| match leaves.as_slice() {
                    [l] => self.num(e[0], &l.ty, false),
                    _ => {
                        let mut out: Vec<String> = vec![];
                        let mut k = 0;
                        while k < e.len() {
                            let base = leaves[k].name.split('[').next().unwrap();
                            let n = leaves[k..].iter().take_while(|l| l.name.split('[').next() == Some(base)).count();
                            let v: Vec<_> = (k..k + n).map(|j| self.num(e[j], &leaves[j].ty, false)).collect();
                            out.push(if leaves[k].name.contains('[') {
                                format!("{base}: [{}]", v.join(", "))
                            } else {
                                format!("{base}: {}", v.join(", "))
                            });
                            k += n;
                        }
                        format!("{{ {} }}", out.join(", "))
                    }
                };
                let e: Vec<_> = vals.chunks(leaves.len().max(1)).map(one).collect();
                let more = if e.len() > 24 { format!(", ... {} in all", e.len()) } else { String::new() };
                format!("[{}{more}]", e.iter().take(24).cloned().collect::<Vec<_>>().join(", "))
            }
            Kind::Num { ty, .. } => self.num(vals[0], ty, true),
        }
    }

    fn show(&self, c: &Case) -> String {
        let v: Vec<_> = c
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let n = &self.job.params[i].name;
                match a {
                    Arg::Num(v) => format!("{n} = {}", self.words(&[*v], i)),
                    Arg::Buf(None) => format!("{n} = NULL"),
                    Arg::Buf(Some(b)) => format!("{n} = {}", self.words(&self.values(i, b), i)),
                }
            })
            .collect();
        if v.is_empty() {
            "(no input)".into()
        } else {
            v.join(", ")
        }
    }

    /// The result, plus only those buffers where the two sides disagree.
    fn say(&self, c: &Case, s: &Seen, other: Option<&Seen>) -> String {
        let mut out = vec![];
        if let Some(r) = s.ret {
            if other.is_none_or(|o| o.ret != s.ret || o.bufs == s.bufs) {
                out.push(format!("returns {}", self.num(r, &self.job.ret, false)));
            }
        }
        let bufs = c.iter().enumerate().filter(|(_, a)| matches!(a, Arg::Buf(Some(_))));
        for (k, (i, _)) in bufs.enumerate() {
            if other.is_none_or(|o| o.bufs[k] != s.bufs[k]) {
                out.push(format!("{} = {}", self.job.params[i].name, self.words(&s.bufs[k], i)));
            }
        }
        out.join(", ")
    }
}

// ---------------------------------------------------------------- inputs

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 11) % n.max(1)
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.below(100) < pct
    }
    fn pick<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.below(v.len() as u64) as usize]
    }
    fn number(&mut self, t: &Ty, lo: i128, hi: i128, hints: &[i128]) -> i128 {
        let Some(i) = t.int() else { return self.below(2) as i128 };
        for _ in 0..8 {
            let v = match self.below(20) {
                0..=4 => self.below(20) as i128 - 3,
                5..=7 => self.pick(&[i.min(), i.max(), 0, 1, -1, i.min() + 1, i.max() - 1, lo, hi]),
                8..=11 if !hints.is_empty() => self.pick(hints) + self.below(3) as i128 - 1,
                12..=14 => {
                    let p = 1i128 << self.below(i.bits as u64);
                    (p + self.below(3) as i128 - 1) * if self.chance(50) { -1 } else { 1 }
                }
                15..=16 if hi - lo < 1 << 32 => lo + self.below((hi - lo + 1) as u64) as i128,
                _ => i.wrap(self.next() as i128),
            };
            if (lo..=hi).contains(&v) {
                return v;
            }
        }
        let span = (hi - lo + 1).min(1 << 62) as u64;
        lo + self.below(span) as i128
    }
    fn text(&mut self, hints: &[i128]) -> Vec<u8> {
        // Rarely, longer than an 8-bit index can count.
        let n = if self.chance(2) { 100 + self.below(300) } else { self.pick(&[0, 1, 2, 3, 5, 8, 13, 24]) } as usize;
        let style = self.below(6);
        let chars: Vec<u8> = hints.iter().filter(|h| (1..256).contains(*h)).map(|h| *h as u8).collect();
        let mut v: Vec<u8> = (0..n)
            .map(|k| match style {
                0 => self.pick(b"0123456789"),
                1 => self.pick(b"ab"),
                2 => self.pick(b"the quick brown fox\t\n  "),
                3 if !chars.is_empty() => self.pick(&chars),
                4 => 1 + self.below(255) as u8,
                _ if k == 0 => self.pick(b" -+az09AZ"),
                _ => self.pick(b"0123456789abzABZ -+.,"),
            })
            .collect();
        if style == 0 && self.chance(50) {
            v.insert(0, self.pick(b"-+ \t"));
        }
        if self.chance(15) {
            let back: Vec<u8> = v.iter().rev().copied().collect();
            v.extend(back);
        }
        v
    }
}

impl Rig {
    fn is_length(&self, i: usize) -> bool {
        self.job
            .params
            .iter()
            .any(|p| matches!(&p.kind, Kind::Buf { len, .. } if len.0.iter().any(|t| t.1.contains(&i))))
    }

    fn make(&self, r: &mut Rng) -> Case {
        let ps = &self.job.params;
        let mut c: Case = vec![];
        for (i, p) in ps.iter().enumerate() {
            c.push(match &p.kind {
                Kind::Num { ty, lo, hi } if self.is_length(i) => {
                    let v = match r.below(20) {
                        0 if *lo < 0 => r.pick(&[-1, *lo]),
                        1 => r.number(ty, *lo, (*hi).min(300), &self.job.hints),
                        // Now and then long enough that an 8-bit index or a small sum gives itself away.
                        2 if r.chance(40) => 256 + r.below(500) as i128,
                        2..=10 => r.below(7) as i128,
                        _ => r.below(33) as i128,
                    };
                    Arg::Num(v.clamp(*lo, *hi))
                }
                Kind::Num { ty, lo, hi } => Arg::Num(r.number(ty, *lo, *hi, &self.job.hints)),
                Kind::Text { null, .. } => {
                    if *null && r.chance(3) {
                        Arg::Buf(None)
                    } else {
                        // Often close to an earlier text, so comparisons get somewhere.
                        let before = c.iter().rev().zip(ps[..i].iter().rev()).find_map(|(a, p)| match (a, &p.kind) {
                            (Arg::Buf(Some(b)), Kind::Text { .. }) => Some(b[..b.len() - 1].to_vec()),
                            _ => None,
                        });
                        let mut t = match before {
                            Some(mut b) if r.chance(50) => {
                                if !b.is_empty() && r.chance(70) {
                                    let k = r.below(b.len() as u64) as usize;
                                    if r.chance(50) {
                                        b.truncate(k)
                                    } else {
                                        b[k] = 1 + r.below(255) as u8
                                    }
                                }
                                b
                            }
                            _ => r.text(&self.job.hints),
                        };
                        t.push(0);
                        Arg::Buf(Some(t))
                    }
                }
                Kind::Buf { null, .. } => Arg::Buf(if *null && r.chance(3) { None } else { Some(vec![]) }),
            });
        }
        self.fit(&mut c);
        for i in 0..c.len() {
            let Kind::Buf { size, leaves, .. } = &ps[i].kind else { continue };
            let Arg::Buf(Some(b)) = &mut c[i] else { continue };
            let style = r.below(6);
            let same = r.next() as i128;
            for (k, e) in b.chunks_exact_mut(*size).enumerate() {
                for l in leaves {
                    let v = match style {
                        0 | 1 => r.below(5) as i128,
                        2 => k as i128 * 2 + r.below(2) as i128,
                        3 => l.ty.int().map_or(same & 1, |i| i.wrap(same)),
                        4 if l.lo < 0 => r.below(200) as i128 - 100,
                        _ => r.number(&l.ty, l.lo, l.hi, &self.job.hints),
                    };
                    let v = if (l.lo..=l.hi).contains(&v) { v } else { r.number(&l.ty, l.lo, l.hi, &self.job.hints) };
                    set(e, l.at, &l.ty, v);
                }
            }
        }
        // Look for something that is really in the buffer.
        for i in 0..c.len() {
            let Kind::Num { ty, lo, hi } = &ps[i].kind else { continue };
            if self.is_length(i) || !r.chance(40) {
                continue;
            }
            for (j, q) in ps.iter().enumerate() {
                let (Kind::Buf { leaves, size, .. }, Arg::Buf(Some(b))) = (&q.kind, &c[j]) else { continue };
                if leaves.len() == 1 && leaves[0].ty == *ty && !b.is_empty() {
                    let k = r.below((b.len() / size) as u64) as usize;
                    let v = get(b, k * size, ty);
                    if (*lo..=*hi).contains(&v) {
                        c[i] = Arg::Num(v);
                    }
                    break;
                }
            }
        }
        c
    }

    /// A small change to an input that reached something new.
    fn nudge(&self, c: &Case, r: &mut Rng) -> Case {
        let mut c = c.clone();
        for _ in 0..1 + r.below(3) {
            if c.is_empty() {
                break;
            }
            let i = r.below(c.len() as u64) as usize;
            match (&mut c[i], &self.job.params[i].kind) {
                (Arg::Num(v), Kind::Num { ty, lo, hi }) => {
                    let n = if r.chance(60) {
                        *v + r.below(5) as i128 - 2
                    } else {
                        r.number(ty, *lo, *hi, &self.job.hints)
                    };
                    let hi = if self.is_length(i) { (*hi).min(300) } else { *hi };
                    *v = n.clamp(*lo, hi);
                }
                (Arg::Buf(Some(b)), Kind::Text { .. }) => {
                    let n = b.len() - 1;
                    let k = r.below(n as u64 + 1) as usize;
                    let x = r.text(&self.job.hints).first().copied().unwrap_or(b'0');
                    if n > 0 && k < n && r.chance(60) {
                        b[k] = x
                    } else if n < 500 {
                        b.insert(k, x)
                    }
                }
                (Arg::Buf(Some(b)), Kind::Buf { size, leaves, .. }) if !b.is_empty() => {
                    let k = r.below((b.len() / size) as u64) as usize * size;
                    let l = &leaves[r.below(leaves.len() as u64) as usize];
                    let v = r.number(&l.ty, l.lo, l.hi, &self.job.hints);
                    set(&mut b[k..k + size], l.at, &l.ty, v);
                }
                _ => {}
            }
        }
        self.fit(&mut c);
        c
    }

    // ------------------------------------------------------------ shrinking

    /// Small numbers are simple, and so are the ends of a type's range.
    fn cost(v: i128, t: &Ty) -> i128 {
        match t.int() {
            Some(i) if i.bits > 8 && (v == i.min() || v == i.max()) && v != 0 => 500,
            _ => v.abs() * 2 + (v < 0) as i128,
        }
    }

    fn weight(&self, c: &Case) -> (usize, i128) {
        let mut w = (0, 0i128);
        for (i, a) in c.iter().enumerate() {
            match a {
                Arg::Num(v) => {
                    if let Kind::Num { ty, .. } = &self.job.params[i].kind {
                        w.1 += Self::cost(*v, ty)
                    }
                }
                Arg::Buf(None) => {}
                Arg::Buf(Some(b)) => {
                    w.0 += b.len();
                    let v = self.values(i, b);
                    w.1 += match &self.job.params[i].kind {
                        Kind::Buf { leaves, .. } => v
                            .iter()
                            .enumerate()
                            .map(|(k, v)| Self::cost(*v, &leaves[k % leaves.len()].ty))
                            .sum::<i128>(),
                        _ => v.iter().map(|v| (*v - 97).abs()).sum(),
                    };
                }
            }
        }
        w
    }

    /// The smallest input we can find for which `still` holds.
    fn shrink(&self, mut c: Case, still: &dyn Fn(&Case) -> bool) -> Case {
        let end = Instant::now() + Duration::from_millis(700);
        loop {
            let mut tries: Vec<Case> = vec![];
            let mut alter = |f: &dyn Fn(&mut Case)| {
                let mut d = c.clone();
                f(&mut d);
                self.fit(&mut d);
                tries.push(d);
            };
            for i in 0..c.len() {
                match (&c[i], &self.job.params[i].kind) {
                    (Arg::Num(v), Kind::Num { lo, hi, ty }) => {
                        let (min, max) = ty.int().map_or((0, 1), |i| (i.min(), i.max()));
                        for n in [0, v / 16, v / 2, v - v.signum() * 8, v - v.signum(), -v, min, max] {
                            if (*lo..=*hi).contains(&n) {
                                alter(&|d| d[i] = Arg::Num(n));
                            }
                        }
                    }
                    (Arg::Buf(Some(b)), Kind::Text { .. }) => {
                        let n = b.len() - 1;
                        alter(&|d| d[i] = Arg::Buf(Some(vec![0])));
                        for k in 0..n {
                            alter(&|d| {
                                if let Arg::Buf(Some(b)) = &mut d[i] {
                                    b.remove(k);
                                }
                            });
                            alter(&|d| {
                                if let Arg::Buf(Some(b)) = &mut d[i] {
                                    b[k] = b'a'
                                }
                            });
                        }
                    }
                    (Arg::Buf(Some(b)), Kind::Buf { size, leaves, len, .. }) => {
                        let n = b.len() / size;
                        // Dropping an element means one less in the length parameter.
                        if let [(_, ps)] = len.0.as_slice() {
                            if let [p] = ps.as_slice() {
                                for k in 0..n.min(64) {
                                    alter(&|d| {
                                        if let Arg::Buf(Some(b)) = &mut d[i] {
                                            b.drain(k * size..(k + 1) * size);
                                        }
                                        if let Arg::Num(v) = &mut d[*p] {
                                            *v -= 1
                                        }
                                    });
                                }
                            }
                        }
                        for k in 0..(n * leaves.len()).min(64) {
                            let (e, l) = (k / leaves.len() * size, &leaves[k % leaves.len()]);
                            let v = get(&b[e..], l.at, &l.ty);
                            let (min, max) = l.ty.int().map_or((0, 1), |i| (i.min(), i.max()));
                            for m in [0, v / 16, v / 2, v - v.signum(), -v, min, max] {
                                if m != v && (l.lo..=l.hi).contains(&m) {
                                    alter(&|d| {
                                        if let Arg::Buf(Some(b)) = &mut d[i] {
                                            set(&mut b[e..], l.at, &l.ty, m)
                                        }
                                    });
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let now = self.weight(&c);
            tries.retain(|t| self.weight(t) < now);
            tries.sort_by_key(|t| self.weight(t));
            let mut better = None;
            for t in tries {
                if Instant::now() > end {
                    return c;
                }
                if still(&t) {
                    better = Some(t);
                    break;
                }
            }
            match better {
                Some(t) => c = t,
                None => return c,
            }
        }
    }
}

// ---------------------------------------------------------------- the test

const HANG: &str = "the new version never finishes on an input the old one does not define";

/// When the new version started its current call, in milliseconds (0: not running).
static SINCE: AtomicU64 = AtomicU64::new(0);
static NOW: Mutex<Option<(Case, Outcome, Turn)>> = Mutex::new(None);

/// Whose call is being timed.
#[derive(Clone, Copy, PartialEq)]
enum Turn {
    Defined,
    Undefined,
    Old,
}

fn work(job: Job, out: String) -> Result<Outcome, String> {
    let (checked, plain, fast) = match &job.old {
        Old::Builds { checked, plain, fast, index } => {
            (Lib::c(checked, *index)?, Some(Lib::c(plain, *index)?), Some(Lib::c(fast, *index)?))
        }
        Old::Exe { path, rva, runtime } => {
            let rt = load(runtime, 0)?;
            // DONT_RESOLVE_DLL_REFERENCES: map and relocate the exe without starting it.
            let exe = load(path, 1)?;
            let call: Call = unsafe { std::mem::transmute(symbol(rt, "rf_call")?) };
            (Lib { call, func: unsafe { exe.byte_add(*rva as usize) }, lib: rt }, None, None)
        }
    };
    let new = match &job.new {
        New::Rust { dll, symbol: s } => {
            let lib = load(dll, 0)?;
            Some(Lib { call: checked.call, func: symbol(lib, s)?, lib })
        }
        New::C { checked, index, .. } => Some(Lib::c(checked, *index)?),
        New::None => None,
    };
    // Branches are counted in a build without the sanitizer, which adds its own.
    let cover = match (&job.new, &plain) {
        (New::C { plain, index, .. }, None) => Some(Lib::c(plain, *index)?),
        _ => None,
    };
    let arenas = job.params.iter().map(|_| Arena::new()).collect();
    let rig = Rig { job, checked, plain, fast, new, arenas };
    let started = Instant::now();

    // The watchdog: if one call of the new version takes too long, report that and leave.
    let (words, patience) = (rig.job.clone(), rig.job.patience);
    std::thread::spawn(move || loop {
        std::thread::sleep(Duration::from_millis(50));
        let s = SINCE.load(Ordering::SeqCst);
        if s == 0 || (started.elapsed().as_millis() as u64) < s + patience {
            continue;
        }
        let Some((case, mut o, turn)) = NOW.lock().unwrap().take() else { continue };
        let shown = Rig {
            job: words.clone(),
            checked: Lib { call: dummy, func: std::ptr::null_mut(), lib: std::ptr::null_mut() },
            plain: None,
            fast: None,
            new: None,
            arenas: vec![],
        };
        let input = shown.show(&case);
        if turn == Turn::Old {
            o.error = Some(format!("the old program never finishes on {input}"));
        } else if turn == Turn::Defined {
            o.differs = Some(Found { input, old: "finishes".into(), new: "never finishes".into() });
        } else {
            o.error = Some(format!("{HANG} ({input})"));
        }
        std::fs::write(&out, serde_json::to_string(&o).unwrap()).ok();
        std::process::exit(0);
    });

    let new_run = |c: &Case, o: &Outcome, defined: bool| -> Option<Ran> {
        let lib = rig.new.as_ref()?;
        *NOW.lock().unwrap() = Some((c.clone(), o.clone(), if defined { Turn::Defined } else { Turn::Undefined }));
        SINCE.store(started.elapsed().as_millis() as u64 + 1, Ordering::SeqCst);
        let r = rig.run(lib, c, false, true);
        SINCE.store(0, Ordering::SeqCst);
        Some(r)
    };

    let mut o = Outcome::default();
    let mut rng = Rng(rig.job.seed | 1);
    let mut good: Vec<Case> = vec![];
    let end = started + Duration::from_millis(rig.job.millis);
    while o.tried < rig.job.cases && (Instant::now() < end || o.tried < 50) {
        let c = if !good.is_empty() && rng.chance(40) {
            let k = rng.below(good.len() as u64) as usize;
            rig.nudge(&good[k], &mut rng)
        } else {
            rig.make(&mut rng)
        };
        o.tried += 1;
        // Machine code has no fuel counter, so the watchdog minds it.
        if rig.plain.is_none() {
            *NOW.lock().unwrap() = Some((c.clone(), o.clone(), Turn::Old));
            SINCE.store(started.elapsed().as_millis() as u64 + 1, Ordering::SeqCst);
        }
        let first = rig.old(&c);
        SINCE.store(0, Ordering::SeqCst);
        match first {
            Ran::Slow => o.too_slow += 1,
            Ran::Trap(what) => {
                let did = if rig.job.defined_only || o.undefined.iter().any(|u| u.what == what && u.count > 200) {
                    None
                } else {
                    new_run(&c, &o, false)
                };
                let k = match o.undefined.iter().position(|u| u.what == what) {
                    Some(k) => k,
                    None => {
                        let small = rig.shrink(c.clone(), &|c| matches!(rig.old(c), Ran::Trap(w) if w == what));
                        let shown = if rig.job.defined_only { None } else { new_run(&small, &o, false) };
                        let message = match shown {
                            Some(Ran::Trap(m)) => m,
                            Some(Ran::Fine(s, _)) => rig.say(&small, &s, None),
                            _ => String::new(),
                        };
                        o.undefined.push(Undefined { what, input: rig.show(&small), message, ..Default::default() });
                        o.undefined.len() - 1
                    }
                };
                let u = &mut o.undefined[k];
                u.count += 1;
                match did {
                    Some(Ran::Trap(_)) => u.stopped += 1,
                    Some(_) => u.returned += 1,
                    None => {}
                }
            }
            Ran::Fine(want, leaks) => {
                if let Some(p) = &cover {
                    *NOW.lock().unwrap() = Some((c.clone(), o.clone(), Turn::Defined));
                    SINCE.store(started.elapsed().as_millis() as u64 + 1, Ordering::SeqCst);
                    rig.run(p, &c, false, true);
                    SINCE.store(0, Ordering::SeqCst);
                }
                if rig.plain.as_ref().or(cover.as_ref()).is_some_and(|p| p.fresh()) && good.len() < 200 {
                    good.push(c.clone());
                }
                if leaks > 0 {
                    o.leaks += 1;
                    if o.leak_input.is_empty() {
                        let small = rig.shrink(c.clone(), &|c| matches!(rig.old(c), Ran::Fine(_, l) if l > 0));
                        o.leak_input = rig.show(&small);
                    }
                }
                let Some(got) = new_run(&c, &o, true) else { continue };
                if matches!(&got, Ran::Fine(g, _) if *g == want) {
                    o.agreed += 1;
                    continue;
                }
                let small = if rig.job.stop_at_first {
                    c
                } else {
                    rig.shrink(c, &|c| match rig.old(c) {
                        Ran::Fine(want, _) => match new_run(c, &o, true) {
                            Some(Ran::Fine(g, _)) => g != want,
                            _ => true,
                        },
                        _ => false,
                    })
                };
                let Ran::Fine(want, _) = rig.old(&small) else {
                    return Err("an input stopped being repeatable".into());
                };
                let (old, new) = match new_run(&small, &o, true) {
                    Some(Ran::Fine(g, _)) => (rig.say(&small, &want, Some(&g)), rig.say(&small, &g, Some(&want))),
                    Some(Ran::Trap(m)) => (rig.say(&small, &want, None), format!("stops: {m}")),
                    _ => (rig.say(&small, &want, None), "never finishes".into()),
                };
                o.differs = Some(Found { input: rig.show(&small), old, new });
                break;
            }
        }
    }
    if let Some(p) = rig.plain.as_ref().or(cover.as_ref()) {
        (o.branches, o.branches_hit) = p.branches();
    }
    Ok(o)
}

unsafe extern "C" fn dummy(_: *mut c_void, _: *const u64, _: i64, _: i32, _: i32, _: *mut Report) -> u64 {
    0
}

pub fn worker(job: &str, out: &str) {
    unsafe { SetErrorMode(0x8003) };
    let r = std::fs::read_to_string(job)
        .map_err(|e| e.to_string())
        .and_then(|t| serde_json::from_str::<Job>(&t).map_err(|e| e.to_string()))
        .and_then(|j| work(j, out.into()));
    let o = r.unwrap_or_else(|e| Outcome { error: Some(e), ..Default::default() });
    std::fs::write(out, serde_json::to_string(&o).unwrap()).expect("cannot write the result");
}

fn run_one(me: &std::path::Path, job: &Job, dir: &std::path::Path, i: usize) -> Outcome {
    let (j, o) = (dir.join(format!("job{i}.json")), dir.join(format!("out{i}.json")));
    std::fs::remove_file(&o).ok();
    std::fs::write(&j, serde_json::to_string(job).unwrap()).expect("cannot write the job");
    let fail = |e: String| Outcome { error: Some(e), ..Default::default() };
    match std::process::Command::new(me).arg("worker").arg(&j).arg(&o).output() {
        Err(e) => fail(format!("cannot start the tester: {e}")),
        Ok(p) => match std::fs::read_to_string(&o).ok().and_then(|t| serde_json::from_str(&t).ok()) {
            Some(r) => r,
            None => fail(format!("the test process died ({})", p.status)),
        },
    }
}

/// Runs jobs in their own processes, a few at a time.
pub fn run_all(jobs: &[Job], dir: &std::path::Path) -> Vec<Outcome> {
    let me = std::env::current_exe().expect("own path");
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done: Mutex<Vec<Option<Outcome>>> = Mutex::new(vec![None; jobs.len()]);
    std::fs::create_dir_all(dir).ok();
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                let Some(job) = jobs.get(i) else { return };
                let mut r = run_one(&me, job, dir, i);
                if r.error.as_ref().is_some_and(|e| e.starts_with(HANG)) {
                    // Judge it on the inputs that count.
                    let note = r.error.take();
                    r = run_one(&me, &Job { defined_only: true, ..job.clone() }, dir, i);
                    if let (Some(u), Some(n)) = (r.undefined.first_mut(), note) {
                        u.message = n;
                    }
                }
                done.lock().unwrap()[i] = Some(r);
            });
        }
    });
    done.into_inner().unwrap().into_iter().map(|o| o.unwrap()).collect()
}
