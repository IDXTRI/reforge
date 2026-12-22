//! Runs an old and a new version of one function on many inputs and compares them.
//! This half lives in its own process (`reforge worker`), so a crash or an endless loop
//! in the code under test cannot take the tool down.

use crate::cast::{IntTy, Ty};
use crate::contract::{bounds, Kind, Leaf, Param, Shape, Size};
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
        /// It returns a `Vec`, which the wrapper copies out.
        vec: bool,
    },
    /// C built the same way as `Old::Builds`.
    C {
        checked: String,
        plain: String,
        index: usize,
        /// The same C, but its tables are read from the exe itself: the end of a table is a
        /// guess, and this settles what happens beyond it.
        whole: Option<String>,
    },
    None,
}

/// What a function hands back, and so how two answers are compared.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Ret {
    Number(Ty),
    /// A pointer, into memory it was given or from malloc.
    Pointer,
    /// A text that lives as long as the program.
    Text,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Job {
    pub old: Old,
    pub new: New,
    pub params: Vec<Param>,
    pub ret: Ret,
    pub shapes: Vec<Shape>,
    /// What a returned pointer leads to.
    pub ret_shape: Option<usize>,
    /// Numbers that appear in the code: good places to look for trouble.
    pub hints: Vec<i128>,
    /// The same for decimal numbers, as the bits of an `f64`.
    pub decimals: Vec<u64>,
    pub seed: u64,
    pub cases: u32,
    pub millis: u64,
    /// How long one call of the new version may take.
    pub patience: u64,
    pub stop_at_first: bool,
    /// Do not show the new version inputs that the old one does not define.
    pub defined_only: bool,
    /// Whole numbers only up to `SMALL`, for an exe that takes too long on big ones.
    pub small: bool,
}

/// The largest whole number tried when bigger ones take too long.
pub const SMALL: i128 = 24;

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
    /// Only small numbers were tried, because the old program takes too long on others.
    pub small: bool,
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
type Look = unsafe extern "C" fn(*mut c_void, u64);
type Call =
    unsafe extern "C" fn(*mut c_void, *const u64, i64, i32, i32, i32, Option<Look>, *mut c_void, *mut Report) -> u64;
type Block = unsafe extern "C" fn(u64, *mut u64, *mut usize) -> i32;
type Give = unsafe extern "C" fn(*mut u8, usize, usize);

struct Lib {
    call: Call,
    func: *mut c_void,
    /// Where the function itself starts, if `func` only passes its result on.
    body: *mut c_void,
    lib: *mut c_void,
    block: Option<Block>,
    give: Option<Give>,
    globals: *const *mut u8,
}

impl Lib {
    /// `rt`: the library that holds the runtime this code was linked with.
    fn new(rt: *mut c_void, lib: *mut c_void, func: *mut c_void) -> Result<Lib, String> {
        unsafe {
            let globals = symbol(lib, "rf_globals").ok().map(|f| {
                let f: extern "C" fn() -> *const *mut u8 = std::mem::transmute(f);
                f()
            });
            Ok(Lib {
                call: std::mem::transmute::<*mut c_void, Call>(symbol(rt, "rf_call")?),
                func,
                body: func,
                lib,
                block: Some(std::mem::transmute::<*mut c_void, Block>(symbol(rt, "rf_block")?)),
                give: Some(std::mem::transmute::<*mut c_void, Give>(symbol(rt, "rf_give")?)),
                globals: globals.unwrap_or(std::ptr::null()),
            })
        }
    }
    fn c(path: &str, index: usize) -> Result<Lib, String> {
        let lib = load(path, 0)?;
        unsafe {
            let table: extern "C" fn() -> *const *mut c_void = std::mem::transmute(symbol(lib, "rf_table")?);
            let mut l = Lib::new(lib, lib, *table().add(index))?;
            if let Ok(f) = symbol(lib, "rf_bodies") {
                let bodies: extern "C" fn() -> *const *mut c_void = std::mem::transmute(f);
                l.body = *bodies().add(index);
            }
            Ok(l)
        }
    }
    fn branches(&self) -> (u32, u32) {
        let Ok(f) = symbol(self.lib, "rf_branches") else { return (0, 0) };
        let f: extern "C" fn(*mut c_void, *mut u32) -> u32 = unsafe { std::mem::transmute(f) };
        let mut hit = 0;
        (f(self.body, &mut hit), hit)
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
    /// One number, or the characters of a text.
    ret: Option<Vec<i128>>,
    bufs: Vec<Vec<i128>>,
    /// Memory the function made and that can be reached from the above: its size, then its contents.
    made: Vec<Vec<i128>>,
}

/// Something in new memory that the old code never set: anything goes.
const UNSET: i128 = i128::MIN;
/// A pointer to something the tester did not make.
const LOST: i128 = i128::MAX;
/// A pointer to memory that was freed.
const FREED: i128 = i128::MAX - 1;
/// Where the numbers of new blocks start, after those of the buffers.
const MADE: usize = 100;
/// How much returned memory is kept for comparing.
const KEEP: usize = 1 << 16;

impl Seen {
    fn is(&self, new: &Seen) -> bool {
        let same =
            |a: &Vec<i128>, b: &Vec<i128>| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a == b || *a == UNSET);
        self.ret == new.ret
            && self.bufs == new.bufs
            && self.made.len() == new.made.len()
            && self.made.iter().zip(&new.made).all(|(a, b)| same(a, b))
    }
    /// The same contents, apart from what the old code never set.
    fn is_part(&self, a: &[i128], b: &[i128]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a == b || *a == UNSET || *b == UNSET)
    }
    fn lost(&self) -> bool {
        self.bufs.iter().chain(&self.ret).chain(&self.made).any(|b| b.contains(&LOST))
    }
}

enum Ran {
    Fine(Seen, u32),
    Trap(String),
    Slow,
}

/// Reads the results while the memory still exists.
struct Looker<'a> {
    rig: &'a Rig,
    lib: &'a Lib,
    case: &'a Case,
    ptrs: &'a [*mut u8],
    /// The Rust wrapper leaves its answer here instead.
    wrapped: Option<(*const u64, &'a [u8])>,
    /// Blocks reached so far: start, size, shape.
    found: Vec<(u64, usize, Option<usize>)>,
    seen: Option<Seen>,
    big: bool,
}

unsafe extern "C" fn look(with: *mut c_void, answer: u64) {
    let l = &mut *(with as *mut Looker);
    l.read_all(answer);
}

impl Looker<'_> {
    /// A pointer as a number that means the same in every run: 0 for NULL, else which
    /// piece of memory it leads into and how far.
    fn code(&mut self, p: u64, shape: Option<usize>) -> i128 {
        // NULL, and the patterns that fill unset and freed memory.
        if [0, 0xAAAA_AAAA_AAAA_AAAA, 0xDDDD_DDDD_DDDD_DDDD].contains(&p) {
            return p as i128;
        }
        for (i, a) in self.case.iter().enumerate() {
            let (Arg::Buf(Some(b)), q) = (a, self.ptrs[i] as u64) else { continue };
            if q != 0 && (q..=q + b.len() as u64).contains(&p) {
                return ((i as i128 + 1) << 32) + (p - q) as i128;
            }
        }
        let (mut start, mut size) = (0u64, 0usize);
        match self.lib.block.map_or(0, |f| unsafe { f(p, &mut start, &mut size) }) {
            1 => {}
            2 => return FREED,
            _ => return LOST,
        }
        let k = self.found.iter().position(|f| f.0 == start).unwrap_or_else(|| {
            self.found.push((start, size, shape));
            self.found.len() - 1
        });
        (((MADE + k) as i128) << 32) + (p - start) as i128
    }

    fn elements(&mut self, b: &[u8], size: usize, leaves: &[Leaf]) -> Vec<i128> {
        let mut v = vec![];
        for e in b.chunks_exact(size) {
            for l in leaves {
                let x = get(e, l.at, &l.ty);
                v.push(if l.ty.is_ptr() { self.code(x as u64, l.points) } else { x });
            }
        }
        v
    }

    fn read_all(&mut self, answer: u64) {
        let rig = self.rig;
        let v = self.wrapped.map_or(answer, |(r, _)| unsafe { *r });
        let vec = matches!(rig.job.new, New::Rust { vec: true, .. }) && self.wrapped.is_some();
        let mut copied = None;
        let ret = match &rig.job.ret {
            Ret::Number(Ty::Void) => None,
            Ret::Number(Ty::Int(i)) => Some(vec![i.wrap(v as i128)]),
            Ret::Number(t @ Ty::Float(32)) => Some(vec![plain((v & 0xffff_ffff) as i128, t)]),
            Ret::Number(t @ Ty::Float(_)) => Some(vec![plain(v as i128, t)]),
            Ret::Number(_) => Some(vec![(v & 0xff) as i128]),
            // One more than the size, so that `None` and an empty `Vec` stay apart.
            Ret::Pointer if vec && v == 0 => Some(vec![0]),
            Ret::Pointer if vec => {
                copied = Some(&self.wrapped.unwrap().1[..(v as usize - 1).min(KEEP)]);
                self.found.push((0, v as usize - 1, rig.job.ret_shape));
                Some(vec![(MADE as i128) << 32])
            }
            Ret::Pointer => Some(vec![self.code(v, rig.job.ret_shape)]),
            Ret::Text if v == 0 => Some(vec![]),
            Ret::Text => {
                let s = unsafe { std::ffi::CStr::from_ptr(v as *const c_char) };
                Some(s.to_bytes_with_nul().iter().map(|b| *b as i128).collect())
            }
        };
        let mut bufs = vec![];
        for (i, a) in self.case.iter().enumerate() {
            let Arg::Buf(Some(b)) = a else { continue };
            if self.ptrs[i].is_null() {
                bufs.push(vec![]);
                continue;
            }
            let now = unsafe { std::slice::from_raw_parts(self.ptrs[i], b.len()) };
            bufs.push(match &rig.job.params[i].kind {
                Kind::Buf { leaves, size, .. } => self.elements(now, *size, leaves),
                _ => now.iter().map(|x| *x as i128).collect(),
            });
        }
        // New memory may lead to more new memory.
        let mut made = vec![];
        while made.len() < self.found.len() {
            let (start, size, shape) = self.found[made.len()];
            if size > KEEP {
                self.big = true;
                break;
            }
            let b = match copied {
                Some(b) if made.is_empty() => b,
                _ => unsafe { std::slice::from_raw_parts(start as *const u8, size) },
            };
            let mut v = vec![size as i128];
            match shape.map(|s| &rig.job.shapes[s]) {
                Some(s) => {
                    v.extend(self.elements(b, s.size, &s.leaves));
                    v.extend(b[size - size % s.size..].iter().map(|b| *b as i128));
                }
                None => v.push(LOST),
            }
            made.push(v);
        }
        self.seen = Some(Seen { ret, bufs, made });
    }
}

struct Rig {
    job: Job,
    checked: Lib,
    plain: Option<Lib>,
    fast: Option<Lib>,
    new: Option<Lib>,
    /// The new version with its tables read from the exe.
    whole: Option<Lib>,
    arenas: Vec<Arena>,
    /// What each global variable holds before the program runs.
    starts: Vec<Option<Vec<u8>>>,
}

fn trap_name(n: u32) -> &'static str {
    match n {
        0 => "a sum that does not fit (signed overflow)",
        3 => "a division by zero, or one that does not fit",
        5 => "a decimal number that does not fit the whole number it is turned into",
        8 => "a bit trick on the number 0",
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
        Ty::Float(32) => plain(u32::from_le_bytes(b[at..at + 4].try_into().unwrap()) as i128, t),
        Ty::Float(_) | Ty::Ptr(_) => plain(u64::from_le_bytes(b[at..at + 8].try_into().unwrap()) as i128, t),
        _ => b[at] as i128,
    }
}

/// Decimal numbers travel as their bits. Every NaN counts as the same one.
fn plain(bits: i128, t: &Ty) -> i128 {
    match t {
        Ty::Float(_) if decimal(bits, t).is_nan() => bits_of(f64::NAN, t),
        _ => bits,
    }
}

fn decimal(bits: i128, t: &Ty) -> f64 {
    match t {
        Ty::Float(32) => f32::from_bits(bits as u32) as f64,
        _ => f64::from_bits(bits as u64),
    }
}

fn bits_of(v: f64, t: &Ty) -> i128 {
    match t {
        Ty::Float(32) => (v as f32).to_bits() as i128,
        _ => v.to_bits() as i128,
    }
}

fn within(v: i128, t: &Ty, lo: i128, hi: i128) -> bool {
    match t {
        Ty::Float(_) if hi < 1 << 99 => (lo as f64..=hi as f64).contains(&decimal(v, t)),
        Ty::Float(_) => true,
        _ => (lo..=hi).contains(&v),
    }
}

/// Simpler values to try in place of `v`.
fn simpler(v: i128, t: &Ty) -> Vec<i128> {
    match t {
        Ty::Float(_) => {
            let d = decimal(v, t);
            [
                0.0,
                1.0,
                -1.0,
                0.5,
                2147483648.0,
                -2147483649.0,
                4294967296.0,
                d.trunc(),
                d / 16.0,
                d / 2.0,
                d - d.signum(),
                (d * 10.0).trunc() / 10.0,
                -d,
            ]
            .iter()
            .map(|d| bits_of(*d, t))
            .collect()
        }
        Ty::Ptr(_) => vec![0],
        _ => {
            let (min, max) = t.int().map_or((0, 1), |i| (i.min(), i.max()));
            vec![0, v / 16, v / 2, v - v.signum() * 8, v - v.signum(), -v, min, max]
        }
    }
}

fn set(b: &mut [u8], at: usize, t: &Ty, v: i128) {
    let n = match t {
        Ty::Int(i) => i.bits as usize / 8,
        Ty::Float(b) => *b as usize / 8,
        Ty::Ptr(_) => 8,
        _ => 1,
    };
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
                    .map(|p| match p {
                        Size::Param(p) => match &c[*p] {
                            Arg::Num(v) => (*v).clamp(0, 1 << 20),
                            Arg::Buf(Some(b)) => b.len() as i128 - 1,
                            Arg::Buf(None) => 0,
                        },
                        Size::Field(p, k) => match (&c[*p], &self.job.params[*p].kind) {
                            (Arg::Buf(Some(b)), Kind::Buf { leaves, size, .. }) if b.len() >= *size => {
                                get(b, leaves[*k].at, &leaves[*k].ty).clamp(0, 1 << 20)
                            }
                            _ => 0,
                        },
                    })
                    .product::<i128>()
            })
            .sum();
        (n.max(0) as usize).min(ROOM / size)
    }

    /// Makes every buffer exactly as long as the contract says.
    fn fit(&self, c: &mut Case) {
        for i in 0..c.len() {
            if let Kind::Buf { size, linked: false, .. } = self.job.params[i].kind {
                let n = self.length(c, i) * size;
                if let Arg::Buf(Some(b)) = &mut c[i] {
                    b.resize(n, 0);
                }
            }
        }
    }

    fn run(&self, lib: &Lib, c: &Case, start: bool, new: bool) -> Ran {
        let mut args = [0u64; 16];
        let mut lens = [0usize; 16];
        let mut ptrs = vec![std::ptr::null_mut(); c.len()];
        for (i, a) in c.iter().enumerate() {
            match a {
                Arg::Num(v) => args[i] = *v as u64,
                Arg::Buf(None) => {}
                Arg::Buf(Some(b)) if b.is_empty() && self.linked(i) => {}
                Arg::Buf(Some(b)) => {
                    ptrs[i] = match self.job.params[i].global {
                        None => self.arenas[i].put(b, start),
                        Some(g) => unsafe {
                            let p = *lib.globals.add(g);
                            std::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len());
                            p
                        },
                    };
                    args[i] = ptrs[i] as u64;
                    lens[i] = match &self.job.params[i].kind {
                        Kind::Buf { size, .. } => b.len() / size,
                        _ => b.len(),
                    };
                }
            }
        }
        // Pointers inside the data were kept as element numbers. Now they get real addresses.
        for (i, a) in c.iter().enumerate() {
            let (Kind::Buf { leaves, size, .. }, Arg::Buf(Some(b))) = (&self.job.params[i].kind, a) else { continue };
            for l in leaves.iter().filter(|l| l.ty.is_ptr()) {
                for at in (0..b.len()).step_by(*size).map(|e| e + l.at) {
                    let k = get(b, at, &l.ty) as usize;
                    let Some(j) = l.to.filter(|j| k > 0 && !ptrs[*j].is_null()) else { continue };
                    let to = ptrs[j] as u64 + ((k - 1) * self.size(j)) as u64;
                    unsafe { (ptrs[i].add(at) as *mut u64).write_unaligned(to) };
                }
            }
        }
        if let Some(give) = lib.give {
            unsafe { give(std::ptr::null_mut(), 0, 0) };
            for i in (0..c.len()).filter(|i| self.linked(*i)) {
                unsafe { give(ptrs[i], self.size(i), lens[i]) };
            }
        }
        let mut r = Report::default();
        let mut msg = [0u8; 400];
        let mut ret = 0u64;
        let fill = if start { 0x00 } else { 0xAA };
        let wrapped = new && matches!(self.job.new, New::Rust { .. });
        let mut keep = vec![0u8; if wrapped && matches!(self.job.ret, Ret::Pointer) { KEEP } else { 0 }];
        let (answer, kept) = (&mut ret as *mut u64, (keep.as_mut_ptr(), keep.len()));
        let mut l = Looker {
            rig: self,
            lib,
            case: c,
            ptrs: &ptrs,
            wrapped: wrapped.then_some((answer as *const u64, keep.as_slice())),
            found: vec![],
            seen: None,
            big: false,
        };
        let with = &mut l as *mut Looker as *mut c_void;
        unsafe {
            if wrapped {
                let mut a = [0u64; 12];
                a[0] = args.as_ptr() as u64;
                a[1] = lens.as_ptr() as u64;
                a[2] = answer as u64;
                a[3] = msg.as_mut_ptr() as u64;
                a[4] = msg.len() as u64;
                a[5] = kept.0 as u64;
                a[6] = kept.1 as u64;
                (lib.call)(lib.func, a.as_ptr(), i64::MAX, 0, 0, 0, Some(look), with, &mut r);
                if r.code == 0 && msg[0] != 0 {
                    let n = msg.iter().position(|b| *b == 0).unwrap_or(msg.len());
                    return Ran::Trap(String::from_utf8_lossy(&msg[..n]).into_owned());
                }
            } else {
                let decimal = matches!(self.job.ret, Ret::Number(Ty::Float(_))) as i32;
                let args = args.as_ptr();
                (lib.call)(lib.func, args, 3_000_000, start as i32, fill, decimal, Some(look), with, &mut r);
            }
        };
        if r.code != 0 {
            return match r.code {
                0xE0000002 | 0xE0000004 => Ran::Slow,
                0xE0000001 => Ran::Trap("memory that is freed twice".into()),
                0xE0000003 => Ran::Trap("freeing something that did not come from malloc".into()),
                0xE0000005 => Ran::Trap("an `assert` that does not hold".into()),
                0xC00000FD => Ran::Trap("a call chain so deep that the stack runs out".into()),
                0xC0000094 | 0xC0000095 => Ran::Trap(trap_name(3).into()),
                0xC000001D => Ran::Trap(trap_name(r.trap).into()),
                0xC0000005 => Ran::Trap(self.touched(&r, &ptrs)),
                c => Ran::Trap(format!("a crash (code {c:08x})")),
            };
        }
        if l.big {
            return Ran::Slow;
        }
        // Memory that can still be reached is not lost.
        let reached = l.found.iter().filter(|f| f.0 != 0).count() as u32;
        Ran::Fine(l.seen.unwrap_or_else(|| unreachable!("nobody looked")), r.leaks.saturating_sub(reached))
    }

    fn linked(&self, i: usize) -> bool {
        matches!(self.job.params[i].kind, Kind::Buf { linked: true, .. })
    }

    fn size(&self, i: usize) -> usize {
        match &self.job.params[i].kind {
            Kind::Buf { size, .. } => *size,
            _ => 1,
        }
    }

    fn values(&self, i: usize, b: &[u8]) -> Vec<i128> {
        match &self.job.params[i].kind {
            Kind::Buf { size, leaves, .. } => {
                let mut v: Vec<i128> =
                    b.chunks_exact(*size).flat_map(|e| leaves.iter().map(|l| get(e, l.at, &l.ty))).collect();
                for (k, v) in v.iter_mut().enumerate() {
                    if let (Some(j), true) = (leaves[k % leaves.len()].to, *v > 0) {
                        *v = ((j as i128 + 1) << 32) + (*v - 1) * self.size(j) as i128;
                    }
                }
                v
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
        let mut a = a.clone();
        match again {
            // New memory may have parts that nobody set. They must not be compared.
            Ran::Fine(b, _) if (&b.ret, &b.bufs, b.made.len()) == (&a.ret, &a.bufs, a.made.len()) => {
                for (x, y) in a.made.iter_mut().zip(&b.made).filter(|(x, y)| x != y) {
                    let fresh = |x: i128, y: i128| {
                        let raw = [0xAAu8; 8];
                        let sizes = [8, 16, 32, 64].map(|n| get(&raw, 0, &Ty::Int(IntTy::new(n, true))));
                        let plain = [8, 16, 32, 64].map(|n| get(&raw, 0, &Ty::Int(IntTy::new(n, false))));
                        y == 0 && (sizes.contains(&x) || plain.contains(&x))
                    };
                    if x.len() != y.len() || x.iter().zip(y).any(|(x, y)| x != y && !fresh(*x, *y)) {
                        return Ran::Trap("using a variable or memory that was never set".into());
                    }
                    x.iter_mut().zip(y).filter(|(x, y)| x != y).for_each(|(x, _)| *x = UNSET);
                }
            }
            Ran::Fine(..) => return Ran::Trap("using a variable or memory that was never set".into()),
            other => return other,
        }
        if let Some(f) = &self.fast {
            match self.run(f, c, false, false) {
                Ran::Fine(b, _) if a.is(&b) => {}
                _ => return Ran::Trap("an answer that changes with the compiler's optimisation level".into()),
            }
        }
        Ran::Fine(a, *leaks)
    }

    // ------------------------------------------------------------ words

    fn num(&self, v: i128, t: &Ty, text: bool) -> String {
        match t {
            _ if v == UNSET => "(never set)".into(),
            _ if v == LOST => "(elsewhere)".into(),
            _ if v == FREED => "(freed memory)".into(),
            Ty::Ptr(_) if v == 0 => "NULL".into(),
            Ty::Ptr(_) => {
                let i = ((v >> 32) as usize).max(1) - 1;
                let at = v & 0xffff_ffff;
                if i + 1 >= MADE {
                    return format!(
                        "&new{}{}",
                        i + 2 - MADE,
                        if at > 0 { format!(" + {at} bytes") } else { "".into() }
                    );
                }
                format!("&{}[{}]", self.job.params[i].name, at / self.size(i) as i128)
            }
            Ty::Float(32) => format!("{:?}", decimal(v, t) as f32),
            Ty::Float(_) => format!("{:?}", decimal(v, t)),
            Ty::Bool => (v != 0).to_string(),
            Ty::Int(IntTy { bits: 8, .. }) if text && (32..127).contains(&v) => format!("'{}'", v as u8 as char),
            Ty::Int(i) if *i == IntTy::new(32, false) && v > 0xffff => format!("0x{v:x}"),
            _ => v.to_string(),
        }
    }

    fn quoted(vals: &[i128]) -> String {
        let b: Vec<u8> = vals.iter().take_while(|v| **v != 0).map(|v| *v as u8).collect();
        format!("\"{}\"", b.iter().map(|b| std::ascii::escape_default(*b).to_string()).collect::<String>())
    }

    fn answer(&self, v: &[i128]) -> String {
        match &self.job.ret {
            Ret::Number(t) => self.num(v[0], t, false),
            Ret::Pointer => self.num(v[0], &Ty::Ptr(Box::new(Ty::Void)), false),
            Ret::Text if v.is_empty() => "NULL".into(),
            Ret::Text => Self::quoted(v),
        }
    }

    fn words(&self, vals: &[i128], i: usize) -> String {
        match &self.job.params[i].kind {
            Kind::Text { .. } => Self::quoted(vals),
            Kind::Buf { leaves, .. } => self.elements(vals, leaves),
            Kind::Num { ty, .. } => self.num(vals[0], ty, true),
        }
    }

    fn elements(&self, vals: &[i128], leaves: &[Leaf]) -> String {
        let one = |e: &[i128]| match leaves {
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

    fn show(&self, c: &Case) -> String {
        let v: Vec<_> = c
            .iter()
            .enumerate()
            .filter(|(i, _)| !self.job.params[*i].output)
            .map(|(i, a)| {
                let n = &self.job.params[i].name;
                match a {
                    Arg::Num(v) => format!("{n} = {}", self.words(&[*v], i)),
                    Arg::Buf(None) => format!("{n} = NULL"),
                    Arg::Buf(Some(b)) if b.is_empty() && self.linked(i) => format!("{n} = NULL"),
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
        if let Some(r) = &s.ret {
            if other.is_none_or(|o| o.ret != s.ret || (o.bufs == s.bufs && o.made == s.made)) {
                out.push(format!("returns {}", self.answer(r)));
            }
        }
        let bufs = c.iter().enumerate().filter(|(_, a)| matches!(a, Arg::Buf(Some(_))));
        for (k, (i, _)) in bufs.enumerate() {
            if other.is_none_or(|o| o.bufs[k] != s.bufs[k]) {
                out.push(format!("{} = {}", self.job.params[i].name, self.words(&s.bufs[k], i)));
            }
        }
        for (k, m) in s.made.iter().enumerate() {
            let same = |o: &Seen| o.made.get(k).is_some_and(|n| s.is_part(m, n));
            if other.is_none_or(|o| !same(o)) {
                // Only the first block's shape is certain here, so others are shown by their numbers.
                let shape = self.job.ret_shape.filter(|_| k == 0 && matches!(self.job.ret, Ret::Pointer));
                let text = match shape.map(|s| &self.job.shapes[s]) {
                    Some(shape) => self.elements(&m[1..], &shape.leaves),
                    None => format!("{} bytes {:?}", m[0], &m[1..m.len().min(12)]),
                };
                out.push(format!("new{} = {text}", k + 1));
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
        if t.is_float() {
            return self.decimal(t, lo, hi, hints);
        }
        let Some(i) = t.int() else { return self.below(2) as i128 };
        for _ in 0..8 {
            let v = match self.below(20) {
                0..=4 => self.below(20) as i128 - 3,
                5..=7 => self.pick(&[i.min(), i.max(), 0, 1, -1, i.min() + 1, i.max() - 1, lo, hi]),
                8..=11 if !hints.is_empty() => match self.pick(hints) {
                    h if h >= 1 << 64 => f64::from_bits((h - (1 << 64)) as u64) as i64 as i128,
                    h => h + self.below(3) as i128 - 1,
                },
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
    /// `hints` are whole numbers; the decimal ones were added to them as bits above 2^64.
    fn decimal(&mut self, t: &Ty, lo: i128, hi: i128, hints: &[i128]) -> i128 {
        for _ in 0..8 {
            let v = match self.below(20) {
                0..=4 => self.below(20) as f64 - 3.0,
                5..=7 => (self.below(4000) as f64 - 2000.0) / self.pick(&[2.0, 4.0, 10.0, 100.0]),
                8 | 9 => {
                    let tiny = if *t == Ty::Float(32) { f32::MIN_POSITIVE as f64 } else { f64::MIN_POSITIVE };
                    let max = if *t == Ty::Float(32) { f32::MAX as f64 } else { f64::MAX };
                    let edges = [0.0, -0.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, tiny, max, -max, tiny / 2.0];
                    self.pick(&edges)
                }
                10..=12 if !hints.is_empty() => {
                    let h = self.pick(hints);
                    let h = if h >= 1 << 64 { f64::from_bits((h - (1 << 64)) as u64) } else { h as f64 };
                    h + self.pick(&[0.0, 0.0, 1.0, -1.0, 0.001, -0.001])
                }
                13 | 14 => 2f64.powi(self.below(120) as i32 - 60) * self.pick(&[1.0, -1.0, 1.5]),
                15 => decimal(self.next() as i128 & 0xffff_ffff_ffff_ffff, &Ty::Float(64)),
                _ if hi < 1 << 99 => lo as f64 + (hi - lo) as f64 * (self.below(1 << 20) as f64 / (1 << 20) as f64),
                _ => (self.below(1 << 30) as f64 - (1 << 29) as f64) / 1000.0,
            };
            let v = plain(bits_of(v, t), t);
            if within(v, t, lo, hi) {
                return v;
            }
        }
        bits_of(lo.max(0).min(hi) as f64, t)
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
    /// The longest a buffer gets: 300, or what a note asks for, such as `n:0..5000`.
    fn most(lo: i128, hi: i128) -> i128 {
        if (300..=20_000).contains(&hi) { hi } else { hi.min(300) }.max(lo)
    }
    fn is_length(&self, i: usize) -> bool {
        self.job
            .params
            .iter()
            .any(|p| matches!(&p.kind, Kind::Buf { len, .. } if len.0.iter().any(|t| t.1.contains(&Size::Param(i)))))
    }
    fn is_field_length(&self, i: usize, leaf: usize) -> bool {
        let me = Size::Field(i, leaf);
        self.job
            .params
            .iter()
            .any(|p| matches!(&p.kind, Kind::Buf { len, .. } if len.0.iter().any(|t| t.1.contains(&me))))
    }

    /// Joins `n` elements into one list or tree, as element numbers plus one.
    fn join(&self, i: usize, n: usize, r: &mut Rng) -> Vec<u8> {
        let Kind::Buf { size, leaves, .. } = &self.job.params[i].kind else { unreachable!() };
        let mut b = vec![0u8; n * size];
        let ways: Vec<&Leaf> = leaves.iter().filter(|l| l.to == Some(i)).collect();
        // In which order the elements lie in memory. The first is where the argument points.
        let mut order: Vec<usize> = (0..n).collect();
        if r.chance(50) {
            (2..n).for_each(|k| order.swap(k, 1 + r.below(k as u64) as usize));
        }
        let mut free: Vec<(usize, usize)> = vec![];
        for (k, &e) in order.iter().enumerate() {
            if k > 0 {
                // Mostly bushy trees, sometimes long branches.
                let at = if r.chance(70) { r.below(free.len() as u64) as usize } else { free.len() - 1 };
                let (parent, way) = free.swap_remove(at);
                set(&mut b[parent * size..], ways[way].at, &ways[way].ty, e as i128 + 1);
            }
            free.extend((0..ways.len()).map(|w| (e, w)));
        }
        b
    }

    /// Gives a tree values that grow from left to right, as search trees need.
    fn sort_tree(&self, i: usize, b: &mut [u8], r: &mut Rng) {
        let Kind::Buf { size, leaves, .. } = &self.job.params[i].kind else { unreachable!() };
        let ways: Vec<&Leaf> = leaves.iter().filter(|l| l.to == Some(i)).collect();
        let (Some(key), true) = (leaves.iter().find(|l| l.ty.int().is_some()), !b.is_empty()) else { return };
        let (mut todo, mut v) = (vec![(0usize, false)], r.below(10) as i128 - 5);
        while let Some((e, ready)) = todo.pop() {
            if ready {
                if (key.lo..=key.hi).contains(&v) {
                    set(&mut b[e * size..], key.at, &key.ty, v);
                }
                v += 1 + r.below(3) as i128;
                continue;
            }
            let next = |w: &&Leaf| (get(&b[e * size..], w.at, &w.ty) as usize).checked_sub(1);
            for w in ways.iter().skip(1).rev() {
                todo.extend(next(w).map(|x| (x, false)));
            }
            todo.push((e, true));
            todo.extend(next(&ways[0]).map(|x| (x, false)));
        }
    }

    /// A few whole blocks, or one element more or less. The size of a block is a number in the code.
    fn round(&self, most: i128, r: &mut Rng) -> i128 {
        let blocks: Vec<i128> = self.job.hints.iter().copied().filter(|h| (most / 100..=most).contains(h)).collect();
        if blocks.is_empty() {
            return r.below(most as u64 + 1) as i128;
        }
        let block = r.pick(&blocks).max(1);
        block * (1 + r.below((most / block).min(8) as u64) as i128) + r.pick(&[0, 0, 1, -1])
    }

    fn make(&self, r: &mut Rng) -> Case {
        let ps = &self.job.params;
        let mut c: Case = vec![];
        for (i, p) in ps.iter().enumerate() {
            c.push(match &p.kind {
                Kind::Num { ty, lo, hi } if self.is_length(i) => {
                    let most = Self::most(*lo, *hi);
                    let v = match r.below(20) {
                        // A note asks for more than the usual. Any length in its range, so that long
                        // ones are not left to luck, and then those with something special about them.
                        3..=5 if most > 300 => *lo + r.below((most - *lo + 1) as u64) as i128,
                        7..=9 if most > 300 => self.round(most, r),
                        6 if most > 300 => r.number(ty, *lo, most, &self.job.hints),
                        0 if *lo < 0 => r.pick(&[-1, *lo]),
                        1 => r.number(ty, *lo, most, &self.job.hints),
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
                Kind::Buf { linked: true, .. } => {
                    let n = match r.below(20) {
                        0 => 30 + r.below(100),
                        1..=9 => r.below(5),
                        _ => r.below(12),
                    };
                    Arg::Buf(Some(self.join(i, n as usize, r)))
                }
                Kind::Buf { null, .. } => Arg::Buf(if *null && r.chance(3) { None } else { Some(vec![]) }),
            });
        }
        for i in 0..c.len() {
            // Memory behind a field is as long as the field says, and that is known by now.
            self.fit(&mut c);
            let Kind::Buf { size, leaves, .. } = &ps[i].kind else { continue };
            let Arg::Buf(Some(b)) = &mut c[i] else { continue };
            if let (Some(start), true) = (&self.starts[i], r.chance(50)) {
                b.copy_from_slice(start);
                continue;
            }
            // Fields that a note limits, all at their lowest: a state in which nothing has happened yet.
            let limited = |l: &Leaf| !l.ty.is_ptr() && !l.ty.is_float() && (l.lo, l.hi) != bounds(&l.ty);
            let fresh = leaves.iter().any(limited) && r.chance(33);
            let style = r.below(6);
            let same = r.next() as i128;
            for (k, e) in b.chunks_exact_mut(*size).enumerate() {
                for (x, l) in leaves.iter().enumerate() {
                    if l.ty.is_ptr() {
                        if l.to.is_some_and(|j| j != i) {
                            set(e, l.at, &l.ty, 1);
                        }
                        continue;
                    }
                    let v = match style {
                        _ if fresh && limited(l) => l.lo,
                        _ if self.is_field_length(i, x) => {
                            let n = if r.chance(4) { -1 } else { r.below(24) as i128 };
                            n.clamp(l.lo, l.hi)
                        }
                        0..=2 if l.ty.is_float() => bits_of(r.below(5) as f64, &l.ty),
                        3 | 4 if l.ty.is_float() => r.number(&l.ty, l.lo, l.hi, &self.job.hints),
                        0 | 1 => r.below(5) as i128,
                        2 => k as i128 * 2 + r.below(2) as i128,
                        3 => l.ty.int().map_or(same & 1, |i| i.wrap(same)),
                        4 if l.lo < 0 => r.below(200) as i128 - 100,
                        _ => r.number(&l.ty, l.lo, l.hi, &self.job.hints),
                    };
                    let v = if within(v, &l.ty, l.lo, l.hi) { v } else { r.number(&l.ty, l.lo, l.hi, &self.job.hints) };
                    set(e, l.at, &l.ty, v);
                }
            }
            if self.linked(i) && leaves.iter().filter(|l| l.to == Some(i)).count() == 2 && r.chance(50) {
                self.sort_tree(i, b, r);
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
                let same = leaves.iter().find(|l| l.ty == *ty).filter(|_| leaves.len() == 1 || self.linked(j));
                if let (Some(l), false) = (same, b.is_empty()) {
                    let k = r.below((b.len() / size) as u64) as usize;
                    let v = get(b, k * size + l.at, ty);
                    if within(v, ty, *lo, *hi) {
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
                (Arg::Num(v), Kind::Num { ty: ty @ Ty::Float(_), lo, hi }) => {
                    let d = decimal(*v, ty);
                    let n = match r.below(4) {
                        0 => r.number(ty, *lo, *hi, &self.job.hints),
                        1 => bits_of(d * r.pick(&[2.0, 0.5, -1.0, 1.0001]), ty),
                        _ => bits_of(d + r.pick(&[1.0, -1.0, 0.25, -0.01]), ty),
                    };
                    let n = plain(n, ty);
                    if within(n, ty, *lo, *hi) {
                        *v = n;
                    }
                }
                (Arg::Num(v), Kind::Num { ty, lo, hi }) => {
                    let n = if r.chance(60) {
                        *v + r.below(5) as i128 - 2
                    } else {
                        r.number(ty, *lo, *hi, &self.job.hints)
                    };
                    let hi = if self.is_length(i) { Self::most(*lo, *hi) } else { *hi };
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
                    if !l.ty.is_ptr() {
                        let v = r.number(&l.ty, l.lo, l.hi, &self.job.hints);
                        let long = self.is_field_length(i, leaves.iter().position(|x| x.at == l.at).unwrap());
                        set(
                            &mut b[k..k + size],
                            l.at,
                            &l.ty,
                            if long { v.clamp(l.lo.max(-1), Self::most(l.lo.max(-1), l.hi)) } else { v },
                        );
                    }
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
        if t.is_float() {
            let d = decimal(v, t);
            return match d {
                _ if !d.is_finite() => 5000,
                _ if d == 0.0 => d.is_sign_negative() as i128,
                _ if d.fract() == 0.0 && d.abs() < 1e6 => d.abs() as i128 * 2 + (d < 0.0) as i128,
                _ => 2000 + format!("{d:?}").len() as i128 * 100 + d.abs().min(99.0) as i128,
            };
        }
        if t.is_ptr() {
            return (v != 0) as i128;
        }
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
                        for n in simpler(*v, ty) {
                            if within(n, ty, *lo, *hi) {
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
                    (Arg::Buf(Some(b)), Kind::Buf { size, leaves, len, linked, .. }) => {
                        let n = b.len() / size;
                        for k in (0..n.min(64)).filter(|_| *linked) {
                            // Take element `k` out. Whatever led to it now leads where it led first.
                            let first = leaves.iter().find(|l| l.to == Some(i)).unwrap();
                            let next = get(&b[k * size..], first.at, &first.ty) as usize;
                            if k == 0 && next != 2 && n > 1 {
                                continue;
                            }
                            alter(&|d| {
                                let Arg::Buf(Some(b)) = &mut d[i] else { return };
                                for e in (0..n).filter(|e| *e != k) {
                                    for l in leaves.iter().filter(|l| l.to == Some(i)) {
                                        let mut p = get(&b[e * size..], l.at, &l.ty) as usize;
                                        p = if p == k + 1 { next } else { p };
                                        p -= (p > k + 1) as usize;
                                        set(&mut b[e * size..], l.at, &l.ty, p as i128);
                                    }
                                }
                                b.drain(k * size..(k + 1) * size);
                            });
                        }
                        // Dropping an element means one less in the length parameter.
                        if let [(_, ps)] = len.0.as_slice() {
                            if let [Size::Param(p)] = ps.as_slice() {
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
                            // Cutting a pointer to other memory would break what the function was promised.
                            let kept = l.ty.is_ptr() && l.to != Some(i);
                            for m in simpler(v, &l.ty).into_iter().filter(|_| !kept) {
                                if m != v && (l.ty.is_ptr() || within(m, &l.ty, l.lo, l.hi)) {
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
    let mut image = std::ptr::null_mut();
    let (checked, plain, fast) = match &job.old {
        Old::Builds { checked, plain, fast, index } => {
            (Lib::c(checked, *index)?, Some(Lib::c(plain, *index)?), Some(Lib::c(fast, *index)?))
        }
        Old::Exe { path, rva, runtime } => {
            let rt = load(runtime, 0)?;
            // DONT_RESOLVE_DLL_REFERENCES: map and relocate the exe without starting it.
            let exe = load(path, 1)?;
            image = exe;
            (Lib::new(rt, rt, unsafe { exe.byte_add(*rva as usize) })?, None, None)
        }
    };
    let new = match &job.new {
        New::Rust { dll, symbol: s, .. } => {
            let lib = load(dll, 0)?;
            Some(Lib::new(lib, lib, symbol(lib, s)?)?)
        }
        New::C { checked, index, .. } => Some(Lib::c(checked, *index)?),
        New::None => None,
    };
    let whole = match &job.new {
        New::C { whole: Some(path), index, .. } => {
            let l = Lib::c(path, *index)?;
            unsafe { *(symbol(l.lib, "rf_image")? as *mut *mut c_void) = image };
            Some(l)
        }
        _ => None,
    };
    // Branches are counted in a build without the sanitizer, which adds its own.
    let cover = match (&job.new, &plain) {
        (New::C { plain, index, .. }, None) => Some(Lib::c(plain, *index)?),
        _ => None,
    };
    let mut job = job;
    job.hints.extend(job.decimals.iter().map(|d| *d as i128 + (1 << 64)));
    let arenas = job.params.iter().map(|_| Arena::new()).collect();
    let starts = job
        .params
        .iter()
        .map(|p| {
            let (g, Kind::Buf { size, leaves, .. }) = (p.global?, &p.kind) else { return None };
            let mut b = unsafe { std::slice::from_raw_parts(*checked.globals.add(g), *size) }.to_vec();
            leaves.iter().filter(|l| l.ty.is_ptr()).for_each(|l| set(&mut b, l.at, &l.ty, 0));
            Some(b)
        })
        .collect();
    let rig = Rig { job, checked, plain, fast, new, whole, arenas, starts };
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
            checked: Lib {
                call: dummy,
                func: std::ptr::null_mut(),
                body: std::ptr::null_mut(),
                lib: std::ptr::null_mut(),
                block: None,
                give: None,
                globals: std::ptr::null(),
            },
            plain: None,
            fast: None,
            new: None,
            whole: None,
            arenas: vec![],
            starts: vec![],
        };
        let input = shown.show(&case);
        if turn == Turn::Old && o.differs.is_some() {
            // The difference stands; only making its input smaller took too long.
        } else if turn == Turn::Old {
            o.error = Some(format!("{ENDLESS} on {input}"));
        } else if turn == Turn::Defined {
            o.differs = Some(Found { input, old: "finishes".into(), new: "never finishes".into() });
        } else {
            o.error = Some(format!("{HANG} ({input})"));
        }
        std::fs::write(&out, serde_json::to_string(&o).unwrap()).ok();
        std::process::exit(0);
    });

    // Machine code has no fuel counter, so the watchdog minds it.
    let old_run = |c: &Case, o: &Outcome| -> Ran {
        if rig.plain.is_none() {
            *NOW.lock().unwrap() = Some((c.clone(), o.clone(), Turn::Old));
            SINCE.store(started.elapsed().as_millis() as u64 + 1, Ordering::SeqCst);
        }
        let r = rig.old(c);
        SINCE.store(0, Ordering::SeqCst);
        r
    };
    let new_run = |c: &Case, o: &Outcome, defined: bool| -> Option<Ran> {
        let lib = rig.new.as_ref()?;
        *NOW.lock().unwrap() = Some((c.clone(), o.clone(), if defined { Turn::Defined } else { Turn::Undefined }));
        SINCE.store(started.elapsed().as_millis() as u64 + 1, Ordering::SeqCst);
        let r = rig.run(lib, c, false, true);
        SINCE.store(0, Ordering::SeqCst);
        Some(r)
    };

    // Past the guessed end of a table, the version that reads the exe's own memory answers.
    let beyond = |c: &Case, r: &Ran| -> Option<Ran> {
        let whole = rig.whole.as_ref().filter(|_| matches!(r, Ran::Trap(m) if m == trap_name(18)))?;
        SINCE.store(started.elapsed().as_millis() as u64 + 1, Ordering::SeqCst);
        let r = rig.run(whole, c, false, true);
        SINCE.store(0, Ordering::SeqCst);
        Some(r)
    };
    let mut o = Outcome { small: rig.job.small, ..Default::default() };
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
        let first = old_run(&c, &o);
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
                        let small = rig.shrink(c.clone(), &|c| matches!(old_run(c, &o), Ran::Trap(w) if w == what));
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
                if want.lost() {
                    return Err("a pointer ends up somewhere the tester cannot follow".into());
                }
                if rig.plain.as_ref().or(cover.as_ref()).is_some_and(|p| p.fresh()) && good.len() < 200 {
                    good.push(c.clone());
                }
                if leaks > 0 {
                    o.leaks += 1;
                    if o.leak_input.is_empty() {
                        let small = rig.shrink(c.clone(), &|c| matches!(old_run(c, &o), Ran::Fine(_, l) if l > 0));
                        o.leak_input = rig.show(&small);
                    }
                }
                let Some(got) = new_run(&c, &o, true) else { continue };
                if matches!(&got, Ran::Fine(g, l) if want.is(g) && *l <= leaks) {
                    o.agreed += 1;
                    continue;
                }
                let more = beyond(&c, &got);
                if matches!(&more, Some(Ran::Fine(g, l)) if want.is(g) && *l <= leaks) {
                    let what = format!("{OUTSIDE}, whose end is only a guess");
                    let k = o.undefined.iter().position(|u| u.what == what).unwrap_or_else(|| {
                        let input = rig.show(&c);
                        let what = what.clone();
                        o.undefined.push(Undefined { what, input, ..Default::default() });
                        o.undefined.len() - 1
                    });
                    o.undefined[k].count += 1;
                    o.undefined[k].stopped += 1;
                    o.undefined[k].message = trap_name(18).into();
                    continue;
                }
                let got = more.unwrap_or(got);
                // Keep what was found, in case a smaller input takes the old program too long.
                let found = |c: &Case, want: &Seen, got: &Ran| {
                    let (old, new) = match got {
                        Ran::Fine(g, _) if want.is(g) => ("frees its memory".into(), "loses memory".into()),
                        Ran::Fine(g, _) => (rig.say(c, want, Some(g)), rig.say(c, g, Some(want))),
                        Ran::Trap(m) => (rig.say(c, want, None), format!("stops: {m}")),
                        _ => (rig.say(c, want, None), "never finishes".into()),
                    };
                    Some(Found { input: rig.show(c), old, new })
                };
                o.differs = found(&c, &want, &got);
                let small = if rig.job.stop_at_first {
                    c
                } else {
                    rig.shrink(c, &|c| match old_run(c, &o) {
                        Ran::Fine(want, leaks) => match new_run(c, &o, true).map(|r| beyond(c, &r).unwrap_or(r)) {
                            Some(Ran::Fine(g, l)) => !want.is(&g) || l > leaks,
                            _ => true,
                        },
                        _ => false,
                    })
                };
                let Ran::Fine(want, _) = old_run(&small, &o) else {
                    return Err("an input stopped being repeatable".into());
                };
                let Some(got) = new_run(&small, &o, true).map(|r| beyond(&small, &r).unwrap_or(r)) else { break };
                o.differs = found(&small, &want, &got);
                break;
            }
        }
    }
    if let Some(p) = rig.plain.as_ref().or(cover.as_ref()) {
        (o.branches, o.branches_hit) = p.branches();
    }
    Ok(o)
}

#[rustfmt::skip]
unsafe extern "C" fn dummy(_: *mut c_void, _: *const u64, _: i64, _: i32, _: i32, _: i32, _: Option<Look>, _: *mut c_void, _: *mut Report) -> u64 {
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

/// Not a fault of the old program: the exe does not say where a table ends.
pub const OUTSIDE: &str = "reading outside a table of the exe";
const ENDLESS: &str = "the old program never finishes";

/// Like `run_once`, and again with small numbers when an exe takes too long on others.
fn run_one(me: &std::path::Path, job: &Job, dir: &std::path::Path, i: usize) -> Outcome {
    let o = run_once(me, job, dir, i);
    // The recovered C is compiled with every check on, so it may just be slower than the exe.
    let new = matches!(job.old, Old::Exe { .. }) && o.differs.as_ref().is_some_and(|d| d.new == "never finishes");
    if job.small || !new && !o.error.as_ref().is_some_and(|e| e.starts_with(ENDLESS)) {
        return o;
    }
    let mut job = job.clone();
    job.small = true;
    for p in &mut job.params {
        if let Kind::Num { ty, lo, hi } = &mut p.kind {
            if !ty.is_float() {
                (*lo, *hi) = ((*lo).max(-SMALL), (*hi).min(SMALL));
            }
        }
    }
    run_once(me, &job, dir, i)
}

fn run_once(me: &std::path::Path, job: &Job, dir: &std::path::Path, i: usize) -> Outcome {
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
