//! Old C against new Rust: build both, run the tester, collect one result per function.

use crate::cast::*;
use crate::contract::{self, Param};
use crate::engine::{self, Job, New, Old, Outcome, Ret};
use crate::plan;
use crate::rir::{RFn, RT};
use crate::toolchain::Tools;
use crate::translate::{self, Output};
use serde::Serialize;
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Matches,
    Differs,
    Unchecked,
}

#[derive(Clone, Debug, Serialize)]
pub struct FnReport {
    pub name: String,
    pub line: u32,
    /// The header it stands in, if not the file itself.
    pub file: String,
    pub old: String,
    pub new: Option<String>,
    pub verdict: Verdict,
    /// Why it could not be checked.
    pub reason: Option<String>,
    /// `refused`, `rustc`, `contract`, `undefined` or `tester`: who said no.
    pub stage: Option<String>,
    pub is_unsafe: bool,
    pub unsafe_why: Option<String>,
    pub assumes: Vec<String>,
    pub outcome: Option<Outcome>,
}

#[derive(Clone, Debug, Serialize)]
pub struct FileReport {
    pub title: String,
    pub kind: String,
    pub old_language: String,
    pub new_language: String,
    pub functions: Vec<FnReport>,
    pub seconds: f64,
}

#[derive(Clone)]
pub struct Options {
    pub cases: u32,
    pub millis: u64,
    pub seed: u64,
    pub out: PathBuf,
}

const LINT: &str = "#![allow(dead_code, unused, non_snake_case, static_mut_refs, arithmetic_overflow, unconditional_panic, unconditional_recursion, overflowing_literals)]\n";

pub fn slashes(p: &Path) -> String {
    p.to_string_lossy().replace("\\\\?\\", "").replace('\\', "/")
}

/// Builds the runtime once per output folder.
fn runtime(t: &Tools, dir: &Path) -> Result<(), String> {
    let (c, text) = (dir.join("rf_rt.c"), include_str!("../rt/rf_rt.c"));
    if dir.join("rf_rt.o").is_file() && std::fs::read_to_string(&c).is_ok_and(|t| t == text) {
        return Ok(());
    }
    std::fs::write(c, text).map_err(|e| e.to_string())?;
    t.clang(dir, &["-O1", "-w", "-fms-runtime-lib=dll", "-c", "rf_rt.c", "-o", "rf_rt.o"])
}

/// A function that returns a whole struct, for a caller that can only take a number: the struct
/// goes to the memory behind one more argument.
fn give_struct(f: &Function) -> String {
    let one = |(i, p): (usize, &Var)| match &p.ty {
        Ty::Ptr(_) => format!("void *a{i}, "),
        Ty::Float(32) => format!("float a{i}, "),
        Ty::Float(_) => format!("double a{i}, "),
        _ => format!("long long a{i}, "),
    };
    let params: String = f.params.iter().enumerate().map(one).collect();
    let args: Vec<String> = (0..f.params.len()).map(|i| format!("a{i}")).collect();
    let n = &f.name;
    format!(
        "static void rf_give_{n}({params}void *to)\n{{\n    __typeof__(&{n}) volatile f = {n}; /* called for real, so that its branches count */\n    __auto_type r = f({});\n    __builtin_memcpy(to, &r, sizeof r);\n}}\n",
        args.join(", ")
    )
}

/// The three builds of one C file. `names` become the entries of the call table.
pub fn build_c(
    t: &Tools,
    dir: &Path,
    stem: &str,
    source: &Path,
    names: &[String],
    prog: &Program,
) -> Result<[String; 3], String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let by_value = |p: &Var| matches!(p.ty, Ty::Struct(_));
    let whole = |f: &&Function| matches!(f.ret, Ty::Struct(_)) && !f.params.iter().any(by_value);
    let given: Vec<&Function> = prog.functions.iter().filter(whole).filter(|f| names.contains(&f.name)).collect();
    let entry = |n: &String| match given.iter().any(|f| f.name == *n) {
        true => format!("(void *)rf_give_{n}"),
        false => format!("(void *){n}"),
    };
    let table: Vec<String> = names.iter().map(entry).collect();
    let bodies: Vec<String> = names.iter().map(|n| format!("(void *){n}")).collect();
    let unit = format!(
        "#define malloc rf_malloc\n#define calloc rf_calloc\n#define free rf_free\n#define realloc rf_realloc\n#define _wassert rf_assert\n#include \"{}\"\n#undef malloc\n#undef calloc\n#undef free\n{}\
         __declspec(dllexport) void **rf_table(void)\n{{\n    static void *t[] = {{{}, 0}};\n    return t;\n}}\n\
         __declspec(dllexport) void **rf_bodies(void)\n{{\n    static void *t[] = {{{}, 0}};\n    return t;\n}}\n\
         __declspec(dllexport) void **rf_globals(void)\n{{\n    static void *t[] = {{{} 0}};\n    return t;\n}}\n",
        slashes(source),
        given.iter().map(|f| give_struct(f)).collect::<String>(),
        table.join(", "),
        bodies.join(", "),
        prog.globals
            .iter()
            .map(|g| if prog.hidden.contains(&g.id) { "0,".into() } else { format!("(void *)&{},", g.name) })
            .collect::<String>()
    );
    // The same C, runtime and flags give the same builds, so keep them.
    let text = std::fs::read_to_string(source).map_err(|e| e.to_string())?;
    let key = format!(
        "{}\n{:?}\n{unit}\n{text}\n{}\n{}\n{}",
        t.clang.display(),
        t.flags,
        prog.headers,
        include_str!("../rt/rf_rt.c"),
        include_str!("check.rs")
    );
    let dlls = ["checked", "plain", "fast"].map(|k| dir.join(format!("{stem}_{k}.dll")));
    let key_file = dir.join(format!("{stem}_builds.key"));
    if std::fs::read_to_string(&key_file).is_ok_and(|k| k == key) && dlls.iter().all(|d| d.is_file()) {
        return Ok(dlls.map(|d| slashes(&d)));
    }
    std::fs::remove_file(&key_file).ok();
    std::fs::write(dir.join(format!("{stem}_unit.c")), unit).map_err(|e| e.to_string())?;
    runtime(t, dir)?;
    let unit = format!("{stem}_unit.c");
    let cover = "-fsanitize-coverage=trace-pc-guard,pc-table";
    let kinds: [(&str, Vec<&str>); 3] = [
        (
            "checked",
            vec![
                "-O1",
                "-fsanitize=undefined,float-cast-overflow",
                "-fsanitize-trap=undefined,float-cast-overflow",
                cover,
                "-ftrivial-auto-var-init=pattern",
            ],
        ),
        ("plain", vec!["-O0", cover, "-ftrivial-auto-var-init=zero"]),
        ("fast", vec!["-O2"]),
    ];
    let results: Vec<Result<String, String>> = std::thread::scope(|s| {
        let hs: Vec<_> = kinds
            .iter()
            .map(|(k, flags)| {
                let (unit, stem) = (&unit, stem);
                s.spawn(move || {
                    let dll = format!("{stem}_{k}.dll");
                    let mut a = vec![
                        "-w",
                        "-std=c11",
                        "-fms-runtime-lib=dll",
                        "-shared",
                        "-Xlinker",
                        "/nodefaultlib:libcmt",
                        "-Xlinker",
                        "/defaultlib:ucrt",
                        // A file may call what stands in other files. What does so is refused and never run.
                        "-Xlinker",
                        "/force:unresolved",
                    ];
                    a.extend(flags);
                    a.extend(t.flags.iter().map(|f| f.as_str()));
                    a.extend([unit.as_str(), "rf_rt.o", "-o", dll.as_str()]);
                    t.clang(dir, &a)?;
                    Ok(slashes(&dir.join(&dll)))
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut it = results.into_iter();
    let built = [it.next().unwrap()?, it.next().unwrap()?, it.next().unwrap()?];
    std::fs::write(&key_file, key).map_err(|e| e.to_string())?;
    Ok(built)
}

/// Rust glue that turns raw test arguments into slices and references, and panics into text.
fn wrapper(f: &RFn, path: &str, symbol: &str) -> String {
    let mut args = vec![];
    for (i, p) in f.params.iter().enumerate() {
        fn one(t: &RT, i: usize) -> String {
            match t {
                RT::Int(k) => format!("a({i}) as {}", k.rust()),
                RT::Bool => format!("a({i}) & 1 != 0"),
                RT::Float(32) => format!("f32::from_bits(a({i}) as u32)"),
                RT::Float(_) => format!("f64::from_bits(a({i}))"),
                RT::Slice(e, m) => {
                    let m = if *m { "_mut" } else { "" };
                    format!("std::slice::from_raw_parts{m}(a({i}) as *mut {}, l({i}))", ty(e))
                }
                RT::Ref(e, m) => format!("&{}*(a({i}) as *mut {})", if *m { "mut " } else { "" }, ty(e)),
                RT::Raw(e) => format!("a({i}) as *mut {}", ty(e)),
                RT::Opt(t) => format!("if a({i}) == 0 {{ None }} else {{ Some({}) }}", one(t, i)),
                _ => "unreachable!()".into(),
            }
        }
        args.push(one(&p.ty, i));
    }
    fn ty(t: &RT) -> String {
        match t {
            RT::Struct(s) => format!("new::{s}"),
            RT::Array(t, n) => format!("[{}; {n}]", ty(t)),
            t => t.show(),
        }
    }
    let call = format!("{path}::{}({})", f.name, args.join(", "));
    let body = match &f.ret {
        RT::Vec(_) => format!("keep(Some({call}), k, room)"),
        RT::Slice(..) | RT::Text => format!("({call}).as_ptr() as u64"),
        RT::Opt(t) if matches!(**t, RT::Vec(_)) => format!("keep({call}, k, room)"),
        RT::Opt(_) => format!("({call}).map_or(0, |s| s.as_ptr() as u64)"),
        RT::Unit => format!("{call}; 0"),
        // Returned whole: it goes to the memory behind one more argument.
        t @ RT::Struct(_) => format!("*(a({}) as *mut {}) = {call}; 0", f.params.len(), ty(t)),
        RT::Float(_) => format!("({call}).to_bits() as u64"),
        _ => format!("({call}) as u64"),
    };
    format!(
        "#[no_mangle]\npub unsafe extern \"C\" fn {symbol}(a: *const u64, l: *const usize, r: *mut u64, m: *mut u8, n: usize, k: *mut u8, room: usize) -> usize {{\n    \
         let a = |i: usize| *a.add(i);\n    let l = |i: usize| *l.add(i);\n    run(r, m, n, || {{ {body} }})\n}}\n\n"
    )
}

const GLUE: &str = r#"
static mut SAID: String = String::new();
static ONCE: std::sync::Once = std::sync::Once::new();

unsafe fn keep<T>(v: Option<Vec<T>>, k: *mut u8, room: usize) -> u64 {
    let Some(v) = v else { return 0 };
    let size = std::mem::size_of_val(v.as_slice());
    std::ptr::copy_nonoverlapping(v.as_ptr() as *const u8, k, size.min(room));
    size as u64 + 1
}

unsafe fn run(r: *mut u64, m: *mut u8, n: usize, f: impl FnOnce() -> u64) -> usize {
    ONCE.call_once(|| {
        std::panic::set_hook(Box::new(|i| {
            let s = i.payload().downcast_ref::<&str>().map(|s| s.to_string());
            let s = s.or_else(|| i.payload().downcast_ref::<String>().cloned());
            unsafe { SAID = s.unwrap_or_else(|| "it panicked".into()) };
        }))
    });
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(v) => {
            *r = v;
            0
        }
        Err(_) => {
            let k = SAID.len().min(n);
            std::ptr::copy_nonoverlapping(SAID.as_ptr(), m, k);
            k
        }
    }
}

"#;

/// One function that rustc would not accept, and why.
pub struct Rejected {
    pub code: String,
    pub message: String,
}

/// Compiles the wrappers; functions rustc rejects are dropped and the rest tried again.
/// `text` makes the module's source from the names that are still in.
fn build_rust(
    t: &Tools,
    dir: &Path,
    stem: &str,
    all: &[(String, &RFn, Vec<String>)],
    globals: &[Var],
    text: &dyn Fn(&HashSet<String>) -> String,
) -> Result<(String, BTreeMap<String, Rejected>), String> {
    let mut out_names: HashSet<String> = HashSet::new();
    let mut rejected = BTreeMap::new();
    let (module, harness, dll) = (format!("{stem}_new.rs"), format!("{stem}_harness.rs"), format!("{stem}_new.dll"));
    for _ in 0..12 {
        let src = test_heap(&text(&out_names));
        std::fs::write(dir.join(&module), &src).map_err(|e| e.to_string())?;
        let mut h = format!("{LINT}#[path = \"{module}\"]\nmod new;\n{GLUE}{}", global_table(globals, &src));
        for (n, f, _) in all.iter().filter(|a| !out_names.contains(&a.0)) {
            h += &wrapper(f, "new", &format!("rf_new_{n}"));
        }
        std::fs::write(dir.join(&harness), h).map_err(|e| e.to_string())?;
        let r = t.rustc(
            dir,
            &[
                "--edition",
                "2021",
                "--crate-type",
                "cdylib",
                "-C",
                "opt-level=1",
                "-C",
                "overflow-checks=on",
                "-C",
                "debug-assertions=off",
                "-C",
                "link-arg=rf_rt.o",
                "-o",
                &dll,
                &harness,
            ],
        );
        let Err(log) = r else { return Ok((slashes(&dir.join(&dll)), rejected)) };
        let before = rejected.len();
        let lines: Vec<&str> = src.lines().collect();
        for m in log.lines().filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok()) {
            if m["level"] != "error" {
                continue;
            }
            for s in m["spans"].as_array().into_iter().flatten().filter(|s| s["is_primary"] == true) {
                let at = s["line_start"].as_u64().unwrap_or(1) as usize;
                if !s["file_name"].as_str().unwrap_or("").ends_with(&module) {
                    continue;
                }
                let owner = lines[..at.min(lines.len())].iter().rev().find_map(|l| fn_name(l));
                if let Some(n) = owner {
                    rejected.entry(n).or_insert(Rejected {
                        code: m["code"]["code"].as_str().unwrap_or("").into(),
                        message: m["message"].as_str().unwrap_or("").into(),
                    });
                }
            }
        }
        if rejected.len() == before {
            return Err(format!("rustc failed on the test build:\n{log}"));
        }
        out_names = rejected.keys().cloned().collect();
        // Whoever calls a rejected function cannot run either.
        loop {
            let more: Vec<(String, String)> = all
                .iter()
                .filter(|a| !out_names.contains(&a.0))
                .filter_map(|a| Some((a.0.clone(), a.2.iter().find(|c| out_names.contains(*c))?.clone())))
                .collect();
            if more.is_empty() {
                break;
            }
            for (n, c) in more {
                out_names.insert(n.clone());
                rejected.insert(
                    n,
                    Rejected { code: String::new(), message: format!("it calls `{c}`, which rustc rejects") },
                );
            }
        }
    }
    Err("rustc kept finding new errors".into())
}

/// The test build gets its memory from our runtime, which notices every mistake with it.
fn test_heap(src: &str) -> String {
    let mut heap = translate::HEAP.to_string();
    for f in ["malloc", "calloc", "realloc", "free"] {
        heap = heap.replace(&format!("    pub fn {f}("), &format!("    #[link_name = \"rf_{f}\"]\n    pub fn {f}("));
    }
    // The formatter may have changed the spacing, but not the lines.
    let mut out = String::new();
    let mut inside = false;
    for l in src.lines() {
        if l.starts_with("extern \"C\" {") {
            inside = true;
            out += &heap;
        }
        if !inside {
            out += l;
            out.push('\n');
        }
        inside &= l != "}";
    }
    out
}

/// Addresses of the global variables, in the order of `globals`; NULL for those the Rust lacks.
fn global_table(globals: &[Var], src: &str) -> String {
    let one = |g: &Var| {
        let n = g.name.to_uppercase();
        if src.contains(&format!("pub static mut {n}:")) {
            format!("std::ptr::addr_of_mut!(new::{n}) as *mut u8")
        } else {
            "std::ptr::null_mut()".into()
        }
    };
    let list: Vec<String> = globals.iter().map(one).collect();
    let n = list.len() + 1;
    format!(
        "#[no_mangle]\npub unsafe extern \"C\" fn rf_globals() -> *const *mut u8 {{\n    static mut T: [*mut u8; {n}] = [std::ptr::null_mut(); {n}];\n    \
         T = [{}, std::ptr::null_mut()];\n    std::ptr::addr_of!(T) as *const *mut u8\n}}\n\n",
        list.join(", ")
    )
    .replace("[, ", "[")
}

fn fn_name(line: &str) -> Option<String> {
    let l = line.strip_prefix("pub ")?;
    let l = l.strip_prefix("unsafe ").unwrap_or(l).strip_prefix("fn ")?;
    Some(l.split(['(', '<']).next()?.to_string())
}

/// The formatted text of each function in a Rust file.
pub fn split_rust(src: &str) -> BTreeMap<String, String> {
    let mut m = BTreeMap::new();
    let mut cur: Option<(String, String)> = None;
    for l in src.lines() {
        if let Some(n) = fn_name(l) {
            cur = Some((n, String::new()));
        }
        if let Some((n, t)) = &mut cur {
            t.push_str(l);
            t.push('\n');
            if l == "}" || (t.lines().count() == 1 && l.ends_with('}')) {
                m.insert(n.clone(), t.trim_end().to_string());
                cur = None;
            }
        }
    }
    m
}

/// Spelled out, so that a rustfmt.toml nearby cannot change what we write.
const STYLE: &str = "max_width=100,use_small_heuristics=Default";

pub fn format_rust(t: &Tools, dir: &Path, name: &str, src: &str) -> String {
    let p = dir.join(name);
    if std::fs::write(&p, src).is_err() {
        return src.into();
    }
    let fmt = t.rustc.with_file_name("rustfmt.exe");
    let ok = std::process::Command::new(fmt)
        .args(["--edition", "2021", "--config", STYLE])
        .arg(&p)
        .output()
        .is_ok_and(|o| o.status.success());
    let text = std::fs::read_to_string(&p).unwrap_or_default().replace("\r\n", "\n");
    if ok {
        text
    } else {
        src.into()
    }
}

/// The whole translation as one readable Rust file.
pub fn rust_file(t: &Tools, dir: &Path, stem: &str, o: &Output) -> String {
    let mut s = o.prelude.clone();
    for d in &o.done {
        s += &d.rust.print();
        s.push('\n');
    }
    format_rust(t, dir, &format!("{stem}.rs"), &s)
}

/// Numbers written in a function and everything it calls.
pub fn hints(p: &Program, f: &Function) -> (Vec<i128>, Vec<u64>) {
    let mut v: Vec<i128> = vec![];
    let mut decimals: Vec<u64> = vec![];
    let mut todo = vec![f.name.clone()];
    let mut done = HashSet::new();
    while let Some(n) = todo.pop() {
        if !done.insert(n.clone()) {
            continue;
        }
        let Some(f) = p.functions.iter().find(|f| f.name == n) else { continue };
        plan::walk_fn(f, &mut |e| {
            v.extend(translate::const_of(e));
            if let Ek::Float(d) = e.k {
                decimals.push(d.to_bits());
            }
        });
        f.body.iter().for_each(|s| {
            walk_stmts(s, &mut |s| {
                if let Sk::Switch(_, c) = &s.k {
                    v.extend(c.iter().flat_map(|c| &c.labels).filter_map(translate::const_of))
                }
            })
        });
        todo.extend(translate::callees(f));
    }
    v.sort();
    v.dedup();
    decimals.sort();
    decimals.dedup();
    (v, decimals)
}

/// How to test one function.
#[derive(Clone)]
pub struct Contract {
    params: Vec<Param>,
    shapes: Vec<contract::Shape>,
    ret: Ret,
    ret_shape: Option<usize>,
}

pub fn contract_for(p: &Program, o: &Output, f: &Function) -> Result<Contract, String> {
    let mut words = f.words.clone();
    let mut ps: Vec<(String, Ty)> = f.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
    let ids: Vec<DeclId> = f.params.iter().map(|p| p.id).collect();
    // A whole struct comes back through one more pointer; see `give_struct` and `wrapper`.
    let whole = matches!(f.ret, Ty::Struct(_));
    if whole {
        let mut name = String::from("result");
        while ps.iter().any(|p| p.0 == name) {
            name.push('_');
        }
        words += &format!(" {name}[1]");
        ps.push((name, Ty::Ptr(Box::new(f.ret.clone()))));
    }
    let plan = o.plans.get(&f.name);
    let mut params = contract::params(&ps, &ids, plan, &words, &p.structs)?;
    if whole {
        params[f.params.len()].output = true;
    }
    // Global variables, also those of the functions it calls.
    let (mut todo, mut seen, mut used) = (vec![f.name.clone()], HashSet::new(), HashSet::new());
    while let Some(n) = todo.pop() {
        let Some(g) = p.functions.iter().find(|g| g.name == n).filter(|_| seen.insert(n.clone())) else { continue };
        plan::walk_fn(g, &mut |e| {
            if let Ek::Var(id, _) = &e.k {
                used.insert(*id);
            }
        });
        todo.extend(translate::callees(g));
    }
    let globals: Vec<(usize, &Var)> = p.globals.iter().enumerate().filter(|g| used.contains(&g.1.id)).collect();
    if let Some(g) = globals.iter().find(|g| p.hidden.contains(&g.1.id)) {
        return Err(format!("it keeps `{}` between calls, where the tester cannot reach it", g.1.name));
    }
    contract::globals(&mut params, &globals, &words, &p.structs)?;
    let (shapes, ret_shape) = contract::shapes(&mut params, &f.ret, &p.structs)?;
    let ret = match (&f.ret, plan.and_then(|p| p.ret)) {
        (Ty::Ptr(_), Some((plan::RetPtr::Text, _))) => Ret::Text,
        (Ty::Ptr(_), _) => Ret::Pointer,
        (Ty::Struct(_), _) => Ret::Number(Ty::Void),
        _ => Ret::Number(f.ret.clone()),
    };
    Ok(Contract { params, shapes, ret, ret_shape })
}

/// The numbers written in a piece of new code. A mistake may hide behind a number that
/// the old code never mentions.
fn numbers(text: &str) -> Vec<i128> {
    let mut v = vec![];
    let word = |c: char| c.is_alphanumeric() || c == '_';
    for w in text.split(|c| !word(c)).filter(|w| w.starts_with(|c: char| c.is_ascii_digit())) {
        let w = w.replace('_', "").to_lowercase();
        let (digits, base) = match w.get(..2) {
            Some("0x") => (&w[2..], 16),
            Some("0b") => (&w[2..], 2),
            _ => (&w[..], 10),
        };
        let end = digits.find(|c: char| !c.is_digit(base)).unwrap_or(digits.len());
        v.extend(i128::from_str_radix(&digits[..end], base).ok().filter(|n| *n <= u64::MAX as i128));
    }
    // `b'x'` and `'x'`
    v.extend(text.split('\'').skip(1).step_by(2).filter(|c| c.len() == 1).map(|c| c.as_bytes()[0] as i128));
    let minus: Vec<i128> = v.iter().map(|n| -n).collect();
    v.extend(minus);
    v.sort();
    v.dedup();
    v
}

/// Adds them to a job, unless the old code already has them.
fn also(j: &mut Job, text: &str) {
    let more: Vec<i128> = numbers(text).into_iter().filter(|n| !j.hints.contains(n)).collect();
    j.hints.extend(more);
}

fn job(p: &Program, f: &Function, c: Contract, dlls: &[String; 3], index: usize, new: New, opt: &Options) -> Job {
    let (hints, decimals) = hints(p, f);
    Job {
        old: Old::Builds { checked: dlls[0].clone(), plain: dlls[1].clone(), fast: dlls[2].clone(), index },
        new,
        params: c.params,
        ret: c.ret,
        shapes: c.shapes,
        ret_shape: c.ret_shape,
        hints,
        decimals,
        seed: opt.seed,
        cases: opt.cases,
        millis: opt.millis,
        patience: 2000,
        stop_at_first: false,
        defined_only: false,
        small: false,
    }
}

fn gives_vec(o: &Output, name: &str) -> bool {
    let vec = |t: &RT| matches!(t, RT::Vec(_));
    o.done.iter().find(|d| d.name == name).is_some_and(|d| match &d.rust.ret {
        RT::Opt(t) => vec(t),
        t => vec(t),
    })
}

/// Translates, and gives a function raw pointers if rustc says that its borrows clash.
/// Other errors stay: a use after free that the compiler finds is worth showing.
fn translation(t: &Tools, dir: &Path, stem: &str, prog: &Program) -> Result<Output, String> {
    runtime(t, dir)?;
    let mut raw = BTreeMap::new();
    for _ in 0..4 {
        let o = translate::translate_with(prog, raw.clone());
        let before = raw.len();
        let text = rust_file(t, dir, stem, &o);
        std::fs::write(dir.join("borrows.rs"), format!("{LINT}{text}")).map_err(|e| e.to_string())?;
        let args =
            ["--edition", "2021", "--crate-type", "lib", "--emit", "metadata", "-o", "borrows.rmeta", "borrows.rs"];
        let Err(log) = t.rustc(dir, &args) else { return Ok(o) };
        let lines: Vec<&str> = text.lines().collect();
        for m in log.lines().filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok()) {
            let code = m["code"]["code"].as_str().unwrap_or("");
            if !["E0499", "E0502", "E0503", "E0505", "E0506", "E0594", "E0596", "E0716"].contains(&code) {
                continue;
            }
            let at = m["spans"].as_array().into_iter().flatten().find(|s| s["is_primary"] == true);
            let at = at.and_then(|s| s["line_start"].as_u64()).unwrap_or(2) as usize - 1;
            let Some(n) = lines[..at.min(lines.len())].iter().rev().find_map(|l| fn_name(l)) else { continue };
            let Some(f) = prog.functions.iter().find(|f| translate::safe_name(&f.name) == n) else { continue };
            let why = "two parts of it use the same memory at once, which safe Rust does not allow";
            raw.entry(f.name.clone()).or_insert(Refusal { line: f.line, why: why.into() });
        }
        if raw.len() == before {
            return Ok(o);
        }
    }
    Ok(translate::translate_with(prog, raw))
}

/// Translates (or takes `given` Rust), builds, tests. The main road through the tool.
pub fn check(t: &Tools, path: &Path, prog: &Program, given: Option<&str>, opt: &Options) -> Result<FileReport, String> {
    let clock = std::time::Instant::now();
    let stem = path.file_stem().unwrap().to_string_lossy().to_string();
    let dir = opt.out.join(&stem);
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let dir = std::path::absolute(&dir).map_err(|e| e.to_string())?;
    let o = translation(t, &dir, &stem, prog)?;
    let ours = rust_file(t, &dir, &stem, &o);
    let shown = given.unwrap_or(&ours);
    let texts = split_rust(shown);
    let names: Vec<String> = prog.functions.iter().map(|f| f.name.clone()).collect();
    let source = std::path::absolute(path).map_err(|e| e.to_string())?;

    let all: Vec<(String, &RFn, Vec<String>)> = o
        .done
        .iter()
        .filter(|d| texts.contains_key(&d.rust.name))
        .map(|d| {
            let f = prog.functions.iter().find(|f| f.name == d.name).unwrap();
            (d.name.clone(), &d.rust, translate::callees(f))
        })
        .collect();
    let head: String = shown.lines().take_while(|l| fn_name(l).is_none()).map(|l| format!("{l}\n")).collect();
    let text = |without: &HashSet<String>| {
        let mut s = head.clone();
        for (n, t) in &texts {
            if !without.contains(n) {
                s += t;
                s += "\n\n";
            }
        }
        s
    };
    let (dlls, rust) = std::thread::scope(|s| {
        let c = s.spawn(|| {
            if names.is_empty() {
                Ok(Default::default())
            } else {
                build_c(t, &dir, &stem, &source, &names, prog)
            }
        });
        let r = if all.is_empty() {
            Ok((String::new(), BTreeMap::new()))
        } else {
            build_rust(t, &dir, &stem, &all, &prog.globals, &text)
        };
        (c.join().unwrap(), r)
    });
    let (dlls, (dll, rejected)) = (dlls?, rust?);

    let mut jobs = vec![];
    let mut owners = vec![];
    let mut out: Vec<FnReport> = vec![];
    for f in &prog.functions {
        let raw = o.plans.get(&f.name).and_then(|p| p.raw.clone());
        let refused = o.refused.iter().find(|r| r.name == f.name);
        let mut r = FnReport {
            name: f.name.clone(),
            line: f.line,
            file: f.file.clone(),
            old: f.text.clone(),
            new: if refused.is_some() { None } else { texts.get(&translate::safe_name(&f.name)).cloned() },
            verdict: Verdict::Unchecked,
            reason: None,
            stage: None,
            is_unsafe: refused.is_none() && raw.is_some(),
            unsafe_why: raw.filter(|_| refused.is_none()).map(|r| format!("{} (line {})", r.why, r.line)),
            assumes: vec![],
            outcome: None,
        };
        let mut stop = |stage: &str, why: String| {
            r.stage = Some(stage.into());
            r.reason = Some(why);
        };
        let params = contract_for(prog, &o, f);
        let mut new = New::None;
        if let Some(x) = refused {
            stop("refused", format!("line {}: {}", x.refusal.line, x.refusal.why));
        } else if let Some(x) = rejected.get(&f.name) {
            let code = if x.code.is_empty() { String::new() } else { format!(" ({})", x.code) };
            stop("rustc", format!("rustc rejects it: {}{code}", x.message));
        } else if r.new.is_none() {
            stop("refused", "there is no new version of it".into());
        } else {
            new = New::Rust { dll: dll.clone(), symbol: format!("rf_new_{}", f.name), vec: gives_vec(&o, &f.name) };
        }
        match params {
            Err(e) if refused.is_none() && r.reason.is_none() => {
                r.stage = Some("contract".into());
                r.reason = Some(e);
            }
            Err(_) => {}
            // A refused function is not run; one rustc rejects is, to see what the C does.
            Ok(ps) if refused.is_none() => {
                r.assumes = contract::explain(&ps.params);
                let ix = names.iter().position(|n| n == &f.name).unwrap();
                let mut j = job(prog, f, ps, &dlls, ix, new, opt);
                also(&mut j, r.new.as_deref().unwrap_or(""));
                jobs.push(j);
                owners.push(out.len());
            }
            Ok(_) => {}
        }
        out.push(r);
    }
    for (i, oc) in owners.into_iter().zip(engine::run_all(&jobs, &dir)) {
        judge(&mut out[i], oc);
    }
    for x in &prog.refused {
        out.push(FnReport {
            name: x.name.clone(),
            line: x.line,
            file: x.file.clone(),
            old: x.text.clone(),
            new: None,
            verdict: Verdict::Unchecked,
            reason: Some(format!("line {}: {}", x.refusal.line, x.refusal.why)),
            stage: Some("refused".into()),
            is_unsafe: false,
            unsafe_why: None,
            assumes: vec![],
            outcome: None,
        });
    }
    out.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
    Ok(FileReport {
        title: prog.title.clone().unwrap_or(path.file_name().unwrap().to_string_lossy().into()),
        kind: "translate".into(),
        old_language: "C".into(),
        new_language: "Rust".into(),
        functions: out,
        seconds: clock.elapsed().as_secs_f64(),
    })
}

pub fn judge(r: &mut FnReport, o: Outcome) {
    if r.reason.is_none() {
        if o.differs.is_some() {
            r.verdict = Verdict::Differs;
        } else if let Some(e) = &o.error {
            r.stage = Some("tester".into());
            r.reason = Some(e.clone());
        } else if o.agreed == 0 {
            r.stage = Some("undefined".into());
            r.reason = Some("the old code has undefined behaviour on every input that was tried".into());
        } else {
            r.verdict = Verdict::Matches;
        }
    }
    r.outcome = Some(o);
}

#[derive(Clone, Debug, Serialize)]
pub struct Planted {
    pub function: String,
    pub mistake: String,
    /// The changed line, for new Rust.
    pub line: String,
    /// `caught`, `survived` or `rustc` (it does not compile).
    pub result: String,
    pub how: String,
}

/// Plants one mistake at a time in our own translation and asks the tester to find it.
pub fn plant(t: &Tools, path: &Path, prog: &Program, opt: &Options) -> Result<Vec<Planted>, String> {
    let stem = path.file_stem().unwrap().to_string_lossy().to_string();
    let dir = std::path::absolute(opt.out.join(&stem)).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let base = check(t, path, prog, None, opt)?;
    let good: HashSet<&str> =
        base.functions.iter().filter(|f| f.verdict == Verdict::Matches).map(|f| f.name.as_str()).collect();
    let o = translation(t, &dir, &stem, prog)?;
    let mut all: Vec<(String, String, RFn)> = vec![];
    for d in o.done.iter().filter(|d| good.contains(d.name.as_str())) {
        for (what, f) in crate::rir::mutants(&d.rust) {
            all.push((d.name.clone(), what, f));
        }
    }
    // Every mutant lives in its own module next to the correct versions of the other functions.
    let mut out: Vec<Planted> = all
        .iter()
        .map(|m| Planted {
            function: m.0.clone(),
            mistake: m.1.clone(),
            line: {
                let good = o.done.iter().find(|d| d.name == m.0).unwrap().rust.print();
                let bad = m.2.print();
                bad.lines().zip(good.lines()).find(|(b, g)| b != g).map(|l| l.0.trim().into()).unwrap_or_default()
            },
            result: String::new(),
            how: String::new(),
        })
        .collect();
    let mut live: Vec<usize> = (0..all.len()).collect();
    let mut good_src = test_heap(&o.prelude);
    // Also those that could not be tested alone: the others may call them.
    let broken = |n: &str| base.functions.iter().any(|f| f.name == n && f.stage.as_deref() == Some("rustc"));
    o.done.iter().filter(|d| !broken(&d.name)).for_each(|d| good_src += &d.rust.print());
    std::fs::write(dir.join("planted_new.rs"), &good_src).map_err(|e| e.to_string())?;
    loop {
        let mut m = String::new();
        let mut owner = vec![];
        for &i in &live {
            let s = format!("pub mod m{i} {{ use super::new; use super::new::*;\n{}}}\n", all[i].2.print());
            owner.extend(std::iter::repeat_n(i, s.lines().count()));
            m += &s;
        }
        let table = global_table(&prog.globals, &good_src);
        let mut h = format!("{LINT}#[path = \"planted_new.rs\"]\nmod new;\n{GLUE}{table}");
        let skip = h.lines().count();
        h += &m;
        for &i in &live {
            h += &wrapper(&all[i].2, &format!("m{i}"), &format!("rf_m{i}"));
        }
        std::fs::write(dir.join("planted.rs"), h).map_err(|e| e.to_string())?;
        let r = t.rustc(
            &dir,
            &[
                "--edition",
                "2021",
                "--crate-type",
                "cdylib",
                "-C",
                "opt-level=0",
                "-C",
                "overflow-checks=on",
                "-C",
                "link-arg=rf_rt.o",
                "-o",
                "planted.dll",
                "planted.rs",
            ],
        );
        let Err(log) = r else { break };
        let mut gone = HashSet::new();
        for d in log.lines().filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok()) {
            if d["level"] != "error" {
                continue;
            }
            for s in d["spans"].as_array().into_iter().flatten().filter(|s| s["is_primary"] == true) {
                let at = s["line_start"].as_u64().unwrap_or(0) as usize;
                if let Some(&i) = at.checked_sub(skip + 1).and_then(|k| owner.get(k)) {
                    gone.insert(i);
                    out[i].result = "rustc".into();
                    out[i].how = d["message"].as_str().unwrap_or("").into();
                }
            }
        }
        if gone.is_empty() {
            return Err(format!("rustc failed on the planted build:\n{log}"));
        }
        live.retain(|i| !gone.contains(i));
    }
    let names: Vec<String> = prog.functions.iter().map(|f| f.name.clone()).collect();
    let source = std::path::absolute(path).map_err(|e| e.to_string())?;
    let dlls = build_c(t, &dir, &stem, &source, &names, prog)?;
    let dll = slashes(&dir.join("planted.dll"));
    let mut jobs = vec![];
    for &i in &live {
        let f = prog.functions.iter().find(|f| f.name == all[i].0).unwrap();
        let ix = names.iter().position(|n| n == &f.name).unwrap();
        let ps = contract_for(prog, &o, f)?;
        let mut j = job(
            prog,
            f,
            ps,
            &dlls,
            ix,
            New::Rust { dll: dll.clone(), symbol: format!("rf_m{i}"), vec: gives_vec(&o, &f.name) },
            opt,
        );
        also(&mut j, &all[i].2.print());
        j.stop_at_first = true;
        j.patience = 400;
        jobs.push(j);
    }
    for (&i, r) in live.iter().zip(engine::run_all(&jobs, &dir)) {
        verdict(&mut out[i], r);
    }
    Ok(out)
}

fn verdict(p: &mut Planted, r: Outcome) {
    (p.result, p.how) = match (r.differs, r.error) {
        (Some(d), _) => ("caught".into(), format!("{} -> old {}; new {}", d.input, d.old, d.new)),
        (_, Some(e)) if e.contains("died") => ("caught".into(), e),
        _ if r.agreed == 0 => ("survived".into(), "no input could be compared".into()),
        (_, Some(e)) => ("survived".into(), e),
        _ => ("survived".into(), format!("{} inputs agreed", r.agreed)),
    };
}

/// Recovers C from an exe and tests it against the exe's own machine code.
/// Returns the report and the recovered C file.
pub fn recover(
    t: &Tools,
    path: &Path,
    about: &BTreeMap<String, String>,
    opt: &Options,
) -> Result<(FileReport, PathBuf), String> {
    let r = recover_all(t, path, about, opt)?;
    Ok((r.report, r.file))
}

struct Recovered {
    report: FileReport,
    file: PathBuf,
    text: String,
    known: BTreeMap<u32, crate::lift::Sig>,
    /// What was run for each recovered function: its place in the report, the job, the code.
    ran: Vec<(usize, Job, crate::lift::Lifted)>,
}

/// The same C, reading its tables from the exe in memory, for inputs beyond their guessed end.
/// Built without checks: out there an address may wrap around, as it does for the processor.
fn whole_build(t: &Tools, dir: &Path, stem: &str, text: &str, names: &[String]) -> Result<Option<String>, String> {
    let mut out = String::from("__declspec(dllexport) const unsigned char *rf_image;\n");
    let mut inside = false;
    let mut any = false;
    for l in text.lines() {
        let head = l.strip_prefix("    static const ").and_then(|l| l.split_once(" table_"));
        if let Some((ty, (at, _))) = head.and_then(|(ty, l)| Some((ty, l.split_once('[')?))) {
            out += &format!("    const {ty} *const table_{at} = (const {ty} *)(rf_image + 0x{at});\n");
            inside = !l.ends_with("};");
            any = true;
        } else if inside {
            inside = l != "    };";
        } else {
            out += l;
            out.push('\n');
        }
    }
    if !any {
        return Ok(None);
    }
    let file = dir.join(format!("{stem}_whole.c"));
    std::fs::write(&file, out).map_err(|e| e.to_string())?;
    Ok(Some(build_c(t, dir, &format!("{stem}_whole"), &file, names, &Program::default())?[1].clone()))
}

fn recover_all(t: &Tools, path: &Path, about: &BTreeMap<String, String>, opt: &Options) -> Result<Recovered, String> {
    use crate::{emit_c, lift};
    let clock = std::time::Instant::now();
    let stem = path.file_stem().unwrap().to_string_lossy().to_string();
    let dir = std::path::absolute(opt.out.join(&stem)).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let exe = lift::Exe::read(path)?;
    let all = exe.functions();
    let mut text = format!(
        "/* Recovered from {} by reforge. Names and comments were not in the exe. */\n#include <stdint.h>\n",
        path.file_name().unwrap().to_string_lossy()
    );
    text += "/* A number anywhere in memory, not only at an address that divides by its size. */\n";
    for w in [16, 32, 64] {
        text += &format!("typedef uint{w}_t any{w} __attribute__((aligned(1), may_alias));\n");
    }
    let mut out = vec![];
    let mut found: BTreeMap<String, (u32, lift::Lifted)> = BTreeMap::new();
    let mut world = lift::World { exe: &exe, all: &all, data: exe.mentions(&all), known: BTreeMap::new() };
    // A function comes after the ones it calls.
    let mut order: Vec<u32> = vec![];
    while order.len() < all.len() {
        let free = |f: &&u32| {
            !order.contains(f) && exe.calls(**f, &all).iter().all(|c| c == *f || order.contains(c) || !all.contains(c))
        };
        let next: Vec<u32> = all.iter().filter(free).copied().collect();
        if next.is_empty() {
            order.extend(all.iter().filter(|f| !order.contains(f)).copied().collect::<Vec<_>>());
            break;
        }
        order.extend(next);
    }
    for &rva in &order {
        let name = format!("f_{rva:x}");
        let mut r = FnReport {
            name: name.clone(),
            line: rva,
            file: String::new(),
            old: exe.listing(rva, &all),
            new: None,
            verdict: Verdict::Unchecked,
            reason: None,
            stage: None,
            is_unsafe: false,
            unsafe_why: None,
            assumes: vec![],
            outcome: None,
        };
        let mut c = Err("a call to itself that never settled".to_string());
        // To lift a function that calls itself, guess how it is called until the guess comes true.
        for _ in 0..6 {
            if exe.calls(rva, &all).contains(&rva) {
                let first = lift::Sig { name: name.clone(), ret: Some(32), ..Default::default() };
                world.known.entry(rva).or_insert(first);
            }
            let r = lift::lift(&world, rva).and_then(|l| {
                // `*` speaks for every function that takes four arguments.
                let words = about.get(&name).or(about.get("*").filter(|_| l.args.len() == 4));
                Ok((emit_c::emit(&l, &name, words.map(|s| s.as_str()), &world)?, l))
            });
            match r {
                Ok(((text, sig), mut l)) => {
                    if sig.ret.is_none() {
                        l.no_result();
                    }
                    if world.known.insert(rva, sig.clone()).is_none_or(|old| old == sig) {
                        c = Ok((text, l));
                        break;
                    }
                }
                Err(e) => {
                    world.known.remove(&rva);
                    c = Err(e);
                    break;
                }
            }
        }
        match c {
            Ok((c, l)) => {
                text += "\n";
                text += &c;
                found.insert(name, (rva, l));
                r.new = Some(c.trim_end().to_string());
            }
            Err(e) => {
                r.stage = Some("refused".into());
                r.reason = Some(e);
            }
        }
        out.push(r);
    }
    out.sort_by_key(|r| r.line);
    let file = dir.join(format!("{stem}_recovered.c"));
    std::fs::write(&file, &text).map_err(|e| e.to_string())?;
    // Only the first lines matter from here on: what goes in, what comes out, what is assumed.
    let mut outline = String::from("#include <stdint.h>\n");
    for r in &out {
        let Some((head, _)) = r.new.as_ref().and_then(|c| c.split_once("\n{\n")) else { continue };
        let void = found[&r.name].1.ret.is_none();
        outline += &format!("{head}\n{{\n{}}}\n", if void { "" } else { "    return 0;\n" });
    }
    let first = dir.join("outline.c");
    std::fs::write(&first, outline).map_err(|e| e.to_string())?;
    let prog = crate::cfront::read(t, &first)?;
    let names: Vec<String> = prog.functions.iter().map(|f| f.name.clone()).collect();
    if let Some(r) = prog.refused.first() {
        return Err(format!("cannot read the first line of the recovered {}: {}", r.name, r.refusal.why));
    }
    let mut ran = vec![];
    if !names.is_empty() {
        let mut jobs = vec![];
        let mut owners = vec![];
        let dlls = build_c(t, &dir, &format!("{stem}_recovered"), &file, &names, &Program::default())?;
        let whole = whole_build(t, &dir, &stem, &text, &names)?;
        runtime(t, &dir)?;
        t.clang(&dir, &["-shared", "rf_rt.o", "-o", "rf_rt.dll"])?;
        for f in &prog.functions {
            let (rva, l) = &found[&f.name];
            let at = out.iter().position(|r| r.name == f.name).unwrap();
            let words = f.words.clone();
            let ps: Vec<(String, Ty)> = f.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
            let params = match contract::params(&ps, &[], None, &words, &[]) {
                Ok(p) => p,
                Err(e) => {
                    out[at].stage = Some("contract".into());
                    out[at].reason = Some(e);
                    continue;
                }
            };
            out[at].assumes = contract::explain(&params);
            jobs.push(Job {
                old: Old::Exe {
                    path: slashes(&std::path::absolute(path).map_err(|e| e.to_string())?),
                    rva: *rva,
                    runtime: slashes(&dir.join("rf_rt.dll")),
                },
                new: New::C {
                    checked: dlls[0].clone(),
                    plain: dlls[1].clone(),
                    index: names.iter().position(|n| n == &f.name).unwrap(),
                    whole: whole.clone(),
                },
                params,
                ret: Ret::Number(f.ret.clone()),
                shapes: vec![],
                ret_shape: None,
                hints: l.hints.clone(),
                decimals: vec![],
                seed: opt.seed,
                cases: opt.cases,
                millis: opt.millis,
                patience: 2000,
                stop_at_first: false,
                defined_only: false,
                small: false,
            });
            owners.push((at, l.clone()));
        }
        let results = engine::run_all(&jobs, &dir);
        for (((at, l), job), o) in owners.into_iter().zip(jobs).zip(results) {
            judge(&mut out[at], o);
            ran.push((at, job, l));
        }
    }
    let r = FileReport {
        title: path.file_name().unwrap().to_string_lossy().into(),
        kind: "recover".into(),
        old_language: "machine code".into(),
        new_language: "C".into(),
        functions: out,
        seconds: clock.elapsed().as_secs_f64(),
    };
    let known = world.known;
    Ok(Recovered { report: r, file, text, ran, known })
}

/// Plants mistakes in recovered C and counts how many the tester notices.
pub fn plant_exe(
    t: &Tools,
    path: &Path,
    about: &BTreeMap<String, String>,
    opt: &Options,
) -> Result<Vec<Planted>, String> {
    let base = recover_all(t, path, about, opt)?;
    let dir = base.file.parent().unwrap().to_path_buf();
    let exe = crate::lift::Exe::read(path)?;
    let all = exe.functions();
    let world = crate::lift::World { exe: &exe, all: &all, data: exe.mentions(&all), known: base.known };
    // The mistaken versions call the good ones.
    let mut src = base.text;
    let mut out = vec![];
    let mut jobs = vec![];
    for (at, job, l) in base.ran {
        let r = &base.report.functions[at];
        if r.verdict != Verdict::Matches {
            continue;
        }
        let good = crate::emit_c::emit(&l, "f", None, &world).map(|c| c.0).unwrap_or_default();
        for (what, m) in crate::lift::mutants(&l) {
            let mut p = Planted {
                function: r.name.clone(),
                mistake: what,
                line: String::new(),
                result: String::new(),
                how: String::new(),
            };
            match crate::emit_c::emit(&m, "f", None, &world).map(|c| c.0) {
                // The same text means the change was tidied away again.
                Ok(c) if c == good => continue,
                Err(_) => p.result = "refused".into(),
                Ok(_) => {
                    let name = format!("m{}", jobs.len());
                    let c = crate::emit_c::emit(&m, &name, None, &world)?.0;
                    let mut j = job.clone();
                    also(&mut j, &c);
                    src += &c;
                    j.stop_at_first = true;
                    j.patience = 400;
                    jobs.push((out.len(), j));
                }
            }
            out.push(p);
        }
    }
    let file = dir.join("planted.c");
    std::fs::write(&file, src).map_err(|e| e.to_string())?;
    let names: Vec<String> = (0..jobs.len()).map(|i| format!("m{i}")).collect();
    let dlls = build_c(t, &dir, "planted", &file, &names, &Program::default())?;
    let whole = whole_build(t, &dir, "planted", &std::fs::read_to_string(&file).map_err(|e| e.to_string())?, &names)?;
    let (at, mut jobs): (Vec<usize>, Vec<Job>) = jobs.into_iter().unzip();
    for (i, j) in jobs.iter_mut().enumerate() {
        j.new = New::C { checked: dlls[0].clone(), plain: dlls[1].clone(), index: i, whole: whole.clone() };
    }
    for (i, r) in at.into_iter().zip(engine::run_all(&jobs, &dir)) {
        verdict(&mut out[i], r);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    #[test]
    fn numbers_in_new_code() {
        let v = super::numbers("if x1 > 1_000 && c == b'a' { 0xffu8 } else { 7i32 + f_10e0(3) }");
        assert_eq!(v, [-1000, -255, -97, -7, -3, 3, 7, 97, 255, 1000]);
    }
}
