//! REFORGE: old code in, new code out, and a test that the two behave alike.

mod cast;
mod cfront;
mod check;
mod contract;
mod emit_c;
mod engine;
mod fuzz;
mod lift;
mod plan;
mod report;
mod rir;
mod toolchain;
mod translate;

use check::{FileReport, Options, Verdict};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use toolchain::Tools;

const HELP: &str = "\
REFORGE - renews old C code and tests that the new code behaves the same

  reforge translate FILE.c [-o OUT.rs]     write Rust, without testing it
  reforge check FILE.c... [--rust MINE.rs] translate, test, print the results
  reforge survey FILE.c...                 count what it could translate, and what stops the rest
  reforge build FILE.c -o OUT.exe          make a small exe without symbols, to recover from
  reforge recover FILE.exe [--about NOTES] recover C from a small exe of your own, and test it
  reforge report FILE...                   check .c files, recover .exe files, write one HTML page
  reforge plant FILE...                    plant mistakes and see if the tester finds them
  reforge fuzz N [--exe O1]                write N random C functions and check them; with --exe,
                                          compile them to an exe first and recover them from it

Options:
  --cases N     inputs per function (default 20000)
  --seconds S   time limit per function (default 1.5)
  --seed N      start of the random numbers (default 1)
  --out DIR     where builds and reports go (default out)
";

struct Args {
    files: Vec<PathBuf>,
    opt: Options,
    rust: Option<PathBuf>,
    target: Option<PathBuf>,
    about: Option<PathBuf>,
    exe: Option<String>,
}

fn args(v: &[String]) -> Result<Args, String> {
    let mut a = Args {
        files: vec![],
        opt: Options { cases: 20000, millis: 1500, seed: 1, out: "out".into() },
        rust: None,
        target: None,
        about: None,
        exe: None,
    };
    let mut it = v.iter();
    while let Some(x) = it.next() {
        let mut val = || it.next().cloned().ok_or(format!("{x} needs a value"));
        let bad = |_| format!("{x} needs a number");
        match x.as_str() {
            "--cases" => a.opt.cases = val()?.parse().map_err(bad)?,
            "--seconds" => {
                a.opt.millis = (val()?.parse::<f64>().map_err(|_| format!("{x} needs a number"))? * 1000.0) as u64
            }
            "--seed" => a.opt.seed = val()?.parse().map_err(bad)?,
            "--out" => a.opt.out = val()?.into(),
            "--rust" => a.rust = Some(val()?.into()),
            "--exe" => a.exe = Some(val()?.replace("O", "-O")),
            "--about" => a.about = Some(val()?.into()),
            "-o" => a.target = Some(val()?.into()),
            f if f.starts_with('-') => return Err(format!("unknown option {f}")),
            f => a.files.push(f.into()),
        }
    }
    if a.files.is_empty() {
        return Err("which file?".into());
    }
    Ok(a)
}

pub fn print_report(r: &FileReport) {
    println!("\n{}  ({:.1} s)", r.title, r.seconds);
    for f in &r.functions {
        let o = f.outcome.clone().unwrap_or_default();
        let tier = if f.is_unsafe { " [unsafe]" } else { "" };
        match f.verdict {
            Verdict::Matches => {
                println!(
                    "  matches    {}{tier}: {} inputs, {} of {} branches",
                    f.name, o.agreed, o.branches_hit, o.branches
                )
            }
            Verdict::Differs => {
                let d = o.differs.as_ref().unwrap();
                println!(
                    "  DIFFERS    {}{tier}\n               {}\n               old {}\n               new {}",
                    f.name, d.input, d.old, d.new
                );
            }
            Verdict::Unchecked => println!("  unchecked  {}{tier}: {}", f.name, f.reason.as_deref().unwrap_or("")),
        }
        if let Some(why) = &f.unsafe_why {
            println!("               unsafe because {why}");
        }
        for u in &o.undefined {
            let new = match (u.stopped, u.returned) {
                (0, 0) => String::new(),
                (s, 0) => format!("; the new code stopped on all {s} it was given: {}", u.message),
                (s, q) => format!("; of those given to the new code, it stopped on {s} and answered {q}"),
            };
            let kind = if u.what.starts_with(engine::OUTSIDE) { "not counted" } else { "old is undefined" };
            println!("               {kind}: {} [{}] x{}{new}", u.what, u.input, u.count);
        }
        if o.small {
            println!(
                "               only with whole numbers up to {}: larger ones take the old program too long",
                engine::SMALL
            );
        }
        if o.leaks > 0 {
            println!("               old loses memory on {} inputs [{}]", o.leaks, o.leak_input);
        }
    }
}

/// The numbers for a README: results, and how much of the Rust is still `unsafe`.
fn print_totals(all: &[FileReport]) {
    for lang in ["Rust", "C"] {
        let f: Vec<_> = all.iter().filter(|r| r.new_language == lang).flat_map(|r| &r.functions).collect();
        if f.is_empty() {
            continue;
        }
        let of = |v: Verdict| f.iter().filter(|f| f.verdict == v).count();
        let inputs: u64 = f.iter().filter_map(|f| Some(f.outcome.as_ref()?.agreed as u64)).sum();
        println!(
            "\nTo {lang}: {} functions, {} match on the tested inputs, {} differ, {} could not be checked; {inputs} inputs compared",
            f.len(),
            of(Verdict::Matches),
            of(Verdict::Differs),
            of(Verdict::Unchecked)
        );
        if lang == "Rust" {
            let lines = |only: bool| -> usize {
                f.iter()
                    .filter(|f| f.is_unsafe || !only)
                    .filter_map(|f| f.new.as_ref())
                    .map(|n| n.lines().count())
                    .sum()
            };
            let made = f.iter().filter(|f| f.new.is_some()).count();
            let bad = f.iter().filter(|f| f.new.is_some() && f.is_unsafe).count();
            println!("  unsafe: {bad} of {made} translated functions, {} of {} lines", lines(true), lines(false));
        }
    }
}

/// How much of some C code is within reach, without running any of it.
fn survey(t: &Tools, files: &[PathBuf]) -> Result<(), String> {
    let parts: Vec<Result<translate::Output, String>> = {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let out = std::sync::Mutex::new((0..files.len()).map(|_| None).collect::<Vec<_>>());
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some(f) = files.get(i) else { break };
                    let r = read_c(t, f, &BTreeMap::new()).map(|p| translate::translate(&p));
                    out.lock().unwrap()[i] = Some(r);
                });
            }
        });
        out.into_inner().unwrap().into_iter().flatten().collect()
    };
    let (mut safe, mut raw, mut why) = (0, 0, BTreeMap::<String, u32>::new());
    println!("  translated  refused  file");
    for (f, r) in files.iter().zip(parts) {
        let name = f.file_name().unwrap_or_default().to_string_lossy();
        match r {
            Err(e) => println!("           -        -  {name}: {}", e.lines().next().unwrap_or("")),
            Ok(o) => {
                println!("  {:>10}  {:>7}  {name}", o.done.len(), o.refused.len());
                let unsafe_ = o.done.iter().filter(|d| o.plans.get(&d.name).is_some_and(|p| p.raw.is_some())).count();
                raw += unsafe_;
                safe += o.done.len() - unsafe_;
                for r in &o.refused {
                    // Names differ, reasons repeat.
                    let words: Vec<&str> = r.refusal.why.split('`').collect();
                    let known = |w: &str| ["goto", "switch", "for", "static", "extern"].contains(&w);
                    let text: String = words
                        .iter()
                        .enumerate()
                        .map(|(i, w)| if i % 2 == 0 || known(w) { *w } else { "..." })
                        .collect();
                    *why.entry(text).or_default() += 1;
                }
            }
        }
    }
    let refused: u32 = why.values().sum();
    let all = safe + raw + refused as usize;
    println!("\n{all} functions: {safe} to safe Rust, {raw} to unsafe Rust, {refused} refused");
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by_key(|w| std::cmp::Reverse(w.1));
    why.iter().take(25).for_each(|(w, n)| println!("  {n:>5} x {w}"));
    Ok(())
}

/// Reads a C file and adds what `--about` says about its functions.
fn read_c(t: &Tools, f: &Path, about: &BTreeMap<String, String>) -> Result<cast::Program, String> {
    let mut p = cfront::read(t, f)?;
    for f in &mut p.functions {
        if let Some(w) = about.get(&f.name) {
            // Its own words come first; they win over a length written as `a[16]`.
            f.words = format!("{w} {}", f.words);
        }
    }
    plan::measure(&mut p);
    Ok(p)
}

fn run(v: &[String]) -> Result<bool, String> {
    let Some(cmd) = v.first() else {
        print!("{HELP}");
        return Ok(true);
    };
    if cmd == "worker" {
        engine::worker(&v[1], &v[2]);
        return Ok(true);
    }
    if ["help", "-h", "--help"].contains(&cmd.as_str()) {
        print!("{HELP}");
        return Ok(true);
    }
    let a = args(&v[1..])?;
    let t = Tools::find()?;
    let mut fine = true;
    match cmd.as_str() {
        "translate" => {
            let p = read_c(&t, &a.files[0], &notes(&a, &a.files[0])?)?;
            let o = translate::translate(&p);
            std::fs::create_dir_all(&a.opt.out).map_err(|e| e.to_string())?;
            let text = check::rust_file(&t, &a.opt.out, "translated", &o);
            match &a.target {
                Some(f) => std::fs::write(f, text).map_err(|e| e.to_string())?,
                None => print!("{text}"),
            }
            for r in &o.refused {
                eprintln!("refused: {} (line {}): {}", r.name, r.refusal.line, r.refusal.why);
            }
        }
        "check" => {
            let given = a.rust.as_ref().map(std::fs::read_to_string).transpose().map_err(|e| e.to_string())?;
            for f in &a.files {
                let p = read_c(&t, f, &notes(&a, f)?)?;
                let r = check::check(&t, f, &p, given.as_deref(), &a.opt)?;
                print_report(&r);
                fine &= r.functions.iter().all(|f| f.verdict != Verdict::Differs);
            }
        }
        "recover" => {
            for f in &a.files {
                let about = notes(&a, f)?;
                let (r, file) = check::recover(&t, f, &about, &a.opt)?;
                print_report(&r);
                println!("  recovered C: {}", file.display());
                fine &= r.functions.iter().all(|f| f.verdict != Verdict::Differs);
            }
        }
        "survey" => survey(&t, &a.files)?,
        "build" => {
            let to = a.target.clone().ok_or("build needs -o OUT.exe")?;
            let abs =
                |p: &Path| std::path::absolute(p).map(|p| p.to_string_lossy().into_owned()).map_err(|e| e.to_string());
            if let Some(d) = to.parent().filter(|d| !d.as_os_str().is_empty()) {
                std::fs::create_dir_all(d).map_err(|e| e.to_string())?;
            }
            let level = a.exe.as_deref().unwrap_or("-O1");
            t.exe(Path::new("."), &abs(&a.files[0])?, &abs(&to)?, level)?;
        }
        "report" => {
            let mut all = vec![];
            for f in &a.files {
                let about = notes(&a, f)?;
                let r = if f.extension().is_some_and(|e| e == "exe") {
                    check::recover(&t, f, &about, &a.opt)?.0
                } else {
                    check::check(&t, f, &read_c(&t, f, &about)?, None, &a.opt)?
                };
                print_report(&r);
                fine &= r.functions.iter().all(|f| f.verdict != Verdict::Differs);
                all.push(r);
            }
            print_totals(&all);
            let page = a.target.clone().unwrap_or(a.opt.out.join("report.html"));
            std::fs::write(&page, report::html(&all)).map_err(|e| e.to_string())?;
            println!("  report: {}", page.display());
        }
        "plant" => {
            for f in &a.files {
                plant(&t, f, &notes(&a, f)?, &a.opt)?;
            }
        }
        "fuzz" => {
            for f in &a.files {
                let n: u64 = f.to_string_lossy().parse().map_err(|_| "fuzz needs a number of functions")?;
                fine &= match &a.exe {
                    Some(level) => fuzz::fuzz_exe(&t, n, level, &a.opt)?,
                    None => fuzz::fuzz(&t, n, &a.opt)?,
                };
            }
        }
        _ => return Err(format!("unknown command {cmd}\n\n{HELP}")),
    }
    Ok(fine)
}

/// Lines such as `f_1000: a1[a2]`, telling what the arguments of a function are. They come from
/// `--about FILE`, or else from a file next to the code: `crc.about` for `crc.c`.
fn notes(a: &Args, of: &Path) -> Result<BTreeMap<String, String>, String> {
    let beside = Some(of.with_extension("about")).filter(|p| p.is_file());
    let text = a.about.clone().or(beside).map(std::fs::read_to_string).transpose().map_err(|e| e.to_string())?;
    let line = |l: &str| l.split_once(": ").map(|(a, b)| (a.trim().to_string(), b.trim().to_string()));
    Ok(text.unwrap_or_default().lines().filter_map(line).collect())
}

fn plant(t: &Tools, f: &Path, about: &BTreeMap<String, String>, opt: &Options) -> Result<(), String> {
    let r = if f.extension().is_some_and(|e| e == "exe") {
        check::plant_exe(t, f, about, opt)?
    } else {
        check::plant(t, f, &read_c(t, f, about)?, opt)?
    };
    let n = |k: &str| r.iter().filter(|m| m.result == k).count();
    println!(
        "\n{}: {} mistakes planted, {} caught, {} survived ({} more never became a program)",
        f.display(),
        r.len() - n("rustc") - n("refused"),
        n("caught"),
        n("survived"),
        n("rustc") + n("refused")
    );
    for m in r.iter().filter(|m| m.result == "survived") {
        println!("  survived: {} - {} ({})", m.function, m.mistake, m.how);
    }
    std::fs::write(
        opt.out.join(format!("{}-planted.json", f.file_stem().unwrap().to_string_lossy())),
        serde_json::to_string_pretty(&r).unwrap(),
    )
    .map_err(|e| e.to_string())
}

fn main() {
    let v: Vec<String> = std::env::args().skip(1).collect();
    match run(&v) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("reforge: {e}");
            std::process::exit(2);
        }
    }
}
