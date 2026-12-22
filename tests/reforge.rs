//! Runs the real program on the samples. Needs clang and rustc, like the program itself.

use std::path::{Path, PathBuf};
use std::process::Command;

fn out(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Runs reforge with its own output folder; returns the exit code and what it printed.
fn reforge(name: &str, args: &[&str]) -> (i32, String) {
    let r = Command::new(env!("CARGO_BIN_EXE_reforge"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(args)
        .arg("--out")
        .arg(out(name))
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&r.stdout).into_owned() + &String::from_utf8_lossy(&r.stderr);
    (r.status.code().unwrap_or(-1), text)
}

/// The line that starts with this verdict and function name.
fn line<'a>(text: &'a str, verdict: &str, name: &str) -> &'a str {
    text.lines()
        .find(|l| {
            let mut w = l.split_whitespace();
            w.next() == Some(verdict) && w.next().map(|n| n.trim_end_matches(':')) == Some(name)
        })
        .unwrap_or_else(|| panic!("no `{verdict} {name}` in:\n{text}"))
}

fn count(text: &str, verdict: &str) -> usize {
    text.lines().filter(|l| l.starts_with("  ") && l.split_whitespace().next() == Some(verdict)).count()
}

fn lost(name: &str) -> String {
    let exe = out(name).join("lost.exe").to_string_lossy().into_owned();
    let (code, text) = reforge(name, &["build", "samples/lost.c", "-o", &exe]);
    assert_eq!(code, 0, "{text}");
    exe
}

#[test]
fn plain_samples_match() {
    for (file, n) in [("numbers", 10), ("text", 8), ("buffers", 11), ("records", 6)] {
        let (code, text) = reforge("plain", &["check", &format!("samples/{file}.c"), "--cases", "3000"]);
        assert_eq!((code, count(&text, "matches")), (0, n), "{text}");
        assert!(!text.contains("[unsafe]"), "{text}");
    }
}

#[test]
fn memory_mistakes_are_named() {
    let (code, text) = reforge("mistakes", &["check", "samples/mistakes.c", "--cases", "3000"]);
    assert_eq!(code, 0, "{text}");
    assert!(line(&text, "unchecked", "use_after_free").contains("E0382"));
    assert!(line(&text, "unchecked", "double_free").contains("E0382"));
    assert!(line(&text, "unchecked", "uninitialised_best").contains("E0381"));
    for what in [
        "reading past the end of `packet`",
        "reading before the start of `a`",
        "an index outside the array",
        "reading memory that was already freed",
        "memory that is freed twice",
        "never set",
        "old loses memory",
    ] {
        assert!(text.contains(what), "`{what}` is missing in:\n{text}");
    }
}

#[test]
fn what_we_cannot_do_is_refused() {
    let (code, text) = reforge("hard", &["check", "samples/hard.c", "--cases", "3000"]);
    for (name, why) in [
        ("parse_sign", "`goto`"),
        ("hello", "`printf`"),
        ("apply", "a call through a pointer"),
        ("wave", "`sin`"),
        ("call_count", "cannot reach it"),
    ] {
        assert!(line(&text, "unchecked", name).contains(why), "{text}");
    }
    assert_eq!((code, count(&text, "matches")), (0, 5), "{text}");
    assert!(line(&text, "matches", "hash_words").contains("[unsafe]"));
}

#[test]
fn decimals_lists_and_globals_match() {
    let (code, text) = reforge("decimals", &["check", "samples/decimals.c", "--cases", "3000"]);
    assert_eq!((code, count(&text, "matches")), (0, 7), "{text}");
    assert!(!text.contains("[unsafe]"), "{text}");
    let (code, text) = reforge("linked", &["check", "samples/linked.c", "--cases", "3000"]);
    assert_eq!((code, count(&text, "matches")), (0, 13), "{text}");
    assert!(text.contains("an `assert` that does not hold"), "{text}");
}

/// Somebody else's code, unchanged: everything it hashes with becomes safe Rust.
#[test]
fn blake3_becomes_safe() {
    let (code, text) = reforge("blake3", &["check", "samples/blake3/blake3_portable.c", "--cases", "3000"]);
    assert_eq!((code, count(&text, "matches")), (0, 17), "{text}");
    assert_eq!(text.matches("[unsafe]").count(), 1, "{text}");
    assert!(line(&text, "unchecked", "blake3_hash_many_portable").contains("nothing says how long"));
}

/// The tester must see mistakes in every place it reads: new memory, links, globals.
#[test]
fn wrong_links_and_globals_are_caught() {
    let d = out("wrong-links");
    let (c, rs) = (d.join("links.c"), d.join("links.rs"));
    let old = "#include <stdlib.h>\nstruct node { int value; struct node *next; };\nint hits;\n\
        struct node *push(struct node *head, int value)\n{\n    struct node *n = malloc(sizeof *n);\n    if (!n) return head;\n    \
        n->value = value;\n    n->next = head;\n    return n;\n}\nint hit(int by)\n{\n    hits = by;\n    return 1;\n}\n";
    std::fs::write(&c, old).unwrap();
    let c = c.to_str().unwrap();
    let to = |f: &str| {
        let (code, text) = reforge("wrong-links", &["translate", c, "-o", rs.to_str().unwrap()]);
        assert_eq!(code, 0, "{text}");
        let good = std::fs::read_to_string(&rs).unwrap();
        let (a, b) = f.split_once(" => ").unwrap();
        assert!(good.contains(a), "no `{a}` in:\n{good}");
        std::fs::write(&rs, good.replace(a, b)).unwrap();
        reforge("wrong-links", &["check", c, "--rust", rs.to_str().unwrap(), "--cases", "2000"])
    };
    for (change, wrong) in [
        ("(*n).value = value => (*n).value = value + (value == 7) as i32", "push"),
        ("(*n).next = head => (*n).next = if value == 7 { n } else { head }", "push"),
        ("HITS = by => HITS = by & !64", "hit"),
    ] {
        let (code, text) = to(change);
        assert_eq!(code, 1, "{change}\n{text}");
        line(&text, "DIFFERS", wrong);
    }
    assert_eq!(to("(*n).value = value => (*n).value = value").0, 0);
}

/// A person's own Rust can be tested too, and one wrong branch is found with a small input.
#[test]
fn a_wrong_translation_is_caught() {
    let d = out("wrong");
    let (c, rs) = (d.join("clamp.c"), d.join("clamp.rs"));
    std::fs::write(&c, "int clamp(int x, int hi)\n{\n    return x > hi ? hi : x;\n}\n").unwrap();
    let args = |rust: &str| {
        std::fs::write(&rs, rust).unwrap();
        reforge("wrong", &["check", c.to_str().unwrap(), "--rust", rs.to_str().unwrap(), "--cases", "3000"])
    };
    let (code, text) = args("pub fn clamp(x: i32, hi: i32) -> i32 { if x > hi { hi } else { x } }\n");
    assert_eq!((code, count(&text, "matches")), (0, 1), "{text}");
    let (code, text) = args("pub fn clamp(x: i32, hi: i32) -> i32 { if x > hi && x != 1000 { hi } else { x } }\n");
    assert_eq!((code, count(&text, "matches")), (1, 0), "{text}");
    assert!(text.contains("x = 1000"), "{text}");
}

#[test]
fn planted_mistakes_are_found() {
    let (code, text) = reforge("plant", &["plant", "samples/numbers.c"]);
    assert_eq!(code, 0, "{text}");
    // The six that survive cannot change any answer; docs/DESIGN.md goes through them.
    assert!(text.contains("94 mistakes planted, 88 caught, 6 survived"), "{text}");
}

#[test]
fn an_exe_becomes_c_again() {
    let exe = lost("lost");
    let (code, text) = reforge("lost", &["recover", &exe, "--cases", "3000"]);
    assert_eq!((code, count(&text, "matches"), count(&text, "unchecked")), (0, 13, 0), "{text}");
    // From there it can go on to Rust.
    let c = out("lost").join("lost").join("lost_recovered.c");
    let (code, text) = reforge("lost", &["check", c.to_str().unwrap(), "--cases", "3000"]);
    assert_eq!((code, count(&text, "matches")), (0, 13), "{text}");
}

#[test]
fn calls_tables_and_stacks_come_back() {
    let d = out("deeper");
    let build = |c: &str, name: &str, level: &str| {
        let exe = d.join(format!("{name}{level}.exe"));
        let (code, text) = reforge("deeper", &["build", c, "-o", exe.to_str().unwrap(), "--exe", level]);
        assert_eq!(code, 0, "{text}");
        exe.to_str().unwrap().to_string()
    };
    for level in ["O1", "O2"] {
        let exe = build("samples/deeper.c", "deeper", level);
        let (code, text) = reforge("deeper", &["recover", &exe, "--cases", "2000"]);
        assert_eq!((code, count(&text, "matches"), count(&text, "unchecked")), (0, 14, 0), "{text}");
    }
    // The heart of BLAKE3, from machine code. One function takes an array of pointers, one is ours.
    let exe = build("samples/blake3/as_exe.c", "blake3", "O1");
    let (code, text) = reforge("deeper", &["recover", &exe, "--cases", "500"]);
    assert_eq!((code, count(&text, "matches"), count(&text, "unchecked")), (0, 2, 2), "{text}");
}

#[test]
fn wrong_recoveries_are_found() {
    let exe = lost("lost-plant");
    let (code, text) = reforge("lost-plant", &["plant", &exe]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("207 mistakes planted, 190 caught"), "{text}");
}

#[test]
fn random_programs_match() {
    let (code, text) = reforge("fuzz", &["fuzz", "40", "--seed", "99", "--cases", "1000"]);
    assert!(code == 0 && text.contains(" 0 differ"), "{text}");
    let (code, text) = reforge("fuzz", &["fuzz", "60", "--exe", "O1", "--seed", "99", "--cases", "1000"]);
    assert!(code == 0 && text.contains(" 0 differ"), "{text}");
}

/// Seeds that once gave a wrong or broken recovery: a sign left above a small number, a doubled
/// declaration, and a register that only one way through the function had set.
#[test]
fn old_mistakes_stay_fixed() {
    for (seed, level) in [("4", "O2"), ("9", "O1"), ("25", "O1"), ("37", "O2")] {
        let name = format!("fuzz-{seed}");
        let (code, text) = reforge(&name, &["fuzz", "200", "--exe", level, "--seed", seed, "--cases", "500"]);
        assert!(code == 0 && text.contains(" 0 differ"), "{text}");
    }
}

#[test]
fn the_report_is_one_safe_file() {
    let d = out("report");
    let c = d.join("odd.c");
    std::fs::write(&c, "int odd(int x)\n{\n    /* </script><script>alert(1)</script> */\n    return x & 1;\n}\n")
        .unwrap();
    let (code, text) = reforge("report", &["report", c.to_str().unwrap(), "--cases", "500"]);
    assert_eq!(code, 0, "{text}");
    let page = std::fs::read_to_string(d.join("report.html")).unwrap();
    assert!(!page.contains("<script>alert"));
    assert_eq!(page.matches("</script>").count(), 2);
    assert!(!page.contains("http://") || !page.replace("http://www.w3.org/", "").contains("http://"));
}
