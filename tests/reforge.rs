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
    let (_, text) = reforge("hard", &["check", "samples/hard.c", "--cases", "3000"]);
    for (name, why) in [
        ("list_sum", "a pointer inside a struct"),
        ("average", "floating-point"),
        ("next_id", "global variable"),
        ("parse_sign", "`goto`"),
        ("score", "falls into the next"),
        ("hello", "`printf`"),
        ("copy_of", "returning a pointer"),
    ] {
        assert!(line(&text, "unchecked", name).contains(why), "{text}");
    }
    assert!(line(&text, "matches", "hash_words").contains("[unsafe]"));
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
    assert_eq!((code, count(&text, "matches"), count(&text, "unchecked")), (0, 11, 2), "{text}");
    // From there it can go on to Rust.
    let c = out("lost").join("lost").join("lost_recovered.c");
    let (code, text) = reforge("lost", &["check", c.to_str().unwrap(), "--cases", "3000"]);
    assert_eq!((code, count(&text, "matches")), (0, 11), "{text}");
}

#[test]
fn wrong_recoveries_are_found() {
    let exe = lost("lost-plant");
    let (code, text) = reforge("lost-plant", &["plant", &exe]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("127 mistakes planted, 119 caught"), "{text}");
}

#[test]
fn random_programs_match() {
    let (code, text) = reforge("fuzz", &["fuzz", "40", "--seed", "99", "--cases", "1000"]);
    assert!(code == 0 && text.contains(" 0 differ"), "{text}");
    let (code, text) = reforge("fuzz", &["fuzz", "60", "--exe", "O1", "--seed", "99", "--cases", "1000"]);
    assert!(code == 0 && text.contains(" 0 differ"), "{text}");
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
