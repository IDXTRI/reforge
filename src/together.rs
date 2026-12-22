//! Several C files as one program.
//!
//! They are read through one small file that includes them all. Separate files may use the same
//! private name for different things, so such a name gets the file's name added: `count` in `b.c`
//! becomes `count_b`. That happens in a copy; the files themselves are never changed. Macros end
//! with the file that made them.

use crate::check::slashes;
use crate::toolchain::Tools;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The files of a program: a folder stands for every `.c` file in it, except what we wrote to `out`.
pub fn files_in(dir: &Path, out: &Path) -> Result<Vec<PathBuf>, String> {
    let mut found = vec![];
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| format!("cannot read {}: {e}", d.display()))? {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                if same(&p, out) {
                    continue;
                }
                todo.push(p);
            } else if p.extension().is_some_and(|x| x == "c") {
                found.push(p);
            }
        }
    }
    found.sort();
    if found.is_empty() {
        return Err(format!("no .c file in {}", dir.display()));
    }
    Ok(found)
}

/// Is it one folder, however it is written?
pub fn same(a: &Path, b: &Path) -> bool {
    matches!((a.canonicalize(), b.canonicalize()), (Ok(a), Ok(b)) if a == b)
}

fn word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// `count` in `b.c` is `count_b`.
fn own_name(name: &str, file: &Path) -> String {
    let stem = file.file_stem().unwrap_or_default().to_string_lossy();
    format!("{name}_{}", stem.chars().map(|c| if word(c) { c } else { '_' }).collect::<String>())
}

/// The names of the macros a file makes itself.
fn macros(text: &str) -> BTreeSet<&str> {
    let one = |l: &'_ str| -> Option<(usize, usize)> {
        let rest = l.trim_start().strip_prefix('#')?.trim_start().strip_prefix("define")?;
        let rest = rest.strip_prefix([' ', '\t'])?.trim_start();
        let n = rest.find(|c| !word(c)).unwrap_or(rest.len());
        let at = l.len() - rest.len();
        (n > 0).then_some((at, at + n))
    };
    text.lines().filter_map(|l| one(l).map(|(a, b)| &l[a..b])).collect()
}

/// A piece of C: where it is, and whether it is part of a `#` line.
struct Piece<'a> {
    at: usize,
    s: &'a str,
    hash: bool,
}

/// Words and signs, without comments, strings and spaces.
fn pieces(text: &str) -> Vec<Piece<'_>> {
    let b = text.as_bytes();
    let mut out = vec![];
    let (mut i, mut hash, mut fresh) = (0, false, true);
    while i < b.len() {
        let from = i;
        match b[i] {
            b'\n' => {
                let before = text[..i].trim_end_matches('\r');
                hash &= before.ends_with('\\');
                fresh = true;
                i += 1;
                continue;
            }
            b'/' if b.get(i + 1) == Some(&b'/') => {
                i += text[i..].find('\n').unwrap_or(b.len() - i);
                continue;
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i += text[i..].find("*/").map_or(b.len() - i, |n| n + 2);
                continue;
            }
            q @ (b'"' | b'\'') => {
                i += 1;
                while i < b.len() && b[i] != q && b[i] != b'\n' {
                    i += 1 + (b[i] == b'\\') as usize;
                }
                i = (i + 1).min(b.len());
                fresh = false;
                continue;
            }
            c if word(c as char) => {
                while i < b.len() && word(b[i] as char) {
                    i += 1;
                }
            }
            b'-' if b.get(i + 1) == Some(&b'>') => i += 2,
            c if c.is_ascii_whitespace() || !c.is_ascii() => {
                i += 1;
                continue;
            }
            c => {
                hash |= c == b'#' && fresh;
                i += 1;
            }
        }
        fresh = false;
        out.push(Piece { at: from, s: &text[from..i], hash });
    }
    out
}

/// The functions and variables a file declares outside of any function: private, and shared.
fn declared(text: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let (mut own, mut shared) = (BTreeSet::new(), BTreeSet::new());
    let (mut deep, mut round) = (0i32, 0i32);
    let (mut names, mut private, mut done) = (vec![], false, false);
    let all: Vec<Piece> = pieces(text).into_iter().filter(|p| !p.hash).collect();
    for (i, p) in all.iter().enumerate() {
        let mut end = |names: &mut Vec<String>, private: bool| {
            let to = if private { &mut own } else { &mut shared };
            to.extend(names.drain(..));
        };
        match p.s {
            "{" => {
                deep += 1;
                // A body, or the start of a struct or a list of values.
                let body = i > 0 && all[i - 1].s == ")";
                if deep == 1 && body {
                    end(&mut names, private);
                }
            }
            "}" => {
                deep -= 1;
                let body = all.get(i + 1).is_none_or(|n| n.s != ";" && n.s != "," && n.s != "*" && !is_name(n.s))
                    || names.is_empty() && !done;
                if deep == 0 && body {
                    (private, done) = (false, false);
                }
            }
            "(" => round += 1,
            ")" => round -= 1,
            ";" if deep == 0 => {
                end(&mut names, private);
                (private, done) = (false, false);
            }
            "static" if deep == 0 => private = true,
            "typedef" if deep == 0 => done = true,
            _ => {}
        }
        let next = all.get(i + 1).map_or("", |n| n.s);
        let last = if i > 0 { all[i - 1].s } else { "" };
        let tag = ["struct", "union", "enum"].contains(&last);
        if deep == 0 && round == 0 && !done && !tag && is_name(p.s) && ["(", "[", "=", ";", ","].contains(&next) {
            names.push(p.s.to_string());
        }
    }
    (own, shared)
}

fn is_name(s: &str) -> bool {
    s.starts_with(|c: char| word(c) && !c.is_ascii_digit())
}

/// Where a function has a parameter with one of these names, the name means the parameter.
fn shadows(all: &[Piece], names: &BTreeMap<String, String>) -> Vec<(String, std::ops::Range<usize>)> {
    // A macro would look the name up where it is used, so such a name is changed everywhere.
    let in_macro: BTreeSet<&str> = all.iter().filter(|p| p.hash).map(|p| p.s).collect();
    let close = |from: usize, open: &str, shut: &str| {
        let mut deep = 0;
        (from..all.len()).filter(|i| !all[*i].hash).find(|i| {
            deep += (all[*i].s == open) as i32 - (all[*i].s == shut) as i32;
            deep == 0
        })
    };
    let mut out = vec![];
    let mut i = 0;
    while i < all.len() {
        let skip = match all[i].s {
            _ if all[i].hash => None,
            "{" => close(i, "{", "}"),
            "(" => close(i, "(", ")").map(|end| {
                if all.get(end + 1).is_none_or(|p| p.s != "{") {
                    return end;
                }
                let to = close(end + 1, "{", "}").unwrap_or(all.len());
                for k in i + 2..end {
                    let typed = is_name(all[k - 1].s) || all[k - 1].s == "*";
                    let n = all[k].s;
                    if typed
                        && names.contains_key(n)
                        && !in_macro.contains(n)
                        && [",", ")", "["].contains(&all[k + 1].s)
                    {
                        out.push((n.to_string(), i..to));
                    }
                }
                to
            }),
            _ => None,
        };
        i = skip.unwrap_or(i) + 1;
    }
    out
}

/// The text with some names changed. Fields keep theirs, and so do strings and comments.
/// Files included by a short name are looked up from where the text came from.
fn renamed(text: &str, names: &BTreeMap<String, String>, file: &Path) -> String {
    let all = pieces(text);
    let shadows = shadows(&all, names);
    let mut out = String::new();
    let mut at = 0;
    // For every open `{`: does it hold the fields of a struct?
    let mut fields: Vec<bool> = vec![];
    for (i, p) in all.iter().enumerate() {
        let s = |k: usize| all.get(k).map_or("", |p| p.s);
        let before = if i > 0 { s(i - 1) } else { "" };
        match p.s {
            "{" => {
                let tag = |k: usize| ["struct", "union"].contains(&s(k));
                fields.push(i > 0 && tag(i - 1) || i > 1 && tag(i - 2));
            }
            "}" => {
                fields.pop();
            }
            _ => {}
        }
        let Some(new) = names.get(p.s) else { continue };
        let field = before == "->"
            || before == "." && !(i > 1 && s(i - 2) == ".")
            || fields.last() == Some(&true) && [";", ",", "[", ":"].contains(&s(i + 1));
        if !field && !shadows.iter().any(|(n, r)| n == p.s && r.contains(&i)) {
            out += &text[at..p.at];
            out += new;
            at = p.at + p.s.len();
        }
    }
    out += &text[at..];
    let folder = file.parent().unwrap_or(Path::new(""));
    let line = |l: &str| -> Option<String> {
        let rest = l.trim_start().strip_prefix('#')?.trim_start().strip_prefix("include")?.trim_start();
        let name = rest.strip_prefix('"')?.split('"').next()?;
        let full = folder.join(name);
        full.is_file().then(|| format!("#include \"{}\"", slashes(&full)))
    };
    out.split_inclusive('\n').map(|l| line(l).map_or(l.to_string(), |n| n + "\n")).collect()
}

/// An error of clang's that means "this name is taken": both places, and the name.
struct Taken {
    here: String,
    before: String,
    name: String,
    line: String,
}

fn taken(errors: &str) -> Vec<Taken> {
    let known =
        ["redefinition of ", "typedef redefinition", "conflicting types for ", " follows ", "different kind of "];
    // `file:line:column`
    let place = |at: &str| {
        let mut p = at.rsplitn(3, ':');
        let (col, line) = (p.next()?.parse::<usize>().ok()?, p.next()?.parse::<usize>().ok()?);
        Some((p.next()?.to_string(), line, col))
    };
    let lines: Vec<&str> = errors.lines().collect();
    let one = |i: usize| {
        let (at, what) = lines[i].split_once(": error: ")?;
        if !known.iter().any(|k| what.contains(k)) {
            return None;
        }
        let (here, line, col) = place(at)?;
        // Most of them quote the name. A typedef is found by its place.
        let name: String = if what.starts_with("typedef") {
            let bytes = std::fs::read(&here).ok()?;
            let text = String::from_utf8_lossy(&bytes).into_owned();
            text.lines().nth(line - 1)?.get(col - 1..)?.chars().take_while(|c| word(*c)).collect()
        } else {
            what.split('\'').nth(1)?.to_string()
        };
        let note =
            lines[i + 1..].iter().take_while(|l| !l.contains(": error: ")).find_map(|l| l.split_once(": note: "));
        let before = note.and_then(|n| place(n.0)).map(|p| p.0).unwrap_or_default();
        is_name(&name).then(|| Taken { here, before, name, line: lines[i].to_string() })
    };
    (0..lines.len()).filter_map(one).collect()
}

/// For each new name, the one that stands in the file itself.
pub type Old = BTreeMap<String, String>;

/// The code as it was written.
pub fn as_written(text: &str, old: &Old) -> String {
    let mut out = String::new();
    let mut at = 0;
    for p in pieces(text) {
        if let Some(name) = old.get(p.s) {
            out += &text[at..p.at];
            out += name;
            at = p.at + p.s.len();
        }
    }
    out + &text[at..]
}

/// Writes `to`, the file that stands for the whole program.
pub fn write(t: &Tools, files: &[PathBuf], to: &Path) -> Result<Old, String> {
    let full = |f: &PathBuf| std::path::absolute(f).map_err(|e| e.to_string());
    let files: Vec<PathBuf> = files.iter().map(full).collect::<Result<_, _>>()?;
    let mut texts = vec![];
    for f in &files {
        let bytes = std::fs::read(f).map_err(|e| format!("cannot read {}: {e}", f.display()))?;
        texts.push(String::from_utf8(bytes).map_err(|_| format!("{} is not UTF-8 text", f.display()))?);
    }
    // A private name that any other file declares too.
    let all: Vec<_> = texts.iter().map(|t| declared(t)).collect();
    let mut names: Vec<BTreeMap<String, String>> = vec![BTreeMap::new(); files.len()];
    for (i, (own, _)) in all.iter().enumerate() {
        for n in own {
            let other =
                |(j, o): (usize, &(BTreeSet<String>, BTreeSet<String>))| j != i && (o.0.contains(n) || o.1.contains(n));
            if all.iter().enumerate().any(other) {
                names[i].insert(n.clone(), own_name(n, &files[i]));
            }
        }
    }
    let folder = std::path::absolute(to.with_file_name("files")).map_err(|e| e.to_string())?;
    let copy = |i: usize| folder.join(i.to_string()).join(files[i].file_name().unwrap_or_default());
    let made: Vec<BTreeSet<&str>> = texts.iter().map(|t| macros(t)).collect();
    // Macros that a header makes too: later files need them.
    let mut keep: BTreeSet<String> = BTreeSet::new();
    loop {
        let mut unit = String::from("/* Written by REFORGE: every file of the program, read as one. */\n");
        for (i, f) in files.iter().enumerate() {
            let from = if names[i].is_empty() {
                f.clone()
            } else {
                let c = copy(i);
                std::fs::create_dir_all(c.parent().unwrap()).map_err(|e| e.to_string())?;
                std::fs::write(&c, renamed(&texts[i], &names[i], f)).map_err(|e| e.to_string())?;
                c
            };
            // Afterwards each of its macros is again what it was before.
            let own: Vec<&&str> = made[i].iter().filter(|n| !keep.contains(**n)).collect();
            own.iter().for_each(|n| unit += &format!("#pragma push_macro(\"{n}\")\n"));
            unit += &format!("#include \"{}\"\n", slashes(&from));
            own.iter().for_each(|n| unit += &format!("#pragma pop_macro(\"{n}\")\n"));
        }
        std::fs::write(to, unit).map_err(|e| e.to_string())?;
        let out = std::process::Command::new(&t.clang)
            .args(["-fsyntax-only", "-w", "-std=c11", "-ferror-limit=0", "-fno-caret-diagnostics"])
            .args(&t.flags)
            .arg(to)
            .output()
            .map_err(|e| format!("cannot run clang: {e}"))?;
        if out.status.success() {
            return Ok(names.into_iter().flatten().map(|(old, new)| (new, old)).collect());
        }
        let errors = String::from_utf8_lossy(&out.stderr);
        let mut settled = false;
        for n in errors.lines().filter(|l| l.contains(" undeclared ")).filter_map(|l| l.split('\'').nth(1)) {
            settled |= made.iter().any(|m| m.contains(n)) && keep.insert(n.to_string());
        }
        // Types and the values of enums are private to a file as well.
        for x in taken(&errors) {
            let owner = |at: &str| {
                let at = at.replace('\\', "/");
                (0..files.len()).find(|i| [&files[*i], &copy(*i)].iter().any(|f| slashes(f).eq_ignore_ascii_case(&at)))
            };
            let Some(i) = owner(&x.here).or(owner(&x.before)) else {
                return Err(format!(
                    "a header that more than one file includes declares `{}` each time; put `#pragma once` at its top:\n{}",
                    x.name, x.line
                ));
            };
            // Two public things with one name: the linker would not take this for one program either.
            if all[i].1.contains(&x.name) {
                return Err(format!(
                    "two of the files define `{}`, so they are not one program; name the right files with --together:\n{}",
                    x.name, x.line
                ));
            }
            let mine = names[i].values().any(|v| *v == x.name);
            if !mine && !names[i].contains_key(&x.name) {
                let new = own_name(&x.name, &files[i]);
                names[i].insert(x.name, new);
                settled = true;
            }
        }
        if !settled {
            let few: String =
                errors.lines().filter(|l| l.contains("error: ")).take(5).map(|l| format!("{l}\n")).collect();
            return Err(format!("the files could not be read as one program:\n{few}"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn list(s: &BTreeSet<String>) -> String {
        s.iter().cloned().collect::<Vec<_>>().join(" ")
    }
    #[test]
    fn macros_of_a_file() {
        let m = macros("#define A 1\n  # define B_2(x) x\n#include <a.h>\nint define;\n#undef C\n#define D");
        assert_eq!(m.into_iter().collect::<Vec<_>>(), ["A", "B_2", "D"]);
    }
    #[test]
    fn names_a_file_declares() {
        let text = "
            #define X static int no;
            static int count, *last = 0; /* static int not_this; */
            struct item { int size; };
            static struct item box[4] = {{1}, {2}};
            typedef struct { int n; } pair;
            static int find(struct item *list, int count) { static int inner; return count; }
            int total(void) { int here = 0; return here; }
            extern int rate;
            struct item *first(void);
            static const char *const words[] = { \"static int s;\" };
            int after = 3;";
        let (own, shared) = declared(text);
        assert_eq!(list(&own), "box count find last words");
        assert_eq!(list(&shared), "after first rate total");
    }
    #[test]
    fn names_change_but_fields_do_not() {
        let names = BTreeMap::from([("count".to_string(), "count_b".to_string())]);
        let text = "struct s { int count; };\nstatic int count; // count\n#define UP count++\nint f(struct s *p) { p->count = count; struct s q = {.count = 1}; puts(\"count\"); return q.count + counts; }";
        let want = "struct s { int count; };\nstatic int count_b; // count\n#define UP count_b++\nint f(struct s *p) { p->count = count_b; struct s q = {.count = 1}; puts(\"count\"); return q.count + counts; }";
        assert_eq!(renamed(text, &names, Path::new("b.c")), want);
        assert_eq!(as_written(want, &Old::from([("count_b".into(), "count".into())])), text);
        // A parameter hides the variable, unless a macro may mean either.
        let text = "int f(int count) { return count; }\nint g(int n) { return count; }";
        let want = "int f(int count) { return count; }\nint g(int n) { return count_b; }";
        assert_eq!(renamed(text, &names, Path::new("b.c")), want);
        let text = "#define C count\nint f(int count) { return C; }";
        let want = "#define C count_b\nint f(int count_b) { return C; }";
        assert_eq!(renamed(text, &names, Path::new("b.c")), want);
    }
    #[test]
    fn errors_about_taken_names() {
        let e = "D:/x/b.c:7:12: error: redefinition of 'find'\nD:/x/a.c:3:12: note: previous definition is here\nD:/x/b.c:9:1: error: unknown type name 'foo'\n";
        let t = taken(e);
        assert_eq!(
            (t.len(), t[0].here.as_str(), t[0].before.as_str(), t[0].name.as_str()),
            (1, "D:/x/b.c", "D:/x/a.c", "find")
        );
    }
}
