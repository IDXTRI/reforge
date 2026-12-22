//! Random C functions, translated and tested: a search for wrong translations
//! in places nobody thought of.

use crate::check::{self, Options, Verdict};
use crate::toolchain::Tools;
use std::fmt::Write;

struct G {
    r: u64,
    /// Variables in scope: name, C type, may be assigned.
    vars: Vec<(String, &'static str, bool)>,
    out: String,
    n: u32,
    loops: u32,
    /// Decimal variables. Empty means: whole numbers only.
    decimals: Vec<String>,
}

const TYPES: [&str; 9] = [
    "char",
    "signed char",
    "unsigned char",
    "short",
    "unsigned short",
    "int",
    "unsigned int",
    "long long",
    "unsigned long long",
];

impl G {
    fn below(&mut self, n: u64) -> u64 {
        self.r ^= self.r << 13;
        self.r ^= self.r >> 7;
        self.r ^= self.r << 17;
        (self.r.wrapping_mul(0x2545F4914F6CDD1D) >> 20) % n
    }
    fn pick<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.below(v.len() as u64) as usize]
    }
    fn number(&mut self) -> String {
        match self.below(6) {
            0 => self.pick(&["0", "1", "2", "255", "256", "65535", "-1", "127", "128"]).into(),
            1 => format!("{}u", self.below(1 << 32)),
            2 => format!("'{}'", (b'a' + self.below(26) as u8) as char),
            3 => format!("{}ull", self.below(1 << 40)),
            _ => format!("{}", self.below(100)),
        }
    }
    fn var(&mut self) -> String {
        let k = self.below(self.vars.len() as u64) as usize;
        self.vars[k].0.clone()
    }
    fn expr(&mut self, d: u32) -> String {
        if d == 0 || self.below(8) == 0 {
            return match self.below(6) {
                0 => self.number(),
                1 => format!("a[{} & 7]", self.var()),
                _ => self.var(),
            };
        }
        let d = d - 1;
        match self.below(22) {
            // Sums are done in unsigned types most of the time, so that few inputs are undefined.
            0..=4 => {
                let op = self.pick(&["+", "-", "*"]);
                let t = self.pick(&[
                    "(unsigned int)",
                    "(unsigned long long)",
                    "(unsigned int)",
                    "(signed char)",
                    "(unsigned char)",
                ]);
                format!("({t}{} {op} {})", self.atom(d), self.atom(d))
            }
            5..=7 => {
                let op = self.pick(&["&", "|", "^"]);
                format!("({} {op} {})", self.expr(d), self.expr(d))
            }
            8 | 9 => {
                let op = self.pick(&["/", "%"]);
                format!("({} {op} (({} & 63) + 1))", self.expr(d), self.expr(d))
            }
            10 | 11 => {
                let (t, op) = self.pick(&[
                    ("(unsigned int)", "<<"),
                    ("", ">>"),
                    ("(unsigned long long)", "<<"),
                    ("(short)", ">>"),
                ]);
                format!("({t}{} {op} ({} & 7))", self.atom(d), self.expr(d))
            }
            12..=14 => {
                let op = self.pick(&["<", "<=", ">", ">=", "==", "!="]);
                format!("({} {op} {})", self.expr(d), self.expr(d))
            }
            15 => {
                let op = self.pick(&["&&", "||"]);
                format!("({} {op} {})", self.expr(d), self.expr(d))
            }
            16 | 17 => format!("({} ? {} : {})", self.expr(d), self.expr(d), self.expr(d)),
            18 => format!("(({})({}))", self.pick(&TYPES), self.expr(d)),
            19 => format!("(~{})", self.atom(d)),
            20 => format!("(!{})", self.atom(d)),
            _ => format!("(-(unsigned int){})", self.atom(d)),
        }
    }
    /// A decimal value. Only operations whose result is fixed to the last bit.
    fn decimal(&mut self, d: u32) -> String {
        let k = self.below(self.decimals.len() as u64) as usize;
        if d == 0 {
            return match self.below(4) {
                0 => self.pick(&["0.5", "1.0f", "-3.25", "1e10", "0.1", "0.1f", "255.0"]).into(),
                1 => format!("d[{} & 3]", self.var()),
                _ => self.decimals[k].clone(),
            };
        }
        let d = d - 1;
        match self.below(12) {
            0..=5 => {
                let op = self.pick(&["+", "-", "*", "/"]);
                format!("({} {op} {})", self.decimal(d), self.decimal(d))
            }
            6 => format!("(double)({})", self.expr(1)),
            7 => format!("(float)({})", self.decimal(d)),
            8 => format!("({} ? {} : {})", self.compare(d), self.decimal(d), self.decimal(d)),
            9 => format!("{}({})", self.pick(&["sqrt", "fabs", "floor", "ceil", "sqrtf"]), self.decimal(d)),
            10 => format!("(- {})", self.decimal(d)),
            _ => format!("({} + {})", self.decimal(d), self.expr(1)),
        }
    }
    fn compare(&mut self, d: u32) -> String {
        let op = self.pick(&["<", "<=", ">", ">=", "==", "!="]);
        let c = format!("({} {op} {})", self.decimal(d), self.decimal(d));
        if self.below(3) == 0 {
            format!("(!{c})")
        } else {
            c
        }
    }
    fn decimal_stmt(&mut self, d: u32) {
        let e = self.decimal(2);
        let k = self.below(self.decimals.len() as u64) as usize;
        let to = if self.below(3) == 0 { format!("d[{} & 3]", self.var()) } else { self.decimals[k].clone() };
        match self.below(8) {
            0..=2 => writeln!(self.out, "{to} = {e};").unwrap(),
            3 => {
                let op = self.pick(&["+=", "-=", "*=", "/="]);
                writeln!(self.out, "{to} {op} {e};").unwrap();
            }
            4 => {
                if let Some(t) = self.target() {
                    writeln!(self.out, "y = {e};\n{t} = (int)(!(y > -1000) ? -1000 : y > 1000 ? 1000 : y);").unwrap();
                }
            }
            5 => {
                if let Some(t) = self.target() {
                    let (a, b) = (self.compare(1), self.compare(1));
                    writeln!(self.out, "{t} = {a} && {b};").unwrap();
                }
            }
            _ => {
                let c = self.compare(1);
                writeln!(self.out, "if ({c}) {{").unwrap();
                self.block(1, d.saturating_sub(1));
                self.out += "}\n";
            }
        }
    }
    /// A `switch` whose cases may run into the next one.
    fn falling(&mut self) {
        let e = self.expr(1);
        writeln!(self.out, "switch (({e}) & 7) {{").unwrap();
        for c in ["case 0:", "case 3:\ncase 5:", "default:", "case 6:"] {
            writeln!(self.out, "{c} {{").unwrap();
            self.block(1, 0);
            if self.below(3) == 0 {
                let c = self.expr(1);
                writeln!(self.out, "if ({c}) break;").unwrap();
                self.block(1, 0);
            }
            let end = if self.below(2) == 0 { "break;\n}\n" } else { "}\n" };
            self.out += end;
        }
        self.out += "}\n";
    }
    fn atom(&mut self, d: u32) -> String {
        format!("({})", self.expr(d))
    }
    fn target(&mut self) -> Option<String> {
        if self.below(4) == 0 {
            return Some(format!("a[{} & 7]", self.var()));
        }
        let v: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].2).collect();
        if v.is_empty() {
            return None;
        }
        let k = self.pick(&v);
        Some(self.vars[k].0.clone())
    }
    fn block(&mut self, n: u64, d: u32) {
        let scope = self.vars.len();
        for _ in 0..n {
            self.stmt(d);
        }
        self.vars.truncate(scope);
    }
    fn stmt(&mut self, d: u32) {
        if !self.decimals.is_empty() {
            match self.below(8) {
                0..=2 => return self.decimal_stmt(d),
                3 if d > 0 => return self.falling(),
                _ => {}
            }
        }
        let e = self.expr(2);
        match self.below(if d == 0 { 8 } else { 14 }) {
            0 | 1 => {
                let (t, n) = (self.pick(&TYPES), format!("v{}", self.n));
                self.n += 1;
                writeln!(self.out, "{t} {n} = {e};").unwrap();
                self.vars.push((n, t, true));
            }
            2..=4 => {
                if let Some(t) = self.target() {
                    writeln!(self.out, "{t} = {e};").unwrap();
                }
            }
            5 | 6 => {
                if let Some(t) = self.target() {
                    let op = self.pick(&["+=", "-=", "^=", "|=", "&=", "*=", "<<=", ">>=", "/=", "%="]);
                    match op {
                        "<<=" | ">>=" => writeln!(self.out, "{t} {op} ({e}) & 7;").unwrap(),
                        "/=" | "%=" => writeln!(self.out, "{t} {op} (({e}) & 63) + 1;").unwrap(),
                        _ => writeln!(self.out, "{t} {op} (unsigned int)({e});").unwrap(),
                    }
                }
            }
            7 => {
                let v: Vec<usize> = (0..self.vars.len())
                    .filter(|i| self.vars[*i].2 && self.vars[*i].1.starts_with("unsigned"))
                    .collect();
                if !v.is_empty() {
                    let k = self.pick(&v);
                    let v = self.vars[k].0.clone();
                    let w =
                        self.pick(&["a[X++ & 7] ^= 1;", "X++;", "--X;", "a[++X & 7] = 3;", "if (X-- > 9) a[0] ^= 5;"]);
                    writeln!(self.out, "{}", w.replace('X', &v)).unwrap();
                }
            }
            8..=10 => {
                writeln!(self.out, "if ({e}) {{").unwrap();
                self.block(2, d - 1);
                if self.below(2) == 0 {
                    self.out += "} else {\n";
                    self.block(2, d - 1);
                }
                self.out += "}\n";
            }
            11 | 12 => {
                let i = format!("i{}", self.n);
                self.n += 1;
                let k = 1 + self.below(9);
                let head = match self.below(5) {
                    0 => format!("for (int {i} = {k}; {i} > 0; {i}--)"),
                    1 => format!("for (int {i} = {k}; {i} >= 0; {i}--)"),
                    2 => format!("for (unsigned char {i} = 0; {i} < {k}; {i}++)"),
                    3 => format!("for (int {i} = 0; {i} <= {k}; {i} += 2)"),
                    _ => format!("for (unsigned int {i} = 0; {i} < {k}; {i}++)"),
                };
                writeln!(self.out, "{head} {{").unwrap();
                self.vars.push((i, "int", false));
                self.loops += 1;
                if self.below(3) == 0 {
                    let (c, w) = (self.expr(1), self.pick(&["continue", "break"]));
                    writeln!(self.out, "if ({c}) {w};").unwrap();
                }
                self.block(2, d - 1);
                self.loops -= 1;
                self.vars.pop();
                self.out += "}\n";
            }
            _ => {
                writeln!(self.out, "switch (({e}) & 3) {{\ncase 0:").unwrap();
                self.block(1, 0);
                self.out += "break;\ncase 1:\ncase 2: {\n";
                self.block(1, 0);
                self.out += "break;\n}\ndefault:\n";
                self.block(1, 0);
                self.out += "break;\n}\n";
            }
        }
    }
}

fn write_all(n: u64, seed: u64, small: bool, front: &str) -> String {
    let mut src = String::from("/* Random functions written by `reforge fuzz`. */\n");
    if !small {
        src += "#include <math.h>\nunsigned int g0 = 7;\nshort g1;\n\n";
    }
    for k in 0..n {
        let mut g = G {
            r: (seed * 1_000_003 + k + 1).wrapping_mul(0x9E3779B97F4A7C15) | 1,
            vars: vec![],
            out: String::new(),
            n: 0,
            loops: 0,
            decimals: vec![],
        };
        // Every second function also has decimals, every fourth uses global variables.
        let rich = !small && k % 2 == 1;
        if rich {
            g.decimals = ["x", "y"].map(String::from).into();
        }
        if !small && k % 4 == 3 {
            g.vars.extend([("g0".to_string(), "unsigned int", true), ("g1".to_string(), "short", true)]);
        }
        let types: Vec<&str> = (0..3).map(|_| g.pick(&TYPES)).collect();
        for (i, t) in types.iter().enumerate() {
            g.vars.push((format!("p{i}"), t, i > 0));
        }
        let ret = g.pick(&TYPES);
        let count = if small { 1 + g.below(3) } else { 3 + g.below(6) };
        g.block(count, if small { 1 } else { 2 });
        let e = g.expr(if small { 1 } else { 3 });
        let (more, words) = if rich { (", double x, float y, float *d", " d[4]") } else { ("", "") };
        let (ret, e) = match k % 6 {
            1 if rich => ("double", g.decimal(2)),
            _ => (ret, e),
        };
        write!(
            src,
            "/* reforge: a[8]{words} */\n{front}{ret} f{k}({} p0, {} p1, {} p2, unsigned int *a{more})\n{{\n{}return {e};\n}}\n\n",
            types[0], types[1], types[2], g.out
        )
        .unwrap();
    }
    src
}

/// Random C, compiled to an exe, recovered from it and tested against it.
pub fn fuzz_exe(t: &Tools, n: u64, level: &str, opt: &Options) -> Result<bool, String> {
    let stem = format!("lost{level}-{}", opt.seed);
    let dir = std::path::absolute(opt.out.join(&stem)).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let mut src = write_all(n, opt.seed, true, "__attribute__((noinline)) ");
    src += "int start(void)\n{\n    unsigned int a[8] = {0};\n    unsigned long long r = 0;\n";
    (0..n).for_each(|k| writeln!(src, "    r += f{k}(1, 2, 3, a);").unwrap());
    src += "    return (int)(r + a[0]);\n}\n";
    std::fs::write(dir.join("source.c"), src).map_err(|e| e.to_string())?;
    let exe = format!("{stem}.exe");
    t.exe(&dir, "source.c", &exe, level)?;
    let about = [("*".to_string(), "a4[8]".to_string())].into();
    let inner = Options { out: dir.clone(), ..opt.clone() };
    let (r, _) = check::recover(t, &dir.join(&exe), &about, &inner)?;
    let all: Vec<_> = r.functions.iter().filter(|f| !f.old.contains("call ")).collect();
    let of = |v: Verdict| all.iter().filter(|f| f.verdict == v).count();
    let refused = all.iter().filter(|f| f.stage.as_deref() == Some("refused")).count();
    let inputs: u64 = all.iter().filter_map(|f| Some(f.outcome.as_ref()?.agreed as u64)).sum();
    println!(
        "{} random functions in an exe ({level}, seed {}): {} recovered and match, {} differ, {refused} refused, {} could not be checked; {inputs} inputs compared ({:.1} s)",
        all.len(),
        opt.seed,
        of(Verdict::Matches),
        of(Verdict::Differs),
        of(Verdict::Unchecked) - refused,
        r.seconds
    );
    let mut why: std::collections::BTreeMap<String, u32> = Default::default();
    for f in all.iter().filter(|f| f.verdict != Verdict::Matches) {
        match f.outcome.as_ref().and_then(|o| o.differs.clone()) {
            Some(d) => println!("  DIFFERS {}: {} | old {} | new {}", f.name, d.input, d.old, d.new),
            None => *why.entry(f.reason.clone().unwrap_or_default()).or_default() += 1,
        }
    }
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by_key(|w| std::cmp::Reverse(w.1));
    why.iter().take(12).for_each(|(w, n)| println!("  {n:4} x {w}"));
    Ok(of(Verdict::Differs) == 0)
}

pub fn fuzz(t: &Tools, n: u64, opt: &Options) -> Result<bool, String> {
    let src = write_all(n, opt.seed, false, "");
    let stem = format!("fuzz{}", opt.seed);
    std::fs::create_dir_all(opt.out.join(&stem)).map_err(|e| e.to_string())?;
    let path = opt.out.join(&stem).join(format!("{stem}.c"));
    std::fs::write(&path, src).map_err(|e| e.to_string())?;
    let p = crate::cfront::read(t, &path)?;
    let r = check::check(t, &path, &p, None, opt)?;
    let of = |v: Verdict| r.functions.iter().filter(|f| f.verdict == v).count();
    let inputs: u64 = r.functions.iter().filter_map(|f| Some(f.outcome.as_ref()?.agreed as u64)).sum();
    println!(
        "{n} random functions (seed {}): {} match, {} differ, {} could not be checked; {inputs} inputs compared ({:.1} s)",
        opt.seed,
        of(Verdict::Matches),
        of(Verdict::Differs),
        of(Verdict::Unchecked),
        r.seconds
    );
    for f in r.functions.iter().filter(|f| f.verdict != Verdict::Matches) {
        match f.outcome.as_ref().and_then(|o| o.differs.clone()) {
            Some(d) => println!("  DIFFERS {} (line {}): {} | old {} | new {}", f.name, f.line, d.input, d.old, d.new),
            None => println!("  unchecked {} (line {}): {}", f.name, f.line, f.reason.as_deref().unwrap_or("")),
        }
    }
    Ok(of(Verdict::Differs) == 0)
}
