//! From blocks and expressions to C that a person can read: loops and `if`s instead of
//! jumps, arrays instead of address arithmetic. Arithmetic is written in unsigned types,
//! because that is what the processor does and C defines it fully.

use crate::lift::*;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

type R<T> = Result<T, String>;

#[derive(Clone, Debug)]
enum S {
    Code(Vec<St>),
    If(X, Vec<S>, Vec<S>),
    Loop(Vec<S>),
    While(X, Vec<S>),
    DoWhile(Vec<S>, X),
    Break,
    Continue,
    Ret(Option<X>),
    /// For jumps that no loop or `if` describes.
    Label(usize),
    Goto(usize),
}

/// Variables set more than once directly in the same list of statements.
fn set_twice(list: &[S], out: &mut HashSet<Var>) {
    let mut seen = HashSet::new();
    for s in list {
        match s {
            S::Code(c) => out.extend(c.iter().filter_map(|s| s.target()).filter(|v| !seen.insert(*v))),
            S::If(_, a, b) => {
                set_twice(a, out);
                set_twice(b, out);
            }
            S::Loop(a) | S::While(_, a) | S::DoWhile(a, _) => set_twice(a, out),
            _ => {}
        }
    }
}

// ---------------------------------------------------------------- structure

struct Shape<'a> {
    f: &'a Lifted,
    /// Reverse postorder number of each block.
    order: Vec<usize>,
    idom: Vec<usize>,
    loops: HashMap<usize, HashSet<usize>>,
    joins: Vec<bool>,
    /// Blocks that some `goto` leads to.
    targets: RefCell<BTreeSet<usize>>,
}

impl<'a> Shape<'a> {
    fn new(f: &'a Lifted) -> R<Self> {
        let n = f.blocks.len();
        let mut post = vec![];
        let mut seen = vec![false; n];
        fn walk(f: &Lifted, i: usize, seen: &mut [bool], post: &mut Vec<usize>) {
            seen[i] = true;
            for s in f.blocks[i].end.next() {
                if !seen[s] {
                    walk(f, s, seen, post)
                }
            }
            post.push(i);
        }
        walk(f, 0, &mut seen, &mut post);
        let rpo: Vec<usize> = post.into_iter().rev().collect();
        let mut order = vec![usize::MAX; n];
        rpo.iter().enumerate().for_each(|(k, b)| order[*b] = k);
        let mut preds = vec![vec![]; n];
        for &i in &rpo {
            f.blocks[i].end.next().into_iter().for_each(|s| preds[s].push(i));
        }
        let mut idom = vec![usize::MAX; n];
        idom[0] = 0;
        let mut again = true;
        while again {
            again = false;
            for &i in &rpo[1..] {
                let mut d = usize::MAX;
                for &p in preds[i].iter().filter(|p| idom[**p] != usize::MAX) {
                    if d == usize::MAX {
                        d = p;
                        continue;
                    }
                    let (mut a, mut b) = (d, p);
                    while a != b {
                        while order[a] > order[b] {
                            a = idom[a]
                        }
                        while order[b] > order[a] {
                            b = idom[b]
                        }
                    }
                    d = a;
                }
                if idom[i] != d {
                    idom[i] = d;
                    again = true;
                }
            }
        }
        let dominates = |a: usize, mut b: usize| loop {
            if a == b {
                return true;
            }
            if b == 0 {
                return false;
            }
            b = idom[b];
        };
        let mut loops: HashMap<usize, HashSet<usize>> = HashMap::new();
        let mut joins = vec![false; n];
        for &i in &rpo {
            let mut forward = 0;
            for &p in &preds[i] {
                if order[p] < order[i] {
                    forward += 1;
                    continue;
                }
                if !dominates(i, p) {
                    // A loop with two ways in: the way back becomes a `goto`.
                    forward += 2;
                    continue;
                }
                let body = loops.entry(i).or_insert_with(|| HashSet::from([i]));
                let mut todo = vec![p];
                while let Some(q) = todo.pop() {
                    if body.insert(q) {
                        todo.extend(&preds[q]);
                    }
                }
            }
            joins[i] = forward > 1;
        }
        Ok(Shape { f, order, idom, loops, joins, targets: Default::default() })
    }

    fn whole(&self) -> R<Vec<S>> {
        let mut v = self.tree(0, None, &mut vec![], false)?;
        // A block that only a `goto` reaches has no place of its own yet.
        loop {
            let mut placed = HashSet::new();
            labels(&v, &mut placed);
            let Some(b) = self.targets.borrow().iter().copied().find(|b| !placed.contains(b)) else { break };
            v.extend(self.tree(b, None, &mut vec![], false)?);
        }
        let targets = self.targets.borrow();
        Ok(tidy(only(v, &targets)))
    }

    /// The code from block `x` on. `follow` is what runs next anyway; `around` holds the
    /// start and the exit of each surrounding loop.
    fn tree(
        &self,
        x: usize,
        follow: Option<usize>,
        around: &mut Vec<(usize, Option<usize>)>,
        inside: bool,
    ) -> R<Vec<S>> {
        if !inside {
            let mut v = vec![S::Label(x)];
            v.extend(self.place(x, follow, around)?);
            return Ok(v);
        }
        self.block(x, follow, around)
    }

    /// Block `x` where it belongs, with the loop that starts there.
    fn place(&self, x: usize, follow: Option<usize>, around: &mut Vec<(usize, Option<usize>)>) -> R<Vec<S>> {
        if let Some(body) = self.loops.get(&x) {
            let mut exits: Vec<usize> = (0..self.idom.len())
                .filter(|b| self.order[*b] != usize::MAX && !body.contains(b) && body.contains(&self.idom[*b]))
                .collect();
            exits.sort_by_key(|b| self.order[*b]);
            // Prefer the exit where paths meet again; short `return`s can stay inside.
            let exit = exits.iter().copied().rfind(|e| self.joins[*e]).or(exits.last().copied());
            let out = exit.or(follow);
            around.push((x, out));
            let b = self.tree(x, Some(x), around, true)?;
            around.pop();
            let mut v = vec![S::Loop(b)];
            if let Some(e) = exit {
                v.extend(self.tree(e, follow, around, false)?);
            }
            return Ok(v);
        }
        self.block(x, follow, around)
    }

    fn block(&self, x: usize, follow: Option<usize>, around: &mut Vec<(usize, Option<usize>)>) -> R<Vec<S>> {
        let here = around.last().copied();
        let same_loop = |b: usize| match here {
            Some((h, _)) => self.loops[&h].contains(&b),
            None => true,
        };
        let mut joins: Vec<usize> = (0..self.idom.len())
            .filter(|b| *b != 0 && self.order[*b] != usize::MAX && self.idom[*b] == x && self.joins[*b])
            .filter(|b| same_loop(*b) && here.is_none_or(|h| h.1 != Some(*b)))
            .collect();
        joins.sort_by_key(|b| self.order[*b]);
        let bl = &self.f.blocks[x];
        let mut v = vec![];
        if !bl.code.is_empty() {
            v.push(S::Code(bl.code.clone()));
        }
        let next = joins.first().copied().or(follow);
        match &bl.end {
            End::Ret(r) => v.push(S::Ret(r.clone())),
            End::Jump(t) => v.extend(self.go(x, *t, next, around)?),
            End::Branch(c, t, e) => {
                let (a, b) = (self.go(x, *t, next, around)?, self.go(x, *e, next, around)?);
                v.push(S::If(c.clone(), a, b));
            }
        }
        for (i, j) in joins.iter().enumerate() {
            v.extend(self.tree(*j, joins.get(i + 1).copied().or(follow), around, false)?);
        }
        Ok(v)
    }

    fn go(&self, from: usize, to: usize, follow: Option<usize>, around: &mut Vec<(usize, Option<usize>)>) -> R<Vec<S>> {
        if follow == Some(to) {
            return Ok(vec![]);
        }
        if let Some((start, exit)) = around.last() {
            if *start == to {
                return Ok(vec![S::Continue]);
            }
            if *exit == Some(to) {
                return Ok(vec![S::Break]);
            }
        }
        if self.idom[to] == from && !self.joins[to] {
            return self.tree(to, follow, around, false);
        }
        // A shared `return` can simply be written twice.
        let bl = &self.f.blocks[to];
        if let (End::Ret(r), true) = (&bl.end, bl.code.len() <= 1) {
            let mut v = vec![];
            if !bl.code.is_empty() {
                v.push(S::Code(bl.code.clone()));
            }
            v.push(S::Ret(r.clone()));
            return Ok(v);
        }
        self.targets.borrow_mut().insert(to);
        Ok(vec![S::Goto(to)])
    }
}

fn labels(v: &[S], out: &mut HashSet<usize>) {
    for s in v {
        match s {
            S::Label(n) => drop(out.insert(*n)),
            S::If(_, a, b) => {
                labels(a, out);
                labels(b, out);
            }
            S::Loop(b) => labels(b, out),
            _ => {}
        }
    }
}

/// Drops the labels nobody jumps to.
fn only(v: Vec<S>, keep: &BTreeSet<usize>) -> Vec<S> {
    let one = |s| match s {
        S::Label(n) if !keep.contains(&n) => None,
        S::If(c, a, b) => Some(S::If(c, only(a, keep), only(b, keep))),
        S::Loop(b) => Some(S::Loop(only(b, keep))),
        s => Some(s),
    };
    v.into_iter().filter_map(one).collect()
}

fn not(x: X) -> X {
    match x {
        X::Cmp(c, w, a, b) => X::Cmp(c.not(), w, a, b),
        X::Both(a, b) => X::Either(Box::new(not(*a)), Box::new(not(*b))),
        X::Either(a, b) => X::Both(Box::new(not(*a)), Box::new(not(*b))),
        x => x,
    }
}

fn tidy(v: Vec<S>) -> Vec<S> {
    let mut out = vec![];
    for s in v {
        match s {
            S::If(c, a, b) => {
                let (a, b) = (tidy(a), tidy(b));
                match (a.is_empty(), b.is_empty()) {
                    (true, true) => {}
                    (true, false) => out.push(S::If(not(c), b, a)),
                    // `if (c) return x; rest` needs no `else`.
                    (false, false) if matches!(a.last(), Some(S::Ret(_) | S::Break | S::Continue | S::Goto(_))) => {
                        out.push(S::If(c, a, vec![]));
                        out.extend(b);
                    }
                    (false, false) if matches!(b.last(), Some(S::Ret(_) | S::Break | S::Continue | S::Goto(_))) => {
                        out.push(S::If(not(c), b, vec![]));
                        out.extend(a);
                    }
                    _ => out.push(S::If(c, a, b)),
                }
            }
            S::Loop(b) => {
                let mut b = tidy(b);
                if let Some(S::If(c, a, e)) = b.first() {
                    if matches!(a.as_slice(), [S::Break]) && e.is_empty() {
                        let c = not(c.clone());
                        b.remove(0);
                        out.push(S::While(c, b));
                        continue;
                    }
                }
                if let Some(S::If(c, a, e)) = b.last() {
                    if matches!(a.as_slice(), [S::Break]) && e.is_empty() && !has_continue(&b) {
                        let c = not(c.clone());
                        b.pop();
                        out.push(S::DoWhile(b, c));
                        continue;
                    }
                }
                out.push(S::Loop(b));
            }
            s => out.push(s),
        }
    }
    out
}

fn has_continue(v: &[S]) -> bool {
    v.iter().any(|s| match s {
        S::Continue => true,
        S::If(_, a, b) => has_continue(a) || has_continue(b),
        _ => false,
    })
}

// ---------------------------------------------------------------- types

/// `coefficient * value` terms and a constant.
fn terms(x: &X, k: i64, out: &mut Vec<(i64, X)>) -> i64 {
    match x {
        X::K(v, _) => (*v as i64).wrapping_mul(k),
        X::Bin(Op::Add, 64, a, b) => terms(a, k, out).wrapping_add(terms(b, k, out)),
        X::Bin(Op::Sub, 64, a, b) => terms(a, k, out).wrapping_add(terms(b, -k, out)),
        X::Bin(Op::Mul, 64, a, b) if matches!(**b, X::K(..)) => {
            let X::K(m, _) = **b else { unreachable!() };
            terms(a, k.wrapping_mul(m as i64), out)
        }
        X::Bin(Op::Shl, 64, a, b) if matches!(**b, X::K(n, _) if n < 32) => {
            let X::K(n, _) = **b else { unreachable!() };
            terms(a, k.wrapping_mul(1 << n), out)
        }
        x => {
            out.push((k, x.clone()));
            0
        }
    }
}

fn build(ts: &[(i64, X)], k: i64) -> X {
    let mut x: Option<X> = None;
    let bin = |o, a, b| X::Bin(o, 64, Box::new(a), Box::new(b));
    for (c, t) in ts {
        let t = if c.abs() == 1 { t.clone() } else { bin(Op::Mul, t.clone(), X::K(c.unsigned_abs(), 64)) };
        x = Some(match (x, *c < 0) {
            (None, false) => t,
            (None, true) => bin(Op::Sub, X::K(0, 64), t),
            (Some(x), neg) => bin(if neg { Op::Sub } else { Op::Add }, x, t),
        });
    }
    match (x, k) {
        (None, k) => X::K(k as u64, 64),
        (Some(x), 0) => x,
        (Some(x), k) => bin(if k < 0 { Op::Sub } else { Op::Add }, x, X::K(k.unsigned_abs(), 64)),
    }
}

struct Types<'a> {
    f: &'a Lifted,
    /// Bytes per element, for variables that are pointers.
    ptr: HashMap<Var, u8>,
    signed: HashSet<Var>,
    signed_elem: HashSet<Var>,
    /// Numbers with their highest bits set by hand, such as `~n`.
    wild: HashSet<Var>,
    name: HashMap<Var, String>,
    world: &'a World<'a>,
    /// Buffers are plain bytes, and each access says its own size.
    bytes: bool,
}

impl<'a> Types<'a> {
    fn new(f: &'a Lifted, world: &'a World<'a>, bytes: bool) -> R<Self> {
        let mut t = Types {
            f,
            ptr: HashMap::new(),
            signed: HashSet::new(),
            signed_elem: HashSet::new(),
            wild: HashSet::new(),
            name: HashMap::new(),
            world,
            bytes,
        };
        let table = |v: &Var| f.tables.iter().any(|t| t.0 == *v);
        let local = |v: &Var| f.local.is_some_and(|l| l.0 == *v);
        let mut spots: Vec<(u8, X)> = vec![];
        let mut stores: Vec<(u8, X)> = vec![];
        t.all(&mut |x| {
            visit(x, &mut |x| {
                if let X::Load(w, a) = x {
                    spots.push((w / 8, (**a).clone()))
                }
            })
        });
        for b in &f.blocks {
            for s in &b.code {
                if let St::Store(w, a, _) = s {
                    spots.push((w / 8, a.clone()));
                    stores.push((*w / 8, a.clone()));
                }
            }
        }
        let loose = spots.len();
        for s in f.blocks.iter().flat_map(|b| &b.code) {
            let St::Call(_, to, args) = s else { continue };
            for (x, (_, w)) in args.iter().zip(&world.known[to].types) {
                spots.extend(w.filter(|_| !matches!(x, X::K(0, _))).map(|w| (w, x.clone())));
            }
        }
        if bytes {
            let fixed = |a: &X| vars(a).iter().any(table);
            spots.iter_mut().chain(&mut stores).filter(|s| !fixed(&s.1)).for_each(|s| s.0 = 1);
        }
        // Counters start from a constant; a pointer never does.
        let mut counters = HashSet::new();
        for b in &f.blocks {
            for s in &b.code {
                if let St::Set(v, X::K(..)) = s {
                    counters.insert(*v);
                }
            }
        }
        for (n, (w, a)) in spots.iter().enumerate() {
            let mut ts = vec![];
            terms(a, 1, &mut ts);
            let mut c: Vec<Var> = ts
                .iter()
                .filter_map(|t| match t {
                    (1, X::V(v)) if f.width[*v] == 64 && !counters.contains(v) => Some(*v),
                    _ => None,
                })
                .collect();
            c.sort_by_key(|v| (!table(v) && !local(v), !f.args.contains(&Some(*v))));
            let Some(p) = c.first() else { return Err("an address this tool cannot explain".into()) };
            // The widest access is the element; a narrower read takes its low part.
            let e = t.ptr.entry(*p).or_insert(*w);
            if n < loose {
                *e = (*e).max(*w);
            }
        }
        // Pointers made from pointers.
        loop {
            let before = t.ptr.clone();
            for b in &f.blocks {
                for s in &b.code {
                    let St::Set(v, x) = s else { continue };
                    if f.width[*v] != 64 {
                        continue;
                    }
                    let mut ts = vec![];
                    terms(x, 1, &mut ts);
                    let ones: Vec<Var> =
                        ts.iter().filter_map(|t| if let (1, X::V(u)) = t { Some(*u) } else { None }).collect();
                    let from: Vec<u8> = ones.iter().filter_map(|u| t.ptr.get(u).copied()).collect();
                    let minus = ts.iter().any(|q| matches!(q, (-1, X::V(u)) if t.ptr.contains_key(u)));
                    match (t.ptr.get(v).copied(), from.first().copied()) {
                        (None, Some(w)) if !minus && !counters.contains(v) => {
                            t.ptr.insert(*v, w);
                        }
                        (Some(w), None) => match ones.as_slice() {
                            [u] => {
                                t.ptr.insert(*u, w);
                            }
                            _ => return Err("a pointer made from numbers".into()),
                        },
                        (Some(a), Some(b)) if a != b => {
                            t.ptr.insert(*v, a.max(b));
                            ones.iter()
                                .filter(|u| t.ptr.contains_key(u))
                                .copied()
                                .collect::<Vec<_>>()
                                .into_iter()
                                .for_each(|u| {
                                    t.ptr.insert(u, a.max(b));
                                });
                        }
                        _ => {}
                    }
                }
            }
            if t.ptr == before {
                break;
            }
        }
        if stores.iter().any(|(w, a)| t.base(a).and_then(|p| t.ptr.get(&p)) != Some(w)) {
            return Err("one buffer written with different element sizes (perhaps a struct)".into());
        }
        if stores.iter().any(|(_, a)| t.base(a).is_some_and(|v| table(&v))) {
            return Err("it writes into constant data".into());
        }
        if f.local.is_some_and(|v| !t.ptr.contains_key(&v.0)) {
            return Err("the address of a local variable used as a number".into());
        }
        if f.tables.iter().any(|v| !t.ptr.contains_key(&v.0)) {
            return Err("the address of a table used as a number".into());
        }
        t.vote();
        Ok(t)
    }

    fn all(&self, g: &mut dyn FnMut(&X)) {
        for b in &self.f.blocks {
            b.code.iter().flat_map(|s| s.exprs()).chain(b.end.expr()).for_each(&mut *g);
        }
    }

    fn base(&self, a: &X) -> Option<Var> {
        let mut ts = vec![];
        terms(a, 1, &mut ts);
        ts.iter().find_map(|t| match t {
            (1, X::V(v)) if self.ptr.contains_key(v) => Some(*v),
            _ => None,
        })
    }

    /// Signed or not? Count what the code does with each value.
    fn vote(&mut self) {
        let mut score: HashMap<(bool, Var), i32> = HashMap::new();
        let mut copies: Vec<((bool, Var), (bool, Var))> = vec![];
        let key = |x: &X| match x {
            X::V(v) if !self.ptr.contains_key(v) => Some((false, *v)),
            X::Load(_, a) => self.base(a).map(|p| (true, p)),
            _ => None,
        };
        self.all(&mut |x| {
            visit(x, &mut |x| {
                let mut add = |x: &X, n: i32| {
                    if let Some(k) = key(x) {
                        *score.entry(k).or_default() += n;
                    }
                };
                match x {
                    X::Cmp(c, _, a, b) if !matches!(c, Cc::Eq | Cc::Ne) => {
                        let n = if c.signed() { 3 } else { -3 };
                        add(a, n);
                        add(b, n);
                    }
                    X::Ext(s, _, _, a) => add(a, if *s { 3 } else { -1 }),
                    X::Bin(Op::Sar | Op::Sdiv | Op::Srem, _, a, _) => add(a, 3),
                    X::Bin(Op::Shr | Op::Udiv | Op::Urem, _, a, _) => add(a, -3),
                    X::Bin(_, _, a, b) => {
                        add(a, -1);
                        add(b, -1);
                    }
                    _ => {}
                }
            })
        });
        for b in &self.f.blocks {
            for s in &b.code {
                let mut link = |to: Option<(bool, Var)>, x: &X| match x {
                    X::Sel(_, _, a, b) => [a, b].into_iter().for_each(|x| copies.extend(to.zip(key(x)))),
                    x => copies.extend(to.zip(key(x))),
                };
                match s {
                    St::Set(v, x) => link(key(&X::V(*v)), x),
                    St::Store(w, a, x) => link(key(&X::Load(*w, Box::new(a.clone()))), x),
                    _ => {}
                }
            }
        }
        for _ in 0..3 {
            let old = score.clone();
            for (a, b) in &copies {
                let g = |k| old.get(k).copied().unwrap_or(0).signum();
                *score.entry(*a).or_default() += g(b);
                *score.entry(*b).or_default() += g(a);
            }
        }
        for ((elem, v), n) in score {
            if n > 0 {
                if elem {
                    self.signed_elem.insert(v)
                } else {
                    self.signed.insert(v)
                };
            }
        }
        // An index that counts down goes below zero, which an unsigned type would hide.
        let mut index: HashSet<Var> = HashSet::new();
        self.all(&mut |x| {
            visit(x, &mut |x| {
                let mut ts = vec![];
                if let X::Load(_, a) = x {
                    terms(a, 1, &mut ts);
                }
                index.extend(ts.iter().filter_map(|t| if let X::V(v) = t.1 { Some(v) } else { None }));
            })
        });
        for s in self.f.blocks.iter().flat_map(|b| &b.code) {
            if let St::Set(v, X::Bin(Op::Xor, 64, _, m)) = s {
                if matches!(**m, X::K(m, _) if m >> 48 != 0) {
                    self.wild.insert(*v);
                }
            }
            let St::Set(v, X::Bin(Op::Sub, 64, a, _)) = s else { continue };
            if index.contains(v) && **a == X::V(*v) && !self.ptr.contains_key(v) {
                self.signed.insert(*v);
            }
        }
        // Pointers into the same buffer agree on its elements.
        for b in &self.f.blocks {
            for s in &b.code {
                if let St::Set(v, x) = s {
                    if let (true, Some(u)) = (self.ptr.contains_key(v), self.base(x)) {
                        if self.signed_elem.contains(&u) || self.signed_elem.contains(v) {
                            self.signed_elem.extend([u, *v]);
                        }
                    }
                }
            }
        }
    }

    fn ty(&self, v: Var) -> String {
        match self.ptr.get(&v) {
            Some(w) => format!("{} *", int(w * 8, self.signed_elem.contains(&v))),
            None => int(self.f.width[v], self.signed.contains(&v)) + " ",
        }
    }
}

fn int(w: u8, signed: bool) -> String {
    format!("{}int{}_t", if signed { "" } else { "u" }, w.max(8))
}

// ---------------------------------------------------------------- expressions

/// A piece of C and the type C gives it.
struct E {
    s: String,
    prec: u8,
    /// 32 or 64: small types become `int` as soon as they are used.
    w: u8,
    signed: bool,
    /// Never negative, whatever the type says.
    plain: bool,
    literal: bool,
}

impl E {
    fn at(&self, p: u8) -> String {
        if self.prec < p {
            format!("({})", self.s)
        } else {
            self.s.clone()
        }
    }
    fn cast(self, w: u8, signed: bool) -> E {
        let s = format!("({}){}", int(w, signed), self.at(14));
        E { s, prec: 14, w: w.max(32), signed: signed || w < 32, plain: !signed, literal: false }
    }
    fn is_unsigned(&self, w: u8) -> bool {
        !self.signed && self.w == w.max(32)
    }
    /// Makes sure arithmetic with this operand is done in the unsigned type of width `w`.
    fn force(self, w: u8) -> E {
        if self.is_unsigned(w) {
            self
        } else {
            self.cast(w.max(32), false)
        }
    }
}

fn number(v: u64, w: u8) -> E {
    let big = v > i32::MAX as u64;
    let s = match v {
        0..=4095 => v.to_string(),
        v if v % 1000 == 0 && !big => v.to_string(),
        v => format!("0x{v:x}"),
    };
    let s = if v > u32::MAX as u64 {
        s + "ull"
    } else if big {
        s + "u"
    } else {
        s
    };
    E { s, prec: 16, w: if v > u32::MAX as u64 { 64 } else { 32 }, signed: !big, plain: true, literal: w > 0 }
}

fn signed_number(v: u64, w: u8) -> E {
    let n = ((v << (64 - w)) as i64) >> (64 - w);
    if n >= 0 {
        return number(n as u64, w);
    }
    let s = if n == i32::MIN as i64 {
        "INT32_MIN".into()
    } else if n == i64::MIN {
        "INT64_MIN".into()
    } else {
        n.to_string()
    };
    E { s, prec: 14, w: w.max(32), signed: true, plain: false, literal: true }
}

impl Types<'_> {
    fn var(&self, v: Var) -> String {
        self.name[&v].clone()
    }

    /// Bits per element of the buffer this address points into.
    fn elem(&self, a: &X) -> Option<u8> {
        self.ptr.get(&self.base(a)?).map(|w| w * 8)
    }

    /// `p[i]`, `*p`
    fn spot(&self, w: u8, a: &X) -> R<(String, bool)> {
        let p = self.base(a).ok_or("an address this tool cannot explain")?;
        if self.bytes && w > 8 && self.ptr[&p] == 1 {
            let at = self.pointer(a, 1)?;
            let at = if at.contains(' ') { format!("({at})") } else { at };
            return Ok((format!("*(any{w} *){at}"), false));
        }
        let mut ts = vec![];
        let k = terms(a, 1, &mut ts);
        let at = ts.iter().position(|t| *t == (1, X::V(p))).unwrap();
        ts.remove(at);
        let n = (w / 8) as i64;
        if k % n != 0 || ts.iter().any(|t| t.0 % n != 0) {
            return Err("an address that does not fall on whole elements".into());
        }
        ts.iter_mut().for_each(|t| t.0 /= n);
        let name = self.var(p);
        let s = match (ts.is_empty(), k / n) {
            (true, 0) => format!("*{name}"),
            (true, k) => format!("{name}[{k}]"),
            (false, k) => format!("{name}[{}]", self.index(&ts, k, n)?.s),
        };
        Ok((s, self.signed_elem.contains(&p)))
    }

    fn pointer(&self, x: &X, w: u8) -> R<String> {
        let mut ts = vec![];
        let k = terms(x, 1, &mut ts);
        let Some(at) = ts.iter().position(|t| matches!(t, (1, X::V(v)) if self.ptr.contains_key(v))) else {
            return Err("a pointer made from numbers".into());
        };
        let (_, X::V(p)) = ts.remove(at) else { unreachable!() };
        let (n, name) = (w as i64, self.var(p));
        if k % n != 0 || ts.iter().any(|t| t.0 % n != 0) {
            return Err("a pointer that does not move by whole elements".into());
        }
        ts.iter_mut().for_each(|t| t.0 /= n);
        Ok(match (ts.is_empty(), k / n) {
            (true, 0) => name,
            (true, k) if k < 0 => format!("{name} - {}", -k),
            (true, k) => format!("{name} + {k}"),
            (false, k) => format!("{name} + {}", self.index(&ts, k, n)?.at(13)),
        })
    }

    /// `ts` and `k` count elements of `n` bytes.
    fn index(&self, ts: &[(i64, X)], k: i64, n: i64) -> R<E> {
        let x = build(ts, k);
        if n > 1 && ts.iter().any(|t| matches!(t.1, X::V(v) if self.wild.contains(&v))) {
            // The address is only right because the product wraps around.
            let all = X::Bin(Op::Mul, 64, Box::new(x), Box::new(X::K(n as u64, 64)));
            let e = self.signed(&all, 64)?;
            return Ok(E { s: format!("{} / {n}", e.at(13)), prec: 13, ..e });
        }
        // Signed numbers give a signed index: `(int64_t)a2 - 1`.
        let wide = |x: &X| matches!(x, X::Ext(true, 0..=32, 64, _));
        if !ts.is_empty() && ts.iter().all(|t| wide(&t.1)) && ts[0].0 > 0 {
            let mut s = String::new();
            for (n, (c, x)) in ts.iter().enumerate() {
                let X::Ext(_, from, _, x) = x else { unreachable!() };
                let one = self.signed(x, *from)?;
                let one = if ts.len() == 1 && *c == 1 && k == 0 { one } else { one.cast(64, true) };
                let times = if c.abs() == 1 { String::new() } else { format!(" * {}", c.abs()) };
                s += match (n, *c < 0) {
                    (0, _) => "",
                    (_, false) => " + ",
                    (_, true) => " - ",
                };
                s += &(one.at(if times.is_empty() { 12 } else { 13 }) + &times);
            }
            if k != 0 {
                s += &format!(" {} {}", if k < 0 { '-' } else { '+' }, k.abs());
            }
            return Ok(E { s, prec: 12, w: 64, signed: true, plain: false, literal: false });
        }
        if ts.iter().any(|t| t.0 < 0) {
            return self.signed(&x, 64);
        }
        self.ex(&x)
    }

    /// What is known about an address: the variable it was made from, how far from there if that
    /// is fixed, and otherwise the size of the steps.
    fn place(&self, a: &X, depth: u8) -> Option<(Var, Option<i64>, i64)> {
        let mut ts = vec![];
        let k = terms(a, 1, &mut ts);
        let p = self.base(a)?;
        ts.retain(|t| *t != (1, X::V(p)));
        let step = ts.iter().map(|t| t.0.abs()).min().unwrap_or(0);
        let here = if ts.is_empty() { Some(k) } else { None };
        if self.f.args.contains(&Some(p)) && !self.f.blocks.iter().any(|b| b.code.iter().any(|s| s.target() == Some(p)))
        {
            return Some((p, here, step));
        }
        let mut from: Option<(Var, Option<i64>, i64)> = None;
        let mut walk = 0;
        let mut many = 0;
        for s in self.f.blocks.iter().flat_map(|b| &b.code) {
            let St::Set(v, x) = s else { continue };
            if *v != p {
                continue;
            }
            if self.base(x) == Some(p) {
                let mut ts = vec![];
                walk = terms(x, 1, &mut ts).abs().max(1);
            } else {
                from = if depth == 0 { None } else { self.place(x, depth - 1) };
                many += 1;
            }
        }
        if self.f.args.contains(&Some(p)) {
            return Some((p, if walk == 0 { here } else { None }, step.max(walk)));
        }
        let (v, at, s) = from?;
        let fixed = at.zip(here).map(|(a, h)| a + h).filter(|_| many == 1 && walk == 0);
        Some((v, fixed, [step, walk, s].into_iter().max().unwrap()))
    }

    /// The furthest that this address can be from `v`.
    fn most(&self, a: &X, v: Var) -> Option<i64> {
        let mut ts = vec![];
        let mut far = terms(a, 1, &mut ts);
        for (n, x) in ts.iter().filter(|t| **t != (1, X::V(v))) {
            far += n * self.top(x, 3).filter(|_| *n > 0)?;
        }
        Some(far)
    }

    /// The last value of a variable that counts from a constant up to a constant.
    fn counter(&self, v: Var) -> Option<i64> {
        let mut up = false;
        for s in self.f.blocks.iter().flat_map(|b| &b.code).filter(|s| s.target() == Some(v)) {
            match s {
                St::Set(_, X::K(..)) => {}
                St::Set(_, X::Bin(Op::Add, _, a, n)) if **a == X::V(v) && matches!(**n, X::K(..)) => up = true,
                _ => return None,
            }
        }
        let mut end = None;
        self.all(&mut |x| {
            visit(x, &mut |x| {
                if let X::Cmp(c, _, a, m) = x {
                    if let (true, X::K(m, _)) = (**a == X::V(v), &**m) {
                        let past = !matches!(c, Cc::Ule | Cc::Ugt | Cc::Sle | Cc::Sgt);
                        end = Some(*m as i64 - past as i64).filter(|m| *m < 4096);
                    }
                }
            })
        });
        end.filter(|_| up)
    }

    /// The largest value of a number, when it is small whatever the input.
    fn top(&self, x: &X, depth: u8) -> Option<i64> {
        match x {
            X::K(v, _) if *v < 4096 => Some(*v as i64),
            X::Ext(false, 8, _, _) | X::Load(8, _) => Some(255),
            X::Ext(false, _, _, x) => self.top(x, depth),
            X::Bin(Op::And, _, _, m) => match **m {
                X::K(m, _) if m < 4096 => Some(m as i64),
                _ => None,
            },
            X::V(v) if self.counter(*v).is_some() => self.counter(*v),
            X::V(v) if depth > 0 && !self.f.args.contains(&Some(*v)) => {
                let set = self.f.blocks.iter().flat_map(|b| &b.code).filter(|s| s.target() == Some(*v));
                set.map(|s| if let St::Set(_, x) = s { self.top(x, depth - 1) } else { None })
                    .collect::<Option<Vec<_>>>()?
                    .into_iter()
                    .max()
            }
            _ => None,
        }
    }

    /// For a pointer parameter `v`: the bytes it surely uses at fixed places, and the size of the
    /// steps through it when there are any.
    /// Numbers that are used as they are to index it come last.
    fn reach(&self, v: Var) -> (i64, i64, BTreeSet<Var>) {
        let (mut far, mut step, mut direct) = (0, 0, BTreeSet::new());
        let mut compared = HashSet::new();
        self.all(&mut |x| {
            visit(x, &mut |x| {
                if let X::Cmp(..) = x {
                    compared.extend(vars(x));
                }
            })
        });
        let set: HashSet<Var> = self.f.blocks.iter().flat_map(|b| &b.code).filter_map(|s| s.target()).collect();
        let free = |v: &Var| self.f.args.contains(&Some(*v)) && !set.contains(v) && !compared.contains(v);
        let single = |a: &X| {
            let mut ts = vec![];
            let k = terms(a, 1, &mut ts);
            ts.retain(|t| *t != (1, X::V(v)));
            match ts.as_slice() {
                [(_, X::V(u))] if free(u) && k >= 0 => Some((*u, k)),
                [(_, X::Ext(false, _, _, u))] if k >= 0 => match **u {
                    X::V(u) if free(&u) => Some((u, k)),
                    _ => None,
                },
                _ => None,
            }
        };
        let mut add = |a: &X, n: i64| match self.place(a, 4) {
            Some((u, None, s)) if u == v && self.base(a) == Some(v) && single(a).is_some() => {
                let (u, k) = single(a).unwrap();
                direct.insert(u);
                far = far.max(k + s * INDEX + n);
            }
            Some((u, Some(at), _)) if u == v => far = far.max(at + n),
            // An index that cannot be more than, say, 255 tells the size as well.
            Some((u, None, s)) if u == v && self.base(a) == Some(v) && self.most(a, v).is_some() => {
                far = far.max(self.most(a, v).unwrap() + s.min(n));
            }
            Some((u, None, s)) if u == v => step = step.max(s.max(1)),
            _ => {}
        };
        self.all(&mut |x| {
            visit(x, &mut |x| {
                if let X::Load(w, a) = x {
                    add(a, *w as i64 / 8);
                }
            })
        });
        for s in self.f.blocks.iter().flat_map(|b| &b.code) {
            match s {
                St::Store(w, a, _) => add(a, *w as i64 / 8),
                St::Call(_, to, args) => {
                    for (x, n) in args.iter().zip(&self.world.known[to].reach) {
                        if let Some(n) = n {
                            add(x, *n);
                        }
                    }
                }
                _ => {}
            }
        }
        (far, step, direct)
    }

    fn signed(&self, x: &X, w: u8) -> R<E> {
        if let X::K(v, _) = x {
            return Ok(signed_number(*v, w));
        }
        let e = self.ex(x)?;
        // A value of a signed type of this very width needs no cast.
        let own = match x {
            X::V(v) => self.signed.contains(v),
            X::Load(w, a) => self.elem(a) == Some(*w) && self.base(a).is_some_and(|p| self.signed_elem.contains(&p)),
            X::Bin(Op::Sar | Op::Sdiv | Op::Srem, ..) | X::Ext(true, ..) => e.signed,
            X::Sel(..) => e.signed && w == 32,
            _ => false,
        };
        Ok(if own { e } else { e.cast(w, true) })
    }

    fn small(&self, e: E, w: u8) -> E {
        // C computed it in 32 bits; keep the low part.
        if w < 32 {
            e.cast(w, false)
        } else {
            e
        }
    }

    fn ex(&self, x: &X) -> R<E> {
        Ok(match x {
            X::K(v, w) => number(*v, *w),
            X::V(v) => {
                let w = self.f.width[*v];
                if self.ptr.contains_key(v) {
                    E {
                        s: format!("(uint64_t){}", self.var(*v)),
                        prec: 14,
                        w: 64,
                        signed: false,
                        plain: true,
                        literal: false,
                    }
                } else {
                    let s = self.signed.contains(v);
                    E { s: self.var(*v), prec: 16, w: w.max(32), signed: s || w < 32, plain: !s, literal: false }
                }
            }
            X::G(_) | X::Junk => return Err("a value this tool cannot explain".into()),
            X::Load(w, a) if self.elem(a).is_some_and(|e| e > *w) => {
                let e = self.elem(a).unwrap();
                self.ex(&X::Trunc(*w, Box::new(X::Load(e, a.clone()))))?
            }
            X::Load(w, a) => {
                let (s, signed) = self.spot(*w, a)?;
                E {
                    prec: if s.starts_with('*') { 14 } else { 16 },
                    s,
                    w: (*w).max(32),
                    signed: signed || *w < 32,
                    plain: !signed,
                    literal: false,
                }
            }
            X::Trunc(w, a) => self.ex(a)?.cast(*w, false),
            X::Ext(false, from, _, a) => {
                let e = self.ex(a)?;
                if e.plain || (!e.signed && *from >= 32) {
                    e
                } else {
                    e.cast(*from, false)
                }
            }
            X::Ext(true, from, to, a) => {
                let e = self.signed(a, *from)?;
                if *to == 64 && e.w < 64 {
                    e.cast(64, true)
                } else {
                    e
                }
            }
            X::Bin(o, w, a, b) => self.bin(*o, *w, a, b)?,
            X::Cmp(c, w, a, b) => self.cmp(*c, *w, a, b)?,
            X::Both(a, b) | X::Either(a, b) => {
                let both = matches!(x, X::Both(..));
                let (p, o) = if both { (5, "&&") } else { (4, "||") };
                let side = |x: &X| -> R<String> {
                    let mixed = both && matches!(x, X::Either(..)) || !both && matches!(x, X::Both(..));
                    Ok(if mixed { format!("({})", self.ex(x)?.s) } else { self.ex(x)?.at(p) })
                };
                E {
                    s: format!("{} {o} {}", side(a)?, side(b)?),
                    prec: p,
                    w: 32,
                    signed: true,
                    plain: true,
                    literal: false,
                }
            }
            X::Sel(_, c, a, b) if matches!((&**a, &**b), (X::K(1, _), X::K(0, _))) => self.ex(c)?,
            X::Sel(w, c, a, b) => {
                let (mut x, mut y) = (self.ex(a)?, self.ex(b)?);
                if *w == 64 {
                    x = if x.w == 64 || x.literal { x } else { x.cast(64, false) };
                    y = if y.w == 64 || y.literal { y } else { y.cast(64, false) };
                }
                let wide = x.w.max(y.w);
                E {
                    s: format!("{} ? {} : {}", self.ex(c)?.at(4), x.at(3), y.at(3)),
                    prec: 3,
                    w: wide,
                    signed: x.signed && y.signed,
                    plain: x.plain && y.plain,
                    literal: false,
                }
            }
        })
    }

    fn bin(&self, o: Op, w: u8, a: &X, b: &X) -> R<E> {
        use Op::*;
        if let (Sub, X::V(p), X::V(q)) = (o, a, b) {
            if let (Some(1), Some(1)) = (self.ptr.get(p), self.ptr.get(q)) {
                let e = E {
                    s: format!("{} - {}", self.var(*p), self.var(*q)),
                    prec: 12,
                    w: 64,
                    signed: true,
                    plain: false,
                    literal: false,
                };
                return Ok(e.cast(64, false));
            }
        }
        let made =
            |s: String, prec: u8, signed: bool, plain: bool| E { s, prec, w: w.max(32), signed, plain, literal: false };
        Ok(match o {
            // `x ^ 0xffffffff` is `~x`.
            Xor if matches!(b, X::K(v, _) if *v == if w == 64 { u64::MAX } else { (1 << w) - 1 }) => {
                let e = self.ex(a)?.force(w);
                self.small(made(format!("~{}", e.at(14)), 14, false, true), w)
            }
            Add | Sub | Mul | And | Or | Xor => {
                let (mut x, y) = (self.ex(a)?, self.ex(b)?);
                let (s, p) = match o {
                    Add => ("+", 12),
                    Sub => ("-", 12),
                    Mul => ("*", 13),
                    And => ("&", 8),
                    Or => ("|", 6),
                    _ => ("^", 7),
                };
                let bits = matches!(o, And | Or | Xor);
                // In a small type, a negative part leaves its sign in the bits above.
                let clean = if o == And { x.plain || y.plain } else { x.plain && y.plain };
                let fine = x.is_unsigned(w)
                    || y.is_unsigned(w)
                    || (bits && w <= 32 && x.plain && y.plain)
                    || (w < 32 && o != Mul && x.plain && y.plain);
                if !fine {
                    x = x.force(w);
                }
                let signed = x.signed && y.signed;
                let plain = (!signed && w >= 32) || (bits && clean);
                // Spell out what few people remember about & | ^.
                let side =
                    |e: &E, q: u8| if bits && e.prec < 14 && e.prec != p { format!("({})", e.s) } else { e.at(q) };
                let r = made(format!("{} {s} {}", side(&x, p), side(&y, p + 1)), p, signed, plain);
                if w < 32 && !(bits && plain) {
                    self.small(r, w)
                } else {
                    r
                }
            }
            MulHi => {
                let (x, y) = (self.ex(a)?.force(64), self.ex(b)?.force(64));
                made(format!("(uint64_t)((unsigned __int128){} * {} >> 64)", x.at(14), y.at(14)), 14, false, false)
            }
            Shl => {
                let x = self.ex(a)?.force(w);
                self.small(made(format!("{} << {}", x.at(13), self.count(b)?), 11, false, true), w)
            }
            Shr => {
                let mut x = self.ex(a)?;
                if !x.plain && (x.signed || w < 32) {
                    x = x.cast(w, false);
                }
                let (sg, pl) = (x.signed, x.plain);
                made(format!("{} >> {}", x.at(13), self.count(b)?), 11, sg, pl)
            }
            Sar => made(format!("{} >> {}", self.signed(a, w)?.at(12), self.count(b)?), 11, true, false),
            Udiv | Urem => {
                let whole = |e: E| if w < 32 && !e.plain { e.cast(w, false) } else { e };
                let (mut x, y) = (whole(self.ex(a)?), whole(self.ex(b)?));
                if !(x.plain && y.plain) {
                    x = x.force(w);
                }
                let sg = x.signed && y.signed;
                made(format!("{} {} {}", x.at(13), if o == Udiv { "/" } else { "%" }, y.at(14)), 13, sg, true)
            }
            Sdiv | Srem => {
                let (x, y) = (self.signed(a, w)?, self.signed(b, w)?);
                made(format!("{} {} {}", x.at(13), if o == Sdiv { "/" } else { "%" }, y.at(14)), 13, true, false)
            }
        })
    }

    fn count(&self, b: &X) -> R<String> {
        Ok(self.ex(b)?.at(12))
    }

    fn cmp(&self, c: Cc, w: u8, a: &X, b: &X) -> R<E> {
        let s = match c {
            Cc::Eq => "==",
            Cc::Ne => "!=",
            Cc::Ult | Cc::Slt => "<",
            Cc::Ule | Cc::Sle => "<=",
            Cc::Ugt | Cc::Sgt => ">",
            Cc::Uge | Cc::Sge => ">=",
        };
        let p = if matches!(c, Cc::Eq | Cc::Ne) { 9 } else { 10 };
        let done = |x: String, y: String| E {
            s: format!("{x} {s} {y}"),
            prec: p,
            w: 32,
            signed: true,
            plain: true,
            literal: false,
        };
        if let (X::V(x), true) = (a, w == 64) {
            if self.ptr.contains_key(x) {
                match b {
                    X::V(y) if self.ptr.contains_key(y) => return Ok(done(self.var(*x), self.var(*y))),
                    X::K(0, _) => return Ok(done(self.var(*x), "0".into())),
                    _ => {}
                }
            }
        }
        let (x, y) = if c.signed() {
            (self.signed(a, w)?, self.signed(b, w)?)
        } else {
            let (x, y) = (self.ex(a)?, self.ex(b)?);
            let same = matches!(c, Cc::Eq | Cc::Ne);
            if w < 32 {
                let f = |e: E| if e.plain { e } else { e.cast(w, false) };
                (f(x), f(y))
            } else if same && x.signed && !x.plain && y.literal {
                (x, signed_number(if let X::K(v, _) = b { *v } else { 0 }, w))
            } else if (x.plain && y.plain)
                || (same && x.signed && y.signed && x.w == y.w && w == x.w)
                || x.is_unsigned(w)
                || y.is_unsigned(w)
            {
                (x, y)
            } else {
                (x.cast(w, false), y)
            }
        };
        Ok(done(x.at(p + 1), y.at(p + 1)))
    }
}

// ---------------------------------------------------------------- the text

struct Print<'a> {
    t: Types<'a>,
    out: String,
    /// Variables declared where they are first set.
    local: HashSet<Var>,
    ret_signed: Option<bool>,
}

impl Print<'_> {
    fn line(&mut self, d: usize, s: &str) {
        self.out += &"    ".repeat(d);
        self.out += s;
        self.out.push('\n');
    }

    fn body(&mut self, v: &[S], d: usize) -> R<()> {
        for s in v {
            match s {
                S::Code(c) => {
                    for s in c {
                        let l = self.statement(s)?;
                        self.line(d, &l);
                    }
                }
                S::If(c, a, b) => {
                    let c = self.t.ex(c)?.s;
                    self.line(d, &format!("if ({c}) {{"));
                    self.body(a, d + 1)?;
                    if !b.is_empty() {
                        self.line(d, "} else {");
                        self.body(b, d + 1)?;
                    }
                    self.line(d, "}");
                }
                S::Loop(b) => {
                    self.line(d, "for (;;) {");
                    self.body(b, d + 1)?;
                    self.line(d, "}");
                }
                S::While(c, b) => {
                    let c = self.t.ex(c)?.s;
                    self.line(d, &format!("while ({c}) {{"));
                    self.body(b, d + 1)?;
                    self.line(d, "}");
                }
                S::DoWhile(b, c) => {
                    let c = self.t.ex(c)?.s;
                    self.line(d, "do {");
                    self.body(b, d + 1)?;
                    self.line(d, &format!("}} while ({c});"));
                }
                S::Label(n) => self.line(d.saturating_sub(1), &format!("L{n}:;")),
                S::Goto(n) => self.line(d, &format!("goto L{n};")),
                S::Break => self.line(d, "break;"),
                S::Continue => self.line(d, "continue;"),
                S::Ret(None) => self.line(d, "return;"),
                S::Ret(Some(x)) => {
                    let e = self.t.ex(x)?;
                    if !e.literal {
                        let s = e.signed && !(e.plain && !matches!(x, X::Sel(..)));
                        self.ret_signed = Some(self.ret_signed.unwrap_or(true) && s);
                    }
                    let e = match x {
                        X::K(v, w) if *v > i32::MAX as u64 => signed_number(*v, *w),
                        _ => e,
                    };
                    self.line(d, &format!("return {};", e.s));
                }
            }
        }
        Ok(())
    }

    fn statement(&mut self, s: &St) -> R<String> {
        let t = &self.t;
        match s {
            St::Store(w, a, x) => {
                let (place, _) = t.spot(*w, a)?;
                // `*p = *p + x`
                if let X::Bin(o @ (Op::Add | Op::Sub | Op::Xor | Op::Or | Op::And), _, l, r) = x {
                    if matches!(&**l, X::Load(v, b) if v == w && **b == *a) {
                        let r = t.ex(r)?;
                        let whole = t.ex(x)?;
                        let signed = t.base(a).is_some_and(|p| t.signed_elem.contains(&p));
                        if !signed && (*w < 32 || whole.is_unsigned(*w)) {
                            return Ok(format!("{place} {}= {};", sign(*o), r.s));
                        }
                    }
                }
                Ok(format!("{place} = {};", t.ex(x)?.s))
            }
            St::Zero(_) => Err("a value this tool cannot explain".into()),
            St::Call(v, to, args) => {
                let sig = &t.world.known[to];
                let mut a = vec![];
                for (x, (ty, elem)) in args.iter().zip(&sig.types) {
                    a.push(match elem {
                        None => t.ex(x)?.s,
                        Some(_) if matches!(x, X::K(0, _)) => "0".into(),
                        Some(_) => {
                            let from = t.base(x).ok_or("a pointer made from numbers")?;
                            let p = t.pointer(x, t.ptr[&from])?;
                            let plain = |s: &str| s.trim_start_matches("const ").to_string();
                            if plain(&t.ty(from)) == plain(ty) {
                                p
                            } else if p.contains(' ') {
                                format!("({})({p})", ty.trim_end())
                            } else {
                                format!("({}){p}", ty.trim_end())
                            }
                        }
                    });
                }
                let call = format!("{}({});", sig.name, a.join(", "));
                Ok(match t.name.get(v) {
                    None => call,
                    Some(n) if self.local.contains(v) => format!("{}{n} = {call}", t.ty(*v)),
                    Some(n) => format!("{n} = {call}"),
                })
            }
            St::Set(v, x) => {
                let name = t.var(*v);
                let decl = if self.local.contains(v) { t.ty(*v) } else { String::new() };
                if let Some(w) = t.ptr.get(v) {
                    let p = t.pointer(x, *w)?;
                    if decl.is_empty() {
                        if let Some(n) = p.strip_prefix(&format!("{name} + ")) {
                            return Ok(if n == "1" { format!("{name}++;") } else { format!("{name} += {n};") });
                        }
                        if p == format!("{name} - 1") {
                            return Ok(format!("{name}--;"));
                        }
                    }
                    return Ok(format!("{decl}{name} = {p};"));
                }
                if decl.is_empty() && !t.signed.contains(v) {
                    if let X::Bin(o, w, l, r) = x {
                        if **l == X::V(*v) && !matches!(o, Op::Sar | Op::Sdiv | Op::Srem) && (*w >= 32 || *o != Op::Mul)
                        {
                            let one = **r == X::K(1, *w);
                            return Ok(match o {
                                Op::Add if one => format!("{name}++;"),
                                Op::Sub if one => format!("{name}--;"),
                                _ => format!("{name} {}= {};", sign(*o), t.ex(r)?.s),
                            });
                        }
                    }
                }
                let e = match x {
                    X::K(k, w) if t.signed.contains(v) || (*w == 64 && (*k as i64) < 0) => signed_number(*k, *w),
                    x => t.ex(x)?,
                };
                Ok(format!("{decl}{name} = {};", e.s))
            }
        }
    }
}

fn sign(o: Op) -> &'static str {
    use Op::*;
    match o {
        Add => "+",
        Sub => "-",
        Mul | MulHi => "*",
        And => "&",
        Or => "|",
        Xor => "^",
        Shl => "<<",
        Shr | Sar => ">>",
        Udiv | Sdiv => "/",
        Urem | Srem => "%",
    }
}

/// The C for one function, and how others can call it.
/// `words` replaces the guessed `reforge:` line when given.
pub fn emit(f: &Lifted, name: &str, words: Option<&str>, world: &World) -> R<(String, Sig)> {
    // Buffers with one kind of element read best; the rest are bytes with casts.
    let either = |f| {
        emit_as(f, name, words, world, false)
            .or_else(|e| emit_as(f, name, words, world, true).map_err(|new| if new == ADDRESS { new } else { e }))
    };
    let r = either(f);
    if !matches!(&r, Err(e) if e == ADDRESS) {
        return r;
    }
    let mut g = f.clone();
    g.no_result();
    let (text, sig) = either(&g)?;
    Ok((format!("/* It also leaves an address in rax, which nothing here checks. */\n{text}"), sig))
}

/// A number that is used as an index without any check is tried up to this.
const INDEX: i64 = 7;
const ADDRESS: &str = "it returns an address";

/// `static const` lines for the tables a function reads.
fn tables(t: &Types) -> R<String> {
    let mut out = String::new();
    for (v, at) in &t.f.tables {
        let n = t.ptr[v] as usize;
        let signed = t.signed_elem.contains(v);
        let all = t.world.exe.table(*at).ok_or("a table outside the constant data")?;
        // The exe does not say where a table ends. The next thing the code mentions is a good guess.
        let next = t.world.data.range(at + 1..).next().map_or(all.len(), |d| (d - at) as usize);
        let bytes = &all[..next.min(all.len()).min(256 * n) / n * n];
        if bytes.is_empty() {
            return Err("a table with no room for its elements".into());
        }
        if t.world.exe.has_pointer(*at, bytes.len() as u32) {
            return Err("a table of addresses in the exe".into());
        }
        let one = |b: &[u8]| {
            let v = b.iter().rev().fold(0u64, |v, b| v << 8 | *b as u64);
            let s = (v << (64 - 8 * n)) as i64 >> (64 - 8 * n);
            if signed {
                signed_number(s as u64, 8 * n as u8).s
            } else {
                number(v, 8 * n as u8).s
            }
        };
        let list: Vec<String> = bytes.chunks_exact(n).map(one).collect();
        out += &format!("    static const {} {}[{}] = {{", int(8 * n as u8, signed), t.var(*v), list.len());
        if list.len() <= 16 {
            out += &format!("{}}};\n", list.join(", "));
        } else {
            for l in list.chunks(16) {
                out += &format!("\n        {},", l.join(", "));
            }
            out += "\n    };\n";
        }
    }
    Ok(out)
}

fn emit_as(f: &Lifted, name: &str, words: Option<&str>, world: &World, bytes: bool) -> R<(String, Sig)> {
    let shape = Shape::new(f)?;
    let body = shape.whole()?;
    let mut t = Types::new(f, world, bytes)?;
    let mut leaves = f.blocks.iter().filter_map(|b| if let End::Ret(Some(x)) = &b.end { Some(x) } else { None });
    if leaves.any(|x| t.base(x).is_some()) {
        return Err(ADDRESS.into());
    }
    let mut used = HashSet::new();
    t.all(&mut |x| used.extend(vars(x)));

    for (v, at) in &f.tables {
        t.name.insert(*v, format!("table_{at:x}"));
    }
    if let Some((v, _)) = f.local {
        t.name.insert(v, "local".into());
    }
    for (i, a) in f.args.iter().enumerate() {
        if let Some(v) = a {
            t.name.insert(*v, format!("a{}", i + 1));
        }
    }
    let mut order = vec![];
    fn names(v: &[S], used: &HashSet<Var>, out: &mut Vec<Var>) {
        for s in v {
            match s {
                S::Code(c) => out.extend(c.iter().filter_map(|s| match s {
                    // The result of a call only needs a name when somebody reads it.
                    St::Call(v, ..) if !used.contains(v) => None,
                    s => s.target(),
                })),
                S::If(_, a, b) => {
                    names(a, used, out);
                    names(b, used, out);
                }
                S::Loop(b) | S::While(_, b) | S::DoWhile(b, _) => names(b, used, out),
                _ => {}
            }
        }
    }
    names(&body, &used, &mut order);
    let (mut nv, mut np) = (0, 0);
    for v in &order {
        if !t.name.contains_key(v) {
            let n = if t.ptr.contains_key(v) {
                np += 1;
                format!("p{np}")
            } else {
                nv += 1;
                format!("v{nv}")
            };
            t.name.insert(*v, n);
        }
    }

    // Declare at the first assignment when everything that follows can see it.
    let args: HashSet<Var> = f.args.iter().flatten().copied().collect();
    let mut place: HashMap<Var, BTreeSet<usize>> = HashMap::new();
    let mut sets: HashMap<Var, Vec<usize>> = HashMap::new();
    for (i, b) in f.blocks.iter().enumerate() {
        for s in &b.code {
            if let Some(v) = s.target() {
                sets.entry(v).or_default().push(i);
                place.entry(v).or_default().insert(i);
            }
        }
        for v in b.code.iter().flat_map(|s| s.exprs()).chain(b.end.expr()).flat_map(vars) {
            place.entry(v).or_default().insert(i);
        }
    }
    let in_loop = |b: usize| shape.loops.values().any(|l| l.contains(&b));
    // A block can be written out twice, after a `goto`; twice in one place needs one declaration.
    let mut twice = HashSet::new();
    set_twice(&body, &mut twice);
    let mut local = HashSet::new();
    let mut top = vec![];
    for v in order.iter().filter(|v| !args.contains(v)) {
        let first = sets[v][0];
        let once = sets[v].len() == 1;
        let cond_uses = matches!(&f.blocks[first].end, End::Branch(x, ..) if vars(x).contains(v)) && in_loop(first);
        let once = once && !twice.contains(v);
        let near = once && place[v].len() == 1 && !cond_uses;
        let at_start = once && first == 0 && !in_loop(0);
        if near || at_start {
            local.insert(*v);
        } else if !top.contains(v) {
            top.push(*v);
        }
    }
    // Set more than once, but first in the opening block: declare it there.
    let mut p = Print { t, out: String::new(), local, ret_signed: None };
    let mut opening: HashSet<Var> = HashSet::new();
    if !in_loop(0) {
        for s in &f.blocks[0].code {
            if let Some(v) = s.target() {
                if top.contains(&v) && f.blocks[0].code.iter().filter(|s| s.target() == Some(v)).count() == 1 {
                    opening.insert(v);
                }
            }
        }
    }
    top.retain(|v| !opening.contains(v));
    let mut rest = body.as_slice();
    if let (Some(S::Code(c)), false) = (rest.first(), opening.is_empty()) {
        p.local.extend(&opening);
        p.body(&[S::Code(c.clone())], 1)?;
        opening.iter().for_each(|v| {
            p.local.remove(v);
        });
        rest = &rest[1..];
    }
    p.body(rest, 1)?;
    let mut code = std::mem::take(&mut p.out);
    // `t = f(x); return t;` says no more than `return f(x);`.
    let lines: Vec<&str> = code.lines().collect();
    let mut short = String::new();
    let mut i = 0;
    while i < lines.len() {
        let call = lines[i].split_once(" = f_").and_then(|(to, rest)| {
            let name = to.split(' ').next_back()?;
            let next = lines.get(i + 1)?;
            let pad = &next[..next.len() - next.trim_start().len()];
            let once = code.split(|c: char| !c.is_alphanumeric()).filter(|w| *w == name).count() == 2;
            (once && next.trim_start() == format!("return {name};")).then(|| format!("{pad}return f_{rest}\n"))
        });
        match call {
            Some(l) => {
                short += &l;
                i += 2;
            }
            None => {
                short += lines[i];
                short.push('\n');
                i += 1;
            }
        }
    }
    code = short;
    if let Some(s) = code.strip_suffix("    return;\n") {
        code = s.into();
    }

    let writes = |v: Option<Var>| {
        let hits = |x: &X| origin(&p.t, f, p.t.base(x)) == v;
        f.blocks.iter().flat_map(|b| &b.code).any(|s| match s {
            St::Store(_, x, _) => hits(x),
            St::Call(_, to, a) => {
                let ty = &world.known[to].types;
                a.iter().zip(ty).any(|(x, t)| t.1.is_some() && !t.0.starts_with("const") && hits(x))
            }
            _ => false,
        })
    };
    let mut params = vec![];
    let mut types = vec![];
    let mut reach = vec![];
    let mut indexes = BTreeSet::new();
    let mut guess = vec![];
    for (i, a) in f.args.iter().enumerate() {
        let n = format!("a{}", i + 1);
        match a {
            None => {
                reach.push(None);
                types.push(("uint32_t ".to_string(), None));
                params.push(format!("uint32_t {n}"));
            }
            Some(v) => {
                let written = writes(Some(*v));
                if let Some(w) = p.t.ptr.get(v) {
                    let c = if written { "" } else { "const " };
                    types.push((format!("{c}{}", p.t.ty(*v)), Some(*w)));
                    params.push(format!("{c}{}{n}", p.t.ty(*v)));
                    // How long is it? The next number says, or the furthest place it uses.
                    let (far, step, direct) = p.t.reach(*v);
                    indexes.extend(direct);
                    let far = (far + *w as i64 - 1) / *w as i64;
                    let is_ptr = |a: &Option<Var>| a.is_some_and(|q| p.t.ptr.contains_key(&q));
                    let count = (i + 1..f.args.len()).find(|n| !is_ptr(&f.args[*n]));
                    let count = count.filter(|n| f.args[*n].is_some_and(|q| f.width[q] >= 32));
                    let each = (step / *w as i64).clamp(1, 64);
                    guess.push(match count {
                        Some(c) if step > 0 || far <= 1 => {
                            let times = if each > 1 { format!("*{each}") } else { String::new() };
                            format!("{n}[a{}{times}]", c + 1)
                        }
                        _ if step > 0 && *w == 1 && far <= 1 => format!("{n}:str"),
                        _ => format!("{n}[{}]", far.max(1)),
                    });
                    reach.push(Some(far * *w as i64));
                } else {
                    reach.push(None);
                    types.push((p.t.ty(*v), None));
                    params.push(format!("{}{n}", p.t.ty(*v)));
                }
            }
        }
    }
    for (i, _) in f.args.iter().enumerate().filter(|a| a.1.is_some_and(|v| indexes.contains(&v))) {
        guess.push(format!("a{}:0..{INDEX}", i + 1));
    }
    // Local pointers into read-only parameters are read-only too.
    let konst = |v: Var| !writes(origin(&p.t, f, Some(v)));
    let mut head = tables(&p.t)?;
    if let Some((v, size)) = f.local {
        let w = p.t.ptr[&v];
        let ty = int(w * 8, p.t.signed_elem.contains(&v));
        head += &format!("    _Alignas(16) {ty} local[{}];\n", size.div_ceil(w as u32));
    }
    for v in &top {
        let c = if p.t.ptr.contains_key(v) && konst(*v) { "const " } else { "" };
        head += &format!("    {c}{}{};\n", p.t.ty(*v), p.t.var(*v));
    }
    for v in p.local.iter().chain(&opening).filter(|v| p.t.ptr.contains_key(v) && konst(**v)) {
        let d = format!("{}{} =", p.t.ty(*v), p.t.var(*v));
        code = code.replace(&d, &format!("const {d}"));
    }
    let ret = match f.ret {
        None => "void".into(),
        Some(w) => int(w, p.ret_signed.unwrap_or(true)),
    };
    let words = words.map(String::from).unwrap_or(guess.join(" "));
    let note = if words.is_empty() { String::new() } else { format!("/* reforge: {words} */\n") };
    let params = if params.is_empty() { "void".into() } else { params.join(", ") };
    let args = f.args.iter().map(|a| a.map(|v| f.width[v])).collect();
    let sig = Sig { name: name.into(), args, ret: f.ret, types, reach };
    Ok((format!("{note}{ret} {name}({params})\n{{\n{head}{code}}}\n"), sig))
}

/// The argument a pointer was made from.
fn origin(t: &Types, f: &Lifted, v: Option<Var>) -> Option<Var> {
    let mut v = v?;
    for _ in 0..16 {
        if f.args.contains(&Some(v)) {
            break;
        }
        let from = f.blocks.iter().flat_map(|b| &b.code).find_map(|s| match s {
            St::Set(u, x) if *u == v => t.base(x).filter(|w| *w != v),
            _ => None,
        });
        match from {
            Some(u) => v = u,
            None => break,
        }
    }
    Some(v)
}
