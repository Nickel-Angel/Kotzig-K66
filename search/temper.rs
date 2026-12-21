//! Parallel-tempering heuristic for normalized cyclic starters. Rust std only.
//! Each replica keeps a complete legal matching. No fixed-radius outer loop.
#[allow(dead_code)]
mod common;
use common::*;
use std::{env, fs};
type M = [u8; 130];
#[derive(Clone, Copy)]
struct R(u64);
impl R {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn pick(&mut self, n: usize) -> usize {
        ((self.next() as u128 * n as u128) >> 64) as usize
    }
    fn bit(&mut self, mut bits: u128) -> usize {
        let n = self.pick(bits.count_ones() as usize);
        for _ in 0..n {
            bits &= bits - 1;
        }
        bits.trailing_zeros() as usize
    }
    fn accept(&mut self, z: f64) -> bool {
        z >= 0. || ((self.next() >> 11) as f64) < z.exp() * 9007199254740992.
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Eval {
    good: usize,
    e: usize,
    short: usize,
    focus: u128,
}
fn blocked(m: &M, q: usize) -> bool {
    q == 65
        && ([13, 26, 39, 52].iter().all(|&x| m[x] % 13 == 0) || (1..=12).all(|i| m[5 * i] % 5 == 0))
}
// Traverse *every* component. Its support for destruction consists of the
// endpoints of its red edges and of the blue edges translated back by d.
#[inline]
fn eval(m: &M, q: usize) -> Eval {
    let mut a = Eval {
        good: 0,
        e: 0,
        short: 0,
        focus: 0,
    };
    let mut shortest = q + 1;
    let finite = (1u128 << q) - 1;
    for d in 1..=q / 2 {
        let mut left = (1u128 << (q + 1)) - 1;
        let mut c = 0;
        while left != 0 {
            let start = left.trailing_zeros() as usize;
            let mut x = start;
            let mut used = 0u128;
            loop {
                let y = if x == 0 { q } else { m[x] as usize };
                used |= (1u128 << x) | (1u128 << y);
                x = if y == q {
                    d
                } else if y == d {
                    q
                } else {
                    let z = m[y + q - d] as usize + d;
                    if z >= q {
                        z - q
                    } else {
                        z
                    }
                };
                if x == start {
                    break;
                }
            }
            left &= !used;
            c += 1;
            let len = used.count_ones() as usize;
            if len < q + 1 {
                a.short += 16usize.saturating_sub(len);
                if len <= shortest {
                    if len < shortest {
                        a.focus = 0;
                        shortest = len;
                    }
                    let v = used & finite;
                    a.focus |= (v | (v >> d) | (v << (q - d))) & (finite - 1);
                }
            }
        }
        a.e += c - 1;
        a.good += (c == 1) as usize;
    }
    a
}
impl Eval {
    fn cost(self, q: usize, beta: usize) -> i32 {
        (64 * self.e + beta * (q / 2 - self.good) + self.short) as i32
    }
    fn key(self, q: usize) -> (usize, usize, usize) {
        (q / 2 - self.good, self.e, self.short)
    }
    fn energy(self, q: usize) -> (usize, usize, usize) {
        (self.e, q / 2 - self.good, self.short)
    }
}
#[derive(Clone, Copy)]
struct State {
    m: M,
    a: Eval,
}
impl State {
    fn from(m: M, q: usize) -> Self {
        check(&m, q);
        Self { m, a: eval(&m, q) }
    }
}
fn dist(x: usize, y: usize, q: usize) -> usize {
    let t = x.abs_diff(y);
    t.min(q - t)
}
fn endpoints(x: usize, y: usize) -> u128 {
    (1u128 << x) | (1u128 << y)
}
// A small alternating trail proposes a support guaranteed to have an
// alternative. At most two free vertices and one missing difference.
struct Trail<'a> {
    q: usize,
    r: &'a mut R,
    base: &'a M,
    budget: usize,
}
impl Trail<'_> {
    fn grow(&mut self, m: &mut M, x: usize, y: usize, d: usize, taken: u128, depth: usize) -> u128 {
        if dist(x, y, self.q) == d {
            pair(m, self.q, x, y);
            return taken;
        }
        if depth == 0 || self.budget == 0 {
            return 0;
        }
        self.budget -= 1;
        let (x, y) = if self.r.next() & 1 == 0 {
            (x, y)
        } else {
            (y, x)
        };
        let mut z = [(x + d) % self.q, (x + self.q - d) % self.q];
        if self.r.next() & 1 == 0 {
            z.swap(0, 1)
        }
        for u in z {
            if u == 0 || taken >> u & 1 != 0 {
                continue;
            }
            let v = self.base[u] as usize;
            pair(m, self.q, x, u);
            let s = self.grow(
                m,
                v,
                y,
                dist(u, v, self.q),
                taken | endpoints(u, v),
                depth - 1,
            );
            if s != 0 {
                return s;
            }
            pair(m, self.q, u, v);
        }
        0
    }
    fn start(&mut self, m: &mut M, x: usize, maxk: usize) -> u128 {
        let y = self.base[x] as usize;
        let z = (2 * x + self.q - y) % self.q;
        if z == 0 {
            return 0;
        }
        let w = self.base[z] as usize;
        pair(m, self.q, x, z);
        self.grow(
            m,
            y,
            w,
            dist(z, w, self.q),
            endpoints(x, y) | endpoints(z, w),
            maxk - 2,
        )
    }
}
// Exact cover on a small selected support. Vertex and distance columns
// compete on the same scale. Unit columns propagate by the next call.
fn cover<F: FnMut(&M)>(q: usize, m: &mut M, v: u128, ds: u128, f: &mut F) {
    if v == 0 {
        f(m);
        return;
    }
    let mut best = 100u32;
    let mut a = 0;
    let mut opts = 0u128;
    let mut along = false;
    let mut rem = ds;
    while rem != 0 {
        let d = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        let starts = v & ((v >> d) | (v << (q - d)));
        let n = starts.count_ones();
        if n == 0 {
            return;
        }
        if n < best {
            best = n;
            a = d;
            opts = starts;
            along = true;
        }
    }
    let signed = ds | (ds.reverse_bits() >> (127 - q));
    rem = v;
    while rem != 0 {
        let x = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        let ys = v & ((signed << x) | (signed >> (q - x)));
        let n = ys.count_ones();
        if n == 0 {
            return;
        }
        if n < best {
            best = n;
            a = x;
            opts = ys;
            along = false;
        }
    }
    while opts != 0 {
        let b = opts.trailing_zeros() as usize;
        opts &= opts - 1;
        let (x, y, d) = if along {
            (b, (b + a) % q, a)
        } else {
            (a, b, dist(a, b, q))
        };
        pair(m, q, x, y);
        cover(q, m, v ^ endpoints(x, y), ds ^ (1u128 << d), f)
    }
}
fn ds_for(m: &M, q: usize, mut v: u128) -> u128 {
    let mut ds = 0;
    while v != 0 {
        let x = v.trailing_zeros() as usize;
        let y = m[x] as usize;
        v ^= endpoints(x, y);
        ds |= 1 << dist(x, y, q);
    }
    ds
}
fn pad(r: &mut R, m: &M, q: usize, mut v: u128, k: usize) -> u128 {
    while (v.count_ones() as usize) < 2 * k.min(q / 2) {
        let x = 1 + r.pick(q - 1);
        v |= endpoints(x, m[x] as usize)
    }
    v
}
fn seed(q: usize, path: &str) -> M {
    if path == "pattern" {
        return pattern(q);
    }
    let mut m = [0; 130];
    let s = fs::read_to_string(path).unwrap();
    let v = s
        .split_whitespace()
        .map(|x| x.parse::<u8>().unwrap())
        .collect::<Vec<_>>();
    m[1..q].copy_from_slice(&v);
    m[q + 1..2 * q].copy_from_slice(&v);
    check(&m, q);
    m
}
fn bench(q: usize, seed: M, n: usize, mut r: R) {
    for targeted in [false, true] {
        for k in 5..=8 {
            let mut hits = 0;
            let mut alt = 0;
            let mut full = 0;
            let mut nodes = 0;
            let a = eval(&seed, q);
            for _ in 0..n {
                let x = if targeted && a.focus != 0 {
                    r.bit(a.focus)
                } else {
                    1 + r.pick(q - 1)
                };
                let v = pad(&mut r, &seed, q, endpoints(x, seed[x] as usize), k);
                let mut found = false;
                cover(q, &mut seed.clone(), v, ds_for(&seed, q, v), &mut |m| {
                    nodes += 1;
                    if m != &seed {
                        found = true;
                        alt += 1;
                        if m[x] != seed[x] {
                            full += 1
                        }
                    }
                });
                hits += found as usize;
            }
            assert_eq!(nodes, n + alt);
            println!("focus={targeted} k={k} draws={n} alternate_supports={hits} alternatives={alt} change_first={full}");
        }
    }
}
const N: usize = 8;
const T: [f64; N] = [0.66, 1.06, 1.48, 2.06, 2.85, 4.0, 6.2, 14.0];
struct Run {
    q: usize,
    beta: usize,
    style: usize,
    root: String,
    r: R,
    states: [State; N],
    top: Option<State>,
    least: Option<State>,
    attempts: u64,
    scored: u64,
    skipped: u64,
    covers: u64,
    moved: [u64; N],
    swaps: [u64; N],
    draws: [u64; N],
    hist: [u64; 33],
    sizes: [u64; 33],
}
impl Run {
    fn new(q: usize, beta: usize, style: usize, root: String, r: R, m: M) -> Self {
        let s = State::from(m, q);
        Self {
            q,
            beta,
            style,
            root,
            r,
            states: [s; N],
            top: None,
            least: None,
            attempts: 0,
            scored: 0,
            skipped: 0,
            covers: 0,
            moved: [0; N],
            swaps: [0; N],
            draws: [0; N],
            hist: [0; 33],
            sizes: [0; 33],
        }
    }
    fn record(&mut self, s: State, tag: &str) {
        if self.root.is_empty() {
            return;
        }
        check(&s.m, self.q);
        let c = candidate(&s.m, self.q);
        assert_eq!(s.a.good, score(&s.m, self.q));
        save(&format!("{}.{tag}.json", self.root), &c);
        println!(
            "{} {tag} scored={} E={} short={} {}",
            now(),
            self.scored,
            s.a.e,
            s.a.short,
            c.trim()
        );
    }
    fn rate(&mut self, m: &M, parent: &M, best: &mut Option<State>) {
        if m == parent {
            return;
        }
        if blocked(m, self.q) {
            self.skipped += 1;
            return;
        }
        let q = self.q;
        let a = eval(m, q);
        let s = State { a, m: *m };
        self.scored += 1;
        self.hist[a.good] += 1;
        if self.top.map_or(true, |old| a.key(q) < old.a.key(q)) {
            self.top = Some(s);
            self.record(s, "best");
        }
        if self.least.map_or(true, |old| a.energy(q) < old.a.energy(q)) {
            self.least = Some(s);
            self.record(s, "energy");
        }
        if best.map_or(true, |old| a.cost(q, self.beta) < old.a.cost(q, self.beta)) {
            *best = Some(s)
        }
    }
    fn solved(&self) -> bool {
        self.top.is_some_and(|s| s.a.e == 0)
    }
    fn step(&mut self) {
        let q = self.q;
        let idx = (self.attempts as usize) % N;
        let s = self.states[idx];
        let mut best = None;
        let guided = self.style != 2;
        let count = if self.style == 1 {
            1
        } else if idx < 4 {
            4
        } else {
            2
        };
        for _ in 0..count {
            let x = if guided && s.a.focus != 0 && self.r.pick(4) != 0 {
                self.r.bit(s.a.focus)
            } else {
                1 + self.r.pick(q - 1)
            };
            let k = if self.r.pick(4) == 0 {
                12 + self.r.pick(11)
            } else {
                5 + self.r.pick(7)
            };
            let mut m = s.m;
            let v = Trail {
                q,
                r: &mut self.r,
                base: &s.m,
                budget: 128,
            }
            .start(&mut m, x, k);
            if v == 0 {
                continue;
            }
            let size = v.count_ones() as usize / 2;
            self.sizes[size] += 1;
            if size <= 8 && self.style != 2 && (self.style == 1 || self.r.pick(3) == 0) {
                let v = pad(&mut self.r, &s.m, q, v, 8.min(q / 2));
                self.covers += 1;
                cover(q, &mut m, v, ds_for(&s.m, q, v), &mut |fresh| {
                    self.rate(fresh, &s.m, &mut best)
                })
            } else {
                self.rate(&m, &s.m, &mut best)
            }
        }
        if let Some(b) = best {
            self.draws[idx] += 1;
            let z = (s.a.cost(q, self.beta) - b.a.cost(q, self.beta)) as f64 / (64. * T[idx]);
            // Initial dispersal avoids freezing in a supplied high-scoring seed.
            if self.attempts < 32 * N as u64 || blocked(&s.m, q) || self.r.accept(z) {
                self.states[idx] = b;
                self.moved[idx] += 1;
            }
        }
        self.attempts += 1;
        if self.attempts % (8 * N as u64) == 0 {
            let off = (self.attempts / (8 * N as u64) % 2) as usize;
            for i in (off..N - 1).step_by(2) {
                let c = |i: usize| self.states[i].a.cost(q, self.beta) as f64 / 64.;
                if self
                    .r
                    .accept((1. / T[i] - 1. / T[i + 1]) * (c(i) - c(i + 1)))
                {
                    self.states.swap(i, i + 1);
                    self.swaps[i] += 1;
                }
            }
        }
    }
    fn serialize(&self) -> String {
        let mut w = vec![
            3,
            self.q as u64,
            self.beta as u64,
            self.style as u64,
            self.r.0,
            self.attempts,
            self.scored,
            self.skipped,
            self.covers,
        ];
        w.extend(self.moved);
        w.extend(self.swaps);
        w.extend(self.draws);
        w.extend(self.hist);
        w.extend(self.sizes);
        for s in self
            .states
            .iter()
            .copied()
            .map(Some)
            .chain([self.top, self.least])
        {
            w.push(s.is_some() as u64);
            if let Some(s) = s {
                w.extend(s.m[1..self.q].iter().map(|&x| x as u64))
            }
        }
        w.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(" ")
    }
    fn restore(&mut self, data: &str) {
        let mut it = data.split_whitespace().map(|s| s.parse::<u64>().unwrap());
        let mut next = || it.next().unwrap();
        assert_eq!(next(), 3);
        assert_eq!(next(), self.q as u64);
        assert_eq!(next(), self.beta as u64);
        assert_eq!(next(), self.style as u64);
        self.r.0 = next();
        self.attempts = next();
        self.scored = next();
        self.skipped = next();
        self.covers = next();
        for x in self
            .moved
            .iter_mut()
            .chain(&mut self.swaps)
            .chain(&mut self.draws)
            .chain(&mut self.hist)
            .chain(&mut self.sizes)
        {
            *x = next()
        }
        let mut load = || {
            if next() == 0 {
                return None;
            }
            let mut m = [0; 130];
            for i in 1..self.q {
                m[i] = next() as u8;
                m[i + self.q] = m[i];
            }
            Some(State::from(m, self.q))
        };
        for s in &mut self.states {
            *s = load().unwrap()
        }
        self.top = load();
        self.least = load();
        assert!(it.next().is_none());
        assert_eq!(self.hist.iter().sum::<u64>(), self.scored);
    }
    fn snapshot(&self) {
        save(&format!("{}.state", self.root), &self.serialize());
        println!("{} steps={} scored={} skipped={} covers={} good={} minE={} liveE={:?} moved={:?} swaps={:?}",now(),self.attempts,self.scored,self.skipped,self.covers,self.top.map_or(0,|s|s.a.good),self.least.map_or(999,|s|s.a.e),self.states.map(|s|s.a.e),self.moved,self.swaps);
    }
}
fn main() {
    let args: Vec<_> = env::args().collect();
    assert!(args.len()>=6,"temper q rng prefix|bench deadline_unix|draws pattern|mates.txt [beta] [style] [step_limit]");
    let q = args[1].parse::<usize>().unwrap();
    assert!(q >= 7 && q <= 65 && q % 2 == 1);
    let m = seed(q, &args[5]);
    let r = R(args[2].parse().unwrap());
    let limit = args[4].parse().unwrap();
    if args[3] == "bench" {
        bench(q, m, limit as usize, r);
        return;
    }
    let mut run = Run::new(
        q,
        args.get(6).map_or(32, |s| s.parse().unwrap()),
        args.get(7).map_or(0, |s| s.parse().unwrap()),
        args[3].clone(),
        r,
        m,
    );
    let max = args.get(8).map_or(0, |s| s.parse().unwrap());
    if let Ok(s) = fs::read_to_string(format!("{}.state", run.root)) {
        run.restore(&s)
    }
    let mut prev = now();
    while now() < limit && !run.solved() && (max == 0 || run.attempts < max) {
        for _ in 0..1024 {
            run.step();
            if run.solved() || run.attempts == max {
                break;
            }
        }
        if now() >= prev + 60 {
            if std::path::Path::new(&format!("{}.stop", run.root)).exists() {
                break;
            }

            run.snapshot();
            prev = now()
        }
    }
    run.snapshot();
}
#[cfg(test)]
mod tests {
    use super::*;
    fn direct(m: &M, q: usize) -> (usize, usize, usize) {
        let mut good = 0;
        let mut e = 0;
        let mut short = 0;
        for d in 1..=q / 2 {
            let mut grp: Vec<_> = (0..=q).collect();
            for t in [0, d] {
                for x in 0..q {
                    let a = grp[(x + t) % q];
                    let b = grp[if x == 0 { q } else { (m[x] as usize + t) % q }];
                    for p in &mut grp {
                        if *p == b {
                            *p = a
                        }
                    }
                }
            }
            let mut sizes = [0usize; 66];
            for x in grp {
                sizes[x] += 1
            }
            let n = sizes.into_iter().filter(|&s| s != 0).count();
            good += (n == 1) as usize;
            e += n - 1;
            if n > 1 {
                short += sizes
                    .into_iter()
                    .filter(|&s| s != 0)
                    .map(|s| 16usize.saturating_sub(s))
                    .sum::<usize>()
            }
        }
        (good, e, short)
    }
    #[test]
    fn components_and_legality() {
        for q in [9, 15, 21, 27, 35, 39, 49, 65] {
            let mut p = Run::new(q, 32, 0, String::new(), R(43), pattern(q));
            for i in 0..1000 {
                p.step();
                let s = p.states[i % N];
                check(&s.m, q);
                if i % 57 == 0 {
                    assert_eq!((s.a.good, s.a.e, s.a.short), direct(&s.m, q))
                }
            }
            if q == 65 {
                assert!(p.covers > 0 && p.scored > 0)
            }
        }
    }
    #[test]
    fn resume() {
        let mut p = Run::new(65, 32, 0, String::new(), R(999), pattern(65));
        for _ in 0..252 {
            p.step()
        }
        let mut b = Run::new(65, 32, 0, String::new(), R(36), pattern(65));
        b.restore(&p.serialize());
        for _ in 0..10000 {
            p.step();
            b.step()
        }
        assert_eq!(p.serialize(), b.serialize())
    }
    #[test]
    fn full_cover() {
        for (q, n) in [(7, 3), (9, 9), (11, 25), (13, 133), (15, 631), (17, 3857)] {
            let mut num = 0;
            let mut m = pattern(q);
            cover(q, &mut m, (1 << q) - 2, (1 << (q / 2 + 1)) - 2, &mut |m| {
                check(m, q);
                num += 1
            });
            assert_eq!(num, n)
        }
    }
}
