// Conditional on at most six full triples, test |S intersect 16S| = 23.
// rustc --edition=2021 -O search/overlap.rs -o runs/overlap.exe
#![allow(dead_code)]
mod common;
use common::*;
use std::collections::BTreeMap;
include!("orbit_shared.rs");
const ALL: u32 = (1 << 30) - 1;
include!("core_scan.rs");

fn units() -> impl Iterator<Item = usize> {
    (1..65).filter(|&u| gcd(u, 65) == 1)
}
fn vertices(a: &Matrix, v: u32) -> [usize; 8] {
    let mut out = [0; 8];
    let mut n = 0;
    for x in 1..65 {
        if vrep(x) == x && v & a.vm[x] != 0 {
            out[n] = x;
            n += 1;
        }
    }
    assert_eq!(n, 8);
    out
}
fn image(a: &Matrix, xs: &[usize; 8], u: usize) -> u32 {
    xs.iter().fold(0, |b, &x| b | a.vm[u * x % 65])
}
fn tasks(a: &Matrix) -> Vec<u32> {
    let mut ans = Vec::new();
    for v in 0u32..(1 << 20) {
        if v.count_ones() != 8 {
            continue;
        }
        let xs = vertices(a, v);
        if units().all(|u| image(a, &xs, u) >= v) {
            ans.push(v)
        }
    }
    // Interleave costs reproducibly across checkpoint shards.
    let mut r = 660923u64;
    for j in (1..ans.len()).rev() {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        ans.swap(j, (r >> 16) as usize % (j + 1));
    }
    ans
}

fn points(a: &Matrix, v: u32, mut work: impl FnMut([usize; 8], u128)) {
    let mut xs = vertices(a, v);
    let stabilizer: Vec<_> = units()
        .filter(|&u| u != 1 && u != 16 && u != 61 && image(a, &xs, u) == v)
        .collect();
    let first = 1u128 << xs[0];
    // A common power of 16 always puts the first point at its representative.
    for phase in 0..2187 {
        let bits = xs.iter().fold(0u128, |b, &x| b | (1 << x));
        if !stabilizer.iter().any(|u| {
            let img = xs.iter().fold(0u128, |b, &x| b | (1 << (x * u % 65)));
            img & first != 0 && img < bits
        }) {
            work(xs, bits);
        }
        let mut t = phase;
        for x in &mut xs[1..] {
            *x = mu(*x);
            if t % 3 != 2 {
                break;
            }
            t /= 3;
        }
    }
}
#[derive(Clone, Copy)]
struct Anchor {
    a: usize,
    b: usize,
    f: usize,
    g: usize,
    h: usize,
    i: usize,
}
struct Generate<'a> {
    a: &'a Matrix,
    missing: [usize; 65],
    anchors: Vec<Anchor>,
    external: bool,
    cross: Vec<(u128, [(usize, usize); 6])>,
    bits: u128,
    edges: [(usize, usize); 4],
    buckets: BTreeMap<u32, Vec<M>>,
    raw: u64,
    retained: u64,
}
impl<'a> Generate<'a> {
    fn new(a: &'a Matrix) -> Self {
        Self {
            a,
            missing: [0; 65],
            external: false,
            cross: vec![],
            anchors: vec![],
            bits: 0,
            edges: [(0, 0); 4],
            buckets: BTreeMap::new(),
            raw: 0,
            retained: 0,
        }
    }

    fn support(&mut self, xs: [usize; 8], bits: u128) {
        if self.external {
            self.cross.clear();
            let mut edges = [(0, 0); 6];
            self.choose_cross(bits, &mut edges, 0, 0);
            if !self.cross.is_empty() {
                self.old(bits, 0, 0, 0)
            }
            return;
        }
        self.bits = bits;
        self.anchors.clear();
        for (j, &x) in xs.iter().enumerate() {
            for &y in &xs[j + 1..] {
                if x % 13 != y % 13 {
                    continue;
                }
                let d = norm(x.abs_diff(y), 65);
                // f,g use the other fixed difference. h,i have to leave A.
                for (f, g, h, i) in [
                    (13, 26, 39, 52),
                    (13, 39, 26, 52),
                    (13, 52, 26, 39),
                    (26, 39, 13, 52),
                    (26, 52, 13, 39),
                    (39, 52, 13, 26),
                ] {
                    if norm(g - f, 65) != d {
                        self.anchors.push(Anchor {
                            a: x,
                            b: y,
                            f,
                            g,
                            h,
                            i,
                        });
                    }
                }
            }
        }
        if !self.anchors.is_empty() {
            self.old(bits, 0, 0, 0);
        }
    }
    // With no internal fixed edge, differences 13 and 26 both occur on X.
    // The four remaining external vertices are matched bijectively to A - {0}.
    fn choose_cross(&mut self, v: u128, e: &mut [(usize, usize); 6], j: usize, dif: u128) {
        if j == 6 {
            self.cross.push((dif, *e));
        } else if j < 2 {
            let mut a = v;
            while a != 0 {
                let x = a.trailing_zeros() as usize;
                a &= a - 1;
                let mut b = a & choices(mask(0, 13 * (j + 1)), x);
                while b != 0 {
                    let y = b.trailing_zeros() as usize;
                    b &= b - 1;
                    e[j] = (x, y);
                    self.choose_cross(v ^ (1 << x) ^ (1 << y), e, j + 1, dif);
                }
            }
        } else {
            let x = (j - 1) * 13;
            let mut a = v;
            while a != 0 {
                let y = a.trailing_zeros() as usize;
                a &= a - 1;
                let bit = mask(x, y);
                if bit & dif != 0 {
                    continue;
                }
                e[j] = (x, y);
                self.choose_cross(v ^ (1 << y), e, j + 1, dif | bit);
            }
        }
    }
    fn store(&mut self, cols: u32, edges: [(usize, usize); 6]) {
        let mut m = [0; 130];
        for (a, b) in edges {
            pair(&mut m, 65, a, b)
        }
        for (a, b) in self.edges {
            pair(&mut m, 65, mu(a), mu(b));
            pair(&mut m, 65, mu(mu(a)), mu(mu(b)));
        }
        self.raw += 1;
        if !cut(&m) {
            self.retained += 1;
            self.buckets.entry(cols).or_default().push(m);
        }
    }
    // The four missing edges must use different nonfixed difference orbits.
    fn old(&mut self, v: u128, dif: u128, cols: u32, j: usize) {
        if v == 0 {
            if self.external {
                for l in 0..self.cross.len() {
                    let (label, edges) = self.cross[l];
                    if dif == label {
                        self.store(cols, edges);
                    }
                }
                return;
            }
            for l in 0..self.anchors.len() {
                let t = self.anchors[l];
                let rem = self.bits ^ (1 << t.a) ^ (1 << t.b);
                if (rem & choices(dif, t.i)) == 0 {
                    continue;
                }
                let mut ys = rem & choices(dif, t.h);
                while ys != 0 {
                    let y = ys.trailing_zeros() as usize;
                    ys &= ys - 1;
                    let d = dif ^ mask(t.h, y);
                    let mut zs = (rem ^ (1 << y)) & choices(d, t.i);
                    while zs != 0 {
                        let z = zs.trailing_zeros() as usize;
                        zs &= zs - 1;
                        let left = rem ^ (1 << y) ^ (1 << z);
                        let u = left.trailing_zeros() as usize;
                        let left = left ^ (1 << u);
                        let d = d ^ mask(t.i, z);
                        let mut ws = left & choices(d, u) & !(1 << self.missing[u]);
                        while ws != 0 {
                            let w = ws.trailing_zeros() as usize;
                            ws &= ws - 1;
                            let last = left ^ (1 << w);
                            let r = last.trailing_zeros() as usize;
                            let s = 127 - last.leading_zeros() as usize;
                            if self.missing[r] == s || (d ^ mask(u, w)) != mask(r, s) {
                                continue;
                            }
                            self.store(
                                cols,
                                [(t.a, t.b), (t.f, t.g), (t.h, y), (t.i, z), (u, w), (r, s)],
                            );
                        }
                    }
                }
            }
            return;
        }
        let x = v.trailing_zeros() as usize;
        let v = v ^ (1 << x);
        let mut ys = v;
        while ys != 0 {
            let y = ys.trailing_zeros() as usize;
            ys &= ys - 1;
            let bit = self.a.dm[x.abs_diff(y)];
            if bit == 0 || cols & bit != 0 {
                continue;
            }
            self.missing[x] = y;
            self.missing[y] = x;
            self.edges[j] = (x, y);
            self.old(v ^ (1 << y), dif | mask(x, y), cols | bit, j + 1);
        }
    }
}
#[inline(always)]
fn mask(x: usize, y: usize) -> u128 {
    let d = x.abs_diff(y);
    (1u128 << d) | (1u128 << (65 - d))
}
#[inline(always)]
fn choices(d: u128, x: usize) -> u128 {
    (d << x) | (d >> (65 - x))
}
fn process<const EXTERNAL: bool>(s: &mut Scan, v: u32) {
    let mut g = Generate::new(s.matrix);
    g.external = EXTERNAL;
    points(s.matrix, v, |xs, bits| g.support(xs, bits));
    s.stats.raw += g.raw;
    s.stats.retained += g.retained;
    for (cols, ts) in g.buckets {
        s.templates = ts;
        s.m = [0; 130];
        s.dfs(ALL ^ v ^ cols);
        if s.stats.found {
            break;
        }
    }
    s.stats.done += 1;
}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("--check-x") {
        use std::io::BufRead;
        let a = Matrix::new();
        let mut g = Generate::new(&a);
        let (mut cases, mut positive) = (0, 0);
        for line in std::io::stdin().lock().lines() {
            let xs: [usize; 8] = line
                .unwrap()
                .split_whitespace()
                .map(|t| t.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            let bits = xs.iter().fold(0u128, |v, &x| v | (1 << x));
            assert_eq!(image(&a, &xs, 1).count_ones(), 8);
            let before = g.raw;
            g.support(xs, bits);
            cases += 1;
            positive += u64::from(g.raw > before);
            g.buckets.clear();
        }
        println!("{} {} {}", cases, positive, g.raw);
        return;
    }
    let mut argv: Vec<String> = std::env::args().collect();
    if argv.len() == 6 && argv[5] == "--external" {
        argv.pop();
        argv[3].push_str(".external");
        run_args(tasks, process::<true>, argv);
    } else {
        run(tasks, process::<false>);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn burnside() {
        let a = Matrix::new();
        let jobs = tasks(&a);
        let mut n = 0;
        for v in jobs.iter() {
            points(&a, *v, |_, _| n += 1);
        }
        println!("tasks={} normalized X={n}", jobs.len());
        assert_eq!(n, 17221542);
    }
    #[test]
    fn residual_invariants() {
        let a = Matrix::new();
        for external in [false, true] {
            let mut kept = 0;
            for v in tasks(&a).into_iter().take(12) {
                let mut g = Generate::new(&a);
                g.external = external;
                points(&a, v, |xs, bits| g.support(xs, bits));
                for (cols, ts) in g.buckets {
                    for m in ts {
                        let mut ds = 0u128;
                        let mut overlaps = 0;
                        for x in 1..65 {
                            let y = m[x] as usize;
                            assert_eq!(y != 0, x % 13 == 0 || v & a.vm[x] != 0);
                            if x < y {
                                assert_eq!(m[y] as usize, x);
                                let d = mask(x, y);
                                assert_eq!(ds & d, 0);
                                ds |= d;
                                if m[mu(x)] as usize == mu(y) {
                                    overlaps += 1
                                }
                            }
                        }
                        for d in 1..65 {
                            assert_eq!(ds >> d & 1 != 0, d % 13 == 0 || cols & a.dm[d] != 0);
                        }
                        assert_eq!(overlaps, if external { 4 } else { 5 });
                        kept += 1;
                    }
                }
            }
            assert!(kept > 0);
        }
    }
}
