//! Join two complete lists of K34 even-starter quotient seeds.
//! CLI: k34_join <k34.state> <output-prefix> <deadline-unix-or-0> <pair-limit-or-0>
//! See notes/groups64.md for coordinates, completeness and stopping rules.
#[allow(dead_code)]
mod common;
use common::{now, save};
use std::io::Write;
type Row = [u8; 256];
#[derive(Clone)]
struct Group {
    q: usize,
    m: usize,
    left: Vec<Row>,
    inv: Row,
    aut: Vec<Row>,
    label: [[u8; 32]; 32],
    bits: usize,
    tag: String,
}
impl Group {
    fn new(tag: &str) -> Self {
        let q = tag[1..].parse::<usize>().unwrap();
        let qt = match &tag[..1] {
            "Q" => true,
            "C" => false,
            _ => panic!(),
        };
        assert!(matches!(q, 4 | 8 | 16 | 32) && (!qt || q >= 16));
        let m = q / 2;
        let r = m / 2;
        let unpack = |i: usize| {
            if qt {
                (i % r + i / m * r, i / r % 2)
            } else {
                (i, 0)
            }
        };
        let pack = |u: usize, v: usize| {
            if qt {
                u % r + v * r + u % m / r * m
            } else {
                u % q
            }
        };
        let mut g = Group {
            q,
            m,
            left: vec![[0; 256]; q],
            inv: [0; 256],
            aut: vec![],
            label: [[0; 32]; 32],
            bits: 0,
            tag: tag.to_string(),
        };
        for x in 0..q {
            let (a, b) = unpack(x);
            for y in 0..q {
                let (c, d) = unpack(y);
                let u = if b == 1 { a + q - c + r * d } else { a + c };
                let w = pack(u, b ^ d);
                g.left[x][y] = w as u8;
                g.left[x][y + q] = (w + q) as u8;
                if w == 0 {
                    g.inv[x] = y as u8
                }
            }
            for y in 2 * q..2 * q + 2 {
                g.left[x][y] = y as u8;
            }
        }
        let mut labels = [u8::MAX; 32];
        for i in 1..m {
            let j = i.min(g.inv[i] as usize % m);
            if labels[j] == u8::MAX {
                labels[j] = g.bits as u8;
                g.bits += 1;
            }
        }
        for i in 0..q {
            for j in 0..q {
                let a = g.left[g.inv[i] as usize][j] as usize;
                let d = (a % m).min(g.inv[a] as usize % m);
                g.label[i][j] = labels[d];
            }
        }
        let len = if qt { m } else { q };
        for a in (1..len).step_by(2) {
            for b in 0..if qt { m } else { 1 } {
                let mut p = [0; 256];
                for i in 0..q {
                    let (u, v) = unpack(i);
                    p[i] = pack(a * u + b * v, v) as u8;
                }
                p[q] = q as u8;
                p[q + 1] = (q + 1) as u8;
                g.aut.push(p);
            }
        }
        g
    }
    fn orientations(&self, seed: &Row, all: bool) -> Vec<Row> {
        let q = self.q;
        let mut out = Vec::new();
        for rev in [false, true] {
            let start = seed[q + usize::from(rev)] as usize;
            let t = &self.left[self.inv[start] as usize];
            for a in &self.aut[..if all { self.aut.len() } else { 1 }] {
                let mut p = [0u8; 256];
                for i in 0..q {
                    p[i] = a[t[i] as usize];
                }
                p[q] = q as u8 + rev as u8;
                p[q + 1] = q as u8 + 1 - rev as u8;
                let mut f = [0u8; 256];
                for i in 0..q + 2 {
                    f[p[i] as usize] = p[seed[i] as usize];
                }
                assert_eq!(f[q], 0);
                out.push(f);
            }
        }
        out
    }
    fn lift(&self, seed: &Row, second: bool) -> Lift {
        let q = self.q;
        let mut l = Lift {
            mate: [0; 256],
            which: [[0; 8]; 12],
            len: [0; 12],
            toggle: if second { (q + self.m) as u8 } else { q as u8 },
        };
        let point = |x: usize| if second { x + q } else { x };
        let flip = |x: usize| x ^ (l.toggle as usize);
        fn join(f: &mut Row, x: usize, y: usize) {
            f[x] = y as u8;
            f[y] = x as u8
        }
        let pole = point(seed[q] as usize);
        join(&mut l.mate, 2 * q, pole);
        join(&mut l.mate, 2 * q + 1, flip(pole));
        let diam = point(seed[q + 1] as usize);
        join(&mut l.mate, diam, flip(diam));
        for x in 0..q {
            let y = seed[x] as usize;
            if y >= q || y < x {
                continue;
            }
            let d = self.label[x][y] as usize;
            let u = point(x);
            let v = if second { flip(point(y)) } else { point(y) };
            join(&mut l.mate, u, v);
            join(&mut l.mate, flip(u), flip(v));
            for a in [u, v, flip(u), flip(v)] {
                l.which[d][l.len[d] as usize] = a as u8;
                l.len[d] += 1;
            }
        }
        assert!(l.len[..self.bits].iter().all(|&k| k == 4 || k == 8));
        l
    }
    fn expanded(&self, f: &Row, r: &Row) -> Vec<Row> {
        let q = self.q;
        let mut ans = Vec::new();
        for row in [f, r] {
            for t in &self.left {
                let mut a = [0u8; 256];
                for i in 0..2 * q + 2 {
                    a[t[i] as usize] = t[row[i] as usize];
                }
                ans.push(a);
            }
        }
        let mut anchor = [0u8; 256];
        for x in 0..2 * q {
            anchor[x] = (x ^ self.m) as u8;
        }
        anchor[2 * q] = (2 * q + 1) as u8;
        anchor[2 * q + 1] = (2 * q) as u8;
        ans.push(anchor);
        ans
    }
    fn direct(&self, f: &Row, r: &Row) -> usize {
        let rows = self.expanded(f, r);
        let n = 2 * self.q + 2;
        let mut seen = [0u128; 66];
        let mut good = 0;
        for (i, a) in rows.iter().enumerate() {
            for x in 0..n {
                let y = a[x] as usize;
                assert!(y < n && y != x && a[y] as usize == x && seen[x] & (1 << y) == 0);
                seen[x] |= 1 << y;
            }
            for (j, b) in rows[..i].iter().enumerate() {
                let mut done = 0u128;
                let mut todo = 1u128;
                while todo != 0 {
                    let u = todo.trailing_zeros() as usize;
                    done |= 1 << u;
                    todo &= todo - 1;
                    todo |= ((1 << a[u]) | (1 << b[u])) & !done;
                }
                let yes = done.count_ones() as usize == n;
                if i == 2 * self.q || i / self.q == j / self.q {
                    assert!(yes)
                }
                good += usize::from(yes);
            }
        }
        good
    }
    fn export(
        &self,
        f: &Row,
        r: &Row,
        i: usize,
        j: usize,
        au: usize,
        av: usize,
        mask: usize,
    ) -> (usize, String) {
        let score = self.direct(f, r);
        let n = 2 * self.q + 2;
        let rows = self
            .expanded(f, r)
            .iter()
            .map(|a| {
                (0..n)
                    .filter(|&x| x < a[x] as usize)
                    .map(|x| [x, a[x] as usize])
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let k = (0..self.m).filter(|&d| self.cross(f, r, d)).count();
        assert_eq!(score, self.q * (self.q + 1) + 2 * self.q * k);
        (score,format!("{{\"order\":{n},\"family\":\"{}xC2\",\"seeds\":[{i},{j}],\"orientations\":[{au},{av}],\"mask\":{mask},\"good_pairs\":{score},\"factors\":{rows:?}}}\n",self.tag))
    }
    #[inline(always)]
    fn cross(&self, f: &Row, r: &Row, d: usize) -> bool {
        let mut x = 0u8;
        if d == 0 {
            for _ in 0..self.q {
                x = f[r[x as usize] as usize];
                if x == 0 {
                    return false;
                }
            }
        } else {
            let g = &self.left[d];
            let h = &self.left[self.inv[d] as usize];
            for _ in 0..self.q {
                x = f[g[r[h[x as usize] as usize] as usize] as usize];
                if x == 0 {
                    return false;
                }
            }
        }
        true
    }
}
#[derive(Clone)]
struct Lift {
    mate: Row,
    which: [[u8; 8]; 12],
    len: [u8; 12],
    toggle: u8,
}
impl Lift {
    #[inline(always)]
    fn change(&mut self, i: usize) {
        for &x in &self.which[i][..self.len[i] as usize] {
            self.mate[x as usize] ^= self.toggle;
        }
    }
}

fn catalogue(file: &str) -> (Group, Vec<Row>, u64) {
    let data = std::fs::read_to_string(file).unwrap();
    let hash = data.bytes().fold(14695981039346656037u64, |s, x| {
        (s ^ u64::from(x)).wrapping_mul(1099511628211)
    });
    let mut lines = data.lines();
    let h = lines.next().unwrap().split_whitespace().collect::<Vec<_>>();
    assert_eq!(h.len(), 7);
    assert_eq!(h[1], h[2], "catalogue incomplete");
    let g = Group::new(h[0]);
    let mut rows = Vec::new();
    for line in lines {
        let mut row = [0u8; 256];
        let v = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect::<Vec<u8>>();
        assert_eq!(v.len(), g.q + 2);
        row[..g.q + 2].copy_from_slice(&v);
        rows.push(row);
    }
    assert_eq!(rows.len(), h[6].parse::<usize>().unwrap());
    (g, rows, hash)
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert!(
        args.len() == 5,
        "k34_join <k34.state> prefix deadline-unix-or-0 pair-limit-or-0"
    );
    let (g, seeds, hash) = catalogue(&args[1]);
    let prefix = &args[2];
    let end: u64 = args[3].parse().unwrap();
    let limit: usize = args[4].parse().unwrap();
    let file = format!("{prefix}.state");
    let mut done = 0;
    let mut best = 0;
    let mut hist = [0u64; 17];
    if let Ok(data) = std::fs::read_to_string(&file) {
        let s = data
            .split_whitespace()
            .map(|x| x.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(s[0], hash);
        done = s[1] as usize;
        best = s[2] as usize;
        hist.copy_from_slice(&s[3..]);
    }
    let jobs = (0..seeds.len())
        .flat_map(|i| (i..seeds.len()).map(move |j| (i, j)))
        .collect::<Vec<_>>();
    let batch = 4 * g.aut.len() * (1 << g.bits);
    let mut next = now() + 20;
    loop {
        let stop =
            done == jobs.len() || (limit != 0 && done >= limit) || (end != 0 && now() >= end);
        if stop || now() >= next {
            assert_eq!(hist.iter().sum::<u64>(), (done * batch) as u64);
            let s = format!(
                "{hash} {done} {best} {}\n",
                hist.iter()
                    .map(|n| n.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            save(&file, &s);
            println!(
                "{} {}xC2 jobs={done}/{} cases={} prefix={best} stop={stop}",
                now(),
                g.tag,
                jobs.len(),
                done * batch
            );
            std::io::stdout().flush().unwrap();
            if stop {
                let summary=format!("{{\"family\":\"{}xC2\",\"catalogue_seeds\":{},\"pairs\":{},\"pairs_done\":{done},\"orientations_per_pair\":{},\"bits\":{},\"cases\":{},\"best_prefix\":{best},\"first_failure_histogram\":{:?}}}\n",
                        g.tag,seeds.len(),jobs.len(),4*g.aut.len(),g.bits,done*batch,&hist[..=g.m]);
                save(&format!("{prefix}.json"), &summary);
                return;
            }
            next = now() + 20;
        }
        let (i, j) = jobs[done];
        let left = g.orientations(&seeds[i], false);
        let right = g.orientations(&seeds[j], true);
        for (au, u) in left.iter().enumerate() {
            for (av, v) in right.iter().enumerate() {
                let mut f = g.lift(u, false);
                let mut r = g.lift(v, true);
                for t in 0usize..1 << g.bits {
                    if t > 0 {
                        let b = t.trailing_zeros() as usize;
                        f.change(b);
                        r.change(b);
                    }
                    let mut k = 0;
                    while k < g.m && g.cross(&f.mate, &r.mate, k) {
                        k += 1;
                    }
                    hist[k] += 1;
                    if k > best || (done == 0 && t == 0 && au == 0 && av == 0) {
                        best = k;
                        let (score, data) = g.export(&f.mate, &r.mate, i, j, au, av, t ^ (t >> 1));
                        println!(
                            "{} {}xC2 pair={done} prefix={k} example_score={score}",
                            now(),
                            g.tag
                        );
                        save(&format!("{prefix}.prefix.json"), &data);
                        if k == g.m {
                            save(&format!("{prefix}.solution.json"), &data);
                            return;
                        }
                    }
                }
            }
        }
        done += 1;
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn k66_witness() {
        let g = Group::new("Q32");
        let base = |pairs: [(usize, usize); 15]| {
            let mut row = [0u8; 256];
            for (i, j) in pairs.into_iter().chain([(0, 32), (18, 33)]) {
                row[i] = j as u8;
                row[j] = i as u8;
            }
            row
        };
        let u = base([
            (1, 20),
            (2, 28),
            (3, 6),
            (4, 24),
            (5, 11),
            (7, 12),
            (8, 25),
            (9, 31),
            (10, 30),
            (13, 22),
            (14, 21),
            (15, 29),
            (16, 17),
            (19, 27),
            (23, 26),
        ]);
        let v = base([
            (1, 23),
            (2, 10),
            (3, 6),
            (4, 31),
            (5, 17),
            (7, 25),
            (8, 9),
            (11, 21),
            (12, 30),
            (13, 28),
            (14, 27),
            (15, 22),
            (16, 29),
            (19, 26),
            (20, 24),
        ]);
        let mut f = g.lift(&u, false);
        let mut r = g.lift(&v, true);
        assert_eq!(g.bits, 12);
        for i in 0..g.bits {
            if 2119 & (1 << i) != 0 {
                f.change(i);
                r.change(i);
            }
        }
        assert_eq!(g.direct(&f.mate, &r.mate), 2080);
        assert!((0..32).all(|k| g.cross(&f.mate, &r.mate, k)));
        // Changing a single lift bit preserves the partition, yet may break perfection.
        f.change(0);
        r.change(0);
        assert!(g.direct(&f.mate, &r.mate) < 2080);
    }
    #[test]
    fn group() {
        for t in ["C4", "C16", "Q16", "C32", "Q32"] {
            let g = Group::new(t);
            for p in &g.aut {
                for x in 0..g.q {
                    for y in 0..g.q {
                        assert_eq!(
                            g.left[p[x] as usize][p[y] as usize],
                            p[g.left[x][y] as usize]
                        );
                    }
                }
            }
        }
    }
    #[test]
    fn full_rows() {
        let g = Group::new("C4");
        let mut seed = [0; 256];
        seed[..6].copy_from_slice(&[4, 2, 1, 5, 0, 3]);
        for a in g.orientations(&seed, false) {
            for b in g.orientations(&seed, true) {
                let mut f = g.lift(&a, false);
                let mut r = g.lift(&b, true);
                g.export(&f.mate, &r.mate, 0, 0, 0, 0, 0);
                f.change(0);
                r.change(0);
                g.export(&f.mate, &r.mate, 0, 0, 0, 0, 1);
            }
        }
    }
}
