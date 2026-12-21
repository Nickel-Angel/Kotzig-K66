// Cyclic starter DFS with additive quotient ordering and partial-path pruning.
// Full enumeration is only intended for small odd q. A bounded run restarts
// with a shuffled quotient order and randomized choices of endpoints.
#[allow(dead_code)]
mod common;
use common::*;
use std::{env, fs};

#[derive(Clone, Copy)]
struct Paths {
    end: [[u8; 66]; 33],
    live: u64,
}
impl Paths {
    fn init(q: usize) -> Self {
        let mut p = Self {
            end: [[0; 66]; 33],
            live: (1 << (q / 2)) - 1,
        };
        for d in 1..=q / 2 {
            for x in 0..=q {
                p.end[d][x] = x as u8
            }
            p.end[d][0] = d as u8;
            p.end[d][d] = 0; // 0--infinity--d
        }
        p
    }
    fn link(a: &mut [u8; 66], x: usize, y: usize) -> bool {
        let (u, v) = (a[x] as usize, a[y] as usize);
        if u == y {
            return false;
        }
        a[u] = v as u8;
        a[v] = u as u8;
        true
    }
    fn add(&mut self, q: usize, x: usize, y: usize, final_pair: bool, need: u32) -> bool {
        let mut live = self.live;
        while live != 0 {
            let d = live.trailing_zeros() as usize + 1;
            live &= live - 1;
            let a = &mut self.end[d];
            if !Self::link(a, x, y) || (!final_pair && !Self::link(a, (x + d) % q, (y + d) % q)) {
                self.live ^= 1 << (d - 1);
                if self.live.count_ones() < need {
                    return false;
                }
            }
        }
        true
    }
}
struct Dfs {
    q: usize,
    index: usize,
    min_good: u32,
    rng: u64,
    prefix: String,
    m: [u8; 130],
    budget: u64,
    nodes: u64,
    pruned: u64,
    leaves: u64,
    batches: u64,
    best: u32,
    deepest: usize,
    order: Vec<u64>,
    stop: bool,
    exhaustive: bool,
}
impl Dfs {
    fn rand(&mut self) -> usize {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng as usize
    }
    fn buckets(&mut self) {
        self.order = vec![0; self.index / 2 + 1];
        for d in 1..=self.q / 2 {
            self.order[norm(d, self.index)] |= 1 << (d - 1)
        }
        for i in (1..self.order.len()).rev() {
            let j = self.rand() % (i + 1);
            self.order.swap(i, j)
        }
    }
    fn dfs(&mut self, free: u128, rem: u64, paths: &Paths) {
        self.nodes += 1;
        if rem == 0 {
            let good = paths.live.count_ones();
            check(&self.m, self.q);
            assert_eq!(good as usize, score(&self.m, self.q));
            self.leaves += 1;
            if good > self.best && !self.prefix.is_empty() {
                save(
                    &format!("{}.best.json", self.prefix),
                    &candidate(&self.m, self.q),
                );
            }
            self.best = self.best.max(good);
            if !self.exhaustive && good as usize == self.q / 2 {
                self.stop = true
            }
            return;
        }
        let q = self.q;
        self.deepest = self.deepest.max(q / 2 - rem.count_ones() as usize);
        let (mut min, mut chosen, mut opts) = (100, 0, 0);
        for &bucket in &self.order {
            let mut bits = rem & bucket;
            if bits == 0 {
                continue;
            }
            while bits != 0 {
                let d = bits.trailing_zeros() as usize + 1;
                bits &= bits - 1;
                let v = free & ((free >> d) | (free << (q - d)));
                let size = v.count_ones();
                if size == 0 {
                    return;
                }
                if size < min {
                    min = size;
                    chosen = d;
                    opts = v
                }
            }
            break;
        }
        let left = rem ^ (1 << (chosen - 1));
        let start = self.rand() % q;
        let mut rotated = ((opts >> start) | (opts << (q - start))) & ((1u128 << q) - 1);
        while rotated != 0 {
            let x = (start + rotated.trailing_zeros() as usize) % q;
            let y = (x + chosen) % q;
            rotated &= rotated - 1;
            let mut next = *paths;
            if !next.add(q, x, y, left == 0, self.min_good) {
                self.pruned += 1;
                continue;
            }
            pair(&mut self.m, q, x, y);
            self.dfs(free ^ (1 << x) ^ (1 << y), left, &next);
            if self.nodes >= self.budget || self.stop {
                return;
            }
        }
    }
    fn batch(&mut self) {
        self.buckets();
        self.budget = if self.exhaustive {
            u64::MAX
        } else {
            self.nodes + 50000
        };
        self.dfs(
            (1u128 << self.q) - 2,
            (1u64 << (self.q / 2)) - 1,
            &Paths::init(self.q),
        );
        self.batches += 1;
    }
    fn new(
        q: usize,
        index: usize,
        min_good: u32,
        rng: u64,
        prefix: String,
        exhaustive: bool,
    ) -> Self {
        assert!(
            q >= 3
                && q <= 65
                && q % 2 == 1
                && index > 0
                && q % index == 0
                && min_good as usize <= q / 2
                && rng != 0
        );
        Self {
            q,
            index,
            min_good,
            rng,
            prefix,
            m: pattern(q),
            budget: 0,
            nodes: 0,
            pruned: 0,
            leaves: 0,
            batches: 0,
            best: 0,
            deepest: 0,
            order: vec![],
            stop: false,
            exhaustive,
        }
    }
    fn report(&self) {
        let info = format!(
            "{} {} {} {} {} {} {} {} {} {} {}",
            self.q,
            self.index,
            self.min_good,
            self.rng,
            self.batches,
            self.nodes,
            self.pruned,
            self.leaves,
            self.best,
            self.deepest,
            self.exhaustive as u8
        );
        println!("{} {info}", now());
        save(&format!("{}.state", self.prefix), &info);
    }
}
fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(
        args.len(),
        7,
        "quotient q index minimum_shifts seed prefix deadline_unix_or_all"
    );
    let all = args[6] == "all";
    let mut s = Dfs::new(
        args[1].parse().unwrap(),
        args[2].parse().unwrap(),
        args[3].parse().unwrap(),
        args[4].parse().unwrap(),
        args[5].clone(),
        all,
    );
    if all {
        assert!(s.q <= 21, "large searches require a time limit");
        s.batch();
        s.report();
        return;
    }
    let end = args[6].parse::<u64>().unwrap();
    if let Ok(text) = fs::read_to_string(format!("{}.state", s.prefix)) {
        let z = text
            .split_whitespace()
            .map(|w| w.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(&z[..3], &[s.q as u64, s.index as u64, s.min_good as u64]);
        assert_eq!(z[10], 0);
        s.rng = z[3];
        s.batches = z[4];
        s.nodes = z[5];
        s.pruned = z[6];
        s.leaves = z[7];
        s.best = z[8] as u32;
        s.deepest = z[9] as usize;
        if s.best as usize == s.q / 2 {
            return;
        }
    }
    let mut t = now();
    while now() < end && !s.stop {
        s.batch();
        if now() >= t + 30 {
            s.report();
            t = now()
        }
    }
    s.report()
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn quotient_order_and_bounds() {
        for q in [9, 15] {
            let mut hist = vec![0; q / 2 + 1];
            fn plain(q: usize, m: &mut [u8; 130], v: u64, d: u64, h: &mut [u64]) {
                if v == 0 {
                    h[score(m, q)] += 1;
                    return;
                }
                let x = v.trailing_zeros() as usize;
                for y in x + 1..q {
                    let bit = 1 << norm(y - x, q);
                    if v >> y & 1 == 1 && d & bit == 0 {
                        pair(m, q, x, y);
                        plain(q, m, v ^ (1 << x) ^ (1 << y), d | bit, h)
                    }
                }
            }
            plain(q, &mut pattern(q), (1 << q) - 2, 0, &mut hist);
            for i in 1..=q {
                if q % i == 0 {
                    for k in 0..=q / 2 {
                        let mut s = Dfs::new(q, i, k as u32, 101, String::new(), true);
                        s.batch();
                        assert_eq!(s.leaves, hist[k..].iter().sum::<u64>(), "q={q} i={i} k={k}");
                    }
                }
            }
        }
    }
}
