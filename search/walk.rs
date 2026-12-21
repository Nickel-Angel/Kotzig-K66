// A difference-preserving partial matching walk. No external libraries.
#[allow(dead_code)]
mod common;
use common::*;
use std::{env, fs};
type M = [u8; 130];
struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn index(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
}
struct Pool {
    q: usize,
    prefix: String,
    rng: Random,
    scored: u64,
    iterations: u64,
    restarts: u64,
    best: usize,
    secondary: usize,
    best_m: M,
    current: M,
    cur_score: i32,
    hist: [u64; 33],
    next: M,
    next_score: i32,
    leaves: usize,
    limit: usize,
    seed: M,
}
impl Pool {
    fn rate(&mut self, m: &M) {
        // If the zero coset is closed then a shift within it cannot be good.
        if self.q == 65
            && ([13, 26, 39, 52].iter().all(|&x| m[x] % 13 == 0)
                || (1..=12).all(|x| m[5 * x] % 5 == 0))
        {
            return;
        }
        self.leaves += 1;
        let mut good = 0;
        let mut sum = 0;
        for d in 1..=self.q / 2 {
            let k = length(m, self.q, d);
            sum += k;
            if k == self.q + 1 {
                good += 1
            }
        }
        self.scored += 1;
        self.hist[good] += 1;
        if (good, sum) > (self.best, self.secondary) {
            check(m, self.q);
            self.best = good;
            self.secondary = sum;
            self.best_m = *m;
            let data = candidate(m, self.q);
            println!(
                "{} attempts={} good={good} sum={sum} {}",
                now(),
                self.scored,
                data.trim()
            );
            save(&format!("{}.best.json", self.prefix), &data);
        }
        // Give a longer cycle through infinity a small tie-breaking reward.
        let merit = (good * 4096 + sum) as i32;
        if merit > self.next_score {
            self.next_score = merit;
            self.next = *m
        }
    }
    // Unmatched endpoints x,y. The only unused distance is d. A new
    // edge consumes d, displaces one old edge and frees its distance.
    fn augment(&mut self, m: &mut M, x: usize, y: usize, d: usize, available: u128, depth: usize) {
        let q = self.q;
        if norm(x.abs_diff(y), q) == d {
            pair(m, q, x, y);
            self.rate(m);
            return;
        }
        if depth == 0 {
            return;
        }
        let mut moves = [(x + d) % q, (x + q - d) % q];
        if self.rng.next() & 1 == 1 {
            moves.swap(0, 1)
        }
        for z in moves {
            if available >> z & 1 == 0 {
                continue;
            }
            let w = m[z] as usize;
            pair(m, q, x, z);
            let rem = available ^ (1 << z) ^ (1 << w);
            let dist = norm(z.abs_diff(w), q);
            if self.rng.next() & 1 == 0 {
                self.augment(m, w, y, dist, rem, depth - 1);
            } else {
                self.augment(m, y, w, dist, rem, depth - 1);
            }
            pair(m, q, z, w);
            if self.leaves >= self.limit || self.best == q / 2 {
                return;
            }
        }
    }
    fn step(&mut self) {
        let q = self.q;
        self.next_score = -1;
        self.leaves = 0;
        self.limit = if self.iterations % 23 == 0 { 1 } else { 16 };
        let x = 1 + self.rng.index(q - 1);
        let y = self.current[x] as usize;

        let rem = ((1u128 << q) - 2) ^ (1 << x) ^ (1 << y);
        let mut m = self.current;
        let depth = 7 + self.rng.index(8);
        // Force a genuine first change, since x,y themselves could close.
        let z = (2 * x + q - y) % q;
        if z != 0 {
            let w = m[z] as usize;
            pair(&mut m, q, x, z);
            self.augment(
                &mut m,
                w,
                y,
                norm(z.abs_diff(w), q),
                rem ^ (1 << z) ^ (1 << w),
                depth,
            );
        }
        self.iterations += 1;
        if self.next_score >= 0 {
            let heat = 0.4 + 2.6 * (1.0 - (self.iterations % 1024) as f64 / 1024.0);
            let delta = (self.next_score - self.cur_score) as f64 / 4096.;
            if delta >= 0.0 || (self.rng.next() as f64) / (u64::MAX as f64) < (delta / heat).exp() {
                self.current = self.next;
                self.cur_score = self.next_score;
            }
        }
        if self.iterations % 1024 == 0 {
            self.restarts += 1;
            self.current = match self.restarts % 4 {
                0 => self.seed,
                1 => self.best_m,
                2 => pattern(q),
                _ => self.current,
            };
            self.cur_score = -1;
        }
    }
    fn snapshot(&self) {
        let mut v = vec![
            self.q as u64,
            self.rng.0,
            self.scored,
            self.iterations,
            self.restarts,
            self.best as u64,
            self.secondary as u64,
            (self.cur_score + 1) as u64,
        ];
        v.extend(self.hist);
        for m in [&self.current, &self.best_m, &self.seed] {
            v.extend(m[1..self.q].iter().map(|&x| x as u64));
        }
        save(
            &format!("{}.state", self.prefix),
            &v.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" "),
        );
        println!(
            "{} iterations={} attempts={} restarts={} best={}",
            now(),
            self.iterations,
            self.scored,
            self.restarts,
            self.best
        );
    }
    fn restore(&mut self, s: &str) {
        let z = s
            .split_whitespace()
            .map(|w| w.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(z[0], self.q as u64);
        self.rng.0 = z[1];
        self.scored = z[2];
        self.iterations = z[3];
        self.restarts = z[4];
        self.best = z[5] as usize;
        self.secondary = z[6] as usize;
        self.cur_score = z[7] as i32 - 1;
        self.hist.copy_from_slice(&z[8..41]);
        for (k, m) in [&mut self.current, &mut self.best_m, &mut self.seed]
            .into_iter()
            .enumerate()
        {
            for i in 1..self.q {
                pair(m, self.q, i, z[40 + k * (self.q - 1) + i] as usize)
            }
            check(m, self.q);
        }
    }
    fn new(q: usize, seed: M, prefix: String, rng: u64) -> Self {
        check(&seed, q);
        Self {
            q,
            prefix,
            rng: Random(rng),
            scored: 0,
            iterations: 0,
            restarts: 0,
            best: 0,
            secondary: 0,
            best_m: seed,
            current: seed,
            cur_score: -1,
            hist: [0; 33],
            next: seed,
            next_score: -1,
            leaves: 0,
            limit: 0,
            seed,
        }
    }
}
fn main() {
    let args = env::args().collect::<Vec<_>>();
    assert_eq!(
        args.len(),
        6,
        "walk q random_seed prefix deadline_unix pattern|mate_table.txt"
    );
    let q = args[1].parse::<usize>().unwrap();
    assert!(q >= 7 && q <= 65 && q % 2 == 1);
    let mut seed = pattern(q);
    if args[5] != "pattern" {
        let input = fs::read_to_string(&args[5]).unwrap();
        let v = input
            .split_whitespace()
            .map(|s| s.parse::<u8>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(v.len(), q - 1);
        seed[1..q].copy_from_slice(&v);
        seed[q + 1..2 * q].copy_from_slice(&v);
    }
    let mut p = Pool::new(q, seed, args[3].clone(), args[2].parse().unwrap());
    let deadline = args[4].parse::<u64>().unwrap();
    if let Ok(s) = fs::read_to_string(format!("{}.state", p.prefix)) {
        p.restore(&s)
    }
    let mut prev = now();
    while now() < deadline && p.best < q / 2 {
        for _ in 0..4096 {
            p.step();
            if p.best == q / 2 {
                break;
            }
        }
        if now() >= prev + 30 {
            p.snapshot();
            prev = now()
        }
    }
    p.snapshot()
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn valid_trades() {
        for q in [9, 15, 21, 25, 35, 49, 65] {
            let mut p = Pool::new(q, pattern(q), String::new(), 661);
            p.best = 33; // suppress file output
            for _ in 0..1024 {
                p.step();
                check(&p.current, q);
                if p.next_score > 0 {
                    check(&p.next, q)
                }
            }
            println!("q={q} proposed={}", p.scored);
            if q == 65 {
                assert!(p.scored > 0)
            }
        }
    }
}
