// Search the 16-invariant family and its symmetry-breaking completions at q=65.
// rustc --edition=2021 -O search/orbits.rs -o runs/orbits.exe
#[allow(dead_code)]
mod common;
use common::*;
use std::env;

include!("orbit_shared.rs");
struct Solver {
    a: Matrix,
    m: M,
    prefix: String,
    best: usize,
    quality: usize,
    nodes: u64,
    visited: u64,
    hist: [u64; 33],
    core: bool,
    deadline: u64,
    stop: bool,
    target: usize,
    batches: u64,
    rng: u64,
    cap: u64,
    last: u64,
}
impl Solver {
    fn rand(&mut self) -> usize {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        (self.rng >> 16) as usize
    }
    fn record(&mut self) {
        self.visited += 1;
        let good = if self.core {
            self.a
                .reps
                .iter()
                .filter(|&&d| length(&self.m, 65, d) == 66)
                .count()
                * 3
        } else {
            score(&self.m, 65)
        };
        self.hist[good] += 1;
        if good < self.best {
            return;
        }
        let quality = if self.core {
            outside(&self.m, 13) + outside(&self.m, 26)
        } else {
            (1..=32).map(|d| length(&self.m, 65, d)).sum()
        };
        if good > self.best || quality > self.quality {
            self.best = good;
            self.quality = quality;
            check(&self.m, 65);
            assert_eq!(score(&self.m, 65), good);
            let data = candidate(&self.m, 65);
            println!(
                "{} scored={} best={good} secondary={quality} {}",
                now(),
                self.visited,
                data.trim()
            );
            save(&format!("{}.best.json", self.prefix), &data);
            if good >= self.target && (!self.core || quality == 120) {
                self.stop = true
            }
        }
    }
    fn dfs(&mut self, left: u32) {
        self.nodes += 1;
        if left == 0 {
            self.record();
            return;
        }
        // Avoid allocating candidate lists at internal nodes.
        let mut col = 0;
        let mut size = usize::MAX;
        let mut l = left;
        while l != 0 {
            let i = l.trailing_zeros() as usize;
            l &= l - 1;
            let mut n = 0;
            for r in &self.a.cols[i] {
                if r.cols & left == r.cols {
                    n += 1;
                    if n >= size {
                        break;
                    }
                }
            }
            if n == 0 {
                return;
            }
            if n < size {
                col = i;
                size = n;
                if n == 1 {
                    break;
                }
            }
            if left.count_ones() > 15 {
                break;
            }
        }
        let n = self.a.cols[col].len();
        let start = self.rand() % n;
        for j in 0..n {
            let r = self.a.cols[col][(j + start) % n];
            if r.cols & left == r.cols {
                row(&mut self.m, r.x, r.y);
                self.dfs(left ^ r.cols);
                if self.nodes >= self.cap || self.stop {
                    return;
                }
            }
        }
    }
    fn state(&mut self) {
        let t = now();
        self.last = t;
        let mut v = vec![
            self.core as u64,
            self.rng,
            self.batches,
            self.nodes,
            self.visited,
            self.best as u64,
            self.quality as u64,
        ];
        v.extend(self.hist);
        save(
            &format!("{}.state", self.prefix),
            &v.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" "),
        );
        println!(
            "{t} batches={} nodes={} scored={} best={} secondary={} stop={}",
            self.batches, self.nodes, self.visited, self.best, self.quality, self.stop
        );
    }
    fn run(&mut self, templates: &[Template]) {
        if let Ok(data) = std::fs::read_to_string(format!("{}.state", self.prefix)) {
            let z = data
                .split_whitespace()
                .map(|w| w.parse::<u64>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(z[0], self.core as u64);
            self.rng = z[1];
            self.batches = z[2];
            self.nodes = z[3];
            self.visited = z[4];
            self.best = z[5] as usize;
            self.quality = z[6] as usize;
            self.hist.copy_from_slice(&z[7..]);
            if self.best >= self.target && (!self.core || self.quality == 120) {
                return;
            }
        }
        while !self.stop && now() < self.deadline {
            self.cap = self.nodes + 100000;
            let mut left = (1 << 30) - 1;
            if !self.core {
                let t = &templates[self.rand() % templates.len()];
                left ^= t.cols;
                for &(a, b) in &t.edges {
                    pair(&mut self.m, 65, a as usize, b as usize)
                }
            }
            self.dfs(left);
            self.batches += 1;
            if now() >= self.last + 30 {
                self.state()
            }
        }
        self.state()
    }
}

fn templates(a: &Matrix, include_extra: bool) -> Vec<Template> {
    let mut out = Vec::new();
    let mut m = pattern(65);
    for vs in 0u32..1 << 20 {
        if vs.count_ones() != 4 {
            continue;
        }
        let mut v = 0u128;
        let mut mods = 0u32;
        for x in 1..65 {
            if x % 13 == 0 || vs & a.vm[x] != 0 {
                v |= 1 << x;
                mods |= 1 << (x % 13)
            }
        }
        if mods.count_ones() == 13 {
            continue;
        }
        for i in 20..30 {
            for j in i + 1..30 {
                let ds = (1 << i) | (1 << j);
                let mut dif = 0u128;
                for x in 1..65 {
                    if x % 13 == 0 || ds & a.dm[x] != 0 {
                        dif |= 1 << x
                    }
                }
                complete(include_extra, &mut m, v, dif, vs | ds, &mut out, v);
            }
        }
    }
    out
}
fn sample_main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(), 5, "orbits core|break seed prefix deadline_unix");
    let core = match args[1].as_str() {
        "core" => true,
        "break" => false,
        _ => panic!("mode"),
    };
    let rng = args[2].parse().unwrap();
    assert!(rng != 0);
    let mut s = Solver {
        a: Matrix::new(),
        m: pattern(65),
        prefix: args[3].clone(),
        best: 0,
        quality: 0,
        nodes: 0,
        visited: 0,
        hist: [0; 33],
        core,
        deadline: args[4].parse().unwrap(),
        stop: false,
        target: if core { 30 } else { 32 },
        batches: 0,
        rng,
        cap: 0,
        last: now(),
    };
    println!(
        "{} core={core} seed={rng} reps={:?} rows={}",
        now(),
        s.a.reps,
        s.a.cols.iter().map(Vec::len).sum::<usize>() / 3
    );
    let ts = if core { vec![] } else { templates(&s.a, false) };
    println!("{} templates={}", now(), ts.len());
    s.run(&ts);
}

// An 8-edge remainder is normalized under all 48 units, not required
// to be invariant under any of them. Extra intact triples are allowed.
fn canonical(t: &Template) -> bool {
    for u in 2..65 {
        if gcd(u, 65) != 1 {
            continue;
        }
        let mut img = t.edges.map(|(x, y)| {
            let (x, y) = ((u * x as usize % 65) as u8, (u * y as usize % 65) as u8);
            (x.min(y), x.max(y))
        });
        img.sort_unstable();
        if img < t.edges {
            return false;
        }
    }
    true
}
use std::collections::HashMap;
fn count(a: &Matrix, left: u32, cache: &mut HashMap<u32, u64>) -> u64 {
    if left == 0 {
        return 1;
    }
    if let Some(&n) = cache.get(&left) {
        return n;
    }
    let i = left.trailing_zeros() as usize;
    let mut n = 0;
    for r in &a.cols[i] {
        if r.cols & left == r.cols {
            n += count(a, left ^ r.cols, cache)
        }
    }
    if cache.len() < 1800000 {
        cache.insert(left, n);
    }
    n
}
fn exact_main(args: &[String]) {
    let prefix = &args[2];
    let mut s = Solver {
        a: Matrix::new(),
        m: pattern(65),
        prefix: prefix.clone(),
        best: 0,
        quality: 0,
        nodes: 0,
        visited: 0,
        hist: [0; 33],
        core: false,
        deadline: args[3].parse().unwrap(),
        stop: false,
        target: 32,
        batches: 0,
        rng: 1,
        cap: u64::MAX,
        last: now(),
    };
    let mut ts = templates(&s.a, true);
    println!("{} before={}", now(), ts.len());
    ts.retain(canonical);
    let n = ts.len();
    println!("{} canonical={n}", now());
    if args[1] == "count" {
        let mut cache = HashMap::new();
        let mut expected = 0;
        let mut largest = 0;
        for t in &ts {
            let k = count(&s.a, ((1 << 30) - 1) ^ t.cols, &mut cache);
            expected += k;
            largest = largest.max(k);
        }
        println!(
            "{} leaves={expected} max={largest} cached={}",
            now(),
            cache.len()
        );
        return;
    }
    let file = format!("{prefix}.exact");
    if let Ok(data) = std::fs::read_to_string(&file) {
        let z = data
            .split_whitespace()
            .map(|w| w.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(z[0], n as u64);
        s.rng = z[1];
        s.batches = z[2];
        s.nodes = z[3];
        s.visited = z[4];
        s.best = z[5] as usize;
        s.quality = z[6] as usize;
        s.hist.copy_from_slice(&z[7..]);
        if s.best == 32 {
            return;
        }
    }
    for t in &ts[s.batches as usize..] {
        if now() >= s.deadline {
            break;
        }
        for &(a, b) in &t.edges {
            pair(&mut s.m, 65, a as usize, b as usize)
        }
        s.dfs(((1 << 30) - 1) ^ t.cols);
        if s.stop {
            return;
        }
        s.batches += 1;
        let mut v = vec![
            n as u64,
            s.rng,
            s.batches,
            s.nodes,
            s.visited,
            s.best as u64,
            s.quality as u64,
        ];
        v.extend(s.hist);
        save(
            &file,
            &v.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" "),
        );
        if now() >= s.last + 30 || s.batches == n as u64 {
            s.last = now();
            println!(
                "{} templates={}/{n} scored={} best={}",
                s.last, s.batches, s.visited, s.best
            );
        }
    }
}
fn main() {
    let args = env::args().collect::<Vec<_>>();
    if args.len() == 4 && (args[1] == "exact" || args[1] == "count") {
        exact_main(&args)
    } else {
        sample_main()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn template_counts_and_symmetry() {
        let a = Matrix::new();
        assert_eq!(a.cols.iter().map(Vec::len).sum::<usize>(), 3 * 530);
        let all = templates(&a, true);
        assert_eq!(all.len(), 32064);
        assert_eq!(all.iter().filter(|t| canonical(t)).count(), 671);
        // Verify every representative by reconstructing columns independently.
        for t in all {
            let mut v = 0u128;
            let mut d = 0u64;
            let mut c = 0u32;
            for (x, y) in t.edges {
                let (x, y) = (x as usize, y as usize);
                assert!(x > 0 && x < y && y < 65);
                v |= (1 << x) | (1 << y);
                d |= 1 << norm(y - x, 65);
                c |= a.vm[x] | a.vm[y] | a.dm[y - x];
            }
            assert_eq!((v.count_ones(), d.count_ones(), c), (16, 8, t.cols));
            assert_eq!((c & 0xfffff).count_ones(), 4);
            assert_eq!((c >> 20).count_ones(), 2);
            assert_eq!(d & ((1 << 13) | (1 << 26)), (1 << 13) | (1 << 26));
        }
    }
    #[test]
    fn frozen_witness() {
        let mut m = pattern(65);
        for (x, y) in [
            (1, 24),
            (2, 21),
            (3, 10),
            (4, 6),
            (5, 35),
            (7, 43),
            (8, 58),
            (9, 62),
            (19, 20),
            (22, 56),
        ] {
            row(&mut m, x, y)
        }
        check(&m, 65);
        assert_eq!(
            (score(&m, 65), outside(&m, 13), outside(&m, 26)),
            (30, 60, 60)
        );
        assert_eq!(
            candidate(&m, 65).trim(),
            include_str!("../results/k66_orbit16.json").trim()
        )
    }
}
