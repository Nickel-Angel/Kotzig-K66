// Order-13 subgroup, independent base factors with a fixed quotient template.
// Compare local_pool in multistarter.py. Self-compatible rows are checkpointed
// after all branches with a given smallest altered label have been enumerated.
#![allow(dead_code)]
mod common;
use common::*;
type Mate = [u8; 130];
#[derive(Clone, Copy)]
struct Choice {
    x: u8,
    points: u128,
    owners: u32,
}
struct Search {
    old: [u8; 32],
    curr: [u8; 32],
    ds: [u8; 32],
    opt: [Vec<Choice>; 32],
    k: u32,
    end: u64,
    nodes: u64,
    full: [u64; 33],
    internal: [u64; 33],
    good: Vec<Mate>,
    timed_out: bool,
}
fn initial(name: &str) -> Mate {
    let txt = match name {
        "orbit16" => include_str!("../results/k66_orbit16.mates.txt"),
        "translation28" => include_str!("../results/k66_translation28.mates.txt"),
        _ => panic!("unexpected seed"),
    };
    let mut m = [0; 130];
    for (i, b) in txt.split_whitespace().enumerate() {
        m[i + 1] = b.parse().unwrap();
        m[i + 66] = m[i + 1];
    }
    check(&m, 65);
    m
}
fn compatible(a: &Mate, b: &Mate, gap: usize) -> bool {
    (gap..65).step_by(5).all(|d| {
        let mut x = 0;
        for _ in 0..32 {
            let y = b[x + 65 - d] as usize;
            if y == 0 {
                return false;
            }
            x = a[y + d] as usize;
        }
        x == d
    })
}
impl Search {
    fn new(seed: &Mate, k: u32, end: u64) -> Self {
        let mut owner = [0u32; 65];
        let mut old = [0u8; 32];
        let mut ds = [0u8; 32];
        let mut j = 0;
        for d in 1..65 {
            if d % 5 > 2 || (d % 5 == 0 && d > 32) {
                continue;
            }
            let x = (1..65).find(|&x| seed[x] as usize == (x + d) % 65).unwrap();
            old[j] = x as u8;
            ds[j] = d as u8;
            owner[x] = 1 << j;
            owner[(x + d) % 65] = 1 << j;
            j += 1;
        }
        assert_eq!(j, 32);
        let opt = std::array::from_fn(|i| {
            let mut v = vec![];
            for t in (5..65).step_by(5) {
                let x = (old[i] as usize + t) % 65;
                let y = (x + ds[i] as usize) % 65;
                if x == 0 || y == 0 {
                    continue;
                }
                v.push(Choice {
                    x: x as u8,
                    points: (1u128 << x) | (1u128 << y),
                    owners: owner[x] | owner[y],
                });
            }
            v
        });
        Self {
            old,
            curr: old,
            ds,
            opt,
            k,
            end,
            nodes: 0,
            full: [0; 33],
            internal: [0; 33],
            good: vec![],
            timed_out: false,
        }
    }
    fn emit(&mut self, weight: usize) {
        self.full[weight] += 1;
        let mut a = [0; 130];
        for i in 0..32 {
            let x = self.curr[i] as usize;
            pair(&mut a, 65, x, (x + self.ds[i] as usize) % 65);
        }
        if (5..=30).step_by(5).all(|d| length(&a, 65, d) == 66) {
            check(&a, 65);
            self.internal[weight] += 1;
            self.good.push(a)
        }
    }
    fn dfs(&mut self, done: u32, required: u32, mut fixed: u32, used: u128) {
        self.nodes += 1;
        if self.nodes & 0x3ffff == 0 && now() >= self.end {
            self.timed_out = true;
            return;
        }
        if required == 0 {
            let w = done.count_ones();
            self.emit(w as usize);
            if w + 2 > self.k {
                return;
            }
            let mut rem = !(done | fixed);
            while rem != 0 {
                let bit = rem & rem.wrapping_neg();
                self.dfs(done, bit, fixed, used);
                if self.timed_out {
                    return;
                }
                fixed |= bit;
                rem ^= bit;
            }
            return;
        }
        let i = required.trailing_zeros() as usize;
        let done = done | (1 << i);
        // If the budget is saturated, not one additional owner can be displaced.
        let pending = done | required;
        let forbidden = if pending.count_ones() == self.k {
            !pending
        } else {
            fixed
        };
        for j in 0..self.opt[i].len() {
            let c = self.opt[i][j];
            if used & c.points != 0 || forbidden & c.owners != 0 {
                continue;
            }
            if (pending | c.owners).count_ones() > self.k {
                continue;
            }
            self.curr[i] = c.x;
            self.dfs(done, (required | c.owners) & !done, fixed, used | c.points);
            if self.timed_out {
                return;
            }
        }
        self.curr[i] = self.old[i]
    }
    fn checkpoint(&self, path: &str, seed: &str, next: usize) {
        let mut x = format!("{seed} {} {next} {}\n", self.k, self.nodes);
        for c in self.full.iter().chain(self.internal.iter()) {
            x.push_str(&format!("{c} "));
        }
        x.push('\n');
        for m in &self.good {
            for &b in &m[1..65] {
                x.push((b + 33) as char)
            }
            x.push('\n')
        }
        save(path, &x)
    }
    fn resume(&mut self, path: &str, seed: &str) -> usize {
        if let Ok(x) = std::fs::read_to_string(path) {
            let mut lines = x.lines();
            let mut head = lines.next().unwrap().split_whitespace();
            assert_eq!(head.next(), Some(seed));
            assert_eq!(head.next().unwrap().parse::<u32>().unwrap(), self.k);
            let next = head.next().unwrap().parse().unwrap();
            self.nodes = head.next().unwrap().parse().unwrap();
            let mut vals = lines.next().unwrap().split_whitespace();
            for c in self.full.iter_mut().chain(self.internal.iter_mut()) {
                *c = vals.next().unwrap().parse().unwrap()
            }
            for line in lines {
                assert_eq!(line.len(), 64);
                let mut m = [0; 130];
                for (j, b) in line.bytes().enumerate() {
                    m[j + 1] = b - 33;
                    m[j + 66] = b - 33;
                }
                check(&m, 65);
                self.good.push(m)
            }
            assert_eq!(self.good.len() as u64, self.internal.iter().sum());
            next
        } else {
            self.nodes = 1;
            self.emit(0);
            self.checkpoint(path, seed, 0);
            0
        }
    }
}
fn visit(pool: &[Mate], adj: &[Vec<usize>], seq: &mut Vec<usize>, counts: &mut [u64; 6]) -> bool {
    let k = seq.len();
    counts[k] += 1;
    if k == 5 {
        return true;
    }
    for &j in &adj[seq[k - 1]] {
        if (2..=k).all(|d| compatible(&pool[seq[k - d]], &pool[j], d)) {
            seq.push(j);
            if visit(pool, adj, seq, counts) {
                return true;
            }
            seq.pop();
        }
    }
    false
}
fn assess(pool: &[Mate], end: u64) -> Option<([u64; 6], Vec<usize>)> {
    let mut adj = vec![vec![]; pool.len()];
    for i in 0..pool.len() {
        if now() >= end {
            return None;
        }
        for j in 0..pool.len() {
            if compatible(&pool[i], &pool[j], 1) {
                adj[i].push(j)
            }
        }
    }
    let mut counts = [0; 6];
    counts[0] = 1;
    let mut seq = vec![];
    for j in 0..pool.len() {
        seq.push(j);
        if visit(pool, &adj, &mut seq, &mut counts) {
            break;
        }
        seq.pop();
    }
    Some((counts, seq))
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(
        args.len(),
        5,
        "local_projection seed k prefix absolute_deadline"
    );
    let (name, k, prefix, end) = (
        &args[1],
        args[2].parse().unwrap(),
        &args[3],
        args[4].parse().unwrap(),
    );
    assert!((2..=32).contains(&k));
    let mut s = Search::new(&initial(name), k, end);
    let file = format!("{prefix}.local");
    let start = s.resume(&file, name);
    for i in start..32 {
        if now() >= end {
            return;
        }
        s.dfs(0, 1 << i, (1u32 << i) - 1, 0);
        if s.timed_out {
            return;
        }
        s.checkpoint(&file, name, i + 1);
    }
    if let Some((counts, seq)) = assess(&s.good, end) {
        if !seq.is_empty() {
            let mut factors = vec![];
            for t in 0..65 {
                let m = &s.good[seq[t % 5]];
                let mut edges = vec![[t, 65]];
                for x in 1..65 {
                    let y = m[x] as usize;
                    if x < y {
                        edges.push([(x + t) % 65, (y + t) % 65])
                    }
                }
                factors.push(edges);
            }
            save(
                &format!("{prefix}.solution.json"),
                &format!("{{\"order\":66,\"factors\":{factors:?}}}"),
            );
        }
        let msg=format!("{{\"seed\":\"{name}\",\"k\":{k},\"nodes\":{},\"full\":{:?},\"self_ok\":{:?},\"prefixes\":{counts:?}}}",s.nodes,s.full,s.internal);
        save(&format!("{prefix}.json"), &msg);
        println!(
            "{} {name} k={k} nodes={} kept={} prefixes={counts:?}",
            now(),
            s.nodes,
            s.good.len()
        );
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compare_python() {
        for (seed, nodes, leaves, kept) in [
            ("orbit16", 20475262, 7097, 40),
            ("translation28", 20335123, 8734, 7),
        ] {
            let mut s = Search::new(&initial(seed), 12, u64::MAX);
            s.dfs(0, 0, 0, 0);
            assert_eq!(s.nodes, nodes);
            assert_eq!(s.full.iter().sum::<u64>(), leaves);
            assert_eq!(s.good.len(), kept);
            assert_eq!(
                assess(&s.good, u64::MAX).unwrap().0,
                [1, kept as u64, 0, 0, 0, 0]
            );
        }
    }
}
