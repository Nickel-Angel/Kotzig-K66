//! Exact-cover oracle for small orders and bounded restarts for K66.
//! Reuses the original alternating path join and adds global MRV and rank bounds.
#[allow(dead_code)]
mod engine {
    include!("quotient.rs");
    #[derive(Default, Debug, Clone, Copy)]
    struct Counters {
        empty: u64,
        forced: u64,
        vertex: u64,
        rank: u64,
        cycles: u64,
        blocked: u64,
    }
    struct Solver {
        d: Dfs,
        stats: Counters,
        mode: u32,
        primes: Vec<(usize, u64)>,
    }
    // For modulus p, B is the incidence matrix of the projected chosen edges.
    // Its rank is p-components. Every final inter-component edge must have a
    // nonzero residue difference, and each component has a fixed degree parity.
    fn linkable(p: usize, q: usize, free: u128, m: &[u8; 130], slots: u32) -> bool {
        let mut g = [0u64; 33];
        let mut num = [0u32; 33];
        for x in 1..q {
            let a = x % p;
            if free >> x & 1 != 0 {
                num[a] += 1
            } else {
                g[a] |= 1 << (m[x] as usize % p)
            }
        }
        let mut left = (1u64 << p) - 1;
        let (mut parts, mut tails) = (0, 0);
        while left != 0 {
            let mut new = left & left.wrapping_neg();
            let mut total = 0;
            while new != 0 {
                let x = new.trailing_zeros() as usize;
                left &= !(1 << x);
                new = (new | g[x]) & left;
                total += num[x]
            }
            parts += 1;
            if parts == 1 && left == 0 {
                return true;
            }
            if total == 0 {
                return false;
            }
            tails += 2 - total % 2;
            if parts > slots + 1 || tails > 2 * slots {
                return false;
            }
        }
        true
    }
    fn rotate(b: u128, d: usize, q: usize) -> u128 {
        ((b << d) | (b >> (q - d))) & ((1u128 << q) - 1)
    }
    impl Solver {
        fn init(d: Dfs, mode: u32) -> Self {
            let q = d.q;
            let mut primes = vec![];
            for p in 2..=q / 2 {
                if q % p != 0 || (2..p).any(|a| p % a == 0) {
                    continue;
                }
                let mut s = 0;
                for z in (p..=q / 2).step_by(p) {
                    s |= 1u64 << (z - 1)
                }
                primes.push((p, s))
            }
            Self {
                d,
                stats: Counters::default(),
                mode,
                primes,
            }
        }
        fn dive(&mut self, free: u128, rem: u64, paths: &Paths) {
            self.d.nodes += 1;
            let q = self.d.q;
            let cnt = rem.count_ones() as usize;
            let mut live = paths.live;
            // Only run the incidence test for a small tail. It is optional at every node.
            if self.mode & 2 != 0 && cnt <= 8 {
                for &(p, shifts) in &self.primes {
                    if live & shifts == 0 {
                        continue;
                    }
                    let slots = (rem & !shifts).count_ones();
                    if !linkable(p, q, free, &self.d.m, slots) {
                        self.stats.rank += 1;
                        live &= !shifts;
                        if live.count_ones() < self.d.min_good {
                            return;
                        }
                    }
                }
            }
            if cnt == 0 {
                let g = score(&self.d.m, q);
                check(&self.d.m, q);
                assert_eq!(g, live.count_ones() as usize);
                self.d.leaves += 1;
                if g as u32 > self.d.best && !self.d.prefix.is_empty() {
                    save(
                        &format!("{}.best.json", self.d.prefix),
                        &candidate(&self.d.m, q),
                    )
                }
                self.d.best = self.d.best.max(g as u32);
                if !self.d.exhaustive && g == q / 2 {
                    self.d.stop = true
                }
                return;
            }
            self.d.deepest = self.d.deepest.max(q / 2 - cnt);
            let mut allowed = [0u128; 66];
            let mut least = 100;
            let (mut chosen, mut opts, mut vertex) = (0usize, 0u128, false);
            // Every open endpoint points to the far end of its retained path.
            // When all live shifts are needed, a premature closure forbids a row.
            let mask =
                self.mode & 4 != 0 && cnt > 1 && cnt <= 10 && live.count_ones() == self.d.min_good;
            let mut avoid = [0u128; 66];
            if mask {
                let mut f = free;
                while f != 0 {
                    let x = f.trailing_zeros() as usize;
                    f &= f - 1;
                    let mut z = live;
                    while z != 0 {
                        let d = z.trailing_zeros() as usize + 1;
                        z &= z - 1;
                        let a = &paths.end[d];
                        avoid[x] |= 1u128 << a[x];
                        avoid[x] |= 1u128 << ((a[(x + d) % q] as usize + q - d) % q);
                    }
                }
            }
            for &bucket in &self.d.order {
                let mut z = bucket & rem;
                while z != 0 {
                    let d = z.trailing_zeros() as usize + 1;
                    z &= z - 1;
                    let mut v = free & rotate(free, q - d, q);
                    if mask {
                        let mut xs = v;
                        while xs != 0 {
                            let x = xs.trailing_zeros() as usize;
                            xs &= xs - 1;
                            let y = (x + d) % q;
                            if avoid[x] >> y & 1 != 0 {
                                v &= !(1 << x);
                                self.stats.blocked += 1
                            } else {
                                allowed[x] |= 1 << y;
                                allowed[y] |= 1 << x
                            }
                        }
                    }
                    let n = v.count_ones();
                    if n == 0 {
                        self.stats.empty += 1;
                        return;
                    }
                    if n < least {
                        least = n;
                        chosen = d;
                        opts = v
                    }
                }
                if self.mode == 0 && least != 100 {
                    break;
                }
            }
            if self.mode != 0 {
                let ds = (rem as u128) << 1;
                let signed = ds | (ds.reverse_bits() >> (127 - q));
                let mut v = free;
                while v != 0 {
                    let x = v.trailing_zeros() as usize;
                    v &= v - 1;
                    let ys = if mask {
                        allowed[x]
                    } else {
                        free & rotate(signed, x, q)
                    };
                    let n = ys.count_ones();
                    if n == 0 {
                        self.stats.empty += 1;
                        return;
                    }
                    if n < least {
                        least = n;
                        chosen = x;
                        opts = ys;
                        vertex = true
                    }
                }
            }
            self.stats.vertex += vertex as u64;
            self.stats.forced += (least == 1) as u64;
            let start = self.d.rand() % q;
            let mut v = rotate(opts, q - start, q);
            while v != 0 {
                let b = (v.trailing_zeros() as usize + start) % q;
                v &= v - 1;
                let (x, y, d) = if vertex {
                    (chosen, b, norm(b.abs_diff(chosen), q))
                } else {
                    (b, (b + chosen) % q, chosen)
                };
                let mut next = *paths;
                next.live = live;
                if !next.add(q, x, y, cnt == 1, self.d.min_good) {
                    self.stats.cycles += 1;
                    continue;
                }
                pair(&mut self.d.m, q, x, y);
                self.dive(free ^ (1 << x) ^ (1 << y), rem ^ (1 << (d - 1)), &next);
                if self.d.nodes >= self.d.budget || self.d.stop {
                    return;
                }
            }
        }
        fn round(&mut self, cap: u64) {
            self.d.buckets();
            self.d.budget = self.d.nodes.saturating_add(cap);
            let q = self.d.q;
            self.dive((1u128 << q) - 2, (1u64 << (q / 2)) - 1, &Paths::init(q));
            self.d.batches += 1
        }
        fn store(&self) {
            let d = &self.d;
            let z = self.stats;
            let v = [
                d.q as u64,
                d.index as u64,
                d.min_good as u64,
                self.mode as u64,
                d.rng,
                d.batches,
                d.nodes,
                d.leaves,
                d.best as u64,
                d.deepest as u64,
                z.empty,
                z.forced,
                z.vertex,
                z.rank,
                z.cycles,
                z.blocked,
            ];
            println!(
                "{} mode={} batches={} nodes={} leaves={} best={} depth={} {:?}",
                now(),
                self.mode,
                d.batches,
                d.nodes,
                d.leaves,
                d.best,
                d.deepest,
                z
            );
            save(
                &format!("{}.state", d.prefix),
                &v.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(" "),
            )
        }
        fn restore(&mut self, s: &str) {
            let v = s
                .split_whitespace()
                .map(|t| t.parse::<u64>().unwrap())
                .collect::<Vec<_>>();
            let d = &mut self.d;
            assert_eq!(
                &v[..4],
                &[
                    d.q as u64,
                    d.index as u64,
                    d.min_good as u64,
                    self.mode as u64
                ]
            );
            d.rng = v[4];
            d.batches = v[5];
            d.nodes = v[6];
            d.leaves = v[7];
            d.best = v[8] as u32;
            d.deepest = v[9] as usize;
            self.stats = Counters {
                empty: v[10],
                forced: v[11],
                vertex: v[12],
                rank: v[13],
                cycles: v[14],
                blocked: v[15],
            };
            d.stop = d.best as usize == d.q / 2;
        }
    }
    pub(super) fn run() {
        let v = std::env::args().collect::<Vec<_>>();
        assert_eq!(
            v.len(),
            9,
            "dual q index min_good seed prefix deadline_unix|all mode cumulative_batches_or_0"
        );
        let n = |i: usize| v[i].parse::<usize>().unwrap();
        let all = v[6] == "all";
        assert!(!all || n(1) <= 21);
        assert!([0, 1, 3, 7].contains(&n(7)));
        let mut s = Solver::init(
            Dfs::new(n(1), n(2), n(3) as u32, n(4) as u64, v[5].clone(), all),
            n(7) as u32,
        );
        if all {
            s.round(u64::MAX);
            s.store();
            return;
        }
        if let Ok(data) = fs::read_to_string(format!("{}.state", s.d.prefix)) {
            s.restore(&data)
        }
        let mut t = now();
        let limit = n(8) as u64;
        while !s.d.stop && now() < n(6) as u64 && (limit == 0 || s.d.batches < limit) {
            s.round(50000);
            if now() >= t + 30 {
                s.store();
                t = now();
                if std::path::Path::new(&format!("{}.stop", s.d.prefix)).exists() {
                    break;
                }
            }
        }
        s.store()
    }
    #[cfg(test)]
    mod extra {
        use super::*;
        #[test]
        fn compare_all() {
            for q in [7, 9, 11, 13, 15, 17, 21] {
                for k in 0..=q / 2 {
                    if q == 21 && k < 8 {
                        continue;
                    }
                    let mut base = Dfs::new(
                        q,
                        if q == 21 { 3 } else { q },
                        k as u32,
                        234,
                        String::new(),
                        true,
                    );
                    base.batch();
                    for mode in [1, 3, 7] {
                        let mut s = Solver::init(
                            Dfs::new(
                                q,
                                if q == 21 { 7 } else { q },
                                k as u32,
                                111,
                                String::new(),
                                true,
                            ),
                            mode,
                        );
                        s.round(u64::MAX);
                        assert_eq!(
                            (base.leaves, base.best),
                            (s.d.leaves, s.d.best),
                            "q={q} k={k} mode={mode}"
                        )
                    }
                }
            }
        }
        #[test]
        fn rank_catches_closed() {
            let m = pattern(65);
            for p in [5, 13] {
                assert!(!linkable(p, 65, 0, &m, 0))
            }
        }
    }
}
fn main() {
    engine::run()
}
