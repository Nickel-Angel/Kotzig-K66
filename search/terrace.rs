//! Guided C64 terrace search. The original affine exclusion engine is shared.
//! Its complete solve is run on every selected path surviving prescreening.
#[allow(dead_code)]
mod engine {
    include!("rank_search.rs");
    type Mat = [u32; 32];
    type Forms = [u16; 32];
    fn bits(n: usize) -> u32 {
        if n == 32 {
            u32::MAX
        } else {
            (1 << n) - 1
        }
    }
    fn parity(x: u32) -> u16 {
        (x.count_ones() & 1) as u16
    }
    fn reduce(b: &Basis, mut x: u16) -> u16 {
        for i in (1..16).rev() {
            if x >> i & 1 != 0 {
                x ^= b[i]
            }
        }
        x
    }
    fn rank(b: &Basis) -> usize {
        b.iter().filter(|&&x| x != 0).count()
    }
    fn force(b: &mut Basis, x: u16) -> bool {
        let v = reduce(b, x);
        if v == 1 {
            return false;
        }
        if v > 1 {
            b[v.ilog2() as usize] = v
        }
        true
    }
    // D=C+diag(t), t includes constant bit 0. One byte order is shared for
    // every shift. x denotes a quotient vertex, not an index in the path.
    fn matrices(path: &[usize], obj: &Path, d: usize) -> (Mat, Forms) {
        let m = path.len();
        let mut c = [0u32; 32];
        let mut t = [0u16; 32];
        let mut pre = 0;
        let mut post = 0;
        let mut s = [0u16; 32];
        let base = obj.l.choices(0);
        for (i, &x) in path.iter().enumerate() {
            let y = (x + d) % m;
            c[x] ^= pre;
            c[y] ^= post;
            pre |= 1 << x;
            post |= 1 << y;
            if i > 0 {
                s[x] = ((base >> (i - 1)) & 1) as u16
            }
        }
        for x in 0..m {
            t[x] = obj.coeff[d][x] ^ s[x] ^ s[(x + m - d) % m] ^ ((x < d) as u16)
        }
        (c, t)
    }
    fn twins(b: &mut Basis, c: &Mat, t: &Forms, m: usize) -> bool {
        for i in 0..m {
            for j in 0..i {
                if (c[i] ^ c[j]) & !((1 << i) | (1 << j)) == 0 && !force(b, t[i] ^ t[j] ^ 1) {
                    return false;
                }
            }
        }
        true
    }
    // K = T^2 + T + extra + c c^t. For half shift, T=H and extra=E.
    // Otherwise T=D, extra=0. c is the diagonal before the rank-one update.
    // Each entry is stored as its entire affine form, not just as a sample.
    struct Alt {
        n: usize,
        k: [[u16; 32]; 32],
    }
    fn alt(c: &Mat, t: &Forms, m: usize, half: bool) -> Alt {
        let n = if half { m / 2 } else { m };
        let mut u = [0; 32];
        let mut extra = [0; 32];
        let mut diag = [0u16; 32];
        for i in 0..n {
            if half {
                extra[i] = c[i] >> n
            }
            u[i] = (c[i] & bits(n)) ^ extra[i];
            diag[i] = parity(u[i]) ^ (((u[i] ^ extra[i]) >> i) & 1) as u16;
        }
        let mut k = [[0u16; 32]; 32];
        for i in 0..n {
            for j in 0..i {
                let base = parity(u[i] & u[j])
                    ^ (((u[i] ^ extra[i]) >> j) & 1) as u16
                    ^ (diag[i] & diag[j]);
                let f = base ^ if u[i] >> j & 1 != 0 { t[i] ^ t[j] } else { 0 };
                k[i][j] = f;
                k[j][i] = f;
            }
        }
        Alt { n, k }
    }
    // A cutoff means "unknown", hence keep. False is an exhaustive obstruction.
    fn matching(g: &Mat, rem: u32, budget: &mut usize) -> bool {
        if rem == 0 || *budget == 0 {
            return true;
        }
        *budget -= 1;
        let mut best = 33;
        let (mut at, mut opts) = (0, 0);
        let mut v = rem;
        while v != 0 {
            let x = v.trailing_zeros() as usize;
            v &= v - 1;
            let w = g[x] & rem;
            let n = w.count_ones();
            if n == 0 {
                return false;
            }
            if n < best {
                best = n;
                at = x;
                opts = w
            }
        }
        while opts != 0 {
            let y = opts.trailing_zeros();
            opts &= opts - 1;
            if matching(g, rem ^ (1 << at) ^ (1 << y), budget) {
                return true;
            }
        }
        false
    }
    impl Alt {
        fn graph(&self, b: &Basis) -> Mat {
            let mut g = [0; 32];
            for i in 0..self.n {
                for j in 0..i {
                    if reduce(b, self.k[i][j]) != 0 {
                        g[i] |= 1 << j;
                        g[j] |= 1 << i
                    }
                }
            }
            g
        }
        fn possible(&self, b: &Basis) -> bool {
            matching(&self.graph(b), bits(self.n), &mut 1024)
        }
        fn concrete(&self, w: u16) -> Mat {
            let mut a = [0; 32];
            for i in 0..self.n {
                for j in 0..i {
                    if (self.k[i][j] & w).count_ones() & 1 != 0 {
                        a[i] |= 1 << j;
                        a[j] |= 1 << i
                    }
                }
            }
            a
        }
    }
    fn nonsingular(mut a: Mat, n: usize) -> bool {
        for i in 0..n {
            let Some(j) = (i..n).find(|&j| a[j] >> i & 1 != 0) else {
                return false;
            };
            a.swap(i, j);
            for j in i + 1..n {
                if a[j] >> i & 1 != 0 {
                    a[j] ^= a[i]
                }
            }
        }
        true
    }
    #[derive(Default, Debug, Clone, Copy)]
    struct Stats {
        twins: u64,
        pf: u64,
        half: u64,
        reductions: u64,
        lifted: u64,
        mutations: u64,
        fresh: u64,
        div: u64,
    }
    fn screen(path: &[usize], p: &Path, st: &mut Stats, twist: bool) -> Option<Basis> {
        let mut b = [0; 16];
        let m = p.m;
        let mut tables = Vec::with_capacity(m / 2);
        for d in 1..=m / 2 {
            let (mut c, mut t) = matrices(path, p, d);
            if twist && d % 2 == 1 {
                // The opposite pole order reverses Q and complements its entry sheets.
                for x in 0..m {
                    c[x] ^= bits(m) ^ (1 << x);
                    t[x] ^= 1
                }
            }
            if !twins(&mut b, &c, &t, m) {
                st.twins += 1;
                return None;
            }
            tables.push((c, t));
        }
        st.reductions += rank(&b) as u64;
        // Most generic support graphs are dense. The small half-turn test goes first.
        for d in (1..=m / 2).rev() {
            let (c, t) = &tables[d - 1];
            let half = 2 * d == m && m % 4 == 0;
            let a = alt(c, t, m, half);
            if !a.possible(&b) {
                if half {
                    st.half += 1
                } else {
                    st.pf += 1
                }
                return None;
            }
            if half {
                // Reduce only the forms occurring in the 16 by 16 matrix.
                // If its variation has low rank, test every distinct value.
                let mut rb = b;
                let mut piv = Vec::new();
                'forms: for i in 0..a.n {
                    for j in 0..i {
                        let v = reduce(&rb, a.k[i][j]);
                        if v <= 1 {
                            continue;
                        }
                        let pos = v.ilog2() as usize;
                        rb[pos] = v;
                        piv.push(pos);
                        if piv.len() > 6 {
                            break 'forms;
                        }
                    }
                }
                if piv.len() <= 6 {
                    let mut ok = false;
                    for i in 0..1 << piv.len() {
                        let mut space = rb;
                        for (j, &pos) in piv.iter().enumerate() {
                            space[pos] ^= ((i >> j) & 1) as u16;
                        }
                        if nonsingular(a.concrete(solve_point(&space)), a.n) {
                            ok = true;
                            break;
                        }
                    }
                    if !ok {
                        st.half += 1;
                        return None;
                    }
                }
            }
        }
        st.lifted += 1;
        Some(b)
    }
    fn uniform(r: &mut Rng, n: usize) -> usize {
        r.0 = r.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = r.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        ((u128::from(x ^ (x >> 31)) * n as u128) >> 64) as usize
    }
    fn distance(x: usize, y: usize, m: usize) -> usize {
        let d = x.abs_diff(y);
        d.min(m - d)
    }
    // 2-opt reversal, retaining the multiset of the two boundary distances.
    // If arbitrary reconnections are scarce, the outer sampler also uses fresh DFS.
    fn reconnect(p: &[usize], r: &mut Rng) -> Option<Vec<usize>> {
        let m = p.len();
        let mut picked = None;
        let mut seen = 0;
        for i in 1..m - 1 {
            for j in i + 1..m {
                let a = distance(p[i - 1], p[i], m);
                let b = distance(p[i - 1], p[j], m);
                let good = if j + 1 == m {
                    a == b
                } else {
                    let c = distance(p[j], p[j + 1], m);
                    let d = distance(p[i], p[j + 1], m);
                    (a == b && c == d) || (a == d && c == b)
                };
                if good {
                    seen += 1;
                    if uniform(r, seen) == 0 {
                        picked = Some((i, j))
                    }
                }
            }
        }
        let (i, j) = picked?;
        let mut out = p.to_vec();
        out[i..=j].reverse();
        Some(out)
    }

    // Canonical hash under odd units and reversing the path (K66 only).
    // A collision skips a proposal, never constitutes a mathematical exclusion.
    fn hash(p: &[usize]) -> u64 {
        let mut h = u64::MAX;
        for u in (1..32).step_by(2) {
            let mut a = 7u64;
            let mut b = 7u64;
            for i in 0..32 {
                a = a.wrapping_mul(0x9e3779b97f4a7c15) ^ ((p[i] * u % 32) as u64);
                b = b.wrapping_mul(0x9e3779b97f4a7c15)
                    ^ (((p[31 - i] + 32 - p[31]) * u % 32) as u64);
            }
            h = h.min(a).min(b);
        }
        h
    }
    fn probe(p: &Path, b: &Basis, r: &mut Rng, n: usize, twist: bool) -> (usize, u32, usize) {
        let mut best = 0;
        let mut mask = 0;
        let mut fail = [0; 32];
        for _ in 0..n {
            let mut space = *b;
            let mut v = uniform(r, 1 << p.bits);
            for y in &mut space[1..=p.bits] {
                if *y == 0 {
                    *y = v as u16 & 1;
                }
                v >>= 1
            }
            // Give free coordinates their own pivots, solve dependent bits upward.
            for j in 1..=p.bits {
                if b[j] == 0 {
                    space[j] |= 1 << j
                }
            }
            let k = (solve_point(&space) >> 1) as u32;
            let bd = action_bad(&p.l.mate(p.l.choices(k)), p.m, twist);
            let g = p.m - 1 - bd.len();
            for d in bd {
                fail[d] += 1
            }
            if g >= best {
                best = g;
                mask = k
            }
        }
        let first = (1..p.m).max_by_key(|&d| fail[d]).unwrap();
        (best, mask, first)
    }
    fn encode(p: &Path, path: &[usize], k: u32, score: usize, twist: bool) -> String {
        if !twist {
            return candidate(&p.l, k, score);
        }
        let q = 2 * p.m;
        let f = p.l.mate(p.l.choices(k));
        let bd = action_bad(&f, p.m, true);
        assert_eq!(score + bd.len(), p.m - 1);
        let mut factors = Vec::new();
        for t in 0..q {
            let tr = |x: usize| if x < q { (x + t) % q } else { x ^ (t & 1) };
            let mut row = Vec::new();
            for x in 0..q + 2 {
                let y = f[x] as usize;
                if x < y {
                    row.push([tr(x), tr(y)])
                }
            }
            factors.push(row)
        }
        let mut last = (0..p.m).map(|x| [x, x + p.m]).collect::<Vec<_>>();
        last.push([q, q + 1]);
        factors.push(last);
        format!("{{\"order\":{},\"family\":\"pole_swap\",\"path\":{:?},\"lift_mask\":{},\"good_pairs\":{},\"bad_shifts\":{:?},\"factors\":{:?}}}\n",q+2,path,k,3*p.m+q*score,bd,factors)
    }
    struct Run {
        seed: u64,
        r: Rng,
        c: Counts,
        st: Stats,
        paths: u64,
        high: usize,
        current: Vec<usize>,
        merit: usize,
        mode: usize,
        recent: [u64; 256],
        prefix: String,
    }
    impl Run {
        fn new(seed: u64, mode: usize, prefix: String) -> Self {
            Self {
                seed,
                r: Rng(seed),
                c: Counts::default(),
                st: Stats::default(),
                paths: 0,
                high: 0,
                current: Vec::new(),
                merit: 0,
                mode,
                recent: [0; 256],
                prefix,
            }
        }
        fn tick(&mut self) -> bool {
            let twist = self.mode == 3;
            let mut next = None;
            if self.mode >= 2 && !self.current.is_empty() && uniform(&mut self.r, 5) != 0 {
                for _ in 0..5 {
                    let Some(mut v) = reconnect(&self.current, &mut self.r) else {
                        break;
                    };
                    for _ in 0..uniform(&mut self.r, 4) {
                        if let Some(w) = reconnect(&v, &mut self.r) {
                            v = w
                        }
                    }
                    if !self.recent.contains(&hash(&v)) {
                        next = Some(v);
                        break;
                    }
                    self.st.div += 1
                }
            }
            let mutated = next.is_some();
            let v = if let Some(v) = next {
                self.st.mutations += 1;
                v
            } else {
                self.st.fresh += 1;
                sample(32, &mut self.r)
            };
            self.recent[self.paths as usize % 256] = hash(&v);
            let p = Path::new(v.clone());
            self.paths += 1;
            let mut first = 1;
            let b = if self.mode == 0 {
                [0; 16]
            } else {
                let Some(b) = screen(&v, &p, &mut self.st, twist) else {
                    self.c.rejected += 1 << 15;
                    return false;
                };
                b
            };
            if self.mode >= 2 {
                let (score, mask, d) = probe(&p, &b, &mut self.r, 16, twist);
                first = d;
                let quality = score * 8 + 15 - rank(&b);
                if self.current.is_empty()
                    || quality >= self.merit
                    || uniform(&mut self.r, if mutated { 9 } else { 4 }) == 0
                {
                    self.current = v.clone();
                    self.merit = quality;
                }
                if score > self.high {
                    self.high = score;
                    if !self.prefix.is_empty() {
                        write_atomic(
                            &format!("{}.best.json", self.prefix),
                            &encode(&p, &v, mask, score, twist),
                        )
                    }
                }
            }
            if let Some(mask) = p.solve_action(&mut self.c, b, first, twist) {
                if !self.prefix.is_empty() {
                    write_atomic(
                        &format!("{}.solution.json", self.prefix),
                        &encode(&p, &v, mask, 31, twist),
                    )
                }
                return true;
            }
            false
        }
        fn data(&self) -> String {
            let s = self.st;
            let mut v = vec![
                1,
                self.seed,
                self.mode as u64,
                self.r.0,
                self.paths,
                self.c.samples,
                self.c.shifts,
                self.c.rejected,
                s.twins,
                s.pf,
                s.half,
                s.reductions,
                s.lifted,
                s.mutations,
                s.fresh,
                s.div,
                self.high as u64,
                self.merit as u64,
            ];
            v.extend(self.recent);
            v.extend(self.current.iter().map(|&x| x as u64));
            v.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        }
        fn restore(&mut self, t: &str) {
            let v = t
                .split_whitespace()
                .map(|x| x.parse::<u64>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(&v[..3], &[1, self.seed, self.mode as u64]);
            self.r.0 = v[3];
            self.paths = v[4];
            self.c = Counts {
                samples: v[5],
                shifts: v[6],
                rejected: v[7],
            };
            self.st = Stats {
                twins: v[8],
                pf: v[9],
                half: v[10],
                reductions: v[11],
                lifted: v[12],
                mutations: v[13],
                fresh: v[14],
                div: v[15],
            };
            self.high = v[16] as usize;
            self.merit = v[17] as usize;
            self.recent.copy_from_slice(&v[18..274]);
            self.current = v[274..].iter().map(|&x| x as usize).collect();
            assert_eq!(self.c.rejected, self.paths << 15);
            assert_eq!(self.paths, self.st.mutations + self.st.fresh);
        }
        fn snapshot(&self) {
            write_atomic(&format!("{}.state", self.prefix), &self.data());
            println!(
                "{} paths={} reps={} checks={} masks={} best={} {:?}",
                now(),
                self.paths,
                self.c.samples,
                self.c.shifts,
                self.c.rejected,
                self.high,
                self.st
            )
        }
    }
    fn small(m: usize, out: &str) {
        assert!([4, 8, 12].contains(&m));
        fn go(
            m: usize,
            out: &str,
            v: &mut Vec<usize>,
            unused: u32,
            counts: &mut [u8; 17],
            stats: &mut [u64; 5],
        ) {
            if unused == 0 {
                let p = Path::new(v.clone());
                stats[0] += 1;
                let b = screen(v, &p, &mut Stats::default(), true);
                let actual = b.and_then(|b| p.solve_action(&mut Counts::default(), b, 1, true));
                let mut valid = false;
                for k in 0..1 << p.bits {
                    stats[1] += 1;
                    let f = p.l.mate(p.l.choices(k));
                    let base = bad(&f, m);
                    let t = action_bad(&f, m, true);
                    stats[2] += base.is_empty() as u64;
                    if t.is_empty() {
                        valid = true;
                        stats[3] += 1;
                        if !base.is_empty() {
                            stats[4] += 1
                        }
                        if !out.is_empty() && (stats[3] == 1 || (!base.is_empty() && stats[4] == 1))
                        {
                            write_atomic(out, &encode(&p, v, k, m - 1, true))
                        }
                    }
                }
                assert_eq!(valid, actual.is_some());
                return;
            }
            let x = *v.last().unwrap();
            let mut rem = unused;
            while rem != 0 {
                let y = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                let d = distance(x, y, m);
                if counts[d] == 0 {
                    continue;
                }
                v.push(y);
                counts[d] -= 1;
                go(m, out, v, unused ^ (1 << y), counts, stats);
                counts[d] += 1;
                v.pop();
            }
        }
        let mut counts = [2; 17];
        counts[m / 2] = 1;
        let mut stats = [0; 5];
        go(m, out, &mut vec![0], bits(m) - 1, &mut counts, &mut stats);
        println!(
            "m={m} paths={} normalized_lifts={} ordinary={} swapped={} swapped_only={}",
            stats[0], stats[1], stats[2], stats[3], stats[4]
        );
    }
    pub(super) fn search() {
        let v = std::env::args().collect::<Vec<_>>();
        if v.get(1).map(|s| s.as_str()) == Some("small") {
            small(v[2].parse().unwrap(), &v[3]);
            return;
        }
        assert_eq!(
            v.len(),
            6,
            "terrace seed prefix deadline_unix path_limit_or_0 mode(0=base/1=screen/2=guided/3=pole swap guided)"
        );
        let n = |i: usize| v[i].parse::<u64>().unwrap();
        assert!(n(5) <= 3);
        let mut u = Run::new(n(1), n(5) as usize, v[2].clone());
        let end = n(3);
        let limit = n(4);
        if let Ok(s) = std::fs::read_to_string(format!("{}.state", u.prefix)) {
            u.restore(&s)
        }
        let mut last = now();
        while now() < end && (limit == 0 || u.paths < limit) {
            if u.tick() {
                println!("perfect lift on path {}", u.paths);
                return;
            }
            if now() >= last + 60 {
                u.snapshot();
                last = now();
                if std::path::Path::new(&format!("{}.stop", u.prefix)).exists() {
                    break;
                }
            }
        }
        u.snapshot()
    }
    #[cfg(test)]
    mod extra {
        use super::*;
        #[test]
        fn affine_pfaffian_vs_cycles() {
            let mut r = Rng(119);
            for m in (4..=32).step_by(2) {
                for _ in 0..8 {
                    let v = sample(m, &mut r);
                    let p = Path::new(v.clone());
                    let mut st = Stats::default();
                    let b = screen(&v, &p, &mut st, false);
                    for _ in 0..16 {
                        let mask = uniform(&mut r, 1 << p.bits) as u32;
                        let w = (2 * mask + 1) as u16;
                        let fail = bad(&p.l.mate(p.l.choices(mask)), m);
                        if fail.is_empty() {
                            assert!(b.unwrap().iter().all(|&x| (x & w).count_ones() % 2 == 0))
                        }
                        for d in 1..=m / 2 {
                            let (c, t) = matrices(&v, &p, d);
                            let valid = !fail.contains(&d) && !fail.contains(&(m - d));
                            let a = alt(&c, &t, m, false);
                            assert_eq!(nonsingular(a.concrete(w), m), valid);
                            if valid {
                                assert!(a.possible(&[0; 16]))
                            }
                            if 2 * d == m && m % 4 == 0 {
                                let h = alt(&c, &t, m, true);
                                assert_eq!(nonsingular(h.concrete(w), m / 2), valid);
                            }
                        }
                    }
                }
            }
        }
        #[test]
        fn compare_full_elimination() {
            let mut r = Rng(7733);
            for m in (4..=20).step_by(2).chain([32]) {
                for _ in 0..16 {
                    let v = sample(m, &mut r);
                    let p = Path::new(v.clone());
                    let answer = screen(&v, &p, &mut Stats::default(), false)
                        .and_then(|b| p.solve_from(&mut Counts::default(), b, m / 2));
                    assert_eq!(answer.is_some(), p.solve(&mut Counts::default()).is_some())
                }
            }
        }
        #[test]
        fn matching_counterexample() {
            let mut g = [0; 32];
            for i in 0..6 {
                g[i] = (7 << (3 * (i / 3))) ^ (1 << i)
            }
            assert!(!matching(&g, 63, &mut 1024));
            g[2] |= 1 << 3;
            g[3] |= 1 << 2;
            assert!(matching(&g, 63, &mut 1024))
        }
        #[test]
        fn twist_full_comparison() {
            small(4, "");
            small(8, "");
            let mut r = Rng(239);
            for m in [12, 16, 32] {
                for _ in 0..8 {
                    let v = sample(m, &mut r);
                    let p = Path::new(v.clone());
                    let b = screen(&v, &p, &mut Stats::default(), true);
                    let got = b.and_then(|b| p.solve_action(&mut Counts::default(), b, 1, true));
                    let want = (0..1 << p.bits)
                        .any(|k| action_bad(&p.l.mate(p.l.choices(k)), m, true).is_empty());
                    assert_eq!(want, got.is_some());
                }
            }
        }
        #[test]
        fn replay() {
            let mut a = Run::new(978, 2, String::new());
            for _ in 0..10 {
                assert!(!a.tick())
            }
            let mut b = Run::new(978, 2, String::new());
            b.restore(&a.data());
            for _ in 0..12 {
                assert!(!a.tick());
                assert!(!b.tick())
            }
            assert_eq!(a.data(), b.data());
        }
    }
}
fn main() {
    engine::search()
}
