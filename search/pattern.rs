// Enumerate exactly k changed pairs relative to the patterned starter.
// rustc --edition=2021 -O search/pattern.rs -o runs/pattern.exe
mod common;
use common::*;
use std::env;
use std::time::Instant;
struct Search {
    q: usize,
    m: [u8; 130],
    prefix: String,
    hist: [u64; 33],
    best: usize,
    nodes: u64,
    counts: [u64; 3],
    maps: Vec<[[u32; 256]; 4]>,
    required: Vec<u32>,
    masks: [u128; 33],
    seed: [u8; 130],
    vertices: [u128; 33],
    differences: [u128; 33],
    repair: bool,
    paths: Vec<Vec<u32>>,
    exclude: [u128; 65],
    classes: Vec<Vec<u32>>,
}
impl Search {
    fn new(q: usize, prefix: String) -> Self {
        assert!(q >= 3 && q <= 65 && q % 2 == 1);
        let mut maps = Vec::new();
        for a in 2..=q / 2 {
            if gcd(a, q) != 1 {
                continue;
            }
            let mut t = [[0u32; 256]; 4];
            for i in 0..q / 2 {
                for b in 1..256 {
                    if b & (1 << (i % 8)) != 0 {
                        t[i / 8][b] |= 1 << (norm(a * (i + 1), q) - 1)
                    }
                }
            }
            maps.push(t);
        }
        let mut required = Vec::new();
        for p in 2..q {
            if q % p == 0 {
                for i in 0..=p / 2 {
                    let mut mask = 0;
                    for a in 1..=q / 2 {
                        if norm(a, p) == i {
                            mask |= 1 << (a - 1)
                        }
                    }
                    required.push(mask);
                }
            }
        }
        let mut masks = [0; 33];
        for a in 1..=q / 2 {
            masks[a] = (1u128 << a) | (1u128 << (q - a))
        }
        let mut differences = [0; 33];
        for i in 1..=q / 2 {
            differences[i] = masks[norm(2 * i, q)]
        }
        Self {
            seed: pattern(q),
            vertices: masks,
            differences,
            repair: false,
            paths: vec![],
            exclude: [0; 65],
            classes: vec![],
            q,
            m: pattern(q),
            prefix,
            hist: [0; 33],
            best: 0,
            nodes: 0,
            counts: [0; 3],
            maps,
            required,
            masks,
        }
    }
    // Split the original pairs {x,-x} by their residue modulo p, up to sign.
    // For prime q the empty list simply leaves the full search enabled.
    fn prepare_light(&mut self) {
        assert!(!self.repair && self.paths.is_empty());
        for p in 2..self.q {
            if self.q % p != 0 {
                continue;
            }
            let mut groups = vec![0u32; p / 2 + 1];
            for i in 1..=self.q / 2 {
                groups[norm(i, p)] |= 1 << (i - 1);
            }
            self.classes.push(groups);
        }
    }
    fn light_filter(&mut self, s: u32) -> bool {
        for classes in &self.classes {
            let mut light = 0u128;
            let mut n = 0;
            for &g in &classes[1..] {
                let hits = g & s;
                if hits.is_power_of_two() {
                    light |= self.masks[hits.trailing_zeros() as usize + 1];
                    n += 1;
                }
            }
            // Each light endpoint consumes a distinct new edge. The remaining
            // classes must be joined by edges disjoint from all light endpoints.
            let zero = (s & classes[0]).count_ones();
            if s.count_ones() < n + zero + classes.len() as u32 - 1 {
                return false;
            }
            let mut rem = light;
            while rem != 0 {
                let x = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                self.exclude[x] |= light;
            }
        }
        true
    }
    fn reflection_reps(&mut self, v: u128, dif: u128) {
        let q = self.q;
        let (mut rem, mut x, mut domain, mut n) = (v, 0, 0u128, 100);
        while rem != 0 {
            let a = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if a > q / 2 {
                break;
            }
            let ys = v & ((dif << a) | (dif >> (q - a))) & !(1u128 << (q - a)) & !self.exclude[a];
            let w = ys.count_ones();
            if w < 2 {
                return;
            }
            if w < n {
                n = w;
                x = a;
                domain = ys;
            }
        }
        // Reflection sends (mate(x), -mate(-x)) to its transpose. A fixed
        // pair of choices would repeat a difference. Keep just the upper triangle.
        let v = v ^ self.masks[x];
        while domain != 0 {
            let y = domain.trailing_zeros() as usize;
            domain &= domain - 1;
            let first = self.masks[norm(x.abs_diff(y), q)];
            pair(&mut self.m, q, x, y);
            let mut others = domain & !(1u128 << (q - y));
            while others != 0 {
                let z = others.trailing_zeros() as usize;
                others &= others - 1;
                let second = self.masks[norm(x.abs_diff(z), q)];
                if second == first {
                    continue;
                }
                pair(&mut self.m, q, q - x, q - z);
                self.rec(v ^ (1u128 << y) ^ (1u128 << (q - z)), dif ^ first ^ second);
            }
        }
    }
    fn use_translation(&mut self) {
        assert_eq!(self.q, 65);
        self.repair = true;
        self.maps.clear();
        let values = include_str!("../results/k66_translation28.mates.txt")
            .split_whitespace()
            .map(|x| x.parse::<u8>().unwrap())
            .collect::<Vec<_>>();
        self.seed[1..65].copy_from_slice(&values);
        self.seed[66..130].copy_from_slice(&values);
        check(&self.seed, 65);
        assert_eq!(score(&self.seed, 65), 28);
        for x in 1..65 {
            let y = self.seed[x] as usize;
            let i = norm(x.abs_diff(y), 65);
            self.vertices[i] = (1u128 << x) | (1u128 << y);
            self.differences[i] = self.masks[i];
        }
        // Each component of a disconnected pair must lose an edge. The
        // edges incident to infinity are fixed in our normalization.
        self.required.clear();
        let mate = |x: usize, d: usize| {
            if x == 65 {
                d
            } else if x == d {
                65
            } else {
                (self.seed[(x + 65 - d) % 65] as usize + d) % 65
            }
        };
        for d in 1..=32 {
            let mut unseen = (1u128 << 66) - 1;
            let mut components = Vec::new();
            while unseen != 0 {
                let start = unseen.trailing_zeros() as usize;
                let mut x = start;
                let mut support = 0u32;
                loop {
                    for shift in [0, d] {
                        assert_ne!(unseen >> x & 1, 0);
                        unseen ^= 1u128 << x;
                        let y = mate(x, shift);
                        if x != 65 && y != 65 {
                            support |= 1u32 << (norm(x.abs_diff(y), 65) - 1);
                        }
                        x = y;
                    }
                    if x == start {
                        break;
                    }
                }
                assert_ne!(support, 0);
                components.push(support);
            }
            if components.len() > 1 {
                self.required.extend(components);
            }
        }
        self.required.sort_by_key(|s| s.count_ones());
        assert_eq!(self.required.len(), 9);
    }
    fn use_witness(&mut self) {
        assert_eq!(self.q, 65);
        self.repair = true;
        let raw = include_str!("../results/k66_orbit16.mates.txt");
        let values = raw
            .split_whitespace()
            .map(|x| x.parse::<u8>().unwrap())
            .collect::<Vec<_>>();
        self.seed[1..65].copy_from_slice(&values);
        self.seed[66..130].copy_from_slice(&values);
        check(&self.seed, 65);
        self.maps.clear();
        // Index edges by their unordered differences. Multipliers 16 and 61
        // preserve this particular seed, so their support images are equivalent.
        for u in [16, 61] {
            let mut t = [[0u32; 256]; 4];
            for i in 0..32 {
                for b in 1..256 {
                    if b >> (i % 8) & 1 == 1 {
                        t[i / 8][b] |= 1 << (norm(u * (i + 1), 65) - 1)
                    }
                }
            }
            self.maps.push(t);
        }
        for x in 1..65 {
            let y = self.seed[x] as usize;
            let i = norm(x.abs_diff(y), 65);
            self.vertices[i] = (1u128 << x) | (1u128 << y);
            self.differences[i] = self.masks[i];
            assert_eq!(self.seed[(16 * x) % 65] as usize, (16 * y) % 65);
        }
        self.required = vec![(1 << 12) | (1 << 25)];
    }
    // If x and y are already joined by a short alternating path starting
    // and ending in the translated factor, inserting {x,y} would close it.
    // Save the set of old labels required by each such path. A path survives
    // exactly when none of its labels belongs to the replacement support.
    fn prepare_paths(&mut self) {
        let q = self.q;
        let mut label = [0u32; 66];
        let mut diff = [0u32; 65];
        for i in 1..=q / 2 {
            for x in 1..q {
                if self.vertices[i] >> x & 1 == 1 {
                    label[x] = 1 << (i - 1)
                }
                if self.differences[i] >> x & 1 == 1 {
                    diff[x] = 1 << (i - 1)
                }
            }
        }
        let mate = |x: usize| {
            if x == q {
                0
            } else if x == 0 {
                q
            } else {
                self.seed[x] as usize
            }
        };
        let tr = |x: usize, d: usize| if x == q { q } else { (x + d) % q };
        self.paths = vec![Vec::new(); 65 * 65];
        for x in 1..q {
            for d in 1..q {
                let (mut cur, mut used) = (x, 0u32);
                for _ in 0..6.min(q / 2) {
                    let z = tr(cur, q - d);
                    used |= label[z];
                    let y = tr(mate(z), d);
                    if x < y
                        && y < q
                        && y != mate(x)
                        && (used & (label[x] | label[y] | diff[y - x])) == 0
                    {
                        let paths = &mut self.paths[65 * x + y];
                        if !paths.iter().any(|&w| used & w == w) {
                            paths.push(used)
                        }
                    }
                    used |= label[y];
                    cur = mate(y);
                    if cur == x {
                        break;
                    }
                }
            }
        }
        for p in &mut self.paths {
            p.sort_by_key(|z| z.count_ones())
        }
    }
    fn process(&mut self, s: u32) {
        self.counts[0] += 1;
        if !self.required.iter().all(|&r| s & r != 0) {
            return;
        }
        self.counts[1] += 1;
        let [a, b, c, d] = s.to_le_bytes().map(|x| x as usize);
        for t in &self.maps {
            if t[0][a] | t[1][b] | t[2][c] | t[3][d] < s {
                return;
            }
        }
        self.counts[2] += 1;
        self.m = self.seed;
        let (mut v, mut dif) = (0, 0);
        let mut rem = s;
        while rem != 0 {
            let i = rem.trailing_zeros() as usize + 1;
            rem &= rem - 1;
            v |= self.vertices[i];
            dif |= self.differences[i];
        }
        self.exclude.fill(0);
        if !self.classes.is_empty() {
            if self.light_filter(s) {
                self.reflection_reps(v, dif)
            }
            return;
        }
        if !self.paths.is_empty() {
            let mut a = v;
            while a != 0 {
                let x = a.trailing_zeros() as usize;
                a &= a - 1;
                let mut ys = a & ((dif << x) | (dif >> (self.q - x))) & !(1u128 << self.seed[x]);
                while ys != 0 {
                    let y = ys.trailing_zeros() as usize;
                    ys &= ys - 1;
                    if self.paths[65 * x + y].iter().any(|&w| w & s == 0) {
                        self.exclude[x] |= 1 << y;
                        self.exclude[y] |= 1 << x;
                    }
                }
            }
        }
        self.rec(v, dif)
    }
    fn rec(&mut self, v: u128, dif: u128) {
        self.nodes += 1;
        if v == 0 {
            let good = score(&self.m, self.q);
            self.hist[good] += 1;
            if good > self.best || self.hist.iter().sum::<u64>() == 1 {
                check(&self.m, self.q);
                self.best = good;
                let data = candidate(&self.m, self.q);
                println!("{} best={} {}", now(), good, data.trim());
                save(&format!("{}.best.json", self.prefix), &data);
            }
            return;
        }
        let q = self.q;
        let (mut avail, mut x, mut opts, mut n) = (v, 0, 0, 100);
        while avail != 0 {
            let a = avail.trailing_zeros() as usize;
            avail &= avail - 1;
            let ys =
                v & ((dif << a) | (dif >> (q - a))) & !(1u128 << self.seed[a]) & !self.exclude[a];
            let w = ys.count_ones();
            if w == 0 {
                return;
            }
            if w < n {
                n = w;
                x = a;
                opts = ys;
                if n == 1 {
                    break;
                }
            }
        }
        while opts != 0 {
            let y = opts.trailing_zeros() as usize;
            opts &= opts - 1;
            pair(&mut self.m, q, x, y);
            self.rec(
                v ^ (1u128 << x) ^ (1u128 << y),
                dif ^ self.masks[norm(x.abs_diff(y), q)],
            );
        }
    }
}
fn next(s: u64) -> u64 {
    let c = s & s.wrapping_neg();
    let r = s + c;
    r | (((r ^ s) >> 2) >> c.trailing_zeros())
}
fn main() {
    let args = env::args().collect::<Vec<_>>();
    assert_eq!(
        args.len(),
        if matches!(
            args.last().map(String::as_str),
            Some("repair" | "filtered" | "repair-filtered" | "translation-filtered" | "light" | "light-reverse")
        ) {
            8
        } else {
            7
        },
        "pattern q k shard shards prefix deadline_unix_or_0 [repair|filtered|repair-filtered|translation-filtered|light|light-reverse]"
    );
    let get = |i: usize| args[i].parse::<u64>().unwrap();
    let (q, k, shard, shards, prefix, deadline) =
        (get(1) as usize, get(2), get(3), get(4), &args[5], get(6));
    assert!(k > 0 && k <= q as u64 / 2 && shard < shards);
    let mut s = Search::new(q, prefix.clone());
    if args.len() == 8 && args[7].starts_with("repair") {
        s.use_witness()
    }
    if args.len() == 8 && args[7] == "translation-filtered" {
        s.use_translation()
    }
    if args.len() == 8 && args[7].ends_with("filtered") {
        s.prepare_paths()
    }
    let light = args.len() == 8 && args[7].starts_with("light");
    let reverse = light && args[7] == "light-reverse";
    if light {
        s.prepare_light()
    }
    let file = if !s.paths.is_empty() || light {
        format!("{prefix}.{}", args[7])
    } else if s.repair {
        format!("{prefix}.repair")
    } else {
        format!("{prefix}.state")
    };
    let weight = if reverse { q as u64 / 2 - k } else { k };
    assert!(weight > 0, "reverse requires at least one unchanged pair");
    let mut mask = (1u64 << weight) - 1;
    let mut rank = 0;
    let limit = 1u64 << (q / 2);
    if let Ok(data) = std::fs::read_to_string(&file) {
        let z = data
            .split_whitespace()
            .map(|w| w.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(&z[0..4], &[q as u64, k, shard, shards]);
        mask = z[4];
        rank = z[5];
        s.nodes = z[6];
        s.best = z[7] as usize;
        s.counts.copy_from_slice(&z[8..11]);
        s.hist.copy_from_slice(&z[11..]);
    }
    let begin = Instant::now();
    let mut prev = now();
    println!(
        "{} start q={q} k={k} shard={shard}/{shards} resume_rank={rank}",
        now()
    );
    loop {
        if mask < limit && (deadline == 0 || now() < deadline) {
            for _ in 0..16384 {
                if rank % shards == shard {
                    let support = if reverse { (limit - 1) ^ mask } else { mask };
                    s.process(support as u32)
                }
                rank += 1;
                mask = next(mask);
                if mask >= limit {
                    break;
                }
            }
        }
        let t = now();
        let finished = mask >= limit;
        let stop = finished || (deadline != 0 && t >= deadline);
        if stop || t >= prev + 30 {
            let mut z = vec![
                q as u64,
                k,
                shard,
                shards,
                mask,
                rank,
                s.nodes,
                s.best as u64,
            ];
            z.extend(s.counts);
            z.extend(s.hist);
            save(
                &file,
                &z.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(" "),
            );
            println!("{t} seconds={:.2} rank={rank} masks={:?} nodes={} scored={} best={} complete={finished}",begin.elapsed().as_secs_f64(),s.counts,s.nodes,s.hist.iter().sum::<u64>(),s.best);
            prev = t;
        }
        if stop {
            break;
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn path_filter_preserves_all_perfect_leaves() {
        for q in [7, 9, 11, 13, 15, 17] {
            let mut s = Search::new(q, String::new());
            s.maps.clear();
            s.required.clear();
            s.best = 33;
            s.hist[0] = 1;
            for i in 0..1 << (q / 2) {
                s.process(i)
            }
            let expected = s.hist[q / 2];
            s.hist = [0; 33];
            s.hist[0] = 1;
            s.prepare_paths();
            for i in 0..1 << (q / 2) {
                s.process(i)
            }
            assert_eq!(expected, s.hist[q / 2], "q={q}");
        }
    }
    #[test]
    fn light_and_reflection() {
        for q in [9, 15, 21] {
            let mut plain = Search::new(q, String::new());
            let mut light = Search::new(q, String::new());
            light.prepare_light();
            plain.maps.clear();
            light.maps.clear();
            for s in 1..(1u32 << (q / 2)) {
                for run in [&mut plain, &mut light] {
                    run.best = 33;
                    run.hist = [0; 33];
                    run.hist[0] = 1;
                    run.process(s);
                }
                assert_eq!(plain.hist[q / 2], 2 * light.hist[q / 2], "q={q}, s={s}");
            }
        }
    }
    #[test]
    fn translation_supports() {
        let mut s = Search::new(65, String::new());
        s.use_translation();
        assert!(s.maps.is_empty());
        assert_eq!(s.vertices.iter().fold(0, |x, y| x | y), (1u128 << 65) - 2);
        assert_eq!(s.differences, s.masks);
        assert_eq!(
            (1..=32)
                .filter(|&d| length(&s.seed, 65, d) != 66)
                .collect::<Vec<_>>(),
            [7, 23, 28, 29]
        );
    }
    #[test]
    fn witness_supports() {
        let mut s = Search::new(65, String::new());
        s.use_witness();
        assert_eq!(score(&s.seed, 65), 30);
        assert_eq!(s.vertices[13], (1 << 26) | (1 << 39));
        assert_eq!(s.vertices[26], (1 << 13) | (1 << 52));
        assert_eq!(s.vertices.iter().fold(0, |x, y| x | y), (1u128 << 65) - 2);
        assert_eq!(s.differences, s.masks);
        // Directly enumerate every three-edge replacement as a cross-check.
        s.best = 33;
        s.hist[0] = 1;
        s.maps.clear();
        let mut brute = [0u64; 33];
        brute[0] = 1;
        for i in 1..=30 {
            for j in i + 1..=31 {
                for k in j + 1..=32 {
                    let mask = (1 << (i - 1)) | (1 << (j - 1)) | (1 << (k - 1));
                    s.process(mask);
                    if mask & s.required[0] == 0 {
                        continue;
                    }
                    let v = s.vertices[i] | s.vertices[j] | s.vertices[k];
                    let ids = (1..65).filter(|x| v >> x & 1 != 0).collect::<Vec<_>>();
                    for b in 1..6 {
                        for c in 1..6 {
                            if c == b {
                                continue;
                            }
                            // Pick the least unused index for the second edge.
                            let a = (1..6).find(|&l| l != b).unwrap();
                            if c <= a {
                                continue;
                            }
                            let rem = (1..6)
                                .filter(|&l| l != b && l != a && l != c)
                                .collect::<Vec<_>>();
                            let mut m = s.seed;
                            let mut changed = 0;
                            for (x, y) in [
                                (ids[0], ids[b]),
                                (ids[a], ids[c]),
                                (ids[rem[0]], ids[rem[1]]),
                            ] {
                                if s.seed[x] as usize != y {
                                    changed |= 1 << (norm(x.abs_diff(y), 65) - 1)
                                }
                                pair(&mut m, 65, x, y);
                            }
                            if changed == mask {
                                brute[score(&m, 65)] += 1
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(s.hist, brute);
    }
    #[test]
    fn rotations() {
        for q in (3..=65).step_by(2) {
            let m = pattern(q);
            check(&m, q);
            for d in 1..=q / 2 {
                assert_eq!(length(&m, q, d), 1 + q / gcd(q, d))
            }
        }
    }
    #[test]
    fn all_supports() {
        for q in [7, 9, 11, 13, 15] {
            let mut s = Search::new(q, String::new());
            s.maps.clear();
            s.required.clear();
            s.best = 33;
            s.hist[0] = 1;
            for i in 0..1 << (q / 2) {
                s.process(i)
            }
            let count = s.hist.iter().sum::<u64>() - 1;
            let mut hist = [0u64; 33];
            fn brute(q: usize, m: &mut [u8; 130], v: u64, d: u64, h: &mut [u64; 33]) {
                if v == 0 {
                    h[score(m, q)] += 1;
                    return;
                }
                let x = v.trailing_zeros() as usize;
                for y in x + 1..q {
                    let diff = 1 << norm(y - x, q);
                    if v >> y & 1 != 0 && d & diff == 0 {
                        pair(m, q, x, y);
                        brute(q, m, v ^ (1 << x) ^ (1 << y), d | diff, h)
                    }
                }
            }
            brute(q, &mut pattern(q), (1 << q) - 2, 0, &mut hist);
            s.hist[0] -= 1;
            assert_eq!(s.hist, hist, "q={q} count={count}");
            let expect = s.hist[q / 2];
            s.required = Search::new(q, String::new()).required;
            s.hist = [0; 33];
            s.hist[0] = 1;
            for i in 0..1 << (q / 2) {
                s.process(i)
            }
            assert_eq!(s.hist[q / 2], expect)
        }
    }
}
