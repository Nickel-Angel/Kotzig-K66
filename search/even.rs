//! Cyclic even starters on Z_(2m), plus two fixed poles (6 <= order <= 66).
//! See notes/literature.md for the projection and lift proof.
use std::{
    env, fs,
    io::Write,
    path::Path,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

pub(crate) fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
pub(crate) fn write_atomic(path: &str, text: &str) {
    let tmp = format!("{path}.tmp");
    fs::write(&tmp, text).unwrap();
    for _ in 0..20 {
        if fs::rename(&tmp, path).is_ok() {
            return;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    fs::rename(&tmp, path).unwrap();
}

// SplitMix64. A checkpoint records the entire state, not just the initial seed.
pub(crate) struct Rng(pub(crate) u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
}
fn dist(m: usize, x: usize, y: usize) -> usize {
    let d = x.abs_diff(y);
    d.min(m - d)
}
pub(crate) fn walecki(m: usize) -> Vec<usize> {
    (0..m)
        .map(|i| if i % 2 == 0 { i / 2 } else { m - (i + 1) / 2 })
        .collect()
}
fn remaining(m: usize) -> [u8; 17] {
    let mut counts = [0; 17];
    for d in 1..m {
        counts[dist(m, 0, d)] += 1;
    }
    counts
}
fn dfs(
    path: &mut [usize],
    k: usize,
    unused: u64,
    counts: &mut [u8; 17],
    rng: &mut Rng,
    budget: &mut usize,
) -> bool {
    if unused == 0 {
        return true;
    }
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    let m = path.len();
    let x = path[k - 1];
    let r = unused | (1 << x);
    // Any remaining edge has both endpoints in r. Count available edges in
    // the distance-d circulant, dividing by two for the antipodal matching.
    for d in 1..=m / 2 {
        if counts[d] != 0 {
            let shifted = (r >> d) | (r << (m - d));
            if (shifted & r).count_ones() < u32::from(counts[d]) * (1 + (2 * d == m) as u32) {
                return false;
            }
        }
    }
    let mut moves = [0; 32];
    let mut len = 0;
    let mut v = unused;
    while v != 0 {
        let y = v.trailing_zeros() as usize;
        v &= v - 1;
        if counts[dist(m, x, y)] > 0 {
            moves[len] = y;
            len += 1;
        }
    }
    while len > 0 && *budget > 0 {
        let i = rng.next() as usize % len;
        let y = moves[i];
        len -= 1;
        moves[i] = moves[len];
        let d = dist(m, x, y);
        counts[d] -= 1;
        path[k] = y;
        if dfs(path, k + 1, unused ^ (1 << y), counts, rng, budget) {
            return true;
        }
        counts[d] += 1;
    }
    false
}
pub(crate) fn sample(m: usize, rng: &mut Rng) -> Vec<usize> {
    let mut path = vec![0; m];
    loop {
        let mut counts = remaining(m);
        if dfs(&mut path, 1, (1 << m) - 2, &mut counts, rng, &mut 4096) {
            return path;
        }
    }
}

type Mate = [u8; 66];
fn connect(f: &mut Mate, x: usize, y: usize) {
    f[x] = y as u8;
    f[y] = x as u8;
}

pub(crate) struct Lifts {
    path: Vec<usize>,
    // Sheet of the end of edge i is a constant XOR a linear form in lift bits.
    constant: u32,
    columns: [u32; 16],
    bits: usize,
}
impl Lifts {
    pub(crate) fn new(path: Vec<usize>) -> Self {
        let m = path.len();
        assert!((2..=32).contains(&m));
        let mut seq = path.clone();
        seq.sort_unstable();
        assert!(path[0] == 0 && seq == (0..m).collect::<Vec<_>>());
        // Multiplication by 1+m toggles odd distances when m is even.
        let skip = (m > 2 && m % 2 == 0) as usize;
        let mut counts = remaining(m);
        let mut out = Self {
            path,
            constant: 0,
            columns: [0; 16],
            bits: m / 2 - skip,
        };
        let mut sheet = 1; // 0 is incident to A, m is free.
        let mut form = 0u32;
        for i in 0..m - 1 {
            let a = out.path[i];
            let b = out.path[i + 1];
            let d = dist(m, a, b);
            assert!(counts[d] > 0);
            // Carry if the two lower representatives differ by more than m/2.
            // For repeated d, assign complementary high/low choices.
            sheet ^= ((a.abs_diff(b) > m / 2) ^ (counts[d] == 1 && 2 * d != m)) as u32;
            if d > skip {
                form ^= 1 << (d - 1 - skip);
            }
            counts[d] -= 1;
            out.constant |= sheet << i;
            for j in 0..out.bits {
                out.columns[j] |= ((form >> j) & 1) << i;
            }
            sheet ^= 1;
        }
        assert_eq!(counts, [0; 17]);
        out
    }
    pub(crate) fn choices(&self, mask: u32) -> u32 {
        let mut v = self.constant;
        for j in 0..self.bits {
            if mask & (1 << j) != 0 {
                v ^= self.columns[j];
            }
        }
        v
    }
    pub(crate) fn mate(&self, choices: u32) -> Mate {
        let m = self.path.len();
        let mut f = [0; 66];
        connect(&mut f, 0, 2 * m);
        let mut x = m;
        for i in 0..m - 1 {
            let b = self.path[i + 1];
            let y = b + m * ((choices >> i) & 1) as usize;
            connect(&mut f, x, y);
            x = 2 * b + m - y;
        }
        connect(&mut f, x, 2 * m + 1);
        f
    }
    // K66 only. Encode x as 32+x (finite), 160 (A), 224 (B). Replicate
    // lookups at all offsets -31..31 so translations are byte arithmetic.
    fn table(&self, choices: u32, t: &mut [u8; 256]) {
        let mut x = 64usize;
        t[32] = 160;
        t[96] = 160;
        for i in 0..31 {
            let y = 32 + self.path[i + 1] + (((choices >> i) & 1) as usize) * 32;
            t[x] = y as u8;
            t[x ^ 64] = y as u8;
            t[y] = x as u8;
            t[y ^ 64] = x as u8;
            x = 32 + ((y - 32) ^ 32);
        }
        t[x] = 224;
        t[x ^ 64] = 224;
        t[128..192].fill(32);
        t[192..256].fill(x as u8);
    }
}
fn translate(x: usize, d: usize, q: usize) -> usize {
    if x < q {
        (x + d) % q
    } else {
        x
    }
}
fn hamilton(f: &Mate, d: usize, q: usize) -> bool {
    let mut x = q;
    for i in 1..=q / 2 + 1 {
        let y = translate(f[x] as usize, q - d, q);
        x = translate(f[y] as usize, d, q);
        if x == q {
            return i == q / 2 + 1;
        }
    }
    unreachable!("two matchings always form alternating cycles");
}
pub(crate) fn bad(f: &Mate, m: usize) -> Vec<usize> {
    (1..m).filter(|&d| !hamilton(f, d, 2 * m)).collect()
}

#[inline(always)]
fn batch<const N: usize>(t: &[u8; 256], base: u8) -> usize {
    let mut x = [160u8; N];
    let mut ok = [true; N];
    // For P=Fd o F0 the A-orbit has length half that of its alternating
    // cycle. Length 33 iff first return divides 33 but divides neither 3 nor 11.
    for limit in [3, 8, 22] {
        for _ in 0..limit {
            for j in 0..N {
                let d = base + j as u8;
                let y = t[x[j] as usize].wrapping_sub(d);
                x[j] = t[y as usize].wrapping_add(d);
            }
        }
        for j in 0..N {
            let at_a = x[j] & 192 == 128;
            ok[j] &= at_a == (limit == 22);
        }
    }
    ok.into_iter().map(usize::from).sum()
}

// Return None only if the candidate cannot reach the requested minimum.
fn fast(t: &[u8; 256], min_good: usize) -> Option<usize> {
    let mut good = batch::<8>(t, 1);
    if good + 23 < min_good {
        return None;
    }
    good += batch::<8>(t, 9);
    if good + 15 < min_good {
        return None;
    }
    good += batch::<8>(t, 17);
    if good + 7 < min_good {
        return None;
    }
    good += batch::<7>(t, 25);
    (good >= min_good).then_some(good)
}

fn factors(f: &Mate, m: usize) -> Vec<Vec<[usize; 2]>> {
    let q = m * 2;
    let mut rows = Vec::new();
    for d in 0..q {
        let mut row = Vec::new();
        for x in 0..q + 2 {
            let y = f[x] as usize;
            if x < y {
                row.push([translate(x, d, q), translate(y, d, q)]);
            }
        }
        rows.push(row);
    }
    let mut anchor = (0..m).map(|x| [x, x + m]).collect::<Vec<_>>();
    anchor.push([q, q + 1]);
    rows.push(anchor);
    rows
}
fn pairs(m: usize, good: usize) -> usize {
    3 * m + 2 * m * good
}
pub(crate) fn candidate(lifts: &Lifts, mask: u32, expected: usize) -> String {
    let m = lifts.path.len();
    let f = lifts.mate(lifts.choices(mask));
    let failures = bad(&f, m);
    assert_eq!(expected + failures.len(), m - 1);
    assert!(hamilton(&f, m, m * 2));
    let rows = factors(&f, m);
    format!("{{\"order\":{},\"family\":\"even\",\"path\":{:?},\"lift_mask\":{},\"good_pairs\":{},\"bad_shifts\":{:?},\"factors\":{:?}}}\n",
        2*m+2,lifts.path,mask,pairs(m,expected),failures,rows)
}

struct Settings {
    m: usize,
    seed: u64,
    prefix: String,
    until: u64,
    paths: u64,
    resume: bool,
}
impl Settings {
    fn parse() -> Self {
        let mut args = env::args().skip(1);
        let mut cfg = Self {
            m: 32,
            seed: 1,
            prefix: String::new(),
            until: 0,
            paths: 0,
            resume: false,
        };
        while let Some(k) = args.next() {
            if k == "--resume" {
                cfg.resume = true;
                continue;
            }
            let v = args.next().expect("missing option value");
            match k.as_str() {
                "--order" => {
                    let n: usize = v.parse().unwrap();
                    assert!(n % 2 == 0 && (6..=66).contains(&n));
                    cfg.m = (n - 2) / 2;
                }
                "--seed" => cfg.seed = v.parse().unwrap(),
                "--prefix" => cfg.prefix = v,
                "--until" => cfg.until = v.parse().unwrap(),
                "--paths" => cfg.paths = v.parse().unwrap(),
                _ => panic!("unknown option {k}"),
            }
        }
        assert!(!cfg.prefix.is_empty() && (cfg.until>0 || cfg.paths>0),
            "even --prefix runs/even0 --seed 661 [--order 66] (--until unix_seconds | --paths count) [--resume]");
        cfg
    }
}
struct State {
    rng: Rng,
    paths: u64,
    evaluated: u64,
    best: Option<usize>,
    best_mask: u32,
    best_path: Vec<usize>,
}
impl State {
    fn new(seed: u64) -> Self {
        Self {
            rng: Rng(seed),
            paths: 0,
            evaluated: 0,
            best: None,
            best_mask: 0,
            best_path: vec![],
        }
    }
    fn encode(&self, cfg: &Settings) -> String {
        let path = self
            .best_path
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(" ");
        format!(
            "even-v1 {} {} {} {} {} {} {} {}\n",
            cfg.m,
            cfg.seed,
            self.rng.0,
            self.paths,
            self.evaluated,
            self.best.map_or(0, |k| k + 1),
            self.best_mask,
            path
        )
    }
    fn decode(cfg: &Settings, text: &str) -> Self {
        let mut words = text.split_whitespace();
        assert_eq!(words.next(), Some("even-v1"));
        let data = words.map(|w| w.parse::<u64>().unwrap()).collect::<Vec<_>>();
        assert_eq!(data[0], cfg.m as u64);
        assert_eq!(data[1], cfg.seed);
        let best = (data[5] as usize).checked_sub(1);
        let best_path = data[7..].iter().map(|&n| n as usize).collect::<Vec<_>>();
        assert_eq!(best_path.len(), if best.is_some() { cfg.m } else { 0 });
        let state = Self {
            rng: Rng(data[2]),
            paths: data[3],
            evaluated: data[4],
            best,
            best_mask: data[6] as u32,
            best_path,
        };
        if let Some(k) = state.best {
            let lifts = Lifts::new(state.best_path.clone());
            assert!(state.best_mask < 1 << lifts.bits);
            let _ = candidate(&lifts, state.best_mask, k);
        }
        state
    }
    fn save(&self, cfg: &Settings) {
        write_atomic(&format!("{}.state", cfg.prefix), &self.encode(cfg));
        if let Some(k) = self.best {
            let lifts = Lifts::new(self.best_path.clone());
            write_atomic(
                &format!("{}.json", cfg.prefix),
                &candidate(&lifts, self.best_mask, k),
            );
        }
    }
    fn step(&mut self, m: usize) {
        let path = if self.paths == 0 {
            walecki(m)
        } else {
            sample(m, &mut self.rng)
        };
        let lifts = Lifts::new(path);
        let mut choices = lifts.constant;
        let mut t = [0; 256];
        for index in 0..1u32 << lifts.bits {
            if index > 0 {
                choices ^= lifts.columns[index.trailing_zeros() as usize];
            }
            let min_good = self.best.map_or(0, |k| k + 1);
            self.evaluated += 1;
            let score = if m == 32 {
                lifts.table(choices, &mut t);
                fast(&t, min_good)
            } else {
                let k = m - 1 - bad(&lifts.mate(choices), m).len();
                (k >= min_good).then_some(k)
            };
            if let Some(k) = score {
                self.best = Some(k);
                self.best_path = lifts.path.clone();
                self.best_mask = index ^ (index >> 1);
                if k == m - 1 {
                    break;
                }
            }
        }
        self.paths += 1;
    }
}
fn main() {
    let cfg = Settings::parse();
    let file = format!("{}.state", cfg.prefix);
    let mut state = if cfg.resume {
        State::decode(&cfg, &fs::read_to_string(&file).unwrap())
    } else {
        assert!(
            !Path::new(&file).exists() && !Path::new(&format!("{}.json", cfg.prefix)).exists(),
            "output already exists, use --resume or change --prefix"
        );
        State::new(cfg.seed)
    };
    let begin = Instant::now();
    let start = state.evaluated;
    let mut last = Instant::now();
    println!(
        "{} order={} seed={} until={} paths={} resume={}",
        now(),
        2 * cfg.m + 2,
        cfg.seed,
        cfg.until,
        cfg.paths,
        cfg.resume
    );
    loop {
        let best = state.best;
        let done = state.best == Some(cfg.m - 1)
            || (cfg.paths > 0 && state.paths >= cfg.paths)
            || (cfg.until > 0 && now() >= cfg.until);
        if !done {
            state.step(cfg.m);
        }
        if done || best != state.best || last.elapsed() >= Duration::from_secs(30) {
            state.save(&cfg);
            let dt = begin.elapsed().as_secs_f64();
            println!("{} seconds={dt:.2} paths={} evaluated={} speed={:.0}/s best_pairs={} solved={} stop={done}",
                now(),state.paths,state.evaluated,(state.evaluated-start) as f64/dt.max(0.001),
                state.best.map_or(0,|k|pairs(cfg.m,k)),state.best==Some(cfg.m-1));
            std::io::stdout().flush().unwrap();
            last = Instant::now();
        }
        if done {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent graph traversal over the fully expanded rows. No quotient
    // or symmetry reduction is used to count the Hamiltonian unions here.
    fn independently_count(f: &Mate, m: usize) -> usize {
        let n = 2 * m + 2;
        let rows = factors(f, m);
        let mut edges = vec![vec![false; n]; n];
        let mut perms = vec![];
        for row in &rows {
            let mut p = vec![n; n];
            assert_eq!(row.len(), m + 1);
            for &[x, y] in row {
                assert!(x != y && p[x] == n && p[y] == n && !edges[x][y]);
                p[x] = y;
                p[y] = x;
                edges[x][y] = true;
                edges[y][x] = true;
            }
            perms.push(p);
        }
        for x in 0..n {
            for y in 0..n {
                assert_eq!(edges[x][y], x != y);
            }
        }
        let mut good = 0;
        for i in 0..n - 1 {
            for j in i + 1..n - 1 {
                let mut seen = vec![false; n];
                let mut todo = vec![0];
                while let Some(x) = todo.pop() {
                    if seen[x] {
                        continue;
                    }
                    seen[x] = true;
                    todo.extend([perms[i][x], perms[j][x]]);
                }
                let all = seen.into_iter().all(|b| b);
                if j == 2 * m || j - i == m {
                    assert!(all);
                }
                good += all as usize;
            }
        }
        good
    }
    #[test]
    fn all_orders() {
        let mut rng = Rng(661);
        for m in 2..=32 {
            for p in [walecki(m), sample(m, &mut rng)] {
                let lifts = Lifts::new(p);
                for mask in [0, (1 << lifts.bits) - 1] {
                    let f = lifts.mate(lifts.choices(mask));
                    let good = m - 1 - bad(&f, m).len();
                    assert_eq!(independently_count(&f, m), pairs(m, good));
                }
            }
        }
    }
    #[test]
    fn compare_k66_fast_path() {
        let mut rng = Rng(2026);
        let mut t = [0; 256];
        for _ in 0..32 {
            let lifts = Lifts::new(sample(32, &mut rng));
            for _ in 0..256 {
                let z = lifts.choices(rng.next() as u32 & 32767);
                lifts.table(z, &mut t);
                let f = lifts.mate(z);
                let expected = 31 - bad(&f, 32).len();
                assert_eq!(fast(&t, 0), Some(expected));
                assert_eq!(fast(&t, expected), Some(expected));
                assert_eq!(fast(&t, expected + 1), None);
                for d in 1..32 {
                    assert_eq!(batch::<1>(&t, d), hamilton(&f, d as usize, 64) as usize);
                }
            }
        }
    }
    #[test]
    fn walecki8() {
        let mut s = State::new(1);
        s.step(3);
        assert_eq!(s.best, Some(2));
        let lifts = Lifts::new(s.best_path);
        assert_eq!(
            independently_count(&lifts.mate(lifts.choices(s.best_mask)), 3),
            21
        );
    }
    #[test]
    fn replay_checkpoint() {
        let cfg = Settings {
            m: 32,
            seed: 73,
            prefix: String::new(),
            until: 0,
            paths: 4,
            resume: false,
        };
        let mut initial = State::new(cfg.seed);
        initial.step(cfg.m);
        initial.step(cfg.m);
        let mut resumed = State::decode(&cfg, &initial.encode(&cfg));
        initial.step(cfg.m);
        resumed.step(cfg.m);
        assert_eq!(initial.evaluated, 3 * 32768);
        assert_eq!(initial.encode(&cfg), resumed.encode(&cfg));
    }
    #[test]
    fn pike_k56() {
        // Pike, arXiv:1810.08734v2 p. 3. Translate missing point 9 to zero.
        let mut f = [0; 66];
        for [a, b] in [
            [36, 17],
            [44, 12],
            [39, 45],
            [18, 35],
            [8, 50],
            [23, 15],
            [42, 32],
            [5, 46],
            [19, 49],
            [22, 37],
            [10, 6],
            [33, 30],
            [3, 41],
            [14, 21],
            [48, 43],
            [16, 52],
            [25, 34],
            [7, 38],
            [11, 31],
            [4, 2],
            [29, 28],
            [1, 27],
            [0, 40],
            [13, 24],
            [51, 26],
            [53, 20],
        ] {
            connect(&mut f, (a + 45) % 54, (b + 45) % 54);
        }
        connect(&mut f, 0, 54);
        connect(&mut f, 38, 55);
        assert_eq!(independently_count(&f, 27), 1485);
        let mut x = 27;
        let mut path = vec![0];
        for _ in 0..26 {
            let y = f[x] as usize;
            path.push(y % 27);
            x = (y + 27) % 54;
        }
        let lifts = Lifts::new(path);
        assert!((0..1 << lifts.bits).any(|b| lifts.mate(lifts.choices(b)) == f));
    }
}
