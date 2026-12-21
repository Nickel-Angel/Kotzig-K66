// Five unrestricted base factors for the translation subgroup 5 Z_q.
// Each finite edge orbit has ONE owner across the five rows. Its unsigned
// difference is allowed to appear zero, two, or more times within a row.
#[allow(dead_code)]
mod common;
use common::{now, save};
use std::cmp::Reverse;
use std::{env, fs};

const M: usize = 5;
const MAX: usize = 66;
const KINDS: usize = 5;
const VERSION: u64 = 2;
type Row = [u8; MAX];
type Base = [Row; M];
type Edge = (usize, usize);

#[derive(Clone, Copy)]
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
    fn pick(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
}

fn link(m: &mut Row, x: usize, y: usize) {
    m[x] = y as u8;
    m[y] = x as u8;
}

// Canonical orientation x -> x+d, 1 <= d <= q/2. The first component is
// invariant under translation, and the starting class distinguishes its M orbits.
fn orbit((x, y): Edge, q: usize) -> usize {
    let d = (y + q - x) % q;
    if d <= q / 2 {
        (d - 1) * M + x % M
    } else {
        (q - d - 1) * M + y % M
    }
}

fn translate(row: &Row, t: usize, q: usize) -> Row {
    let mut out = [0; MAX];
    for x in 0..q {
        let y = row[x] as usize;
        if x < y {
            link(&mut out, (x + t) % q, if y == q { q } else { (y + t) % q });
        }
    }
    out
}

fn cyclic(q: usize, seed: &[u8]) -> Base {
    let mut a = [0; MAX];
    link(&mut a, 0, q);
    a[1..q].copy_from_slice(seed);
    std::array::from_fn(|i| translate(&a, i, q))
}

fn start(q: usize, kind: usize) -> Base {
    if q == 65 && kind < 2 {
        let s = if kind == 0 {
            include_str!("../results/k66_orbit16.mates.txt")
        } else {
            include_str!("../results/k66_translation28.mates.txt")
        };
        cyclic(
            q,
            &s.split_whitespace()
                .map(|x| x.parse().unwrap())
                .collect::<Vec<u8>>(),
        )
    } else if q == 15 && kind == 0 {
        cyclic(q, &[3, 11, 1, 5, 4, 13, 10, 12, 14, 7, 2, 8, 6, 9])
    } else {
        cyclic(q, &(1..q as u8).rev().collect::<Vec<_>>())
    }
}

fn check(rows: &Base, q: usize) {
    let mut seen = [false; 160];
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row[q] as usize, i);
        for x in 0..=q {
            let y = row[x] as usize;
            assert!(y <= q && x != y && row[y] as usize == x);
            if x < y && y < q {
                let k = orbit((x, y), q);
                assert!(!seen[k]);
                seen[k] = true;
            }
        }
    }
    assert!(seen[..M * (q / 2)].iter().all(|&x| x));
}

fn repeats(rows: &Base, q: usize) -> [usize; M] {
    std::array::from_fn(|i| {
        let mut diff = 0u64;
        for x in 0..q {
            let y = rows[i][x] as usize;
            if x < y && y < q {
                diff |= 1 << (orbit((x, y), q) / M);
            }
        }
        q / 2 - diff.count_ones() as usize
    })
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Score {
    good: usize,
    extra: usize,
    outside: usize,
}
impl Score {
    fn key(self) -> (usize, Reverse<usize>, Reverse<usize>) {
        (self.good, Reverse(self.extra), Reverse(self.outside))
    }
    fn value(self, phase: u64) -> f64 {
        // Vary the weights for exploration. The reported record is always
        // ranked lexicographically by good pairs, cycle excess, then outside.
        let w = [0.50, 1.25, 0.12, 0.75][phase as usize % 4];
        self.good as f64 - w * self.extra as f64 - 0.009 * self.outside as f64
    }
    fn json(self) -> String {
        format!(
            "{{\"good\":{},\"extra\":{},\"outside\":{}}}",
            self.good, self.extra, self.outside
        )
    }
}

fn cycle(a: &Row, b: &Row, start: usize) -> u128 {
    let mut vertices = 0;
    let mut x = start;
    loop {
        let y = a[x] as usize;
        vertices |= (1u128 << x) | (1u128 << y);
        x = b[y] as usize;
        if x == start {
            return vertices;
        }
    }
}

fn score(rows: &Base, q: usize) -> Score {
    // Use ordered forward difference 1..floor(q/2) for each unordered pair
    // and translate the starting factor index into 0..4.
    let full = (1u128 << (q + 1)) - 1;
    let mut s = Score::default();
    for j in 1..M + q / 2 {
        let b = translate(&rows[j % M], j - j % M, q);
        for i in j.saturating_sub(q / 2)..M.min(j) {
            let a = &rows[i];
            let mut unseen = full;
            let mut longest = 0;
            let mut count = 0;
            while unseen != 0 {
                let c = cycle(a, &b, unseen.trailing_zeros() as usize);
                unseen &= !c;
                longest = longest.max(c.count_ones() as usize);
                count += 1;
            }
            s.good += usize::from(count == 1);
            s.extra += count - 1;
            s.outside += q + 1 - longest;
        }
    }
    s
}

// Hole x takes one endpoint of the missing orbit. If that displaces edge
// zw, the next two holes are y,w and the next missing orbit is that of zw.
// No untouched edge can be displaced twice during this repair.
fn close(
    row: &mut Row,
    q: usize,
    holes: Edge,
    want: usize,
    available: u128,
    depth: usize,
    tries: &mut usize,
    rng: &mut Rng,
) -> Option<u128> {
    if orbit(holes, q) == want {
        link(row, holes.0, holes.1);
        return Some(available);
    }
    if depth == 0 || *tries == 0 {
        return None;
    }
    *tries -= 1;
    let d = want / M + 1;
    let r = want % M;
    let mut ends = [holes.0, holes.1];
    if rng.pick(2) == 0 {
        ends.swap(0, 1);
    }
    for p in 0..2 {
        let x = ends[p];
        let y = ends[1 - p];
        let mut steps = [d, q - d];
        if d % M == 0 && rng.pick(2) == 0 {
            steps.swap(0, 1);
        }
        for h in steps {
            let z = (x + h) % q;
            if (if h == d { x } else { z }) % M != r || available & (1 << z) == 0 {
                continue;
            }
            let w = row[z] as usize;
            let before = row[x];
            link(row, x, z);
            if let Some(rest) = close(
                row,
                q,
                (y, w),
                orbit((z, w), q),
                available ^ (1 << z) ^ (1 << w),
                depth - 1,
                tries,
                rng,
            ) {
                return Some(rest);
            }
            row[x] = before;
            row[z] = w as u8;
        }
    }
    None
}

fn random_edge(row: &Row, q: usize, rng: &mut Rng) -> Edge {
    loop {
        let x = rng.pick(q);
        let y = row[x] as usize;
        if y != q {
            return (x, y);
        }
    }
}

fn same_shape(row: &Row, q: usize, (x, y): Edge, avoid: Edge, rng: &mut Rng) -> Option<Edge> {
    let offset = rng.pick(q / M);
    for k in 0..q / M {
        let a = x % M + M * ((k + offset) % (q / M));
        let b = row[a] as usize;
        if b < q && b % M == y % M && a != avoid.0 && a != avoid.1 {
            return Some((a, b));
        }
    }
    None
}

// Drop one or two old edges, then match their endpoints by quotient class
// to the incoming orbits. Those orbits are owned by a DIFFERENT row.
fn patch(
    row: &mut Row,
    q: usize,
    drop: &[Edge],
    incoming: &[Edge],
    depth: usize,
    rng: &mut Rng,
) -> bool {
    let mut endpoints = [0usize; 4];
    let mut unused = (1u128 << q) - 1;
    unused ^= 1 << row[q];
    for (k, &(x, y)) in drop.iter().enumerate() {
        endpoints[2 * k] = x;
        endpoints[2 * k + 1] = y;
        unused ^= (1 << x) | (1 << y);
    }
    let mut tries = 96;
    for (k, &(a, b)) in incoming.iter().enumerate() {
        for (z, phase) in [a % M, b % M].into_iter().enumerate() {
            let ix = 2 * k + z;
            let mut options = [0; 4];
            let mut cnt = 0;
            for j in ix..drop.len() * 2 {
                if endpoints[j] % M == phase {
                    options[cnt] = j;
                    cnt += 1;
                }
            }
            if cnt == 0 {
                return false;
            }
            endpoints.swap(ix, options[rng.pick(cnt)]);
        }
        let pair = (endpoints[2 * k], endpoints[2 * k + 1]);
        let Some(rem) = close(
            row,
            q,
            pair,
            orbit((a, b), q),
            unused,
            depth,
            &mut tries,
            rng,
        ) else {
            return false;
        };
        unused = rem;
    }
    true
}

fn propose(rows: &mut Base, q: usize, kind: usize, rng: &mut Rng) -> bool {
    let i = rng.pick(M);
    let j = (i + 1 + rng.pick(M - 1)) % M;
    if kind == 3 {
        // Exchange a whole alternating cycle between two developed factors,
        // and translate their changes through H. The cycle avoids infinity.
        let t = M * rng.pick(q / M);
        let mut b = translate(&rows[j], t, q);
        let mut rem = ((1u128 << (q + 1)) - 1) ^ cycle(&rows[i], &b, q);
        if rem == 0 {
            return false;
        }
        let mut chosen = 0;
        let mut n = 0;
        while rem != 0 {
            let c = cycle(&rows[i], &b, rem.trailing_zeros() as usize);
            rem ^= c;
            n += 1;
            if rng.pick(n) == 0 {
                chosen = c;
            }
        }
        while chosen != 0 {
            let x = chosen.trailing_zeros() as usize;
            std::mem::swap(&mut rows[i][x], &mut b[x]);
            chosen &= chosen - 1;
        }
        rows[j] = translate(&b, (q - t) % q, q);
        return true;
    }
    let none = (q, q);
    let e = random_edge(&rows[i], q, rng);
    let depth = 2 + rng.pick(7);
    if kind == 4 {
        // Refit a single row while keeping its *current* orbit set. After
        // an inter-row move that set need not contain every difference.
        // Pick two oriented edges starting in the same class, cross their
        // endpoints, then close both chains with their original orbit labels.
        let a = (e.0 + M * (1 + rng.pick(q / M - 1))) % q;
        let b = rows[i][a] as usize;
        if b == q || a == e.1 {
            return false;
        }
        let mut tries = 96;
        let unused = ((1u128 << q) - 1) ^ (1 << i) ^ (1 << e.0) ^ (1 << e.1) ^ (1 << a) ^ (1 << b);
        let Some(rest) = close(
            &mut rows[i],
            q,
            (a, e.1),
            orbit(e, q),
            unused,
            depth,
            &mut tries,
            rng,
        ) else {
            return false;
        };
        return close(
            &mut rows[i],
            q,
            (e.0, b),
            orbit((a, b), q),
            rest,
            depth,
            &mut tries,
            rng,
        )
        .is_some();
    }
    if kind == 1 {
        let g = random_edge(&rows[i], q, rng);
        if e.0 == g.0 || e.0 == g.1 {
            return false;
        }
        let Some(f) = same_shape(&rows[j], q, (e.0, g.0), none, rng) else {
            return false;
        };
        let Some(h) = same_shape(&rows[j], q, (e.1, g.1), f, rng) else {
            return false;
        };
        return patch(&mut rows[i], q, &[e, g], &[f, h], depth, rng)
            && patch(&mut rows[j], q, &[f, h], &[e, g], depth, rng);
    }
    let Some(f) = same_shape(&rows[j], q, e, none, rng) else {
        return false;
    };
    if kind == 2 {
        let mut k = rng.pick(M);
        while k == i || k == j {
            k = rng.pick(M);
        }
        let Some(g) = same_shape(&rows[k], q, e, none, rng) else {
            return false;
        };
        return patch(&mut rows[i], q, &[e], &[f], depth, rng)
            && patch(&mut rows[j], q, &[f], &[g], depth, rng)
            && patch(&mut rows[k], q, &[g], &[e], depth, rng);
    }
    patch(&mut rows[i], q, &[e], &[f], depth, rng) && patch(&mut rows[j], q, &[f], &[e], depth, rng)
}

fn json(rows: &Base, q: usize) -> String {
    check(rows, q);
    let f = (0..q)
        .map(|t| {
            let row = translate(&rows[t % M], t - t % M, q);
            let pairs = (0..q)
                .filter(|&x| x < row[x] as usize)
                .map(|x| format!("[{},{}]", x, row[x]))
                .collect::<Vec<_>>();
            format!("[{}]", pairs.join(","))
        })
        .collect::<Vec<_>>();
    format!(
        "{{\"order\":{},\"representatives\":{},\"difference_repeats\":{:?},\"factors\":[{}]}}\n",
        q + 1,
        score(rows, q).json(),
        repeats(rows, q),
        f.join(",")
    )
}

const EPOCH: u64 = 8192;
#[derive(Clone)]
struct Run {
    q: usize,
    seed: u64,
    rng: Rng,
    steps: u64,
    attempted: [u64; KINDS],
    legal: [u64; KINDS],
    eligible: [u64; KINDS],
    accepted: [u64; KINDS],
    uphill: u64,
    current: Base,
    cur: Score,
    best: Base,
    overall: Base,
    all_rows: Base,
    free_score: Option<Score>,
    high: Score,
    deep_score: Option<Score>,
    hist: [u64; 161],
}

impl Run {
    fn new(q: usize, seed: u64) -> Self {
        let current = start(q, 0);
        check(&current, q);
        let cur = score(&current, q);
        Self {
            q,
            seed,
            rng: Rng(seed),
            steps: 0,
            attempted: [0; KINDS],
            legal: [0; KINDS],
            eligible: [0; KINDS],
            accepted: [0; KINDS],
            uphill: 0,
            current,
            cur,
            best: current,
            overall: current,
            all_rows: current,
            free_score: None,
            high: cur,
            deep_score: None,
            hist: [0; 161],
        }
    }
    fn step(&mut self) {
        let phase = self.steps / EPOCH;
        let pos = self.steps % EPOCH;
        if pos == 0 && self.steps != 0 {
            self.current = match phase % 8 {
                0 | 3 => start(self.q, 0),
                1 | 5 => start(self.q, 1),
                2 | 6 => self.best,
                4 => self.all_rows,
                _ => self.current,
            };
            self.cur = score(&self.current, self.q);
        }
        let kind = match self.rng.pick(27) {
            0..=6 => 0,
            7..=11 => 1,
            12..=14 => 2,
            15..=19 => 3,
            _ => 4,
        };
        self.steps += 1;
        self.attempted[kind] += 1;
        let mut trial = self.current;
        if !propose(&mut trial, self.q, kind, &mut self.rng) {
            return;
        }
        debug_assert_ne!(trial, self.current);
        #[cfg(test)]
        check(&trial, self.q);
        self.legal[kind] += 1;
        let merit = score(&trial, self.q);
        if merit.key() > self.high.key() {
            check(&trial, self.q);
            self.high = merit;
            self.overall = trial;
        }
        let rep = repeats(&trial, self.q);
        if rep == [0; M] {
            return;
        }
        self.eligible[kind] += 1;
        self.hist[merit.good] += 1;
        if self.free_score.is_none_or(|s| merit.key() > s.key()) {
            check(&trial, self.q);
            self.free_score = Some(merit);
            self.best = trial;
        }
        if !rep.contains(&0) && self.deep_score.is_none_or(|s| merit.key() > s.key()) {
            check(&trial, self.q);
            self.deep_score = Some(merit);
            self.all_rows = trial;
        }
        let gain = merit.value(phase) - self.cur.value(phase);
        let heat = 0.50
            + (1.0 - pos as f64 / EPOCH as f64)
                * [5., 27., 3., 12., 7., 40., 17., 3.][phase as usize % 8];
        // Force a first escape from cyclic seeds. A poor move is never counted
        // as a record unless it really beats the best eligible score.
        let escape = repeats(&self.current, self.q) == [0; M];
        if escape || gain >= 0. || (self.rng.next() as f64 / u64::MAX as f64) < (gain / heat).exp()
        {
            self.accepted[kind] += 1;
            self.uphill += u64::from(gain > 0.);
            self.current = trial;
            self.cur = merit;
        }
    }
    fn encode(&self) -> String {
        let mut data = vec![
            VERSION,
            self.q as u64,
            self.seed,
            self.rng.0,
            self.steps,
            self.uphill,
            u64::from(self.free_score.is_some()),
            u64::from(self.deep_score.is_some()),
        ];
        for a in [self.attempted, self.legal, self.eligible, self.accepted] {
            data.extend(a);
        }
        data.extend(self.hist);
        for b in [&self.current, &self.best, &self.overall, &self.all_rows] {
            data.extend(b.iter().flatten().map(|&x| x as u64));
        }
        data.iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(" ")
    }
    fn restore(&mut self, text: &str) {
        let mut it = text.split_whitespace().map(|s| s.parse::<u64>().unwrap());
        let mut n = || it.next().unwrap();
        assert_eq!(n(), VERSION, "wrong checkpoint version");
        assert_eq!(n(), self.q as u64, "wrong finite order");
        assert_eq!(n(), self.seed, "wrong random seed");
        self.rng.0 = n();
        self.steps = n();
        self.uphill = n();
        let free = n() != 0;
        let deep = n() != 0;
        for a in [
            &mut self.attempted,
            &mut self.legal,
            &mut self.eligible,
            &mut self.accepted,
        ] {
            for x in a {
                *x = n();
            }
        }
        for x in &mut self.hist {
            *x = n();
        }
        for b in [
            &mut self.current,
            &mut self.best,
            &mut self.overall,
            &mut self.all_rows,
        ] {
            for x in b.iter_mut().flatten() {
                *x = n().try_into().unwrap();
            }
            check(b, self.q);
        }
        assert_eq!(it.next(), None);
        assert_eq!(self.attempted.iter().sum::<u64>(), self.steps);
        assert_eq!(
            self.eligible.iter().sum::<u64>(),
            self.hist.iter().sum::<u64>()
        );
        self.cur = score(&self.current, self.q);
        self.high = score(&self.overall, self.q);
        self.free_score = free.then(|| score(&self.best, self.q));
        self.deep_score = deep.then(|| score(&self.all_rows, self.q));
        if free {
            assert_ne!(repeats(&self.best, self.q), [0; M]);
        }
        if deep {
            assert!(!repeats(&self.all_rows, self.q).contains(&0));
        }
    }
    fn snapshot(&self, prefix: &str) {
        check(&self.current, self.q);
        save(&format!("{prefix}.state"), &self.encode());
        if self.free_score.is_some() {
            save(&format!("{prefix}.best.json"), &json(&self.best, self.q));
        }
        if self.deep_score.is_some() {
            save(
                &format!("{prefix}.all5.json"),
                &json(&self.all_rows, self.q),
            );
        }
        save(
            &format!("{prefix}.overall.json"),
            &json(&self.overall, self.q),
        );
        let optional = |s: Option<Score>| s.map_or("null".to_owned(), Score::json);
        let body = format!(
            concat!(
                "{{\"version\":{},\"time\":{},\"seed\":{},\"order\":{},\"steps\":{},",
                "\"attempted\":{:?},\"legal\":{:?},\"eligible\":{:?},\"accepted\":{:?},",
                "\"uphill\":{},\"current\":{},\"overall\":{},\"best\":{},\"all5\":{},",
                "\"hist\":{:?}}}\n"
            ),
            VERSION,
            now(),
            self.seed,
            self.q + 1,
            self.steps,
            self.attempted,
            self.legal,
            self.eligible,
            self.accepted,
            self.uphill,
            self.cur.json(),
            self.high.json(),
            optional(self.free_score),
            optional(self.deep_score),
            &self.hist[..=M * (self.q / 2)]
        );
        save(&format!("{prefix}.status.json"), &body);
        println!(
            "{} steps={} eligible={} accepted={} best={} all5={}",
            now(),
            self.steps,
            self.eligible.iter().sum::<u64>(),
            self.accepted.iter().sum::<u64>(),
            optional(self.free_score),
            optional(self.deep_score)
        );
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert!(
        (4..=6).contains(&args.len()),
        "free_multi PREFIX SEED DEADLINE_UNIX [MAX_TOTAL_STEPS] [Q]"
    );
    let prefix = &args[1];
    let seed = args[2].parse().unwrap();
    let until: u64 = args[3].parse().unwrap();
    let limit = args.get(4).map_or(u64::MAX, |s| s.parse().unwrap());
    let q = args.get(5).map_or(65, |s| s.parse().unwrap());
    assert!((15..=65).contains(&q) && q % 2 == 1 && q % M == 0);
    let mut run = Run::new(q, seed);
    let path = format!("{prefix}.state");
    match fs::read_to_string(path) {
        Ok(text) => run.restore(&text),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("{e}"),
    }
    let mut checkpoint = now();
    let target = M * (q / 2);
    while now() < until && run.steps < limit && run.high.good < target {
        let end = limit.min(run.steps + 512);
        while run.steps < end && run.high.good < target {
            run.step();
        }
        if now() >= checkpoint + 20 {
            run.snapshot(prefix);
            checkpoint = now();
        }
    }
    run.snapshot(prefix);
}

#[cfg(test)]
mod tests {
    use super::*;
    fn brute(rows: &Base, q: usize) -> Score {
        let factors = (0..q)
            .map(|t| translate(&rows[t % 5], t - t % 5, q))
            .collect::<Vec<_>>();
        let mut covered = vec![vec![false; q + 1]; q + 1];
        for row in &factors {
            for x in 0..=q {
                let y = row[x] as usize;
                assert!(!covered[x][y]);
                covered[x][y] = true;
            }
        }
        let mut s = Score::default();
        for i in 0..q {
            for j in 0..i {
                let mut seen = [false; MAX];
                let mut cnt = 0;
                let mut mx = 0;
                for x in 0..=q {
                    if seen[x] {
                        continue;
                    }
                    let mut todo = vec![x];
                    let mut len = 0;
                    seen[x] = true;
                    while let Some(v) = todo.pop() {
                        len += 1;
                        for f in [i, j] {
                            let y = factors[f][v] as usize;
                            if !seen[y] {
                                seen[y] = true;
                                todo.push(y);
                            }
                        }
                    }
                    cnt += 1;
                    mx = mx.max(len);
                }
                s.good += usize::from(cnt == 1);
                s.extra += cnt - 1;
                s.outside += q + 1 - mx;
            }
        }
        s
    }
    fn cross_check(rows: &Base, q: usize) {
        check(rows, q);
        let a = score(rows, q);
        let b = brute(rows, q);
        assert_eq!(
            (a.good * q / M, a.extra * q / M, a.outside * q / M),
            (b.good, b.extra, b.outside)
        );
    }
    #[test]
    fn seeds() {
        assert_eq!(
            score(&start(15, 0), 15),
            Score {
                good: 35,
                extra: 0,
                outside: 0
            }
        );
        assert_eq!(
            score(&start(65, 0), 65),
            Score {
                good: 150,
                extra: 10,
                outside: 60
            }
        );
        assert_eq!(score(&start(65, 1), 65).good, 140);
        for q in [15, 25, 35, 65] {
            for i in 0..3 {
                cross_check(&start(q, i), q);
            }
        }
    }
    #[test]
    fn moves() {
        for q in [15, 25, 35, 65] {
            let mut run = Run::new(q, 660901);
            for _ in 0..if q == 65 { 120_000 } else { 12_000 } {
                run.step();
            }
            cross_check(&run.current, q);
            cross_check(&run.best, q);
            println!(
                "q={q} proposed={:?} legal={:?} eligible={:?} accepted={:?}",
                run.attempted, run.legal, run.eligible, run.accepted
            );
            if q == 65 {
                assert!(run.legal.iter().all(|&n| n > 0));
                assert!(run.accepted.iter().all(|&n| n > 0));
                assert!(run.deep_score.is_some());
            }
        }
    }
    #[test]
    fn replay() {
        let mut a = Run::new(65, 771);
        let mut b = a.clone();
        for _ in 0..4000 {
            a.step();
        }
        b.restore(&a.encode());
        for _ in 0..5000 {
            a.step();
            b.step();
        }
        assert_eq!(a.encode(), b.encode());
    }
}
