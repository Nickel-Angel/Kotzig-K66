//! Two starter paths for C_(2m) fixing two poles. See notes/two_path.md.
//! rustc --edition=2021 -O search/two_path.rs -o runs/two_path.exe
#[allow(dead_code)]
mod common;
use common::{now, save};
use std::collections::BTreeMap;

type Vector = [u8; 32];
type Matching = [u8; 66];
const ONE: u64 = 1 << 32;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ x >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ x >> 27).wrapping_mul(0x94d049bb133111eb);
        x ^ x >> 31
    }
    fn shuffle<T>(&mut self, v: &mut [T]) {
        for i in 1..v.len() {
            let j = self.next() as usize % (i + 1);
            v.swap(i, j);
        }
    }
}

fn pop(bits: &mut u32) -> usize {
    let x = bits.trailing_zeros();
    *bits &= *bits - 1;
    x as usize
}

// Projected vertices are c*m + x. An actual vertex adds sheet*2m.
// Labels 0..m-1 are directed offsets from fibre 0 to fibre 1.
// Labels m..2m-1 are the two sets of internal unsigned distances.
struct Geometry {
    m: usize,
    q: usize,
    demand: Vector,
    label: [Vector; 32],
    carry: [Vector; 32],
    neighbours: [[u32; 32]; 32],
    shift: [Matching; 32],
    gauge: [u32; 4],
}
impl Geometry {
    fn new(m: usize) -> Self {
        assert!((2..=16).contains(&m) && m % 2 == 0);
        let q = 2 * m;
        let mut g = Self {
            m,
            q,
            demand: [0; 32],
            label: [[0; 32]; 32],
            carry: [[0; 32]; 32],
            neighbours: [[0; 32]; 32],
            shift: [[0; 66]; 32],
            gauge: [0; 4],
        };
        for d in 0..q {
            let offset = if d < m { d } else { (d - m) % (m / 2) + 1 };
            g.demand[d] = if d >= m && offset == m / 2 { 1 } else { 2 };
            if d < m {
                g.gauge[1] |= 1 << d;
            }
            if offset % 2 == 1 {
                g.gauge[2] |= 1 << d;
            }
            for x in 0..2 * q {
                let y = (x % m + m * (x / q) + d) % q;
                g.shift[d][x] = (x % q / m * m + y % m + y / m * q) as u8;
            }
            for x in 2 * q..2 * q + 2 {
                g.shift[d][x] = x as u8;
            }
        }
        g.gauge[3] = g.gauge[1] ^ g.gauge[2];
        for x in 0..q {
            for y in 0..q {
                if x == y {
                    continue;
                }
                let (d, b) = if x / m == y / m {
                    let z = x.abs_diff(y);
                    (m + (x / m) * (m / 2) + z.min(m - z) - 1, z > m / 2)
                } else {
                    let (a, b) = (x.min(y) % m, x.max(y) % m);
                    ((m + b - a) % m, b < a)
                };
                g.label[x][y] = d as u8;
                g.carry[x][y] = b as u8;
                g.neighbours[d][x] |= 1 << y;
            }
        }
        g
    }
    fn complement(&self, a: &Vector) -> Vector {
        std::array::from_fn(|d| self.demand[d] - a[d])
    }
    fn extend(
        &self,
        path: &mut Vector,
        used: usize,
        todo: u32,
        rem: &mut Vector,
        rng: &mut Rng,
        budget: &mut usize,
    ) -> bool {
        if todo == 0 {
            return true;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let x = path[used - 1] as usize;
        let mut moves = 0;
        for (d, &need) in rem[..self.q].iter().enumerate() {
            if need == 0 {
                continue;
            }
            let mut v = todo | (1 << x);
            let mut count = 0;
            while v != 0 && count < need {
                let i = pop(&mut v);
                count += (v & self.neighbours[d][i]).count_ones() as u8;
            }
            if count < need {
                return false;
            }
            moves |= self.neighbours[d][x];
        }
        moves &= todo;
        while moves != 0 && *budget > 0 {
            let mut tmp = moves;
            for _ in 0..rng.next() % u64::from(moves.count_ones()) {
                tmp &= tmp - 1;
            }
            let y = tmp.trailing_zeros() as usize;
            moves ^= 1 << y;
            let d = self.label[x][y] as usize;
            path[used] = y as u8;
            rem[d] -= 1;
            if self.extend(path, used + 1, todo ^ (1 << y), rem, rng, budget) {
                return true;
            }
            rem[d] += 1;
        }
        false
    }
    fn sample(&self, r: usize, mut rem: Vector, rng: &mut Rng) -> Option<Vector> {
        let mut p = [0; 32];
        p[0] = (r * self.m) as u8;
        let todo = (u32::MAX >> (32 - self.q)) ^ (1 << p[0]);
        self.extend(&mut p, 1, todo, &mut rem, rng, &mut 4096)
            .then_some(p)
    }
    fn good(&self, f: &Matching, h: &Matching, d: usize) -> bool {
        let plus = &self.shift[d];
        let minus = &self.shift[(self.q - d) % self.q];
        let a = 2 * self.q;
        let mut x = a;
        for step in 1..=self.q + 1 {
            let y = minus[f[x] as usize] as usize;
            x = plus[h[y] as usize] as usize;
            if x == a {
                return step == self.q + 1;
            }
        }
        unreachable!()
    }
    fn rows(&self, f: &Matching, h: &Matching) -> Vec<Matching> {
        let mut out = vec![];
        for r in [f, h] {
            for plus in &self.shift[..self.q] {
                let mut t = [0; 66];
                for x in 0..2 * self.q + 2 {
                    t[plus[x] as usize] = plus[r[x] as usize];
                }
                out.push(t);
            }
        }
        let mut anchor = self.shift[self.m];
        anchor.swap(2 * self.q, 2 * self.q + 1);
        out.push(anchor);
        out
    }
    fn score(&self, f: &Matching, h: &Matching) -> usize {
        let internal = (1..self.m)
            .map(|d| self.good(f, f, d) as usize + self.good(h, h, d) as usize)
            .sum::<usize>();
        let cross = (0..self.q).filter(|&d| self.good(f, h, d)).count();
        self.q * (3 + internal + cross)
    }
    fn export(&self, a: &Path, b: &Path, p: u32) -> String {
        let (f, h) = (a.mate(p), b.mate(p));
        let rows = self.rows(&f, &h);
        let factors = rows
            .iter()
            .map(|r| {
                let e = (0..2 * self.q + 2)
                    .filter(|&x| x < r[x] as usize)
                    .map(|x| [x, r[x] as usize])
                    .collect::<Vec<_>>();
                format!("{e:?}")
            })
            .collect::<Vec<_>>()
            .join(",\n");
        let (n, score) = (2 * self.q + 2, self.score(&f, &h));
        let (pa, pb) = (&a.path[..self.q], &b.path[..self.q]);
        format!("{{\"order\":{n},\"good_pairs\":{score},\"paths\":[{pa:?},{pb:?}],\"mask\":{p},\"factors\":[{factors}]}}\n")
    }
}

// The initial row has c crossings. Its internal counts follow from the
// two endpoint colours and the m occurrences of each fibre.
#[derive(Clone, Copy)]
struct Quota {
    // Each of three categories specifies numbers of split and doubled
    // labels, and whether the single self-distance belongs to row zero.
    parts: [[usize; 3]; 3],
}
impl Quota {
    fn options(m: usize, shared: usize) -> Vec<Self> {
        let mut out = vec![];
        for c in 1..2 * m {
            let counts = [c, m - 1 - c / 2, m - (c + 1) / 2];
            let choices: [Vec<[usize; 3]>; 3] = std::array::from_fn(|j| {
                let l = if j == 0 { m } else { m / 2 - 1 };
                let mut v = vec![];
                for split in 0..=l {
                    for single in 0..=(j > 0) as usize {
                        if counts[j] < split + single {
                            continue;
                        }
                        let rest = counts[j] - split - single;
                        if rest % 2 == 0 && split + rest / 2 <= l {
                            v.push([split, rest / 2, single]);
                        }
                    }
                }
                v
            });
            for &x in &choices[0] {
                for &y in &choices[1] {
                    for &z in &choices[2] {
                        if x[0] + y[0] + z[0] == shared {
                            out.push(Self { parts: [x, y, z] });
                        }
                    }
                }
            }
        }
        out
    }
    fn sample(self, g: &Geometry, rng: &mut Rng) -> Vector {
        let mut rem = [0; 32];
        for (j, [split, double, single]) in self.parts.into_iter().enumerate() {
            let start = [0, g.m, g.m + g.m / 2][j];
            let l = if j == 0 { g.m } else { g.m / 2 - 1 };
            rem[start..start + split].fill(1);
            rem[start + split..start + split + double].fill(2);
            rng.shuffle(&mut rem[start..start + l]);
            if j > 0 {
                rem[start + l] = single as u8;
            }
        }
        rem
    }
}

struct Path {
    q: usize,
    path: Vector,
    vars: u32,
    free: u32,
    forms: [u64; 32],
    before: [u32; 32],
}
impl Path {
    fn new(g: &Geometry, r: usize, path: Vector, counts: &Vector) -> Self {
        let q = g.q;
        assert_eq!(path[0] as usize, r * g.m);
        let mut forms = [0; 32];
        let mut before = [0; 32];
        let mut vars = 0u32;
        let mut seen = 1u32 << path[0];
        let mut used = if r == 0 {
            [0; 32]
        } else {
            g.complement(counts)
        };
        for edge in path[..q].windows(2) {
            let (x, y) = (edge[0] as usize, edge[1] as usize);
            let d = g.label[x][y] as usize;
            assert!(used[d] < g.demand[d] && seen & (1 << y) == 0);
            forms[y] = forms[x] ^ (1 << d) ^ (ONE * u64::from(1 ^ used[d] ^ g.carry[x][y]));
            before[y] = seen;
            seen |= 1 << y;
            vars |= 1 << d;
            used[d] += 1;
        }
        assert_eq!(used, if r == 0 { *counts } else { g.demand });
        // A path joining all points has a crossing, and either an odd
        // internal edge or crossings of both parities. Hence both gauges act.
        let bit = 1u32 << (vars & g.gauge[1]).trailing_zeros();
        let other = vars
            & if bit & g.gauge[2] == 0 {
                g.gauge[2]
            } else {
                g.gauge[3]
            };
        assert!(other != 0);
        let free = vars ^ bit ^ (1u32 << other.trailing_zeros());
        Self {
            q,
            path,
            vars,
            free,
            forms,
            before,
        }
    }
    fn mate(&self, p: u32) -> Matching {
        let mut f = [0; 66];
        let mut v = 2 * self.q;
        for &u in &self.path[..self.q] {
            let x = u as usize;
            let s = (self.forms[x] & (ONE | u64::from(p))).count_ones() as usize & 1;
            let y = x + s * self.q;
            f[v] = y as u8;
            f[y] = v as u8;
            v = x + (1 - s) * self.q;
        }
        f[v] = (2 * self.q + 1) as u8;
        f[2 * self.q + 1] = v as u8;
        f
    }
    // Detect singleton and pair supports of the complementary rank tests.
    // Projected matrix rows are stored as u32, affine equations as u64.
    fn system(&self, g: &Geometry, variables: u32, fixed: u32) -> Option<(u32, Vec<u32>)> {
        assert_eq!(variables & fixed, 0);
        let mut piv = [0u64; 32];
        let mut free = variables;
        for d in 1..=g.m / 2 {
            let mut c = [0u32; 32];
            let mut t = [0u64; 32];
            for x in 0..g.q {
                let u = g.shift[g.q - d][x] as usize % g.q;
                let mut v = self.before[u];
                c[x] = self.before[x];
                while v != 0 {
                    c[x] ^= 1 << (g.shift[d][pop(&mut v)] as usize % g.q);
                }
                if c[x] == 0 {
                    return None;
                }
                t[x] = self.forms[x] ^ self.forms[u] ^ (ONE * ((x % g.m < d) as u64));
                for y in 0..x {
                    if (c[x] ^ c[y]) & !((1 << x) | (1 << y)) != 0 {
                        continue;
                    }
                    let eq = ONE ^ t[x] ^ t[y];
                    let constant = ((eq as u32 & fixed).count_ones() & 1) as u64;
                    let mut row = (eq ^ constant * ONE) & (ONE | u64::from(variables));
                    while row as u32 != 0 {
                        let i = (row as u32).ilog2() as usize;
                        if piv[i] != 0 {
                            row ^= piv[i];
                        } else {
                            piv[i] = row;
                            free &= !(1 << i);
                            break;
                        }
                    }
                    if row == ONE {
                        return None;
                    }
                }
            }
        }
        let solve = |mut w: u64| {
            for (i, &row) in piv.iter().enumerate() {
                if (w & row).count_ones() % 2 == 1 {
                    w |= 1 << i;
                }
            }
            w as u32
        };
        let mut dirs = vec![];
        while free != 0 {
            dirs.push(solve(1 << pop(&mut free)));
        }
        Some((fixed | solve(ONE), dirs))
    }
    fn lifts(&self, g: &Geometry) -> Lifts {
        self.constrained(g, self.free, 0)
    }
    fn constrained(&self, g: &Geometry, variables: u32, fixed: u32) -> Lifts {
        let mut out = Lifts {
            masks: vec![],
            tried: 0,
        };
        let Some((mut p, dirs)) = self.system(g, variables, fixed) else {
            return out;
        };
        out.tried = 1 << dirs.len();
        for i in 0..out.tried {
            if i > 0 {
                p ^= dirs[i.trailing_zeros() as usize];
            }
            let f = self.mate(p);
            if (1..g.m).all(|d| g.good(&f, &f, d)) {
                out.masks.push(p);
            }
        }
        out
    }
}

#[derive(Default)]
struct Lifts {
    masks: Vec<u32>,
    tried: u64,
}

// Row zero fixes the global gauge. Row one has four relative choices.
// Equality on the shared labels is the only remaining partition condition.
fn join(g: &Geometry, a: &Path, b: &Path, u: &Lifts, v: &Lifts, mut visit: impl FnMut(u32)) -> u64 {
    let mut tried = 0;
    for &x in &u.masks {
        let f = a.mate(x);
        for &y in &v.masks {
            for k in g.gauge {
                let z = (y ^ k) & b.vars;
                if (x ^ z) & a.vars & b.vars != 0 {
                    continue;
                }
                let h = b.mate(z);
                tried += 1;
                if (0..g.q).all(|d| g.good(&f, &h, d)) {
                    visit(x | z);
                }
            }
        }
    }
    tried
}

// Exhaust the two smallest even m values by separate quota-indexed lists.
fn catalogue(g: &Geometry, r: usize) -> BTreeMap<Vector, Vec<(Path, Lifts)>> {
    let mut out = BTreeMap::new();
    let mut stack = vec![];
    let mut p = [0; 32];
    p[0] = (r * g.m) as u8;
    stack.push((p, 1, (u32::MAX >> (32 - g.q)) ^ (1 << p[0]), [0; 32]));
    while let Some((p, len, mut todo, counts)) = stack.pop() {
        if todo == 0 {
            let h = Path::new(g, r, p, &counts);
            let lifts = h.lifts(g);
            out.entry(counts).or_insert_with(Vec::new).push((h, lifts));
            continue;
        }
        let x = p[len - 1] as usize;
        let all = todo;
        while todo != 0 {
            let y = pop(&mut todo);
            let d = g.label[x][y] as usize;
            if counts[d] >= g.demand[d] {
                continue;
            }
            let mut t = p;
            t[len] = y as u8;
            let mut c = counts;
            c[d] += 1;
            stack.push((t, len + 1, all ^ (1 << y), c));
        }
    }
    out
}

#[derive(Default, Debug)]
struct Total {
    projected: u64,
    joined: u64,
    solutions: u64,
}
fn exhaust(g: &Geometry, prefix: Option<&str>) -> BTreeMap<(usize, bool), Total> {
    assert!(g.m <= 4);
    let (a, b) = (catalogue(g, 0), catalogue(g, 1));
    let mut totals: BTreeMap<(usize, bool), Total> = BTreeMap::new();
    for (counts, left) in &a {
        let Some(right) = b.get(&g.complement(counts)) else {
            continue;
        };
        let shared = (0..g.q)
            .filter(|&d| g.demand[d] == 2 && counts[d] == 1)
            .count();
        let crossed = counts[..g.m].iter().sum::<u8>() % 2 == 1;
        let stats = totals.entry((shared, crossed)).or_default();
        stats.projected += (left.len() * right.len()) as u64;
        for (p, u) in left {
            if u.masks.is_empty() {
                continue;
            }
            for (h, v) in right {
                if v.masks.is_empty() {
                    continue;
                }
                stats.joined += join(g, p, h, u, v, |x| {
                    if stats.solutions == 0 {
                        if let Some(base) = prefix {
                            let name = format!("{base}.s{shared}.cross{}.json", crossed as u8);
                            save(&name, &g.export(p, h, x));
                        }
                    }
                    stats.solutions += 1;
                });
            }
        }
    }
    totals
}

// Atomic snapshots at the boundary of a completed (or abandoned) attempt.
// S = attempts, complete pairs, row solves, tested row masks, successful
// rows, compatible joins, best diagnostic score, pre-eliminated rows.
fn sample(g: &Geometry, shared: usize, seed: u64, prefix: &str, until: u64, limit: u64) {
    let options = Quota::options(g.m, shared);
    assert!(!options.is_empty() && (until > 0 || limit > 0));
    let file = format!("{prefix}.state");
    let mut rng = Rng(seed);
    let mut s = [0u64; 8];
    if let Ok(data) = std::fs::read_to_string(&file) {
        let w = data
            .split_whitespace()
            .map(|x| x.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(&w[..3], &[seed, g.m as u64, shared as u64]);
        rng.0 = w[3];
        s.copy_from_slice(&w[4..]);
    }
    let mut next = now() + 30;
    let mut changed = false;
    loop {
        let t = now();
        let stop = (until > 0 && t >= until) || (limit > 0 && s[0] >= limit);
        if changed || t >= next || stop {
            let counts = s
                .iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" ");
            let data = format!("{seed} {} {shared} {} {counts}\n", g.m, rng.0);
            save(&file, &data);
            println!("{t} m={} shared={shared} {counts}", g.m);
            changed = false;
            next = t + 30;
        }
        if stop {
            return;
        }
        s[0] += 1;
        let c = options[rng.next() as usize % options.len()].sample(g, &mut rng);
        let e = g.complement(&c);
        let Some(p) = g.sample(0, c, &mut rng) else {
            continue;
        };
        let Some(h) = g.sample(1, e, &mut rng) else {
            continue;
        };
        let a = Path::new(g, 0, p, &c);
        let b = Path::new(g, 1, h, &e);
        assert_eq!((a.vars & b.vars).count_ones() as usize, shared);
        s[1] += 1;
        let mut probe = Rng(rng.0 ^ 0x15f3d738f13b9a51);
        for _ in 0..16 {
            let x = (probe.next() as u32) & (a.vars | b.vars);
            let score = g.score(&a.mate(x), &b.mate(x)) as u64;
            if score > s[6] {
                s[6] = score;
                save(&format!("{prefix}.best.json"), &g.export(&a, &b, x));
                changed = true;
            }
        }
        let mut u = Lifts::default();
        let mut v = Lifts::default();
        let mut rows = [(&a, &mut u), (&b, &mut v)];
        if a.free.count_ones() > b.free.count_ones() {
            rows.swap(0, 1);
        }
        for (path, out) in rows {
            *out = path.lifts(g);
            s[2] += 1;
            s[3] += out.tried;
            s[7] += (out.tried == 0) as u64;
            if out.masks.is_empty() {
                break;
            }
            s[4] += 1;
            let row = path.path[0] as usize / g.m;
            let coords = path.path[..g.q]
                .iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" ");
            for (i, &mask) in out.masks.iter().enumerate() {
                let tag = format!("{prefix}.row{}_{i}", s[4]);
                save(
                    &format!("{tag}.txt"),
                    &format!("{} {row} {mask} {coords}\n", g.m),
                );
                save(&format!("{tag}.json"), &g.export(&a, &b, mask));
            }
        }
        let mut found = None;
        s[5] += join(g, &a, &b, &u, &v, |x| found = Some(x));
        if let Some(x) = found {
            let data = g.export(&a, &b, x);
            save(&format!("{prefix}.solution.json"), &data);
            save(&format!("{prefix}.best.json"), &data);
            s[6] = (g.q * (2 * g.q + 1)) as u64;
            let counts = s
                .iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" ");
            save(
                &file,
                &format!("{seed} {} {shared} {} {counts}\n", g.m, rng.0),
            );
            println!("solution m={} shared={shared} {counts}", g.m);
            return;
        }
    }
}

// Hold a Hamiltonian row fixed. The remaining variables are exactly the
// labels that do not occur there. In "all" mode find the exact best total
// for all sampled paths. In "fast" mode only the internal successes are
// exhaustive. Track them separately even in the exact mode.
fn complete(row_file: &str, mode: &str, seed: u64, prefix: &str, until: u64, limit: u64) {
    assert!(["all", "fast"].contains(&mode) && (until > 0 || limit > 0));
    let params = std::fs::read_to_string(row_file)
        .unwrap()
        .split_whitespace()
        .map(|x| x.parse::<usize>().unwrap())
        .collect::<Vec<_>>();
    let g = Geometry::new(params[0]);
    let (r, mask) = (params[1], u32::try_from(params[2]).unwrap());
    assert!(r < 2 && params.len() == 3 + g.q);
    let mut p = [0; 32];
    for (i, &x) in params[3..].iter().enumerate() {
        assert!(x < g.q);
        p[i] = x as u8;
    }
    let mut counts = [0; 32];
    for edge in p[..g.q].windows(2) {
        counts[g.label[edge[0] as usize][edge[1] as usize] as usize] += 1;
    }
    for (d, &k) in counts.iter().enumerate() {
        assert!(k <= g.demand[d]);
    }
    let a = Path::new(&g, r, p, &counts);
    assert_eq!(mask & !a.vars, 0);
    let f = a.mate(mask);
    assert!((1..g.m).all(|d| g.good(&f, &f, d)));
    let rem = g.complement(&counts);
    let free = (u32::MAX >> (32 - g.q)) ^ a.vars;
    let signature = format!(
        "{mode} {seed} {}",
        params
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(" ")
    );
    let file = format!("{prefix}.state");
    let mut rng = Rng(seed);
    // attempts, paths, masks, internal successes, best score, best with both internal.
    let mut s = [0u64; 6];
    if let Ok(data) = std::fs::read_to_string(&file) {
        let mut lines = data.lines();
        assert_eq!(lines.next().unwrap(), signature);
        let numbers = lines
            .next()
            .unwrap()
            .split_whitespace()
            .map(|x| x.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        rng.0 = numbers[0];
        s.copy_from_slice(&numbers[1..]);
    }
    let mut next = now() + 30;
    let mut changed = false;
    loop {
        let t = now();
        let solved = s[4] == (g.q * (2 * g.q + 1)) as u64;
        let stop = solved || (until > 0 && t >= until) || (limit > 0 && s[0] >= limit);
        if changed || t >= next || stop {
            let counts = s
                .iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(" ");
            save(&file, &format!("{signature}\n{} {counts}\n", rng.0));
            println!("{t} {mode} bits={} {counts}", free.count_ones());
            next = t + 30;
            changed = false;
        }
        if stop {
            return;
        }
        s[0] += 1;
        let Some(q) = g.sample(1 - r, rem, &mut rng) else {
            continue;
        };
        let b = Path::new(&g, 1 - r, q, &rem);
        s[1] += 1;
        let mut visit = |x: u32, record: bool| {
            let h = b.mate(x);
            let mut score = (2 * g.q + 1) * g.q;
            let mut perfect = true;
            for d in 1..g.m {
                if !g.good(&h, &h, d) {
                    perfect = false;
                    score -= g.q;
                    if score <= s[4] as usize {
                        return;
                    }
                }
            }
            if perfect && record {
                s[3] += 1;
            }
            for d in 0..g.q {
                if !g.good(&f, &h, d) {
                    score -= g.q;
                    if !perfect && score <= s[4] as usize {
                        return;
                    }
                }
            }
            if score > s[4] as usize || (perfect && score > s[5] as usize) {
                let data = if r == 0 {
                    g.export(&a, &b, x)
                } else {
                    g.export(&b, &a, x)
                };
                if score > s[4] as usize {
                    s[4] = score as u64;
                    save(&format!("{prefix}.best.json"), &data);
                }
                if perfect && score > s[5] as usize {
                    s[5] = score as u64;
                    save(&format!("{prefix}.both.json"), &data);
                }
                if score == (2 * g.q + 1) * g.q {
                    save(&format!("{prefix}.solution.json"), &data);
                }
                changed = true;
            }
        };
        if mode == "all" {
            let mut subset = free;
            loop {
                visit(mask | subset, true);
                if subset == 0 {
                    break;
                }
                subset = (subset - 1) & free;
            }
            s[2] += 1u64 << free.count_ones();
        } else {
            let mut probe = Rng(rng.0 ^ 0x15f3d738f13b9a51);
            for _ in 0..16 {
                visit(mask | (probe.next() as u32 & free), false);
            }
            let result = b.constrained(&g, free, mask);
            for x in result.masks {
                visit(x, true);
            }
            s[2] += result.tried;
        }
    }
}

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    if args.len() == 8 && args[1] == "complete" {
        complete(
            &args[2],
            &args[3],
            args[4].parse().unwrap(),
            &args[5],
            args[6].parse().unwrap(),
            args[7].parse().unwrap(),
        );
    } else if args.len() >= 3 && args[1] == "catalogue" {
        let g = Geometry::new(args[2].parse().unwrap());
        let report = exhaust(&g, args.get(3).map(String::as_str));
        for ((shared, crossed), t) in report {
            println!("shared={shared} crossed={crossed} {t:?}");
        }
    } else {
        assert!(
            args.len() == 7,
            "usage: two_path catalogue M [PREFIX] | two_path M SHARED SEED PREFIX UNTIL ATTEMPTS | two_path complete ROW_FILE fast|all SEED PREFIX UNTIL ATTEMPTS"
        );
        let g = Geometry::new(args[1].parse().unwrap());
        sample(
            &g,
            args[2].parse().unwrap(),
            args[3].parse().unwrap(),
            &args[4],
            args[5].parse().unwrap(),
            args[6].parse().unwrap(),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Explicitly expand every matching, verify the edge partition, and use
    // ordinary graph search for every pair. No shift reduction is used.
    fn independent(g: &Geometry, f: &Matching, h: &Matching) -> usize {
        let n = 2 * g.q + 2;
        let mut rows = vec![];
        let translate = |x: usize, d: usize| {
            if x >= n - 2 {
                return x;
            }
            let colour = x % g.q / g.m;
            let offset = (x % g.m + g.m * (x / g.q) + d) % g.q;
            colour * g.m + offset % g.m + (offset / g.m) * g.q
        };
        for r in [f, h] {
            for d in 0..g.q {
                let mut row = [0; 66];
                for x in 0..n {
                    row[translate(x, d)] = translate(r[x] as usize, d) as u8;
                }
                rows.push(row);
            }
        }
        let mut last = [0; 66];
        for x in 0..2 * g.q {
            last[x] = ((x + g.q) % (2 * g.q)) as u8;
        }
        last[n - 2] = (n - 1) as u8;
        last[n - 1] = (n - 2) as u8;
        rows.push(last);
        assert_eq!(rows, g.rows(f, h));
        let mut edges = [[false; 66]; 66];
        let mut count = 0;
        for (i, row) in rows.iter().enumerate() {
            for x in 0..n {
                let y = row[x] as usize;
                assert!(y != x && y < n && row[y] == x as u8 && !edges[x][y]);
                edges[x][y] = true;
            }
            for other in &rows[..i] {
                let mut seen = [false; 66];
                let mut stack = vec![0];
                while let Some(x) = stack.pop() {
                    if seen[x] {
                        continue;
                    }
                    seen[x] = true;
                    stack.push(row[x] as usize);
                    stack.push(other[x] as usize);
                }
                count += seen[..n].iter().all(|&x| x) as usize;
            }
        }
        count
    }

    #[test]
    fn scores_and_fixed_rows() {
        let mut rng = Rng(220998);
        for m in [4, 6, 8, 10, 12, 14, 16] {
            let g = Geometry::new(m);
            for shared in [0, 3, 4] {
                let choices = Quota::options(m, shared);
                let mut trials = 0;
                for _ in 0..100 {
                    let c = choices[rng.next() as usize % choices.len()].sample(&g, &mut rng);
                    let e = g.complement(&c);
                    let Some(p) = g.sample(0, c, &mut rng) else {
                        continue;
                    };
                    let Some(h) = g.sample(1, e, &mut rng) else {
                        continue;
                    };
                    let (a, b) = (Path::new(&g, 0, p, &c), Path::new(&g, 1, h, &e));
                    let mask = rng.next() as u32 & (a.vars | b.vars);
                    let f = a.mate(mask);
                    let k = b.mate(mask);
                    let score = independent(&g, &f, &k);
                    for t in g.gauge {
                        assert_eq!(score, g.score(&a.mate(mask ^ t), &b.mate(mask ^ t)));
                    }
                    for (first, second) in [(&a, &b), (&b, &a)] {
                        let fixed = mask & first.vars;
                        let free = second.vars & !first.vars;
                        let mut got = second.constrained(&g, free, fixed).masks;
                        let mut want = vec![];
                        let mut sub = free;
                        loop {
                            let row = second.mate(fixed | sub);
                            if (1..m).all(|d| g.good(&row, &row, d)) {
                                want.push(fixed | sub);
                            }
                            if sub == 0 {
                                break;
                            }
                            sub = (sub - 1) & free;
                        }
                        got.sort_unstable();
                        want.sort_unstable();
                        assert_eq!(got, want);
                    }
                    trials += 1;
                    if trials == 3 {
                        break;
                    }
                }
                assert_eq!(trials, 3);
            }
        }
    }

    #[test]
    fn small_exhaustive() {
        // Independent direct traversal: every normalized global assignment,
        // no affine pruning, separate row normalization or quotient join.
        for m in [2, 4] {
            let g = Geometry::new(m);
            let (a, b) = (catalogue(&g, 0), catalogue(&g, 1));
            let (mut paths, mut tried, mut joined, mut win) = (0u64, 0u64, 0u64, 0u64);
            for (c, aa) in &a {
                let Some(bb) = b.get(&g.complement(c)) else {
                    continue;
                };
                for (p, u) in aa {
                    for (h, v) in bb {
                        paths += 1;
                        let mut fast = vec![];
                        let mut slow = vec![];
                        let n = join(&g, p, h, u, v, |x| fast.push(x));
                        let mut t = 0;
                        let free = p.free | (h.vars & !p.vars);
                        let mut x = free;
                        loop {
                            tried += 1;
                            let (f, k) = (p.mate(x), h.mate(x));
                            if (1..m).all(|d| g.good(&f, &f, d) && g.good(&k, &k, d)) {
                                t += 1;
                                if (0..g.q).all(|d| g.good(&f, &k, d)) {
                                    slow.push(x);
                                }
                            }
                            if x == 0 {
                                break;
                            }
                            x = (x - 1) & free;
                        }
                        fast.sort_unstable();
                        slow.sort_unstable();
                        assert_eq!(fast, slow);
                        assert_eq!(n, t);
                        joined += t;
                        win += slow.len() as u64;
                    }
                }
            }
            assert_eq!(tried, paths << (2 * m - 2));
            assert_eq!(
                (paths, joined, win),
                if m == 2 {
                    (6, 16, 4)
                } else {
                    (43088, 89408, 448)
                }
            );
        }
    }
}
