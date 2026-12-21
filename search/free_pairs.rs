// Exact bounded-distance H=5Z65 search. Distances count *removed edges*
// from each normalized seed, not orbit labels or projected endpoints.
#[allow(dead_code)]
mod common;
use common::save;
use std::env;
const Q: usize = 65;
const M: usize = 5;
const H: usize = 13;
const K: usize = 6;
type Row = [u8; Q + 1];
type Mask = [u32; M];
type Layer = [u64; K + 1];

fn link(a: &mut Row, x: usize, y: usize) {
    a[x] = y as u8;
    a[y] = x as u8;
}
fn seed(id: usize) -> Row {
    let mut row = [0; Q + 1];
    row[0] = Q as u8;
    let text = match id {
        0 => include_str!("../results/k66_orbit16.mates.txt"),
        1 => include_str!("../results/k66_translation28.mates.txt"),
        _ => panic!("seed must be 0 or 1"),
    };
    let v = text
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect::<Vec<u8>>();
    row[1..Q].copy_from_slice(&v);
    for i in 0..=Q {
        assert!(row[i] as usize != i && row[row[i] as usize] as usize == i);
    }
    row
}
fn shift(a: &Row, t: usize) -> Row {
    let mut b = [0; Q + 1];
    link(&mut b, t, Q);
    for i in 1..Q {
        b[(i + t) % Q] = ((a[i] as usize + t) % Q) as u8;
    }
    b
}
#[inline]
fn ham(a: &Row, b: &Row) -> bool {
    let mut x = Q;
    for _ in 0..Q / 2 {
        x = b[a[x] as usize] as usize;
        if x == Q {
            return false;
        }
    }
    true
}
fn label(x: usize, y: usize) -> (usize, u32) {
    let d = (y + Q - x) % Q;
    if d <= Q / 2 {
        (x % M, 1u32 << (d - 1))
    } else {
        (y % M, 1u32 << (Q - d - 1))
    }
}
fn masks(a: &Row) -> Mask {
    let mut mask = [0; M];
    for x in 1..Q {
        let y = a[x] as usize;
        if x < y {
            let (i, m) = label(x, y);
            assert_eq!(mask[i] & m, 0);
            mask[i] |= m;
        }
    }
    mask
}
struct Candidate {
    a: Row,
    mask: Mask,
    radius: usize,
    repeat: bool,
}
struct Pool {
    orig: Row,
    edges: Vec<(usize, usize)>,
    distinct: Layer,
    eligible: Layer,
    repeat: Layer,
    rows: Vec<Candidate>,
}
impl Pool {
    fn new(orig: Row) -> Self {
        let edges = (1..Q)
            .filter(|&x| x < orig[x] as usize)
            .map(|x| (x, orig[x] as usize))
            .collect::<Vec<_>>();
        assert_eq!(edges.len(), Q / 2);
        Self {
            orig,
            edges,
            distinct: [0; K + 1],
            eligible: [0; K + 1],
            repeat: [0; K + 1],
            rows: Vec::new(),
        }
    }
    fn generate(&mut self, radius: usize) {
        let mask = masks(&self.orig);
        for k in 0..=radius {
            self.select(k, 0, k, mask, 0);
            eprintln!(
                "removed={k} distinct={} self={} repeated={}",
                self.distinct[k], self.eligible[k], self.repeat[k]
            );
        }
    }
    fn select(&mut self, k: usize, start: usize, left: usize, mask: Mask, free: u128) {
        if left == 0 {
            self.match_free(k, &mut self.orig.clone(), mask, free);
            return;
        }
        for j in start..=self.edges.len() - left {
            let (x, y) = self.edges[j];
            let (i, m) = label(x, y);
            let mut rem = mask;
            rem[i] ^= m;
            self.select(k, j + 1, left - 1, rem, free | (1 << x) | (1 << y));
        }
    }
    fn match_free(&mut self, k: usize, a: &mut Row, mask: Mask, free: u128) {
        if free == 0 {
            self.distinct[k] += 1;
            if (1..=H / 2).any(|s| !ham(a, &shift(a, M * s))) {
                return;
            }
            let repeat = mask.iter().fold(0u32, |m, v| m | *v) != u32::MAX;
            self.eligible[k] += 1;
            self.repeat[k] += u64::from(repeat);
            self.rows.push(Candidate {
                a: *a,
                mask,
                radius: k,
                repeat,
            });
            return;
        }
        let x = free.trailing_zeros() as usize;
        let rest = free & (free - 1);
        let mut scan = rest;
        while scan != 0 {
            let y = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            if self.orig[x] as usize == y {
                continue;
            }
            let (i, m) = label(x, y);
            if mask[i] & m != 0 {
                continue;
            }
            let mut new = mask;
            new[i] |= m;
            link(a, x, y);
            self.match_free(k, a, new, rest ^ (1 << y));
        }
    }
}
#[derive(Default)]
struct Pairs {
    disjoint: Layer,
    both: Layer,
    good: Layer,
    good_both: Layer,
    edges: Vec<Vec<usize>>,
}
fn compare(rows: &[Candidate], d: usize) -> Pairs {
    let mut p = Pairs {
        edges: vec![Vec::new(); rows.len()],
        ..Default::default()
    };
    let nwords = rows.len().div_ceil(64);
    let mut occupied = vec![vec![0u64; nwords]; 160];
    for (a, x) in rows.iter().enumerate() {
        for i in 0..M {
            let mut bits = x.mask[i];
            while bits != 0 {
                let key = i * 32 + bits.trailing_zeros() as usize;
                occupied[key][a / 64] |= 1u64 << (a % 64);
                bits &= bits - 1;
            }
        }
    }
    let mut banned = vec![0u64; nwords];
    for (b, y) in rows.iter().enumerate() {
        banned.fill(0);
        if rows.len() % 64 != 0 {
            banned[nwords - 1] = u64::MAX << (rows.len() % 64);
        }
        for i in 0..M {
            let mut bits = y.mask[i];
            while bits != 0 {
                let key = ((i + d) % M) * 32 + bits.trailing_zeros() as usize;
                for (dst, src) in banned.iter_mut().zip(&occupied[key]) {
                    *dst |= *src;
                }
                bits &= bits - 1;
            }
        }
        let shifts: [Row; H] = std::array::from_fn(|t| shift(&y.a, d + t * M));
        for (word, &conflicts) in banned.iter().enumerate() {
            let mut choices = !conflicts;
            while choices != 0 {
                let a = word * 64 + choices.trailing_zeros() as usize;
                choices &= choices - 1;
                let x = &rows[a];
                let k = x.radius.max(y.radius);
                let both = x.repeat && y.repeat;
                p.disjoint[k] += 1;
                p.both[k] += u64::from(both);
                if shifts.iter().all(|z| ham(&x.a, z)) {
                    p.good[k] += 1;
                    p.good_both[k] += u64::from(both);
                    p.edges[a].push(b);
                }
            }
        }
    }
    p
}
impl Pairs {
    fn json(&self) -> String {
        format!("{{\"disjoint\":{:?},\"both_repeat\":{:?},\"compatible\":{:?},\"compatible_both_repeat\":{:?}}}",self.disjoint,self.both,self.good,self.good_both)
    }
}
fn related(g: &[Pairs; 2], a: usize, b: usize, d: usize) -> bool {
    let (a, b, d) = if d <= 2 { (a, b, d) } else { (b, a, M - d) };
    g[d - 1].edges[a].binary_search(&b).is_ok()
}
fn spaced_triples(rows: &[Candidate], g: &[Pairs; 2]) -> Layer {
    let mut totals = [0; K + 1];
    for (a, next) in g[1].edges.iter().enumerate() {
        for &b in next {
            for &c in &g[1].edges[b] {
                if related(g, a, c, 4) {
                    let k = rows[a].radius.max(rows[b].radius).max(rows[c].radius);
                    totals[k] += 1;
                }
            }
        }
    }
    totals
}
fn extend(
    rows: &[Candidate],
    g: &[Pairs; 2],
    word: &mut Vec<usize>,
    counts: &mut [Layer; M],
    first: &mut Option<Vec<usize>>,
) {
    let n = word.len();
    let k = word.iter().map(|&a| rows[a].radius).max().unwrap();
    counts[n - 1][k] += 1;
    if n == M {
        if first.is_none() {
            *first = Some(word.clone())
        }
        return;
    }
    for &b in &g[0].edges[word[n - 1]] {
        if (0..n - 1).all(|i| related(g, word[i], b, n - i)) {
            word.push(b);
            extend(rows, g, word, counts, first);
            word.pop();
        }
    }
}
fn witness(rows: &[Candidate], word: &[usize]) -> String {
    let factors = (0..Q)
        .map(|j| {
            let a = shift(&rows[word[j % M]].a, j);
            let pairs = (0..Q)
                .filter(|&x| x < a[x] as usize)
                .map(|x| format!("[{},{}]", x, a[x]))
                .collect::<Vec<_>>();
            format!("[{}]", pairs.join(","))
        })
        .collect::<Vec<_>>();
    format!("{{\"order\":66,\"factors\":[{}]}}\n", factors.join(","))
}
fn main() {
    let args = env::args().collect::<Vec<_>>();
    assert!(
        (4..=5).contains(&args.len()),
        "free_pairs PREFIX SEED_ID RADIUS [rows-only]"
    );
    let prefix = &args[1];
    let seed_id = args[2].parse().unwrap();
    let radius: usize = args[3].parse().unwrap();
    assert!(radius <= K);
    let mut pool = Pool::new(seed(seed_id));
    pool.generate(radius);
    let rows = &pool.rows;
    println!("pool={}", rows.len());
    let mut body = format!(
        "{{\"seed\":{},\"radius\":{},\"distinct\":{:?},\"self\":{:?},\"repeat\":{:?}",
        seed_id, radius, pool.distinct, pool.eligible, pool.repeat
    );
    if let Some(mode) = args.get(4) {
        assert_eq!(mode, "rows-only");
        body.push_str(",\"pairs_complete\":false}\n");
    } else {
        let g = std::array::from_fn(|i| compare(rows, i + 1));
        let mut first = None;
        let mut counts = [[0; K + 1]; M];
        for i in 0..rows.len() {
            extend(rows, &g, &mut vec![i], &mut counts, &mut first);
        }
        if let Some(w) = first {
            save(&format!("{prefix}.solution.json"), &witness(rows, &w));
        }
        body.push_str(&format!(
            ",\"pairs_complete\":true,\"delta1\":{},\"delta2\":{},\"compatible_prefixes\":{:?},\"spaced_triples\":{:?}}}\n",
            g[0].json(),
            g[1].json(),
            counts,
            spaced_triples(rows,&g)
        ));
    }
    println!("{body}");
    save(&format!("{prefix}.json"), &body);
}

#[cfg(test)]
mod tests {
    use super::*;

    // Traverse the actual uncompressed union on 66 vertices using DFS.
    fn connected(a: &Row, b: &Row) -> bool {
        let mut todo = vec![Q];
        let mut seen = [false; Q + 1];
        seen[Q] = true;
        while let Some(x) = todo.pop() {
            for y in [a[x] as usize, b[x] as usize] {
                if !seen[y] {
                    seen[y] = true;
                    todo.push(y);
                }
            }
        }
        seen.into_iter().all(|v| v)
    }
    #[test]
    fn direct_pairs() {
        for id in 0..=1 {
            let mut p = Pool::new(seed(id));
            p.generate(3);
            let mut seen = std::collections::HashSet::new();
            for row in &p.rows {
                assert_eq!(masks(&row.a), row.mask);
                assert!(seen.insert(row.a));
                assert_eq!(
                    (1..Q).filter(|&x| row.a[x] != p.orig[x]).count(),
                    2 * row.radius
                );
                for s in 1..H {
                    assert!(connected(&row.a, &shift(&row.a, s * M)))
                }
            }
            for d in 1..=2 {
                let g = compare(&p.rows, d);
                let mut total = [0; K + 1];
                for (i, x) in p.rows.iter().enumerate() {
                    for (j, y) in p.rows.iter().enumerate() {
                        let mut fits = true;
                        let mut all = true;
                        for t in 0..H {
                            let z = shift(&y.a, d + t * M);
                            if (0..Q).any(|v| x.a[v] == z[v]) {
                                fits = false;
                                break;
                            }
                            if all {
                                all = connected(&x.a, &z)
                            }
                        }
                        if fits {
                            total[x.radius.max(y.radius)] += 1;
                        }
                        assert_eq!(fits && all, g.edges[i].contains(&j));
                    }
                }
                assert_eq!(g.disjoint, total);
            }
        }
    }
    #[test]
    fn nonempty_edges() {
        let mut p = Pool::new(seed(1));
        p.generate(4);
        for d in 1..=2 {
            let g = compare(&p.rows, d);
            assert_eq!(g.good[4], 1);
            for (a, list) in g.edges.iter().enumerate() {
                for &b in list {
                    for t in 0..H {
                        assert!(connected(&p.rows[a].a, &shift(&p.rows[b].a, d + t * M)));
                    }
                }
            }
        }
    }
}
