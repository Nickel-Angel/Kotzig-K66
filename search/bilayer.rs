//! Two 33-vertex layers. Base near-matchings come from a perfect cyclic K34.
//! Produce compatible cross permutations with either 3- or 11-fold symmetry.
use std::{collections::HashSet, env, fs};
type P = [u8; 33];
type Ends = [[u8; 66]; 11];
fn inv(p: &P) -> P {
    let mut a = [0; 33];
    for i in 0..33 {
        a[p[i] as usize] = i as u8
    }
    a
}
fn one(p: &P, qi: &P) -> bool {
    let mut x = 0;
    for k in 1..=33 {
        x = qi[p[x] as usize] as usize;
        if x == 0 {
            return k == 33;
        }
    }
    unreachable!()
}
fn input(path: &str) -> P {
    let s = fs::read_to_string(path).unwrap();
    let t = s
        .split_once("\"starter\"")
        .unwrap()
        .1
        .split_once("]]")
        .unwrap()
        .0;
    let v = t
        .split(|c: char| !c.is_ascii_digit())
        .filter(|t| !t.is_empty())
        .map(|s| s.parse::<u8>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(v.len(), 32);
    let mut p = [0; 33];
    for e in v.chunks(2) {
        p[e[0] as usize] = e[1];
        p[e[1] as usize] = e[0]
    }
    assert!((1..33).all(|x| p[x] != 0 && p[p[x] as usize] as usize == x));
    p
}
fn ends(p: &P) -> Ends {
    let mut rows = [[0; 66]; 11];
    for i in 0..11 {
        for x in 0..33 {
            if i == x {
                rows[i][i] = (33 + i) as u8;
                rows[i][i + 33] = i as u8;
                continue;
            }
            let y = (p[(x + 33 - i) % 33] as usize + i) % 33;
            rows[i][x] = y as u8;
            rows[i][x + 33] = y as u8 + 33;
        }
    }
    rows
}
fn extend(out: &mut Ends, m: usize, x: usize, y: usize, final_row: bool) -> bool {
    for a in &mut out[..m] {
        for t in (0..33).step_by(m) {
            let u = a[x + t] as usize;
            let b = (y + t) % 33 + 33;
            if u == b {
                if final_row && t + m == 33 {
                    break;
                }
                return false;
            }
            let w = a[b] as usize;
            a[u] = w as u8;
            a[w] = u as u8
        }
    }
    true
}
struct Gen {
    m: usize,
    seed: u64,
    cap: usize,
    nodes: u64,
    limit: u64,
    rows: Vec<P>,
    seen: HashSet<P>,
    base: P,
}
impl Gen {
    fn rnd(&mut self, n: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        self.seed as usize % n
    }
    fn visit(&mut self, p: &mut P, x: usize, unused: u32, e: &Ends) {
        if self.nodes >= self.limit || self.rows.len() >= self.cap {
            return;
        }
        self.nodes += 1;
        let m = self.m;
        if x == m {
            let mut t = [0; 33];
            for i in 0..33 {
                t[i] = ((p[i % m] as usize + i / m * m) % 33) as u8
            }
            if self.seen.insert(t) {
                self.rows.push(t)
            }
            return;
        }
        let mut opts = [0; 33];
        let mut count = 0;
        for y in 0..33 {
            if y != x && unused >> (y % m) & 1 == 1 {
                opts[count] = y;
                count += 1
            }
        }
        while count > 0 {
            let j = self.rnd(count);
            let y = opts[j];
            count -= 1;
            opts[j] = opts[count];
            let mut a = *e;
            if extend(&mut a, m, x, y, x + 1 == m) {
                p[x] = y as u8;
                self.visit(p, x + 1, unused ^ (1 << (y % m)), &a);
                if self.nodes >= self.limit || self.rows.len() >= self.cap {
                    return;
                }
            }
        }
    }
    fn make(m: usize, base: P, seed: u64, cap: usize, limit: u64) -> Self {
        let mut g = Self {
            m,
            seed,
            cap,
            nodes: 0,
            limit,
            rows: Vec::new(),
            seen: HashSet::new(),
            base,
        };
        g.visit(&mut [0; 33], 0, (1 << m) - 1, &ends(&base));
        g
    }
}
fn orbit(p: &P, m: usize) -> Vec<P> {
    let mut out = Vec::new();
    for t in 0..m {
        let z = std::array::from_fn(|i| ((p[(i + 33 - t) % 33] as usize + t) % 33) as u8);
        out.push(z);
        out.push(inv(&z));
    }
    out
}
fn representatives(v: &[P], m: usize) -> Vec<P> {
    let mut known = HashSet::new();
    let mut out = vec![];
    for p in v {
        if known.contains(p) {
            continue;
        }
        // Translations by multiples of the other modulus preserve adjacency
        // to every vertex in the other list, but same-list edges may change.
        for t in 0..m {
            let z: P = std::array::from_fn(|i| ((p[(i + 33 - t) % 33] as usize + t) % 33) as u8);
            known.insert(z);
        }
        out.push(*p)
    }
    out
}
fn compatible(base: &P, p: &P) -> bool {
    let qi = inv(p);
    for i in 0..33 {
        let f = |x: usize| (base[(x + 33 - i) % 33] as usize + i) % 33;
        let mut x = i;
        for step in 0..=16 {
            let y = p[x] as usize;
            if y == i {
                if step != 16 {
                    return false;
                }
                break;
            }
            if step == 16 {
                return false;
            }
            x = f(qi[f(y)] as usize)
        }
    }
    true
}
fn triangles(p: &[P]) -> Vec<[usize; 3]> {
    let mut adj = vec![vec![]; p.len()];
    let mut out = vec![];
    for i in 0..p.len() {
        let ii = inv(&p[i]);
        let mut ok = vec![false; i];
        for j in 0..i {
            if one(&p[j], &ii) {
                for &k in &adj[j] {
                    if ok[k] {
                        out.push([i, j, k])
                    }
                }
                ok[j] = true;
                adj[i].push(j)
            }
        }
    }
    out
}
fn find(a: &[P], b: &[P]) -> Vec<P> {
    let tr = triangles(a);
    println!("first triples={}", tr.len());
    let mut best = vec![];
    let mut pools = vec![vec![]; a.len()];
    let mut seen = HashSet::new();
    for &v in &representatives(b, 11) {
        for p in [v, inv(&v)] {
            if seen.contains(&p) {
                continue;
            }
            let mut rows = vec![];
            for t in 0..11 {
                let w: P =
                    std::array::from_fn(|i| ((p[(i + 33 - t) % 33] as usize + t) % 33) as u8);
                if seen.insert(w) {
                    rows.push(w)
                }
            }
            let pinv = inv(&p);
            for (i, w) in a.iter().enumerate() {
                if one(w, &pinv) {
                    pools[i].extend(rows.iter().copied())
                }
            }
        }
    }
    println!(
        "second candidates={} joint edges={}",
        seen.len(),
        pools.iter().map(Vec::len).sum::<usize>()
    );
    for [i, j, k] in tr {
        let mut list = vec![];
        let ij = inv(&a[j]);
        let ik = inv(&a[k]);
        let mut chosen = vec![a[i], a[j], a[k]];
        let mut ext = vec![];
        'neighbors: for v in &pools[i] {
            if !one(v, &ij) || !one(v, &ik) {
                continue;
            }
            let vi = inv(v);
            if ext.is_empty() {
                ext = vec![*v]
            }
            for (t, w) in list.iter().enumerate() {
                if !one(w, &vi) {
                    continue;
                }
                if ext.len() < 2 {
                    ext = vec![*v, *w]
                }
                let wi = inv(w);
                for x in &list[..t] {
                    if one(x, &vi) && one(x, &wi) {
                        ext = vec![*v, *w, *x];
                        break 'neighbors;
                    }
                }
            }
            list.push(*v)
        }
        chosen.extend(ext);
        if chosen.len() > best.len() {
            best = chosen;
            if best.len() == 6 {
                break;
            }
        }
    }
    best
}
fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(
        args.len(),
        6,
        "bilayer K34.json seed cap node_limit output.json"
    );
    let seed = args[2].parse().unwrap();
    let cap = args[3].parse().unwrap();
    let limit = args[4].parse().unwrap();
    let p = input(&args[1]);
    let a = Gen::make(3, p, seed, 10000, 10000000);
    let b = Gen::make(11, p, seed, cap, limit);
    println!(
        "complete3={} nodes3={} rows11={} nodes11={}",
        a.rows.len(),
        a.nodes,
        b.rows.len(),
        b.nodes
    );
    let out = find(&a.rows, &b.rows);
    for (i, f) in out.iter().enumerate() {
        assert!(compatible(&p, f));
        assert!(out[..i].iter().all(|g| one(g, &inv(f))))
    }
    println!("clique={}", 33 + out.len());
    fs::write(&args[5],format!("{{\"base\":{:?},\"cross\":{:?},\"nodes3\":{},\"nodes11\":{},\"rows3\":{},\"rows11\":{}}}\n",p,out,a.nodes,b.nodes,a.rows.len(),b.rows.len())).unwrap();
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn maps() {
        let base = std::array::from_fn(|x| ((33 - x) % 33) as u8);
        for m in [3, 11] {
            let all = Gen::make(m, base, 991, 256, 100000);
            for p in &all.rows {
                assert!(compatible(&all.base, p));
                for t in orbit(p, m) {
                    assert!(compatible(&all.base, &t))
                }
            }
        }
    }
    #[test]
    fn relative() {
        let p = std::array::from_fn(|i| ((i + 1) % 33) as u8);
        let q = std::array::from_fn(|i| ((i + 3) % 33) as u8);
        assert!(one(&p, &inv(&q)));
        assert!(!one(&p, &inv(&p)))
    }
}
