//! Census of two-fixed-pole cyclic and quaternion even starters on K_(q+2).
//! q=8,16,32. See notes/groups64.md. No external dependencies.
#[allow(dead_code)]
mod common;
use common::{now, save};
use std::io::Write;
type Row = [u8; 256];
type Path = [u8; 16];
#[derive(Clone, Copy)]
struct Prefix {
    path: Path,
    used: usize,
    rem: u32,
    stab: u64,
    len: usize,
}
struct Group {
    q: usize,
    m: usize,
    bits: usize,
    left: Vec<Row>,
    inv: Row,
    diff: [[u8; 16]; 16],
    flips: [[u8; 16]; 16],
    cap: Vec<u32>,
    init: u32,
    ends: usize,
    vars: [u16; 16],
    autos: Vec<Path>,
    lt: [[u64; 16]; 16],
    eq: [[u64; 16]; 16],
    order: [usize; 16],
}
fn product(q: usize, qt: bool, x: usize, y: usize) -> usize {
    if !qt {
        return (x + y) % q;
    }
    let m = q / 2;
    let r = q / 4;
    let a = x % r + x / m * r;
    let b = y % r + y / m * r;
    let e = (a + if x & r == 0 { b } else { m - b + (y & r) }) % m;
    e % r + ((x ^ y) & r) + e / r * m
}
impl Group {
    fn new(q: usize, qt: bool) -> Self {
        assert!(matches!(q, 8 | 16 | 32));
        let m = q / 2;
        let r = m / 2;
        let mut g = Self {
            q,
            m,
            bits: 0,
            left: vec![[0; 256]; q],
            inv: [0; 256],
            diff: [[0; 16]; 16],
            flips: [[0; 16]; 16],
            cap: vec![0; 1 << m],
            init: 0,
            ends: 0,
            vars: [0; 16],
            autos: vec![],
            lt: [[0; 16]; 16],
            eq: [[0; 16]; 16],
            order: [0; 16],
        };
        for i in 0..q {
            for j in 0..q {
                let x = product(q, qt, i, j);
                g.left[i][j] = x as u8;
                if x == 0 {
                    g.inv[i] = j as u8
                }
            }
            g.left[i][q] = q as u8;
            g.left[i][q + 1] = (q + 1) as u8;
        }
        for i in 0..m {
            for j in 0..m {
                let x = g.left[g.inv[i] as usize][j] as usize;
                let d = (x % m).min(g.inv[x] as usize % m);
                g.diff[i][j] = d as u8;
                g.flips[i][j] = u8::from(x.min(g.inv[x] as usize) != d);
            }
        }
        // One low bit for the first occurrence, one high bit for the second.
        for i in 1..m {
            let d = g.diff[0][i] as usize;
            let first = g.init & (1 << d) == 0;
            g.init |= 1 << (d + if first { 0 } else { 16 });
            if first && d != 1 && !(qt && d == r) {
                g.vars[d] = 1 << g.bits;
                g.bits += 1;
            }
            if i % 2 == 0 && (!qt || i < r) {
                g.ends |= 1 << i;
            }
        }
        for s in 1usize..1 << m {
            let i = s.trailing_zeros() as usize;
            let mut todo = s & (s - 1);
            let mut cap = g.cap[todo];
            while todo != 0 {
                let j = todo.trailing_zeros() as usize;
                let b = 1u32 << g.diff[i][j];
                cap |= b | ((cap & b) << 16);
                todo &= todo - 1;
            }
            g.cap[s] = cap;
        }
        // Images of a under odd exponents. In the quaternion case b can
        // additionally be sent to a^v b. Work modulo the central involution.
        let aorder = if qt { r } else { m };
        for u in (1..aorder).step_by(2) {
            for v in 0..if qt { r } else { 1 } {
                let mut p = [0u8; 16];
                for i in 0..m {
                    p[i] = ((i * u + (i / aorder) * v) % aorder + (i / aorder) * aorder) as u8;
                }
                let b = 1u64 << g.autos.len();
                for i in 0..m {
                    for j in 0..m {
                        if (p[i] as usize) < j {
                            g.lt[i][j] |= b
                        }
                        if p[i] as usize == j {
                            g.eq[i][j] |= b
                        }
                    }
                }
                g.autos.push(p);
            }
        }
        for i in 1..m {
            g.order[i - 1] = i;
        }
        // First test the involution classes of H, which already include
        // the complete orbit under inversion and multiplication by z.
        g.order[..m - 1].sort_by_key(|&i| (g.inv[i] as usize % m != i, i));
        g
    }
    fn root(&self) -> Prefix {
        Prefix {
            path: [0; 16],
            used: 1,
            rem: self.init,
            stab: (1u64 << self.autos.len()) - 1,
            len: 1,
        }
    }
    fn extend<F: FnMut(&Self, &Prefix)>(&self, node: &mut Prefix, until: usize, f: &mut F) {
        if node.len == until {
            f(self, node);
            return;
        }
        let old = *node;
        let x = old.path[old.len - 1] as usize;
        let mut rest = ((1 << self.m) - 1) ^ old.used;
        if rest & self.ends == 0 || (self.cap[rest | (1 << x)] & old.rem) != old.rem {
            return;
        }
        while rest != 0 {
            let y = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            let b = 1u32 << self.diff[x][y];
            if old.rem & b == 0 || old.stab & self.lt[y][y] != 0 {
                continue;
            }
            node.used = old.used | (1 << y);
            node.rem = old.rem ^ if old.rem & (b << 16) != 0 { b << 16 } else { b };
            node.stab = old.stab & self.eq[y][y];
            node.path[old.len] = y as u8;
            node.len = old.len + 1;
            self.extend(node, until, f);
        }
    }
    fn prefixes(&self) -> Vec<Prefix> {
        let mut out = Vec::new();
        self.extend(&mut self.root(), 5.min(self.m), &mut |_, p| out.push(*p));
        out
    }
    fn rev_smaller(&self, p: &Path) -> bool {
        let mut stab = (1u64 << self.autos.len()) - 1;
        let rev = &self.left[self.inv[p[self.m - 1] as usize] as usize];
        for i in 1..self.m {
            let x = rev[p[self.m - 1 - i] as usize] as usize % self.m;
            let y = p[i] as usize;
            if stab & self.lt[x][y] != 0 {
                return true;
            }
            stab &= self.eq[x][y];
            if stab == 0 {
                break;
            }
        }
        false
    }
}
#[derive(Default, Clone, Debug, PartialEq, Eq)]
struct Stats {
    done: usize,
    paths: u64,
    kept: u64,
    examined: u64,
    rows: Vec<Vec<u8>>,
}
fn connect(f: &mut Row, x: usize, y: usize) {
    f[x] = y as u8;
    f[y] = x as u8;
}
impl Group {
    fn make(&self, p: &Path) -> (Row, [u16; 10]) {
        let mut f = [0u8; 256];
        connect(&mut f, self.q, 0);
        let mut changed = [0u16; 10];
        let mut rem = self.init;
        let mut incoming = 0;
        let mut vars = 0u16;
        for i in 1..self.m {
            let x = p[i - 1] as usize;
            let y = p[i] as usize;
            let d = self.diff[x][y];
            let b = 1u32 << d;
            let repeated = self.init & (b << 16) != 0;
            let high = rem & (b << 16) != 0;
            rem ^= if high { b << 16 } else { b };
            let outgoing = incoming ^ self.m;
            let carry = repeated && ((self.flips[x][y] != 0) ^ (!high));
            incoming = y + ((outgoing & self.m) ^ (usize::from(carry) * self.m));
            connect(&mut f, outgoing, incoming);
            vars ^= self.vars[d as usize];
            let mut mask = vars;
            while mask != 0 {
                changed[mask.trailing_zeros() as usize] |= 1 << y;
                mask &= mask - 1;
            }
        }
        connect(&mut f, incoming ^ self.m, self.q + 1);
        debug_assert_eq!(rem, 0);
        (f, changed)
    }
    fn flip(&self, f: &mut Row, mut mask: u16) {
        while mask != 0 {
            let x = mask.trailing_zeros() as usize;
            let y = x + self.m;
            let a = f[x] as usize;
            let b = f[y] as usize;
            connect(f, x, b);
            connect(f, y, a);
            mask &= mask - 1;
        }
    }
    #[inline(always)]
    fn perfect(&self, f: &Row, order: &mut [usize; 16]) -> bool {
        for i in 0..self.m - 1 {
            let d = order[i];
            let a = &self.left[d];
            let b = &self.left[self.inv[d] as usize];
            // First follow dF from A to d. The next F edge returns to A iff x = 0.
            let mut x = d as u8;
            for _ in 1..self.m {
                x = a[f[b[f[x as usize] as usize] as usize] as usize];
                if x == 0 {
                    if i > 0 {
                        order.swap(i, i - 1);
                    }
                    return false;
                }
            }
        }
        true
    }
    fn census(&self, p: &Path, s: &mut Stats) {
        s.paths += 1;
        if self.rev_smaller(p) {
            return;
        }
        s.kept += 1;
        s.examined += 1 << self.bits;
        let (mut f, changed) = self.make(p);
        let mut order = self.order;
        for i in 0usize..1 << self.bits {
            if i > 0 {
                self.flip(&mut f, changed[i.trailing_zeros() as usize]);
            }
            if self.perfect(&f, &mut order) {
                assert!(self.explicit(&f));
                s.rows.push(f[..self.q + 2].to_vec());
            }
        }
    }
    fn explicit(&self, f: &Row) -> bool {
        let mut used = [0u64; 34];
        let mut rows = Vec::<Row>::new();
        for d in 0..=self.q {
            let mut h = [0; 256];
            if d == self.q {
                for x in 0..self.m {
                    connect(&mut h, x, x + self.m);
                }
                connect(&mut h, self.q, self.q + 1);
            } else {
                for x in 0..self.q + 2 {
                    h[self.left[d][x] as usize] = self.left[d][f[x] as usize];
                }
            }
            for i in 0..self.q + 2 {
                let y = h[i] as usize;
                assert!(y != i && h[y] as usize == i && used[i] & (1 << y) == 0);
                used[i] |= 1 << y;
            }
            rows.push(h);
        }
        for (i, a) in rows.iter().enumerate() {
            for b in &rows[..i] {
                let mut seen = 0u64;
                let mut todo = 1u64;
                while todo != 0 {
                    let x = todo.trailing_zeros() as usize;
                    seen |= 1 << x;
                    todo &= todo - 1;
                    todo |= ((1 << a[x]) | (1 << b[x])) & !seen;
                }
                if seen.count_ones() as usize != self.q + 2 {
                    return false;
                }
            }
        }
        true
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert!(
        args.len() == 5,
        "k34 C32|Q32 prefix deadline_unix prefix_limit_or0"
    );
    let tag = &args[1];
    let qt = match &tag[..1] {
        "C" => false,
        "Q" => true,
        _ => panic!(),
    };
    let g = Group::new(tag[1..].parse().unwrap(), qt);
    let prefix = &args[2];
    let end: u64 = args[3].parse().unwrap();
    let limit: usize = args[4].parse().unwrap();
    let work = g.prefixes();
    let file = format!("{prefix}.state");
    let mut s = Stats::default();
    if let Ok(data) = std::fs::read_to_string(&file) {
        let mut lines = data.lines();
        let mut fields = lines.next().unwrap().split_whitespace();
        assert_eq!(fields.next().unwrap(), tag);
        let mut fields = fields.map(|k| k.parse::<u64>().unwrap());
        assert_eq!(fields.next(), Some(work.len() as u64));
        s.done = fields.next().unwrap() as usize;
        s.paths = fields.next().unwrap();
        s.kept = fields.next().unwrap();
        s.examined = fields.next().unwrap();
        let count = fields.next().unwrap();
        for line in lines {
            let row: Vec<u8> = line
                .split_whitespace()
                .map(|k| k.parse().unwrap())
                .collect();
            assert_eq!(row.len(), g.q + 2);
            s.rows.push(row);
        }
        assert_eq!(s.rows.len() as u64, count);
        assert_eq!(s.examined, s.kept << g.bits);
    }
    let mut next = now() + 20;
    loop {
        let stop =
            s.done == work.len() || (limit != 0 && s.done >= limit) || (end != 0 && now() >= end);
        if stop || now() >= next {
            let header = format!(
                "{tag} {} {} {} {} {} {}",
                work.len(),
                s.done,
                s.paths,
                s.kept,
                s.examined,
                s.rows.len()
            );
            let mut checkpoint = format!("{header}\n");
            for row in &s.rows {
                checkpoint.push_str(
                    &row.iter()
                        .map(|x| x.to_string())
                        .collect::<Vec<_>>()
                        .join(" "),
                );
                checkpoint.push('\n');
            }
            save(&file, &checkpoint);
            println!("{} {header} stop={stop}", now());
            std::io::stdout().flush().unwrap();
            next = now() + 20;
        }
        if stop {
            let result=format!("{{\"group\":\"{}\",\"prefixes\":{},\"done\":{},\"normalized_paths\":{},\"after_reversal\":{},\"examined\":{},\"seeds\":{:?}}}\n",tag,work.len(),s.done,s.paths,s.kept,s.examined,s.rows);
            save(&format!("{prefix}.json"), &result);
            return;
        }
        let mut root = work[s.done];
        g.extend(&mut root, g.m, &mut |group, p| {
            group.census(&p.path, &mut s)
        });
        s.done += 1;
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn full_rows() {
        for qt in [false, true] {
            for q in [8, 16, 32] {
                let g = Group::new(q, qt);
                let mut count = 0;
                for mut root in g.prefixes() {
                    g.extend(&mut root, g.m, &mut |_, p| {
                        if count >= 4 && q == 32 {
                            return;
                        }
                        count += 1;
                        let (mut f, c) = g.make(&p.path);
                        for i in 0usize..1 << g.bits {
                            if i > 0 {
                                g.flip(&mut f, c[i.trailing_zeros() as usize]);
                            }
                            let direct = g.explicit(&f);
                            assert_eq!(g.perfect(&f, &mut g.order.clone()), direct);
                        }
                    });
                    if count >= 4 && q == 32 {
                        break;
                    }
                }
                println!("{}{} tested_paths={}", if qt { "Q" } else { "C" }, q, count);
            }
        }
    }
    #[test]
    fn symmetry() {
        for qt in [false, true] {
            for q in [8, 16, 32] {
                let g = Group::new(q, qt);
                for a in &g.autos {
                    for i in 0..g.m {
                        for j in 0..g.m {
                            assert_eq!(
                                a[g.left[i][j] as usize % g.m] as usize,
                                g.left[a[i] as usize][a[j] as usize] as usize % g.m
                            );
                        }
                    }
                }
                if q == 32 {
                    continue;
                }
                let mut paths = Vec::<Path>::new();
                let mut s = Stats::default();
                for mut root in g.prefixes() {
                    g.extend(&mut root, g.m, &mut |_, p| {
                        paths.push(p.path);
                        g.census(&p.path, &mut s)
                    });
                }
                let mut all = std::collections::BTreeSet::new();
                let mut yes = 0;
                fn plain(
                    g: &Group,
                    i: usize,
                    p: &mut Path,
                    used: usize,
                    c: &mut std::collections::BTreeSet<Path>,
                    yes: &mut usize,
                ) {
                    if i == g.m {
                        let mut count = [0usize; 16];
                        let mut need = [0usize; 16];
                        for j in 1..g.m {
                            count[g.diff[p[j - 1] as usize][p[j] as usize] as usize] += 1;
                            need[g.diff[0][j] as usize] += 1;
                        }
                        if count != need {
                            return;
                        }
                        let (mut f, b) = g.make(p);
                        for k in 0usize..1 << g.bits {
                            if k > 0 {
                                g.flip(&mut f, b[k.trailing_zeros() as usize])
                            }
                            *yes += usize::from(g.explicit(&f));
                        }
                        c.insert(*p);
                        return;
                    }
                    for x in 1..g.m {
                        if used & (1 << x) == 0 {
                            p[i] = x as u8;
                            plain(g, i + 1, p, used | (1 << x), c, yes);
                        }
                    }
                }
                plain(&g, 1, &mut [0; 16], 1, &mut all, &mut yes);
                let mut all_from_canon = std::collections::BTreeSet::new();
                for p in &paths {
                    if g.rev_smaller(p) {
                        continue;
                    }
                    let rev = &g.left[g.inv[p[g.m - 1] as usize] as usize];
                    for a in &g.autos {
                        let mut u = [0; 16];
                        let mut v = [0; 16];
                        for i in 0..g.m {
                            u[i] = a[p[i] as usize];
                            v[i] = a[rev[p[g.m - 1 - i] as usize] as usize % g.m];
                        }
                        assert!(*p <= u && *p <= v);
                        all_from_canon.insert(u);
                        all_from_canon.insert(v);
                    }
                }
                assert_eq!(all, all_from_canon);
                if qt && q == 16 {
                    assert_eq!((all.len(), yes), (48, 16))
                }
                println!(
                    "qt={qt} q={q} paths={} yes={yes} canonical={} rev={} seeds={}",
                    all.len(),
                    s.paths,
                    s.kept,
                    s.rows.len()
                );
            }
        }
    }
}
