// Change the labels in a set T of five vertices independently in every
// factor. Edges entirely outside T keep their original colour.
#[allow(dead_code)]
mod common;
use common::{now, save};
use std::collections::HashMap;

type Perm = [u8; 5];
type Base = [[u8; 66]; 65];
type Shape = [u8; 10];
type Set = [u8; 5];
const FULL: u128 = (1u128 << 120) - 1;

fn seed() -> Base {
    let mut mate = [[0u8; 66]; 65];
    let raw = include_str!("../results/k66_orbit16.mates.txt");
    let m: Vec<_> = raw
        .split_whitespace()
        .map(|w| w.parse::<usize>().unwrap())
        .collect();
    for i in 0..65 {
        mate[i][65] = i as u8;
        mate[i][i] = 65;
        for x in 1..65 {
            mate[i][(i + x) % 65] = ((m[x - 1] + i) % 65) as u8
        }
    }
    mate
}
fn sets() -> Vec<Set> {
    let mut out = vec![];
    for a in 1..63 {
        for b in a + 1..64 {
            for c in b + 1..65 {
                let s = [0u16, a, b, c];
                let mut keep = true;
                for anchor in s {
                    for u in [1, 16, 61] {
                        let mut img = s.map(|x| (65 + x - anchor) * u % 65);
                        img.sort_unstable();
                        if img < s {
                            keep = false
                        }
                    }
                }
                if keep {
                    out.push([65, 0, a as u8, b as u8, c as u8])
                }
            }
        }
    }
    out
}
fn permutations() -> Vec<Perm> {
    fn rec(p: &mut Perm, n: usize, out: &mut Vec<Perm>) {
        if n == 5 {
            out.push(*p);
            return;
        }
        for i in n..5 {
            p.swap(i, n);
            rec(p, n + 1, out);
            p.swap(i, n)
        }
    }
    let mut out = Vec::new();
    rec(&mut [0, 1, 2, 3, 4], 0, &mut out);
    out
}
fn shape(mate: &Base, t: Set, ix: &[u8; 66], i: usize, j: usize) -> Option<Shape> {
    let mut matching = [255; 10];
    let mut edges = 0;
    for a in 0..10 {
        if matching[a] != 255 {
            continue;
        }
        let mut col = a / 5;
        let mut x = t[a % 5] as usize;
        loop {
            x = mate[if col == 0 { i } else { j }][x] as usize;
            edges += 1;
            if ix[x] < 5 {
                let b = 5 * col + ix[x] as usize;
                matching[a] = b as u8;
                matching[b] = a as u8;
                break;
            }
            col ^= 1;
        }
    }
    // Reject if any component is entirely outside T.
    (edges == 66).then_some(matching)
}
fn compatible(s: Shape, p: Perm) -> bool {
    let mut glue = [0; 10];
    for a in 0..5 {
        glue[p[a] as usize] = a + 5;
        glue[a + 5] = p[a] as usize
    }
    let mut v = 0;
    for i in 1..=5 {
        v = glue[s[v] as usize];
        if v == 0 {
            return i == 5;
        }
    }
    false
}
fn recolour(base: &Base, t: Set, perms: &[Perm], choice: &[usize; 65]) -> Base {
    let mut out = [[0; 66]; 65];
    for i in 0..65 {
        let mut p: [u8; 66] = core::array::from_fn(|x| x as u8);
        for a in 0..5 {
            p[t[a] as usize] = t[perms[choice[i]][a] as usize]
        }
        for x in 0..66 {
            out[i][p[x] as usize] = p[base[i][x] as usize]
        }
    }
    out
}
fn direct(mate: &Base, i: usize, j: usize) -> bool {
    let mut x = 0;
    for k in 1..=33 {
        x = mate[j][mate[i][x] as usize] as usize;
        if x == 0 {
            return k == 33;
        }
    }
    false
}
struct Csp {
    base: Base,
    perm: Vec<Perm>,
    compose: Vec<[usize; 120]>,
    cache: HashMap<Shape, usize>,
    allowed: Vec<[u128; 120]>,
    id: [[usize; 65]; 65],
    choice: [usize; 65],
    nodes: u64,
    depth: usize,
}
impl Csp {
    fn new() -> Self {
        let p = permutations();
        let compose = p
            .iter()
            .map(|a| {
                core::array::from_fn(|j| {
                    let r = p[j].map(|x| a[x as usize]);
                    p.iter().position(|v| *v == r).unwrap()
                })
            })
            .collect();
        Self {
            base: seed(),
            perm: p,
            compose,
            cache: HashMap::new(),
            allowed: vec![],
            id: [[0; 65]; 65],
            choice: [0; 65],
            nodes: 0,
            depth: 0,
        }
    }
    fn get(&mut self, shape: Shape) -> usize {
        if let Some(&v) = self.cache.get(&shape) {
            return v;
        }
        let mut mask = [0u128; 120];
        for (j, &p) in self.perm.iter().enumerate() {
            if compatible(shape, p) {
                for (i, row) in mask.iter_mut().enumerate() {
                    *row |= 1 << self.compose[i][j]
                }
            }
        }
        let v = self.allowed.len();
        self.allowed.push(mask);
        self.cache.insert(shape, v);
        v
    }
    fn prepare(&mut self, t: Set) -> bool {
        let mut ix = [255; 66];
        for k in 0..5 {
            ix[t[k] as usize] = k as u8
        }
        for i in 0..65 {
            for j in 0..i {
                let Some(s) = shape(&self.base, t, &ix, i, j) else {
                    return false;
                };
                self.id[i][j] = self.get(s);
                let swap = |a: usize| (a + 5) % 10;
                let rev = core::array::from_fn(|a| swap(s[swap(a)] as usize) as u8);
                self.id[j][i] = self.get(rev);
            }
        }
        true
    }
    fn dfs(&mut self, mut dom: [u128; 65], free: u128) -> bool {
        self.nodes += 1;
        self.depth = self.depth.max(65 - free.count_ones() as usize);
        if free == 0 {
            return true;
        }
        let (mut col, mut n) = (0, 121);
        let mut z = free;
        while z != 0 {
            let i = z.trailing_zeros() as usize;
            z &= z - 1;
            let k = dom[i].count_ones();
            if k < n {
                col = i;
                n = k;
                if n == 1 {
                    break;
                }
            }
        }
        let left = free ^ (1 << col);
        while dom[col] != 0 {
            let p = dom[col].trailing_zeros() as usize;
            dom[col] &= dom[col] - 1;
            let mut next = dom;
            let mut z = left;
            let mut ok = true;
            while z != 0 {
                let i = z.trailing_zeros() as usize;
                z &= z - 1;
                next[i] &= self.allowed[self.id[col][i]][p];
                if next[i] == 0 {
                    ok = false;
                    break;
                }
            }
            if ok {
                self.choice[col] = p;
                if self.dfs(next, left) {
                    return true;
                }
            }
        }
        false
    }
    fn solve(&mut self, t: Set) -> bool {
        if !self.prepare(t) {
            return false;
        }
        let mut d = [FULL; 65];
        // The same permutation of T applied to all output factors is immaterial.
        d[0] = 1;
        self.dfs(d, (1u128 << 65) - 1)
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 3, "interface5 prefix deadline_unix");
    let prefix = &args[1];
    let end = args[2].parse::<u64>().unwrap();
    let mut c = Csp::new();
    let all = sets();
    let path = format!("{prefix}.state");
    let mut done = 0;
    let mut last = now();
    if let Ok(data) = std::fs::read_to_string(&path) {
        let v = data
            .split_whitespace()
            .map(|w| w.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(v[0], all.len() as u64);
        done = v[1] as usize;
        c.nodes = v[2];
        c.depth = v[3] as usize;
    }
    loop {
        let stop = done == all.len() || now() >= end;
        if stop || now() >= last + 30 || done == 1 {
            let info = format!("{} {} {} {}", all.len(), done, c.nodes, c.depth);
            save(&path, &info);
            last = now();
            println!("{last} {info}");
        }
        if stop {
            break;
        }
        let t = all[done];
        if c.solve(t) {
            let m = recolour(&c.base, t, &c.perm, &c.choice);
            for i in 0..65 {
                for j in 0..i {
                    assert!(direct(&m, i, j))
                }
            }
            let factors = m.map(|row| {
                (0..66)
                    .filter(|&i| i < row[i] as usize)
                    .map(|i| [i, row[i] as usize])
                    .collect::<Vec<_>>()
            });
            save(
                &format!("{prefix}.solution.json"),
                &format!("{{\"order\":66,\"factors\":{:?}}}", factors),
            );
            return;
        }
        done += 1
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn crosscheck() {
        let mut c = Csp::new();
        assert_eq!(c.perm[0], [0, 1, 2, 3, 4]);
        assert!(!c.prepare([65, 0, 13, 26, 39]));
        let all = sets();
        for t in all.iter().step_by(419) {
            if !c.prepare(*t) {
                continue;
            }
            for p in 0..120 {
                let assignment = core::array::from_fn(|i| (p + 43 * i) % 120);
                let m = recolour(&c.base, *t, &c.perm, &assignment);
                for i in 0..65 {
                    for j in 0..65 {
                        if i == j {
                            continue;
                        }
                        assert_eq!(
                            direct(&m, i, j),
                            c.allowed[c.id[i][j]][assignment[i]] >> assignment[j] & 1 != 0
                        )
                    }
                }
            }
        }
    }
}
