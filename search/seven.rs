// Exactly seven complete multiplication-by-16 triples, streamed by support.
// Fully checks a starter only if its first 31 shift tests all pass.
#![allow(dead_code)]
mod common;
use common::*;
include!("orbit_shared.rs");
type T = Template<11>;
const ALL: u32 = (1 << 30) - 1;
const VM: u32 = (1 << 20) - 1;

fn tasks(a: &Matrix) -> Vec<u32> {
    let mut actions = Vec::new();
    for u in 1..65 {
        if gcd(u, 65) != 1 {
            continue;
        }
        let mut perm = [0u32; 30];
        for x in 1..65 {
            if a.vm[x] != 0 {
                perm[a.vm[x].trailing_zeros() as usize] = a.vm[x * u % 65];
                perm[a.dm[x].trailing_zeros() as usize] = a.dm[x * u % 65];
            }
        }
        if !actions.contains(&perm) {
            actions.push(perm)
        }
    }
    assert_eq!(actions.len(), 16);
    let image = |mut bits: u32, p: &[u32; 30]| {
        let mut z = 0;
        while bits != 0 {
            z |= p[bits.trailing_zeros() as usize];
            bits &= bits - 1
        }
        z
    };
    let diffs = (0u32..1024)
        .filter(|x| x.count_ones() == 3)
        .map(|x| x << 20)
        .collect::<Vec<_>>();
    let mut ans = Vec::new();
    for vs in 0u32..1 << 20 {
        if vs.count_ones() != 6 || actions.iter().any(|p| image(vs, p) < vs) {
            continue;
        }
        let stabilizer = actions
            .iter()
            .filter(|p| image(vs, p) == vs)
            .collect::<Vec<_>>();
        for &ds in &diffs {
            if stabilizer.iter().all(|p| image(ds, p) >= ds) {
                ans.push(vs | ds)
            }
        }
    }
    // Fixed permutation of tasks to spread the cost of supports across shards.
    let mut r = 7355629u64;
    for j in (1..ans.len()).rev() {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        ans.swap(j, (r >> 16) as usize % (j + 1))
    }
    ans
}

fn remainders(a: &Matrix, cols: u32) -> Vec<T> {
    let (mut v, mut d) = (0u128, 0u128);
    let mut units = Vec::new();
    for x in 1..65 {
        if x % 13 == 0 || a.vm[x] & cols != 0 {
            v |= 1 << x
        }
        if x % 13 == 0 || a.dm[x] & cols != 0 {
            d |= 1 << x
        }
    }
    for u in 2..65 {
        if gcd(u, 65) == 1
            && (1..65).all(|x| {
                let y = x * u % 65;
                (v >> x & 1) == (v >> y & 1) && (d >> x & 1) == (d >> y & 1)
            })
        {
            units.push(u)
        }
    }
    let mut out = Vec::new();
    complete::<11>(false, &mut [0; 130], v, d, cols, &mut out, v);
    out.retain(|t| {
        units.iter().all(|&u| {
            let mut img = t.edges.map(|(x, y)| {
                let (x, y) = ((u * x as usize % 65) as u8, (u * y as usize % 65) as u8);
                (x.min(y), x.max(y))
            });
            img.sort_unstable();
            img >= t.edges
        })
    });
    out
}
include!("core_scan.rs");
impl Scan<'_> {
    fn process(&mut self, cols: u32) {
        let ts = remainders(self.matrix, cols);
        self.stats.raw += ts.len() as u64;
        self.templates.clear();
        for t in ts {
            let mut m = [0; 130];
            for (x, y) in t.edges {
                pair(&mut m, 65, x as usize, y as usize)
            }
            if !cut(&m) {
                self.templates.push(m)
            }
        }
        self.stats.retained += self.templates.len() as u64;
        if !self.templates.is_empty() {
            self.m = [0; 130];
            self.dfs(ALL ^ cols);
        }
        self.stats.done += 1;
    }
}
fn main() {
    run(tasks, |s, c| s.process(c))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shifts() {
        let a = Matrix::new();
        let mut d = ORDER;
        d.sort_unstable();
        assert_eq!(d, core::array::from_fn(|i| i + 1));
        let mut m = pattern(65);
        for (x, y) in [
            (1, 24),
            (2, 21),
            (3, 10),
            (4, 6),
            (5, 35),
            (7, 43),
            (8, 58),
            (9, 62),
            (19, 20),
            (22, 56),
        ] {
            row(&mut m, x, y);
            for shift in 1..=32 {
                // Only check complete matchings below.
                assert_eq!(a.dm[shift], a.dm[mu(shift)]);
            }
        }
        for shift in 1..=32 {
            assert_eq!(passes(&m, shift), length(&m, 65, shift) == 66)
        }
        for x in 1..65 {
            if x % 13 != 0 {
                m[x] = 0
            }
        }
        assert!(cut(&m));
        assert!(!cut(&[0; 130]));
    }
}
