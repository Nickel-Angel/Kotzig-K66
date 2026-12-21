// Native cross-check of multistarter.py's exact cover and constant words.
// Input: 32 directed distances, then one or more 32-byte quotient templates.
// Output per template: ASCII counts line followed by 65 bytes per viable row.
use std::io::{Read, Write};
type Mate = [u8; 130];
type Set = [u64; 3];
#[derive(Clone, Copy, Default)]
struct Choice {
    x: usize,
    y: usize,
    mask: u128,
    blocked: Set,
}
struct Solver {
    choices: Vec<Choice>,
    cols: [Set; 96],
    nodes: u64,
    full: u64,
    m: Mate,
    pool: Vec<Mate>,
}
fn ham(a: &Mate, b: &Mate, d: usize) -> bool {
    let mut x = 0;
    for _ in 0..32 {
        let y = b[x + 65 - d] as usize;
        if y == 0 {
            return false;
        }
        x = a[y + d] as usize;
    }
    x == d
}
fn compatible(a: &Mate, b: &Mate, gap: usize) -> bool {
    (gap..65).step_by(13).all(|d| ham(a, b, d))
}
impl Solver {
    fn new(ds: &[u8], starts: &[u8]) -> Self {
        let mut s = Self {
            choices: vec![],
            cols: [[0; 3]; 96],
            nodes: 0,
            full: 0,
            m: [0; 130],
            pool: vec![],
        };
        for (i, (&d, &r)) in ds.iter().zip(starts).enumerate() {
            for x in (r as usize..65).step_by(13) {
                let y = (x + d as usize) % 65;
                if x == 0 || y == 0 {
                    continue;
                }
                let id = s.choices.len();
                let mut c = Choice {
                    x,
                    y,
                    ..Choice::default()
                };
                for k in [x - 1, y - 1, 64 + i] {
                    s.cols[k][id / 64] |= 1 << (id % 64);
                    c.mask |= 1 << k;
                }
                s.choices.push(c)
            }
        }
        for c in &mut s.choices {
            let mut rem = c.mask;
            while rem != 0 {
                let i = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                for j in 0..3 {
                    c.blocked[j] |= s.cols[i][j]
                }
            }
        }
        s
    }
    fn dfs(&mut self, pending: u128, available: Set) {
        self.nodes += 1;
        if pending == 0 {
            self.full += 1;
            if ham(&self.m, &self.m, 13) && ham(&self.m, &self.m, 26) {
                self.pool.push(self.m)
            }
            return;
        }
        let mut best = 200;
        let mut select = [0u64; 3];
        let mut rem = pending;
        while rem != 0 {
            let c = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            let temp: Set = std::array::from_fn(|i| self.cols[c][i] & available[i]);
            let n = temp.iter().map(|w| w.count_ones()).sum::<u32>();
            if n < best {
                select = temp;
                best = n;
                if n <= 1 {
                    break;
                }
            }
        }
        for (i, mut bits) in select.into_iter().enumerate() {
            while bits != 0 {
                let id = 64 * i + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let c = self.choices[id];
                self.m[c.x] = c.y as u8;
                self.m[c.x + 65] = c.y as u8;
                self.m[c.y] = c.x as u8;
                self.m[c.y + 65] = c.x as u8;
                self.dfs(
                    pending ^ c.mask,
                    std::array::from_fn(|j| available[j] & !c.blocked[j]),
                );
            }
        }
    }
}
fn extend(pool: &[Mate], next: &[Vec<usize>], seq: &mut Vec<usize>, hist: &mut [u64; 14]) -> bool {
    let k = seq.len();
    hist[k] += 1;
    if k == 13 {
        return true;
    }
    for &j in &next[seq[k - 1]] {
        if (2..=k).all(|d| compatible(&pool[seq[k - d]], &pool[j], d)) {
            seq.push(j);
            if extend(pool, next, seq, hist) {
                return true;
            }
            seq.pop();
        }
    }
    false
}
fn main() {
    let mut input = vec![];
    std::io::stdin().read_to_end(&mut input).unwrap();
    assert!(input.len() >= 64 && input.len() % 32 == 0);
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for xs in input[32..].chunks_exact(32) {
        let mut s = Solver::new(&input[..32], xs);
        s.dfs((1u128 << 96) - 1, [u64::MAX; 3]);
        let n = s.pool.len();
        let next: Vec<Vec<usize>> = s
            .pool
            .iter()
            .map(|a| (0..n).filter(|&j| compatible(a, &s.pool[j], 1)).collect())
            .collect();
        let mut hist = [0; 14];
        hist[0] = u64::from(n != 0);
        let mut seq = vec![];
        for j in 0..n {
            seq.push(j);
            if extend(&s.pool, &next, &mut seq, &mut hist) {
                break;
            }
            seq.pop();
        }
        write!(out, "{} {} {}", s.nodes, s.full, n).unwrap();
        for x in hist {
            write!(out, " {x}").unwrap()
        }
        for x in seq {
            write!(out, " {x}").unwrap()
        }
        writeln!(out).unwrap();
        for m in s.pool {
            out.write_all(&m[..65]).unwrap()
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compare_with_direct() {
        let mut m = [0u8; 130];
        for i in 1..65 {
            m[i] = (65 - i) as u8;
            m[65 + i] = m[i];
        }
        for d in 1..65 {
            let mut v = 0u128;
            let mut x = 0;
            for _ in 0..66 {
                if v >> x & 1 != 0 {
                    break;
                }
                v |= 1 << x;
                let y = (m[(x + 65 - d) % 65] as usize + d) % 65;
                if x == d {
                    break;
                }
                v |= 1 << y;
                x = m[y] as usize;
            }
            assert_eq!(ham(&m, &m, d), v.count_ones() == 65)
        }
    }
}
