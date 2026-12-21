// Symbolic elimination for projected paths. A proper component cuts out an
// affine subspace of lift masks. Its paired shift eliminates the complement
// pattern, so only differences of entry-sheet forms have to stay constant.
#[allow(dead_code)]
mod even;
use even::*;

type Basis = [u16; 16]; // row i has highest bit i, bit 0 is the constant
#[derive(Default)]
struct Counts {
    samples: u64,
    shifts: u64,
    rejected: u64,
}
struct Path {
    l: Lifts,
    m: usize,
    bits: usize,
    coeff: [[u16; 32]; 32],
}
fn solve_point(b: &Basis) -> u16 {
    let mut w = 1;
    for i in 1..16 {
        if (b[i] & w).count_ones() & 1 == 1 {
            w |= 1 << i
        }
    }
    w
}
fn add(b: &mut Basis, mut v: u16) -> usize {
    while v > 1 {
        let i = v.ilog2() as usize;
        if b[i] == 0 {
            b[i] = v;
            return i;
        }
        v ^= b[i];
    }
    assert_eq!(v, 0);
    0
}
#[inline(always)]
fn projected(v: usize, m: usize) -> u32 {
    if v < m {
        1 << v
    } else if v < m * 2 {
        1 << (v - m)
    } else {
        0
    }
}
impl Path {
    fn new(path: Vec<usize>) -> Self {
        let m = path.len();
        assert!(m % 2 == 0 && (4..=32).contains(&m));
        let bits = m / 2 - 1;
        let l = Lifts::new(path.clone());
        let mut a = [0; 32];
        for k in 0..bits {
            let col = l.choices(1 << k) ^ l.choices(0);
            for i in 1..m {
                if col >> (i - 1) & 1 != 0 {
                    a[path[i]] |= 2 << k
                }
            }
        }
        let mut coeff = [[0; 32]; 32];
        for d in 1..m {
            for x in 0..m {
                coeff[d][x] = a[x] ^ a[(x + m - d) % m]
            }
        }
        Self { l, m, bits, coeff }
    }
    // A stack of disjoint affine spaces. Never allocates a table of all masks.
    fn solve(&self, c: &mut Counts) -> Option<u32> {
        self.solve_from(c, [0u16; 16], 1)
    }
    // Callers that pre-eliminate necessary affine equations can start here.
    // The caller is responsible for their necessity and consistency.
    fn solve_from(&self, c: &mut Counts, initial: Basis, first: usize) -> Option<u32> {
        self.solve_action(c, initial, first, false)
    }
    // For the second action an odd translation swaps the two poles.
    // This adds the all-ones matrix to D, a constant, so none of the
    // homogeneous sheet differences used by an exclusion cut change.
    fn solve_action(
        &self,
        c: &mut Counts,
        initial: Basis,
        first: usize,
        twist: bool,
    ) -> Option<u32> {
        let m = self.m;
        assert!(!twist || m % 4 == 0);
        let q = 2 * m;
        let codim = initial.iter().filter(|&&v| v != 0).count();
        assert!(codim <= self.bits && first > 0 && first < m);
        let mut stack = vec![(initial, first, codim)];
        let mut removed = (1u64 << self.bits) - (1u64 << (self.bits - codim));
        // Learned affine exclusions hold throughout this projected path.
        let mut cuts: Vec<(usize, u32, [u16; 6])> = Vec::new();
        while let Some((space, start, depth)) = stack.pop() {
            let p = solve_point(&space);
            c.samples += 1;
            let mask = (p >> 1) as u32;
            let f = self.l.mate(self.l.choices(mask));
            let mut best = 16usize;
            let mut witness = (0usize, 0u32);
            for &(d, z, eq) in cuts.iter().rev() {
                if eq.iter().any(|&v| (v & p).count_ones() & 1 != 0) {
                    continue;
                }
                let mut b = space;
                let mut rank = 0;
                for v in eq {
                    if v == 0 {
                        break;
                    }
                    if add(&mut b, v) != 0 {
                        rank += 1
                    }
                    if rank >= best {
                        break;
                    }
                }
                if rank < best {
                    best = rank;
                    witness = (d, z);
                    if best == 0 {
                        break;
                    }
                }
            }
            let trials = if best <= 1 {
                0
            } else if best == 2 {
                3
            } else {
                m - 1
            };
            'shifts: for i in 0..trials {
                let d = 1 + (start + i - 1) % (m - 1);
                let swap = (twist as usize) & d;
                c.shifts += 1;
                let mut unseen = (1u128 << (q + 2)) - 1;
                while unseen != 0 {
                    let root = unseen.trailing_zeros() as usize;
                    let mut x = root;
                    let mut z = 0;
                    loop {
                        let y = f[x] as usize;
                        unseen ^= (1u128 << x) | (1u128 << y);
                        z ^= projected(x, m) ^ projected(y, m);
                        let u = if y >= q {
                            y ^ swap
                        } else if y < d {
                            y + q - d
                        } else {
                            y - d
                        };
                        let v = f[u] as usize;
                        x = if v >= q {
                            v ^ swap
                        } else if v + d >= q {
                            v + d - q
                        } else {
                            v + d
                        };
                        if x == root {
                            break;
                        }
                    }
                    // z=0 for the full cycle. A proper component with z=0
                    // would be closed along the whole contracted red path.
                    if z == 0 {
                        debug_assert_eq!(unseen, 0);
                        continue;
                    }
                    if z.count_ones() <= 7
                        && cuts.len() < 192
                        && !cuts.iter().any(|&(j, u, _)| j == d && u == z)
                    {
                        let base = self.coeff[d][z.trailing_zeros() as usize];
                        let mut r = z & (z - 1);
                        let mut eq = [0u16; 6];
                        let mut h = 0;
                        while r != 0 {
                            let v = base ^ self.coeff[d][r.trailing_zeros() as usize];
                            if v != 0 {
                                eq[h] = v | ((v & p).count_ones() & 1) as u16;
                                h += 1;
                            }
                            r &= r - 1;
                        }
                        cuts.push((d, z, eq));
                    }
                    let mut b = space;
                    let mut rank = 0;
                    let base = self.coeff[d][z.trailing_zeros() as usize];
                    let mut r = z & (z - 1);
                    while r != 0 && rank < best {
                        let mut v = base ^ self.coeff[d][r.trailing_zeros() as usize];
                        v |= ((v & p).count_ones() & 1) as u16;
                        if add(&mut b, v) != 0 {
                            rank += 1
                        }
                        r &= r - 1;
                    }
                    if rank < best {
                        best = rank;
                        witness = (d, z);
                        if best == 0 || (best == 1 && i >= 3) {
                            break 'shifts;
                        }
                    }
                }
            }
            if best == 16 {
                assert!(action_bad(&f, m, twist).is_empty());
                return Some(mask);
            }
            let (d, mut z) = witness;
            let base = self.coeff[d][z.trailing_zeros() as usize];
            z &= z - 1;
            let mut b = space;
            let mut k = depth;
            while z != 0 {
                let mut v = base ^ self.coeff[d][z.trailing_zeros() as usize];
                v |= ((v & p).count_ones() & 1) as u16;
                let pos = add(&mut b, v);
                if pos != 0 {
                    k += 1;
                    let mut other = b;
                    other[pos] ^= 1;
                    stack.push((other, d, k))
                }
                z &= z - 1;
            }
            assert_eq!(k, depth + best);
            removed += 1u64 << (self.bits - k);
        }
        assert_eq!(removed, 1 << self.bits);
        c.rejected += removed;
        None
    }
}
fn action_bad(f: &[u8; 66], m: usize, twist: bool) -> Vec<usize> {
    if !twist {
        return bad(f, m);
    }
    let q = 2 * m;
    assert_eq!(m % 4, 0);
    assert_eq!(f[q + 1] % 2, 0);
    (1..m)
        .filter(|&d| {
            let tr = |x: usize, t: usize| if x >= q { x ^ (t & 1) } else { (x + t) % q };
            let mut x = q;
            for i in 1..=m + 1 {
                x = tr(f[tr(f[x] as usize, q - d)] as usize, d);
                if x == q {
                    return i != m + 1;
                }
            }
            unreachable!()
        })
        .collect()
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(
        args.len(),
        5,
        "rank_search seed prefix deadline_unix path_limit_or_0"
    );
    let parse = |i: usize| args[i].parse::<u64>().unwrap();
    let (seed, prefix, end, limit) = (parse(1), &args[2], parse(3), parse(4));
    let mut rng = Rng(seed);
    let file = format!("{prefix}.state");
    let mut paths = 0;
    let mut c = Counts::default();
    if let Ok(text) = std::fs::read_to_string(&file) {
        let v = text
            .split_whitespace()
            .map(|x| x.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(seed, v[0]);
        rng.0 = v[1];
        paths = v[2];
        c.samples = v[3];
        c.shifts = v[4];
        c.rejected = v[5];
        assert_eq!(c.rejected, paths * 32768)
    }
    let mut last = now();
    loop {
        let stop = now() >= end || (limit != 0 && paths >= limit);
        if stop || now() >= last + 30 {
            last = now();
            let data = format!(
                "{seed} {} {paths} {} {} {}",
                rng.0, c.samples, c.shifts, c.rejected
            );
            write_atomic(&file, &data);
            println!("{last} {data}");
        }
        if stop {
            return;
        }
        let p = Path::new(sample(32, &mut rng));
        if let Some(mask) = p.solve(&mut c) {
            write_atomic(
                &format!("{prefix}.solution.json"),
                &candidate(&p.l, mask, 31),
            );
            println!("{} perfect lift after {paths} paths", now());
            return;
        }
        paths += 1;
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn symbolic_vs_brute() {
        let mut rng = Rng(18222);
        for m in (4..=20).step_by(2) {
            for _ in 0..20 {
                let p = Path::new(sample(m, &mut rng));
                let got = p.solve(&mut Counts::default());
                let expect =
                    (0..1 << p.bits).any(|mask| bad(&p.l.mate(p.l.choices(mask)), m).is_empty());
                assert_eq!(got.is_some(), expect)
            }
        }
    }
    #[test]
    fn check_k66() {
        let mut rng = Rng(9876);
        for t in 0..8 {
            let p = Path::new(if t == 0 {
                walecki(32)
            } else {
                sample(32, &mut rng)
            });
            let mut stats = Counts::default();
            let yes = p.solve(&mut stats).is_some();
            let exhaustive =
                (0..32768).any(|mask| bad(&p.l.mate(p.l.choices(mask)), 32).is_empty());
            assert_eq!(yes, exhaustive);
            if t == 0 {
                assert_eq!(stats.samples, 1)
            }
        }
    }
}
