#[allow(dead_code)]
mod common;
use common::{now, save};
use std::io::Write;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
}

type Row = [u8; 66];
type Vec32 = [u32; 32];
// m=2r, q=4r. Label i + j*r + s*m stands for a^(i+s*r) b^j.
// Projection mod m is the dihedral group. The central involution toggles bit m.
fn mul(r: usize, x: usize, y: usize) -> usize {
    let m = 2 * r;
    let a = x % r + x / m * r;
    let b = y % r + y / m * r;
    let e = (a + if x & r == 0 { b } else { m - b + (y & r) }) % m;
    e % r + ((x ^ y) & r) + e / r * m
}
struct Group {
    m: usize,
    q: usize,
    left: [Row; 64],
    inverse: Row,            // Inverses of finite elements, independent of the pole action.
    diff: [[usize; 32]; 32], // Inverse-pair label in the quotient.
    demand: [u8; 32],
    neighbours: [[u32; 32]; 32],
}
impl Group {
    fn new(r: usize) -> Self {
        assert!([2, 4, 8, 16].contains(&r));
        let m = 2 * r;
        let q = 2 * m;
        let mut g = Self {
            m,
            q,
            left: [[0; 66]; 64],
            inverse: [0; 66],
            diff: [[0; 32]; 32],
            demand: [0; 32],
            neighbours: [[0; 32]; 32],
        };
        for x in 0..q {
            for y in 0..q {
                let z = mul(r, x, y);
                g.left[x][y] = z as u8;
                if z == 0 {
                    g.inverse[x] = y as u8;
                }
            }
            g.left[x][q] = q as u8;
            g.left[x][q + 1] = (q + 1) as u8;
        }
        for x in 0..m {
            for y in 0..m {
                let d = g.left[g.inverse[x] as usize][y] as usize % m;
                let label = d.min(g.inverse[d] as usize % m);
                g.diff[x][y] = label;
                if x == 0 && y != 0 {
                    g.demand[label] += 1;
                }
                g.neighbours[label][x] |= 1 << y;
            }
        }
        g
    }
    fn extend(
        &self,
        path: &mut [usize],
        len: usize,
        todo: u32,
        rem: &mut [u8; 32],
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
        let x = path[len - 1];
        let available = todo | (1 << x);
        let mut moves = 0;
        for (d, &need) in rem[..self.m].iter().enumerate() {
            if need == 0 {
                continue;
            }
            moves |= self.neighbours[d][x];
            // Every still required colour needs at least that many available edges.
            let mut count = 0;
            let mut v = available;
            while v != 0 && count < need {
                let i = v.trailing_zeros() as usize;
                v &= v - 1;
                count += (self.neighbours[d][i] & v).count_ones() as u8;
            }
            if count < need {
                return false;
            }
        }
        moves &= todo;
        while moves != 0 && *budget > 0 {
            let mut temp = moves;
            for _ in 0..rng.next() % u64::from(moves.count_ones()) {
                temp &= temp - 1;
            }
            let y = temp.trailing_zeros() as usize;
            moves ^= 1 << y;
            let d = self.diff[x][y];
            rem[d] -= 1;
            path[len] = y;
            if self.extend(path, len + 1, todo ^ (1 << y), rem, rng, budget) {
                return true;
            }
            rem[d] += 1;
        }
        false
    }
    fn sample(&self, rng: &mut Rng) -> Vec<usize> {
        assert!(self.m >= 8, "Q8 has no suitable terrace");
        let mut path = vec![0; self.m];
        let todo = (u32::MAX >> (32 - self.m)) ^ 1;
        loop {
            let mut rem = self.demand;
            if self.extend(&mut path, 1, todo, &mut rem, rng, &mut 8192) {
                return path;
            }
        }
    }
    fn row(&self, f: &Row, d: usize) -> Row {
        let mut h = [0; 66];
        for x in 0..self.q + 2 {
            h[self.left[d][x] as usize] = self.left[d][f[x] as usize];
        }
        h
    }
    fn anchor(&self) -> Row {
        let mut h = [0; 66];
        for (x, y) in h[..self.q].iter_mut().enumerate() {
            *y = (x ^ self.m) as u8;
        }
        h[self.q] = (self.q + 1) as u8;
        h[self.q + 1] = self.q as u8;
        h
    }
}
fn component_size(f: &Row, h: &Row) -> usize {
    let mut x = 0;
    for i in 1..=33 {
        x = h[f[x] as usize] as usize;
        if x == 0 {
            return 2 * i;
        }
    }
    unreachable!()
}
struct Lift<'a> {
    g: &'a Group,
    path: Vec<usize>,
    bits: usize,
    sheet: Vec32, // bit zero is the constant, the others multiply the free variables
    coeff: [Vec32; 32],
}
impl<'a> Lift<'a> {
    fn new(g: &'a Group, path: Vec<usize>) -> Self {
        let m = g.m;
        let r = m / 2;
        assert_eq!(path[0], 0);
        let mut seq = path.clone();
        seq.sort_unstable();
        assert!(seq == (0..m).collect::<Vec<_>>());
        let mut rem = g.demand;
        let mut sheet = [0; 32];
        let mut coeff = [[0; 32]; 32];
        let mut vars = [0; 32];
        let mut bits = 0;
        for pair in path.windows(2) {
            let (x, y) = (pair[0], pair[1]);
            let d = g.diff[x][y];
            assert!(rem[d] > 0);
            if rem[d] == g.demand[d] && d != 1 && d != r {
                bits += 1;
                vars[d] = 1 << bits;
            }
            // For a repeated rotation difference take opposite low/high choices.
            // Every involution downstairs has only one inverse-pair lift upstairs.
            let carry = if g.demand[d] == 2 {
                ((x % r).abs_diff(y % r) > r / 2) ^ (rem[d] == 1)
            } else {
                false
            };
            sheet[y] = sheet[x] ^ 1 ^ vars[d] ^ (carry as u32);
            rem[d] -= 1;
        }
        assert_eq!(rem, [0; 32]);
        assert_eq!(bits, r + r / 2 - 2);
        for d in 1..m {
            for x in 0..m {
                let y = g.left[g.inverse[d] as usize][x] as usize;
                coeff[d][x] = sheet[x] ^ sheet[y % m] ^ ((y / m) as u32);
            }
        }
        Self {
            g,
            path,
            bits,
            sheet,
            coeff,
        }
    }
    fn mate(&self, p: u32) -> Row {
        let mut f = [0; 66];
        let g = self.g;
        let mut x = g.q;
        for &i in &self.path {
            let y = i + g.m * ((self.sheet[i] & p).count_ones() as usize & 1);
            f[x] = y as u8;
            f[y] = x as u8;
            x = y ^ g.m;
        }
        f[x] = (g.q + 1) as u8;
        f[g.q + 1] = x as u8;
        f
    }
    fn bad(&self, p: u32) -> Vec<usize> {
        let g = self.g;
        let f = self.mate(p);
        assert_eq!(component_size(&f, &g.anchor()), g.q + 2);
        assert_eq!(component_size(&f, &g.row(&f, g.m)), g.q + 2);
        (1..g.m)
            .filter(|&d| component_size(&f, &g.row(&f, d)) < g.q + 2)
            .collect()
    }
    fn export(&self, p: u32) -> String {
        let g = self.g;
        let bad = self.bad(p);
        let f = self.mate(p);
        let mut rows = Vec::new();
        for d in 0..=g.q {
            let h = if d == g.q { g.anchor() } else { g.row(&f, d) };
            let row = (0..g.q + 2)
                .filter(|&x| x < h[x] as usize)
                .map(|x| [x, h[x] as usize])
                .collect::<Vec<_>>();
            rows.push(row);
        }
        let score = g.q * (g.q + 1) / 2 - g.q * bad.len();
        format!("{{\"order\":{},\"family\":\"Q{}\",\"path\":{:?},\"mask\":{},\"bad_shifts\":{:?},\"good_pairs\":{},\"factors\":{:?}}}\n",g.q+2,g.q,self.path,p>>1,bad,score,rows)
    }
}

// 22 lift bits, one optional bit choosing a pole character, one constant.
type Basis = [u32; 24];
const IMPOSSIBLE: usize = usize::MAX;
fn insert(b: &mut Basis, mut a: u32) -> usize {
    while a > 1 {
        let i = a.ilog2() as usize;
        if b[i] == 0 {
            b[i] = a;
            return i;
        }
        a ^= b[i];
    }
    if a == 0 {
        0
    } else {
        IMPOSSIBLE
    }
}
fn point(b: &Basis) -> u32 {
    let mut p = 1;
    for (i, &v) in b.iter().enumerate().skip(1) {
        if (p & v).count_ones() & 1 != 0 {
            p |= 1 << i;
        }
    }
    p
}
#[derive(Default, Clone)]
struct Counts {
    nodes: u64,
    shifts: u64,
    rejected: u64,
    forced: u64,
    contradictions: u64,
}
#[derive(Clone, Copy)]
struct Cut {
    d: usize,
    z: u32,
    eq: [u32; 6],
}
fn equation(v: u32, p: u32) -> u32 {
    let w = v & !1;
    w | ((w & p).count_ones() & 1)
}
impl Lift<'_> {
    // Before searching, every equal pair of off-diagonal neighbourhoods
    // forces opposite entry parities. This is the weight-two kernel test.
    fn forced(&self) -> Option<(Basis, usize)> {
        let m = self.g.m;
        let mut matrix = [0u32; 32];
        let mut base = [0u32; 32];
        let mut prev = 0;
        for &x in &self.path {
            base[x] = prev;
            prev |= 1 << x;
        }
        let mut b = [0; 24];
        let mut depth = 0;
        for d in 1..m {
            let mut prev = 0;
            for &x in &self.path {
                let y = self.g.left[d][x] as usize % m;
                matrix[y] = base[y] ^ prev;
                prev |= 1 << y;
            }
            for x in 0..m {
                for y in 0..x {
                    if (matrix[x] ^ matrix[y]) & !((1 << x) | (1 << y)) == 0 {
                        match insert(&mut b, self.coeff[d][x] ^ self.coeff[d][y] ^ 1) {
                            IMPOSSIBLE => return None,
                            0 => {}
                            _ => depth += 1,
                        }
                    }
                }
            }
        }
        Some((b, depth))
    }
    #[allow(dead_code)]
    fn solve(&self, c: &mut Counts) -> Option<u32> {
        self.solve_pair(c, None)
    }
    // If another action differs only at the poles, an extra bit selects it.
    // Reversing the translated path adds J to its matrix. Hence an even
    // support works unchanged for both actions. Odd supports require at
    // most one additional affine equation, fixing that selector.
    fn solve_pair(&self, c: &mut Counts, other: Option<&Group>) -> Option<u32> {
        let g = self.g;
        let m = g.m;
        let q = g.q;
        let width = self.bits + usize::from(other.is_some());
        let selector = if other.is_some() { 1u32 << width } else { 0 };
        let extra = |d: usize, z: u32| {
            z.count_ones() & 1 != 0 && other.is_some_and(|h| h.left[d][q] != g.left[d][q])
        };
        let total = 1u64 << width;
        let Some((initial, depth)) = self.forced() else {
            c.contradictions += 1;
            c.rejected += total;
            return None;
        };
        c.forced += depth as u64;
        let mut rejected = total - (total >> depth);
        let mut stack = vec![(initial, 1usize, depth)];
        let mut cuts: Vec<Cut> = Vec::new();
        let mut proj = [0u32; 66];
        for x in 0..q {
            proj[x] = 1 << (x % m);
        }
        while let Some((space, start, depth)) = stack.pop() {
            let p = point(&space);
            let mut best = 24usize;
            let mut witness = (0usize, 0u32);
            c.nodes += 1;
            for cut in cuts.iter().rev() {
                if cut.eq.iter().any(|&v| (v & p).count_ones() & 1 != 0) {
                    continue;
                }
                let mut b = space;
                let mut rank = 0;
                for &v in &cut.eq {
                    if v == 0 {
                        break;
                    }
                    if insert(&mut b, v) != 0 {
                        rank += 1;
                    }
                    if rank >= best {
                        break;
                    }
                }
                if rank < best {
                    best = rank;
                    witness = (cut.d, cut.z);
                    if best == 0 {
                        break;
                    }
                }
            }
            let trials = if best <= 1 {
                0
            } else if best == 2 {
                3.min(m - 1)
            } else {
                m - 1
            };
            if trials > 0 {
                let f = self.mate(p);
                let action = if p & selector != 0 { other.unwrap() } else { g };
                'outer: for i in 0..trials {
                    let d = 1 + (start + i - 1) % (m - 1);
                    let forward = &action.left[d];
                    let reverse = &action.left[g.inverse[d] as usize];
                    c.shifts += 1;
                    let mut unseen = (1u128 << (q + 2)) - 1;
                    while unseen != 0 {
                        let root = unseen.trailing_zeros() as usize;
                        let mut x = root;
                        let mut z = 0;
                        loop {
                            let y = f[x] as usize;
                            unseen ^= (1u128 << x) | (1u128 << y);
                            z ^= proj[x] ^ proj[y];
                            x = forward[f[reverse[y] as usize] as usize] as usize;
                            if x == root {
                                break;
                            }
                        }
                        if z == 0 {
                            debug_assert_eq!(unseen, 0);
                            continue;
                        }
                        let a = self.coeff[d][z.trailing_zeros() as usize];
                        let mut v = z & (z - 1);
                        let mut b = space;
                        let mut rank = 0;
                        let mut eq = [0; 6];
                        let small = z.count_ones() <= 6;
                        let mut n = 0;
                        if extra(d, z) {
                            eq[0] = equation(selector, p);
                            n = 1;
                            rank = usize::from(insert(&mut b, eq[0]) != 0);
                        }
                        while v != 0 && rank < best {
                            let term = equation(a ^ self.coeff[d][v.trailing_zeros() as usize], p);
                            if term != 0 {
                                if small {
                                    eq[n] = term;
                                    n += 1;
                                }
                                if insert(&mut b, term) != 0 {
                                    rank += 1;
                                }
                            }
                            v &= v - 1;
                        }
                        if small
                            && v == 0
                            && cuts.len() < 96
                            && !cuts.iter().any(|t| t.d == d && t.z == z)
                        {
                            cuts.push(Cut { d, z, eq });
                        }
                        if rank < best {
                            best = rank;
                            witness = (d, z);
                            if best == 0 || (best == 1 && i >= 3) {
                                break 'outer;
                            }
                        }
                    }
                }
            }
            if best == 24 {
                let action = if p & selector != 0 { other.unwrap() } else { g };
                let candidate = Lift::new(action, self.path.clone());
                assert!(candidate.bad(p).is_empty());
                return Some(p);
            }
            let (d, mut z) = witness;
            let split_character = extra(d, z);
            let a = self.coeff[d][z.trailing_zeros() as usize];
            z &= z - 1;
            let mut k = depth;
            let mut b = space;
            if split_character {
                let pivot = insert(&mut b, equation(selector, p));
                if pivot != 0 {
                    k += 1;
                    let mut other = b;
                    other[pivot] ^= 1;
                    stack.push((other, d, k));
                }
            }
            while z != 0 {
                let term = equation(a ^ self.coeff[d][z.trailing_zeros() as usize], p);
                let pivot = insert(&mut b, term);
                if pivot != 0 {
                    k += 1;
                    let mut other = b;
                    other[pivot] ^= 1;
                    stack.push((other, d, k));
                }
                z &= z - 1;
            }
            assert_eq!(k, depth + best);
            rejected += total >> k;
        }
        assert_eq!(rejected, total);
        c.rejected += total;
        None
    }
}
