// Shared by the core, eight-orbit and seven-orbit searches.
const Q: usize = 65;
type M = [u8; 130];
fn mu(x: usize) -> usize {
    x * 16 % Q
}
fn vrep(x: usize) -> usize {
    x.min(mu(x)).min(mu(mu(x)))
}
fn drep(x: usize) -> usize {
    vrep(x).min(vrep(Q - x))
}
fn row(m: &mut M, mut x: usize, mut y: usize) {
    for _ in 0..3 {
        pair(m, Q, x, y);
        x = mu(x);
        y = mu(y)
    }
}
fn outside(m: &M, d: usize) -> usize {
    let mut x = 1;
    for i in 1..=30 {
        x = m[(m[x + 65 - d] as usize) + d] as usize;
        if x == 1 {
            return i * 2;
        }
    }
    panic!("outside not closed")
}
#[derive(Clone, Copy)]
struct Row {
    cols: u32,
    x: usize,
    y: usize,
}
struct Matrix {
    cols: Vec<Vec<Row>>,
    reps: Vec<usize>,
    vm: [u32; 65],
    dm: [u32; 65],
}
impl Matrix {
    fn new() -> Self {
        let mut vm = [0u32; 65];
        let mut dm = [0u32; 65];
        let reps = (1..=32)
            .filter(|&x| x % 13 != 0 && drep(x) == x)
            .collect::<Vec<_>>();
        let vr = (1..65)
            .filter(|&x| x % 13 != 0 && vrep(x) == x)
            .collect::<Vec<_>>();
        assert_eq!((vr.len(), reps.len()), (20, 10));
        for x in 1..65 {
            if x % 13 != 0 {
                vm[x] = 1 << vr.iter().position(|&a| a == vrep(x)).unwrap();
                dm[x] = 1 << (20 + reps.iter().position(|&a| a == drep(x)).unwrap());
            }
        }
        let mut cols = vec![vec![]; 30];
        for &x in &vr {
            for y in 1..65 {
                if vm[x] >= vm[y] || x % 13 == y % 13 {
                    continue;
                }
                let cols_mask = vm[x] | vm[y] | dm[x.abs_diff(y)];
                for i in 0..30 {
                    if cols_mask >> i & 1 != 0 {
                        cols[i].push(Row {
                            cols: cols_mask,
                            x,
                            y,
                        })
                    }
                }
            }
        }
        Self { cols, reps, vm, dm }
    }
}
#[derive(Debug)]
struct Template<const N: usize = 8> {
    cols: u32,
    edges: [(u8, u8); N],
}
fn complete<const N: usize>(
    include_extra: bool,
    m: &mut M,
    v: u128,
    dif: u128,
    cols: u32,
    out: &mut Vec<Template<N>>,
    full: u128,
) {
    if v == 0 {
        let mut idx = 0;
        let mut edges = [(0u8, 0u8); N];
        for x in 1..65 {
            if (full >> x) & 1 == 0 {
                continue;
            }
            let y = m[x] as usize;
            if x < y {
                if !include_extra
                    && x % 13 != 0
                    && m[mu(x)] as usize == mu(y)
                    && m[mu(mu(x))] as usize == mu(mu(y))
                {
                    return;
                }
                edges[idx] = (x as u8, y as u8);
                idx += 1
            }
        }
        if [13, 26, 39, 52].iter().all(|&x| m[x] % 13 == 0) {
            return;
        }
        assert_eq!(idx, N);
        out.push(Template { cols, edges });
        return;
    }
    let (mut z, mut best, mut x, mut opts) = (v, 100, 0, 0);
    while z != 0 {
        let i = z.trailing_zeros() as usize;
        z &= z - 1;
        let ys = v & ((dif << i) | (dif >> (65 - i)));
        let n = ys.count_ones();
        if n == 0 {
            return;
        }
        if n < best {
            best = n;
            x = i;
            opts = ys;
            if best == 1 {
                break;
            }
        }
    }
    while opts != 0 {
        let y = opts.trailing_zeros() as usize;
        opts &= opts - 1;
        let d = x.abs_diff(y);
        pair(m, 65, x, y);
        complete(
            include_extra,
            m,
            v ^ (1 << x) ^ (1 << y),
            dif ^ (1 << d) ^ (1 << (65 - d)),
            cols,
            out,
            full,
        )
    }
}
