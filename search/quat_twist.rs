//! Generalized quaternion action with a nontrivial pole character.
//! See notes/quat_twist.md for the two-character elimination.
include!("quaternion_core.rs");

fn action(r: usize, mode: u8) -> Group {
    assert!(mode <= 3 && r >= 4);
    let mut g = Group::new(r);
    for x in 0..g.q {
        let swap = (((x & 1) as u8 & mode) ^ (((x & r != 0) as u8) & (mode >> 1))) != 0;
        if swap {
            g.left[x].swap(g.q, g.q + 1);
        }
    }
    g
}
fn candidate(l: &Lift, mode: u8, p: u32) -> String {
    assert_eq!(l.g.left[*l.path.last().unwrap()][l.g.q], l.g.q as u8);
    let data = l.export(p & ((2 << l.bits) - 1));
    format!(
        "{{\"character\":[{},{}],{}",
        mode & 1,
        mode >> 1,
        &data[1..]
    )
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert!(
        args.len() == 6 || args.len() == 7,
        "quat_twist seed prefix deadline_unix path_limit_or_0 mode_1_2_3_12 [r=16]"
    );
    let get = |i: usize| args[i].parse::<u64>().unwrap();
    let (seed, prefix, end, limit, mode) = (get(1), &args[2], get(3), get(4), get(5));
    assert!(matches!(mode, 1 | 2 | 3 | 12));
    let r = if args.len() == 7 { get(6) as usize } else { 16 };
    assert!(matches!(r, 4 | 8 | 16) && (end != 0 || limit != 0));
    let first = if mode == 12 { 1 } else { mode as u8 };
    let g = action(r, first);
    let h = (mode == 12).then(|| action(r, 2));
    let width = r + r / 2 - 2 + usize::from(h.is_some());
    let mut c = Counts::default();
    let mut rng = Rng(seed);
    let mut paths = 0;
    let mut best = 0;
    let mut scored = 0;
    let file = format!("{prefix}.state");
    if let Ok(text) = std::fs::read_to_string(&file) {
        let v = text
            .split_whitespace()
            .map(|s| s.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(v.len(), 12);
        assert_eq!(v[0], seed);
        assert_eq!(v[1], r as u64);
        assert_eq!(v[2], mode);
        rng.0 = v[3];
        paths = v[4];
        c.nodes = v[5];
        c.shifts = v[6];
        c.rejected = v[7];
        c.forced = v[8];
        c.contradictions = v[9];
        best = v[10] as usize;
        scored = v[11];
        assert_eq!(c.rejected, paths << width);
    }
    let mut last = now();
    let mut changed = false;
    loop {
        let stop = (limit != 0 && paths >= limit) || (end != 0 && now() >= end);
        if stop || changed || now() >= last + 30 {
            last = now();
            let s = format!(
                "{seed} {r} {mode} {} {paths} {} {} {} {} {} {best} {scored}\n",
                rng.0, c.nodes, c.shifts, c.rejected, c.forced, c.contradictions
            );
            save(&file, &s);
            println!("{last} Q{} mode={mode} paths={paths} representatives={} shifts={} rejected={} forced={} contradictions={} best_pairs={best} scored={scored} stop={stop}",
                     g.q,c.nodes,c.shifts,c.rejected,c.forced,c.contradictions);
            std::io::stdout().flush().unwrap();
            changed = false;
        }
        if stop {
            return;
        }
        let l = Lift::new(&g, g.sample(&mut rng));
        let other = h.as_ref().map(|a| Lift::new(a, l.path.clone()));
        let mut probe = Rng(rng.0 ^ 0x6a09e667f3bcc909);
        for _ in 0..16 {
            let p = 1 | ((probe.next() as u32 & ((1 << l.bits) - 1)) << 1);
            for (a, m) in [Some((&l, first)), other.as_ref().map(|a| (a, 2))]
                .into_iter()
                .flatten()
            {
                let k = g.q * (g.q + 1) / 2 - g.q * a.bad(p).len();
                scored += 1;
                if k > best {
                    best = k;
                    changed = true;
                    save(&format!("{prefix}.best.json"), &candidate(a, m, p));
                }
            }
        }
        if let Some(p) = l.solve_pair(&mut c, h.as_ref()) {
            let (a, m) = if (p >> (l.bits + 1)) & 1 == 1 {
                (other.as_ref().unwrap(), 2)
            } else {
                (&l, first)
            };
            assert!(a.bad(p).is_empty());
            let data = candidate(a, m, p);
            save(&format!("{prefix}.solution.json"), &data);
            save(&format!("{prefix}.best.json"), &data);
            println!(
                "{} Q{} solution mode={m} after {paths} rejected paths",
                now(),
                g.q
            );
            return;
        }
        paths += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn verify(l: &Lift, p: u32) -> usize {
        let g = l.g;
        let f = l.mate(p);
        let n = g.q + 2;
        let mut rows = (0..g.q).map(|d| g.row(&f, d)).collect::<Vec<_>>();
        rows.push(g.anchor());
        let mut seen = [0u128; 66];
        let mut good = 0;
        for (i, a) in rows.iter().enumerate() {
            for x in 0..n {
                let y = a[x] as usize;
                assert!(x != y && y < n && a[y] as usize == x && seen[x] & (1 << y) == 0);
                seen[x] |= 1 << y;
            }
            for b in &rows[..i] {
                let mut reached = 0u128;
                let mut todo = 1u128;
                while todo != 0 {
                    let v = todo.trailing_zeros() as usize;
                    reached |= 1 << v;
                    todo &= todo - 1;
                    todo |= ((1 << a[v]) | (1 << b[v])) & !reached;
                }
                good += usize::from(reached.count_ones() as usize == n);
            }
        }
        assert_eq!(good, g.q * (g.q + 1) / 2 - g.q * l.bad(p).len());
        good
    }

    #[test]
    fn actions() {
        for r in [4, 8, 16] {
            for mode in 1..=3 {
                let g = action(r, mode);
                let mut rng = Rng(21643);
                for x in 0..g.q {
                    for y in 0..g.q {
                        for z in g.q..g.q + 2 {
                            assert_eq!(
                                g.left[g.left[x][y] as usize][z],
                                g.left[x][g.left[y][z] as usize]
                            );
                        }
                    }
                }
                for _ in 0..8 {
                    let l = Lift::new(&g, g.sample(&mut rng));
                    verify(&l, rng.next() as u32 | 1);
                }
            }
        }
    }
    fn complete(l: &Lift, p: u32) -> bool {
        let g = l.g;
        let f = l.mate(p);
        (1..g.m).all(|d| component_size(&f, &g.row(&f, d)) == g.q + 2)
    }
    #[test]
    fn all_q16() {
        let groups = (0..=3).map(|m| action(4, m)).collect::<Vec<_>>();
        let mut hist = [[0usize; 8]; 4];
        let mut paths = 0;
        fn visit(
            gs: &[Group],
            path: &mut Vec<usize>,
            used: usize,
            h: &mut [[usize; 8]; 4],
            n: &mut usize,
        ) {
            if path.len() == 8 {
                let mut cnt = [0; 32];
                for e in path.windows(2) {
                    cnt[gs[0].diff[e[0]][e[1]]] += 1;
                }
                if cnt != gs[0].demand {
                    return;
                }
                *n += 1;
                let mut yes = [false; 4];
                for mode in 0..=3 {
                    let l = Lift::new(&gs[mode], path.clone());
                    for v in 0..1 << l.bits {
                        let p = 1 | (v << 1);
                        let k = (verify(&l, p) - 24) / 16;
                        h[mode][k] += 1;
                        if k == 7 {
                            yes[mode] = true;
                        }
                    }
                    assert_eq!(yes[mode], l.solve(&mut Counts::default()).is_some());
                }
                let l = Lift::new(&gs[1], path.clone());
                assert_eq!(
                    l.solve_pair(&mut Counts::default(), Some(&gs[2])).is_some(),
                    yes[1] || yes[2]
                );
                return;
            }
            for i in 1..8 {
                if used & (1 << i) != 0 {
                    continue;
                }
                path.push(i);
                visit(gs, path, used | (1 << i), h, n);
                path.pop();
            }
        }
        visit(&groups, &mut vec![0], 1, &mut hist, &mut paths);
        println!("Q16 paths={paths} hist={hist:?}");
        assert_eq!(paths, 48);
        assert_eq!(hist[0][7], 16);
        assert_eq!(hist[1][7], 8);
        assert_eq!(hist[2][7], 0);
        assert_eq!(hist[1], hist[3]);
    }
    #[test]
    fn q32_and_q64_replay() {
        for r in [8, 16] {
            let g = action(r, 1);
            let h = action(r, 2);
            let mut rng = Rng(907);
            for _ in 0..if r == 8 { 32 } else { 1 } {
                let l = Lift::new(&g, g.sample(&mut rng));
                let k = Lift::new(&h, l.path.clone());
                let mut yes = false;
                for a in [&l, &k] {
                    let expected = (0..1 << a.bits).any(|x| complete(a, 1 | (x << 1)));
                    assert_eq!(a.solve(&mut Counts::default()).is_some(), expected);
                    yes |= expected;
                }
                let mut c = Counts::default();
                assert_eq!(l.solve_pair(&mut c, Some(&h)).is_some(), yes);
                if !yes {
                    assert_eq!(c.rejected, 2 << l.bits);
                }
                if r == 16 {
                    println!(
                        "Q64 paired search nodes={} rejected={} perfect={yes}",
                        c.nodes, c.rejected
                    );
                }
            }
        }
    }
}
