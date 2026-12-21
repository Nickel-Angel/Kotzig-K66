//! Generalized quaternion even starters.  See notes/quaternion.md.
//! rustc --edition=2021 -O search/quaternion.rs -o runs/quaternion.exe
include!("quaternion_core.rs");

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert!(
        args.len() == 5 || args.len() == 6,
        "quaternion seed prefix deadline_unix path_limit_or_0 [r=16]"
    );
    let get = |i: usize| args[i].parse::<u64>().unwrap();
    let (seed, prefix, end, limit) = (get(1), &args[2], get(3), get(4));
    let r = if args.len() == 6 { get(5) as usize } else { 16 };
    assert!([4, 8, 16].contains(&r));
    assert!(end > 0 || limit > 0);
    let g = Group::new(r);
    let mut rng = Rng(seed);
    let mut c = Counts::default();
    let mut paths = 0;
    let mut best = 0;
    let mut scored = 0;
    let file = format!("{prefix}.state");
    if let Ok(text) = std::fs::read_to_string(&file) {
        let v = text
            .split_whitespace()
            .map(|w| w.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(v.len(), 11);
        assert_eq!(v[0], seed);
        assert_eq!(v[1], r as u64);
        rng.0 = v[2];
        paths = v[3];
        c.nodes = v[4];
        c.shifts = v[5];
        c.rejected = v[6];
        c.forced = v[7];
        c.contradictions = v[8];
        best = v[9] as usize;
        scored = v[10];
        assert_eq!(c.rejected, paths << (r + r / 2 - 2));
    }
    let mut last = now();
    let mut changed = false;
    loop {
        let stop = (limit > 0 && paths >= limit) || (end > 0 && now() >= end);
        if stop || changed || now() >= last + 30 {
            last = now();
            let s = format!(
                "{seed} {r} {} {paths} {} {} {} {} {} {best} {scored}\n",
                rng.0, c.nodes, c.shifts, c.rejected, c.forced, c.contradictions
            );
            save(&file, &s);
            println!("{last} Q{} paths={paths} representatives={} shifts={} rejected={} forced={} contradictions={} best_pairs={best} scored={scored} stop={stop}",
                g.q,c.nodes,c.shifts,c.rejected,c.forced,c.contradictions);
            std::io::stdout().flush().unwrap();
            changed = false;
        }
        if stop {
            return;
        }
        let l = Lift::new(&g, g.sample(&mut rng));
        // Independent diagnostics only. The proof search does not use this score.
        let mut probe = Rng(rng.0 ^ 0x6a09e667f3bcc909);
        for _ in 0..16 {
            let p = 1 | ((probe.next() as u32 & ((1 << l.bits) - 1)) << 1);
            let k = g.q * (g.q + 1) / 2 - g.q * l.bad(p).len();
            scored += 1;
            if k > best {
                best = k;
                changed = true;
                save(&format!("{prefix}.best.json"), &l.export(p));
            }
        }
        if let Some(p) = l.solve(&mut c) {
            let solution = l.export(p);
            save(&format!("{prefix}.solution.json"), &solution);
            save(&format!("{prefix}.best.json"), &solution);
            println!("{} solution Q{} after {paths} rejected paths", now(), g.q);
            return;
        }
        paths += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn group_laws() {
        for r in [2, 4, 8, 16] {
            let g = Group::new(r);
            let q = g.q;
            let f = |x: usize, y: usize| g.left[x][y] as usize;
            assert_eq!(f(r, r), g.m);
            assert_eq!(f(f(r, 1), g.inverse[r] as usize), g.inverse[1] as usize);
            for x in 0..q {
                assert_eq!(f(x, x) == 0, x == 0 || x == g.m);
                assert_eq!(f(x, g.m), x ^ g.m);
                assert_eq!(f(x, g.inverse[x] as usize), 0);
                for y in 0..q {
                    for z in 0..q {
                        assert_eq!(f(f(x, y), z), f(x, f(y, z)));
                    }
                }
            }
        }
    }
    // Expand every row, check the edge partition, and traverse both colours
    // by graph search. This count uses no shift reduction or matrix argument.
    fn independent(l: &Lift, p: u32) -> usize {
        let g = l.g;
        let n = g.q + 2;
        let f = l.mate(p);
        let mut rows = (0..g.q).map(|d| g.row(&f, d)).collect::<Vec<_>>();
        rows.push(g.anchor());
        let mut edges = vec![vec![false; n]; n];
        for row in &rows {
            for x in 0..n {
                let y = row[x] as usize;
                assert!(x != y && row[y] as usize == x && !edges[x][y]);
                edges[x][y] = true;
            }
        }
        let mut good = 0;
        for i in 0..n - 1 {
            for j in i + 1..n - 1 {
                let mut seen = vec![false; n];
                let mut stack = vec![0];
                while let Some(x) = stack.pop() {
                    if seen[x] {
                        continue;
                    }
                    seen[x] = true;
                    stack.push(rows[i][x] as usize);
                    stack.push(rows[j][x] as usize);
                }
                good += seen.into_iter().all(|s| s) as usize;
            }
        }
        good
    }
    #[test]
    fn edge_and_pair_checks() {
        let mut rng = Rng(663);
        for r in [4, 8, 16] {
            let g = Group::new(r);
            for _ in 0..8 {
                let l = Lift::new(&g, g.sample(&mut rng));
                for p in [1, (1 << (l.bits + 1)) - 1, rng.next() as u32 | 1] {
                    let bad = l.bad(p);
                    assert_eq!(independent(&l, p), g.q * (g.q + 1) / 2 - g.q * bad.len());
                    let f = l.mate(p);
                    for d in 1..g.m {
                        let h = g.row(&f, d);
                        // Verify coefficients against actual transported entry sheets.
                        for x in 0..g.m {
                            let y = g.left[g.inverse[d] as usize][x] as usize;
                            let red = (l.sheet[x] & p).count_ones() & 1;
                            let blue = ((l.sheet[y % g.m] & p).count_ones() & 1) ^ (y / g.m) as u32;
                            assert_eq!(red ^ blue, (l.coeff[d][x] & p).count_ones() & 1);
                        }
                        assert_eq!(component_size(&f, &h) == g.q + 2, !bad.contains(&d));
                    }
                }
            }
        }
    }
    #[test]
    fn all_small_paths() {
        fn walk(g: &Group, path: &mut Vec<usize>, seen: u32, count: &mut [usize; 3]) {
            if path.len() == g.m {
                let mut used = [0; 32];
                for w in path.windows(2) {
                    used[g.diff[w[0]][w[1]]] += 1;
                }
                if used != g.demand {
                    return;
                }
                count[0] += 1;
                let l = Lift::new(g, path.clone());
                let mut yes = false;
                for x in 0..(1 << l.bits) {
                    let p = (x << 1) | 1;
                    let b = l.bad(p);
                    count[1] += 1;
                    if b.is_empty() {
                        count[2] += 1;
                        yes = true;
                    }
                }
                assert_eq!(yes, l.solve(&mut Counts::default()).is_some());
                return;
            }
            for x in 1..g.m {
                if seen & (1 << x) != 0 {
                    continue;
                }
                path.push(x);
                walk(g, path, seen | (1 << x), count);
                path.pop();
            }
        }
        for r in [2, 4] {
            let mut count = [0; 3];
            walk(&Group::new(r), &mut vec![0], 1, &mut count);
            println!(
                "Q{} terraces={} normalized lifts={} perfect={}",
                4 * r,
                count[0],
                count[1],
                count[2]
            );
            if r == 2 {
                assert_eq!(count, [0; 3]);
            } else {
                assert_eq!(count, [48, 768, 16]);
            }
        }
    }
    #[test]
    fn q32_solver() {
        let g = Group::new(8);
        let mut rng = Rng(1201);
        for _ in 0..30 {
            let l = Lift::new(&g, g.sample(&mut rng));
            let mut c = Counts::default();
            let got = l.solve(&mut c);
            assert_eq!(
                got.is_some(),
                (0..1 << l.bits).any(|x| l.bad(2 * x + 1).is_empty())
            );
            if got.is_none() {
                assert_eq!(c.rejected, 1 << l.bits);
            }
        }
    }
    #[test]
    fn q64_symbolic_and_direct() {
        let mut rng = Rng(907);
        let g = Group::new(16);
        let mut seen = [false; 2];
        for _ in 0..100 {
            let l = Lift::new(&g, g.sample(&mut rng));
            let k = usize::from(l.forced().is_none());
            if seen[k] {
                continue;
            }
            seen[k] = true;
            let mut c = Counts::default();
            let got = l.solve(&mut c);
            let brute = (0..1 << l.bits).any(|x| {
                let f = l.mate(2 * x + 1);
                (1..g.m).all(|d| component_size(&f, &g.row(&f, d)) == g.q + 2)
            });
            assert_eq!(got.is_some(), brute);
            if !brute {
                assert_eq!(c.rejected, 1 << 22);
            }
            println!(
                "Q64 forced_contradiction={} symbolic_nodes={} perfect={} path={:?}",
                k, c.nodes, brute, l.path
            );
            if seen == [true, true] {
                break;
            }
        }
        assert_eq!(seen, [true, true]);
    }
}
