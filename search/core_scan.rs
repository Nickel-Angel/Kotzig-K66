// Jointly scan compatible triples against every surviving partial matching.
// A proper cycle entirely inside a partial pair of factors cannot be repaired.
fn cut(m: &M) -> bool {
    for d in 1..=32 {
        let mut parent = [0u8; 66];
        for x in 0..66 {
            parent[x] = x as u8
        }
        fn root(p: &[u8; 66], mut x: usize) -> usize {
            while p[x] as usize != x {
                x = p[x] as usize
            }
            x
        }
        parent[0] = 65;
        parent[d] = 65;
        for x in 1..65 {
            let y = m[x] as usize;
            if x < y {
                for offset in [0, d] {
                    let u = root(&parent, (x + offset) % 65);
                    let v = root(&parent, (y + offset) % 65);
                    if u == v {
                        return true;
                    }
                    parent[u] = v as u8;
                }
            }
        }
    }
    false
}
const ORDER: [usize; 32] = [
    13, 26, 5, 10, 15, 20, 25, 30, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23,
    24, 27, 28, 29, 31, 32,
];

#[inline(always)]
fn passes(m: &M, d: usize) -> bool {
    // If the orbit under F0 * Fd closes early, the pair fails.
    // After step 32 the next Fd edge must reach infinity.
    let mut x = 0;
    for _ in 0..32 {
        let y = m[x + 65 - d] as usize;
        if y == 0 {
            return false;
        }
        x = m[y + d] as usize;
    }
    x == d
}
#[derive(Default)]
struct Stats {
    done: u64,
    raw: u64,
    retained: u64,
    cores: u64,
    leaves: u64,
    nodes: u64,
    record: usize,
    found: bool,
}
struct Scan<'a> {
    matrix: &'a Matrix,
    templates: Vec<M>,
    m: M,
    stats: Stats,
    prefix: String,
}
impl Scan<'_> {
    fn emit(&mut self) {
        self.stats.cores += 1;
        self.stats.leaves += self.templates.len() as u64;
        let mut m = [0u8; 130];
        for t in self.templates.iter() {
            for i in 0..130 {
                m[i] = t[i] | self.m[i]
            }
            let mut passed = 0;
            while passed < 32 && passes(&m, ORDER[passed]) {
                passed += 1
            }
            if passed > self.stats.record {
                self.stats.record = passed;
                check(&m, 65);
                let data = candidate(&m, 65);
                assert_eq!(
                    ORDER
                        .iter()
                        .take_while(|&&d| length(&m, 65, d) == 66)
                        .count(),
                    passed
                );
                save(&format!("{}.prefix.json", self.prefix), &data);
                println!(
                    "{} prefix={} actual={} leaves={}",
                    now(),
                    passed,
                    score(&m, 65),
                    self.stats.leaves
                );
                if passed == 32 {
                    self.stats.found = true;
                    return;
                }
            }
        }
    }
    fn dfs(&mut self, left: u32) {
        self.stats.nodes += 1;
        if left == 0 {
            self.emit();
            return;
        }
        let col = left.trailing_zeros() as usize;
        for r in &self.matrix.cols[col] {
            if r.cols & left == r.cols {
                row(&mut self.m, r.x, r.y);
                self.dfs(left ^ r.cols);
                if self.stats.found {
                    return;
                }
            }
        }
    }
}
fn run(tasks: fn(&Matrix) -> Vec<u32>, process: fn(&mut Scan, u32)) {
    run_args(tasks, process, std::env::args().collect())
}
fn run_args(tasks: fn(&Matrix) -> Vec<u32>, process: fn(&mut Scan, u32), args: Vec<String>) {
    assert_eq!(args.len(), 5, "shard shards prefix absolute_deadline");
    let num = |i: usize| args[i].parse::<u64>().unwrap();
    let (shard, shards, prefix, end) = (num(1), num(2), &args[3], num(4));
    assert!(shard < shards);
    let a = Matrix::new();
    let jobs = tasks(&a);
    let path = format!("{prefix}.state");
    let mut s = Scan {
        matrix: &a,
        templates: vec![],
        m: [0; 130],
        stats: Stats::default(),
        prefix: prefix.clone(),
    };
    if let Ok(data) = std::fs::read_to_string(&path) {
        let v = data
            .split_whitespace()
            .map(|w| w.parse::<u64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(&v[..3], &[shard, shards, jobs.len() as u64]);
        s.stats = Stats {
            done: v[3],
            raw: v[4],
            retained: v[5],
            cores: v[6],
            leaves: v[7],
            nodes: v[8],
            record: v[9] as usize,
            found: v[9] == 32,
        };
    }
    let mut last = now();
    let size = jobs.len() as u64;
    loop {
        let st = &s.stats;
        let idx = st.done * shards + shard;
        let stop = idx >= size || now() >= end || st.found;
        if stop || now() >= last + 30 {
            last = now();
            let info = format!(
                "{shard} {shards} {size} {} {} {} {} {} {} {}",
                st.done, st.raw, st.retained, st.cores, st.leaves, st.nodes, st.record
            );
            save(&path, &info);
            println!("{last} {info}");
        }
        if stop {
            break;
        }
        process(&mut s, jobs[idx as usize]);
    }
}
