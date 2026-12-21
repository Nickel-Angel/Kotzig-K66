// Standalone projection enumerator, driven by mixed_projection.py.
// All IDs written to stdout refer to the original SQLite catalogue order.
use std::io::{self, Read, Write};
use std::time::{SystemTime, UNIX_EPOCH};
const M: usize = 13;
const L: usize = 32;
const W: usize = 97; // 6156 templates
type Bits = [u64; W];
type State = [Bits; M];

fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

struct Row {
    id: usize,
    tied: usize,
    delta: [usize; L],
}

struct Search {
    rows: Vec<Row>,
    valid: Vec<Bits>,
    links: Vec<State>,
    words: Vec<[u16; M]>,
    frequencies: [u64; M + 1],
    count_only: bool,
    path: [u16; M],
    nodes: u64,
    start: usize,
    end: usize,
    until: u64,
    cap: usize,
    used: Bits,
}

impl Search {
    fn dfs(&mut self, free: u16, tied: usize, states: &State, nt: usize) -> bool {
        self.nodes += 1;
        if self.nodes & 32767 == 0 && now() >= self.until {
            return false;
        }
        if free == 0 {
            if self.path.iter().any(|&i| i != self.path[0]) {
                self.frequencies[nt] += 1;
                if !self.count_only {
                    self.words.push(self.path);
                }
            }
            return true;
        }
        // Choose by current domain size after the orderly generation filter.
        // A tie in domain size is resolved by the smaller position.
        let mut pending = free;
        let (mut best, mut at) = (u32::MAX, 0);
        while pending != 0 {
            let t = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            let mut count = 0;
            for k in self.start..self.end {
                let extra = if nt == self.cap {
                    self.used[k]
                } else {
                    u64::MAX
                };
                count += (states[t][k] & self.valid[tied][k] & extra).count_ones();
            }
            if count == 0 {
                return true;
            }
            if count < best {
                best = count;
                at = t;
            }
        }
        let rest = free ^ (1 << at);
        let mut next = [[0u64; W]; M];
        for k in self.start..self.end {
            let mut bits = states[at][k] & self.valid[tied][k];
            if nt == self.cap {
                bits &= self.used[k];
            }
            'choice: while bits != 0 {
                let i = 64 * k + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                pending = rest;
                while pending != 0 {
                    let t = pending.trailing_zeros() as usize;
                    pending &= pending - 1;
                    let allowed = &self.links[i][(M + t - at) % M];
                    let mut any = 0;
                    for u in self.start..self.end {
                        let b = states[t][u] & allowed[u];
                        next[t][u] = b;
                        any |= b;
                    }
                    if any == 0 {
                        continue 'choice;
                    }
                }
                self.path[at] = self.rows[i].id as u16;
                let old = self.used[k];
                self.used[k] |= 1 << (i % 64);
                let more = usize::from(self.used[k] != old);
                if !self.dfs(rest, tied & self.rows[i].tied, &next, nt + more) {
                    return false;
                }
                self.used[k] = old;
            }
        }
        true
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("join") {
        return join_pools();
    }
    if std::env::args().nth(1).as_deref() == Some("pools") {
        return screen_pools();
    }
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut data = input
        .split_whitespace()
        .map(|x| x.parse::<usize>().unwrap());
    let mut read = || data.next().unwrap();
    let (n, tags, pairs, begin, limit, until) =
        (read(), read(), read(), read(), read(), read() as u64);
    let cap = read();
    let end = n.div_ceil(64);
    assert!(end <= W && pairs <= 16);
    let mut masks = [[[0u64; W]; M]; L];
    let mut rejects = vec![[0u64; W]; pairs];
    let mut anchors = Vec::new();
    let mut rows = Vec::new();
    for i in 0..n {
        let (tag, bad, tied, id) = (read(), read(), read(), read());
        let delta = std::array::from_fn(|_| read());
        if tag == anchors.len() {
            assert_eq!(bad, 0);
            anchors.push(i);
        } else {
            assert_eq!(tag + 1, anchors.len());
        }
        for (k, mask) in rejects.iter_mut().enumerate() {
            if bad >> k & 1 != 0 {
                mask[i / 64] |= 1 << (i % 64);
            }
        }
        for j in 0..L {
            masks[j][delta[j]][i / 64] |= 1 << (i % 64);
        }
        rows.push(Row { id, tied, delta });
    }
    assert_eq!(anchors.len(), tags);
    let mut full = [0u64; W];
    for i in 0..n {
        full[i / 64] |= 1 << (i % 64);
    }
    let mut valid = vec![full; 1 << pairs];
    for i in 1..valid.len() {
        let low = &rejects[i.trailing_zeros() as usize];
        for u in 0..end {
            valid[i][u] = valid[i & (i - 1)][u] & !low[u];
        }
    }
    let mut links = vec![[full; M]; n];
    for i in 0..n {
        for gap in 1..M {
            for j in 0..L {
                let conflict = &masks[j][(rows[i].delta[j] + M - gap) % M];
                for k in 0..end {
                    links[i][gap][k] &= !conflict[k];
                }
            }
        }
    }
    let mut engine = Search {
        rows,
        valid,
        links,
        words: vec![],
        frequencies: [0; M + 1],
        count_only: std::env::args().nth(1).as_deref() == Some("count"),
        path: [0; M],
        nodes: 0,
        start: 0,
        end,
        until,
        cap,
        used: [0; W],
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    for tag in begin..limit.min(tags) {
        if now() >= until {
            break;
        }
        let anchor = anchors[tag];
        engine.start = anchor / 64;
        engine.path[0] = engine.rows[anchor].id as u16;
        engine.words.clear();
        engine.frequencies.fill(0);
        engine.nodes = 0;
        let mut states = engine.links[anchor];
        for bits in &mut states {
            bits[engine.start] &= u64::MAX << (anchor % 64);
        }
        engine.used = [0; W];
        engine.used[anchor / 64] |= 1 << (anchor % 64);
        if !engine.dfs((1 << M) - 2, engine.rows[anchor].tied, &states, 1) {
            break;
        }
        if engine.count_only {
            write!(out, "{} {}", tag, engine.nodes).unwrap();
            for n in engine.frequencies {
                write!(out, " {n}").unwrap();
            }
            writeln!(out).unwrap();
            out.flush().unwrap();
            continue;
        }
        writeln!(out, "{} {} {}", tag, engine.nodes, engine.words.len()).unwrap();
        for w in &engine.words {
            for &i in w {
                write!(out, "{} ", i).unwrap();
            }
            writeln!(out).unwrap();
        }
        out.flush().unwrap();
    }
}

fn canonical(xs: &[usize]) -> bool {
    xs.iter().all(|&a| {
        let mut v: Vec<_> = xs.iter().map(|&x| (x + M - a) % M).collect();
        v.sort_unstable();
        xs <= v.as_slice()
    })
}

#[inline(always)]
fn ham(a: &[u8; 130], b: &[u8; 130], d: usize) -> bool {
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

type Graph = Vec<Vec<Vec<usize>>>;
fn clique(g: &Graph, pos: &[usize]) -> bool {
    let (a, b) = (pos[1], pos[2]);
    for (i, row) in g[a].iter().enumerate() {
        for &j in row {
            for &k in &g[b][i] {
                if g[b - a][j].binary_search(&k).is_err() {
                    continue;
                }
                if pos.len() == 3 {
                    return true;
                }
                let c = pos[3];
                for &l in &g[c][i] {
                    if g[c - a][j].binary_search(&l).is_ok()
                        && g[c - b][k].binary_search(&l).is_ok()
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn screen_pools() {
    let mut triples = vec![];
    let mut quads = vec![];
    for a in 1..M {
        for b in a + 1..M {
            if canonical(&[0, a, b]) {
                triples.push([0, a, b]);
            }
            for c in b + 1..M {
                if canonical(&[0, a, b, c]) {
                    quads.push([0, a, b, c]);
                }
            }
        }
    }
    assert_eq!((triples.len(), quads.len()), (22, 55));
    let mut input = io::stdin().lock();
    let mut out = io::BufWriter::new(io::stdout().lock());
    let deadline: u64 = std::env::args().nth(2).unwrap().parse().unwrap();
    loop {
        let mut h = [0u8; 8];
        if input.read_exact(&mut h).is_err() {
            break;
        }
        let id = u32::from_le_bytes(h[..4].try_into().unwrap());
        let n = u32::from_le_bytes(h[4..].try_into().unwrap()) as usize;
        let mut rows = vec![[0u8; 130]; n];
        for r in &mut rows {
            input.read_exact(&mut r[..65]).unwrap();
            r.copy_within(..65, 65);
        }
        let mut g: Graph = vec![vec![vec![]; n]; M];
        let mut edges = [0usize; 6];
        for d in 1..=6 {
            for (i, a) in rows.iter().enumerate() {
                if i % 64 == 0 && now() >= deadline {
                    return;
                }
                for (j, b) in rows.iter().enumerate() {
                    if (d..65).step_by(M).all(|x| ham(a, b, x)) {
                        g[d][i].push(j);
                        g[M - d][j].push(i);
                        edges[d - 1] += 1;
                    }
                }
            }
        }
        let mut three = 0u64;
        let mut four = 0u64;
        for (k, tr) in triples.iter().enumerate() {
            if clique(&g, tr) {
                three |= 1 << k;
            }
        }
        if three != 0 {
            for (k, qu) in quads.iter().enumerate() {
                if clique(&g, qu) {
                    four |= 1 << k;
                }
            }
        }
        writeln!(
            out,
            "{id} {three} {four} {} {} {} {} {} {}",
            edges[0], edges[1], edges[2], edges[3], edges[4], edges[5]
        )
        .unwrap();
        out.flush().unwrap();
    }
}

// A pool is cached on first use. The driver transmits a word only after all
// its pools have been sent, and reads one short response per word.
fn join_pools() {
    fn number(r: &mut impl Read) -> usize {
        let mut bytes = [0u8; 4];
        r.read_exact(&mut bytes).unwrap();
        u32::from_le_bytes(bytes) as usize
    }
    type Pool = Vec<[u8; 130]>;
    fn visit(
        pools: &[Pool],
        w: &[usize; 13],
        order: &[usize; 13],
        choice: &mut [usize; 13],
        counts: &mut [u64; 14],
        depth: usize,
    ) -> bool {
        counts[depth] += 1;
        if depth == 13 {
            return true;
        }
        let t = order[depth];
        for (j, b) in pools[w[t]].iter().enumerate() {
            let valid = order[..depth].iter().all(|&p| {
                let a = &pools[w[p]][choice[p]];
                ((13 + t - p) % 13..65).step_by(13).all(|d| ham(a, b, d))
            });
            if valid {
                choice[t] = j;
                if visit(pools, w, order, choice, counts, depth + 1) {
                    return true;
                }
            }
        }
        false
    }
    // Only relative offsets and pool indices affect a partial assignment.
    // Cache the entire list of compatible ordered pairs and triples, so the
    // continuation still sees every possible assignment at depth three.
    use std::collections::HashMap;
    let mut pairs = HashMap::<(usize, usize, usize), Vec<(usize, usize)>>::new();
    let mut triples = HashMap::<(usize, usize, usize, usize, usize), Vec<[usize; 3]>>::new();
    let mut pools: Vec<Pool> = vec![vec![]; 6156];
    let mut r = io::BufReader::new(io::stdin().lock());
    let mut out = io::BufWriter::new(io::stdout().lock());
    loop {
        match number(&mut r) {
            0 => break,
            1 => {
                let tag = number(&mut r);
                let n = number(&mut r);
                assert!(n > 0 && pools[tag].is_empty());
                let mut m = [0u8; 130];
                for _ in 0..n {
                    r.read_exact(&mut m[..65]).unwrap();
                    m.copy_within(0..65, 65);
                    pools[tag].push(m);
                }
            }
            2 => {
                let w = std::array::from_fn(|_| number(&mut r));
                let mut order = std::array::from_fn(|i| i);
                order.sort_by_key(|&i| pools[w[i]].len());
                assert!(pools[w[order[0]]].len() > 0);
                let mut choice = [0; 13];
                let mut counts = [0; 14];
                let (a, b, c) = (order[0], order[1], order[2]);
                let (ta, tb, tc) = (w[a], w[b], w[c]);
                let (ab, ac, bc) = ((b + 13 - a) % 13, (c + 13 - a) % 13, (c + 13 - b) % 13);
                let good =
                    |x: &[u8; 130], y: &[u8; 130], gap| (gap..65).step_by(13).all(|d| ham(x, y, d));
                let ps = pairs.entry((ta, tb, ab)).or_insert_with(|| {
                    let mut out = vec![];
                    for (i, x) in pools[ta].iter().enumerate() {
                        for (j, y) in pools[tb].iter().enumerate() {
                            if good(x, y, ab) {
                                out.push((i, j))
                            }
                        }
                    }
                    out
                });
                let ts = triples.entry((ta, tb, ab, tc, ac)).or_insert_with(|| {
                    let mut out = vec![];
                    for &(i, j) in ps.iter() {
                        let (x, y) = (&pools[ta][i], &pools[tb][j]);
                        for (k, z) in pools[tc].iter().enumerate() {
                            if good(x, z, ac) && good(y, z, bc) {
                                out.push([i, j, k])
                            }
                        }
                    }
                    out
                });
                counts[0] = 1;
                counts[1] = pools[ta].len() as u64;
                counts[2] = ps.len() as u64;
                let mut found = false;
                for &[i, j, k] in ts.iter() {
                    choice[a] = i;
                    choice[b] = j;
                    choice[c] = k;
                    if visit(&pools, &w, &order, &mut choice, &mut counts, 3) {
                        found = true;
                        break;
                    }
                }
                for c in counts {
                    write!(out, "{c} ").unwrap()
                }
                if found {
                    for j in choice {
                        write!(out, "{j} ").unwrap()
                    }
                }
                writeln!(out).unwrap();
                out.flush().unwrap();
            }
            _ => panic!("unknown opcode"),
        }
    }
}
