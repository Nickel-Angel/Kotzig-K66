//! Complete C3-fixed rows by free orbits of factors. No dependencies.
//! voltage frames.json.txt prefix node_budget_per_frame_or_0 deadline_unix_or_0
use std::io::Write;
type Row = [u8; 66];
type Mask = u128;
fn bit(x: usize) -> Mask {
    1 << x
}
fn now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
fn next(x: usize) -> usize {
    if x % 3 == 2 {
        x - 2
    } else {
        x + 1
    }
}
fn prev(x: usize) -> usize {
    if x % 3 == 0 {
        x + 2
    } else {
        x - 1
    }
}
fn rotate(f: &Row, n: usize) -> Row {
    let mut a = [255; 66];
    for x in 0..n {
        a[next(x)] = next(f[x] as usize) as u8;
    }
    a
}
fn length(a: &Row, b: &Row) -> usize {
    let mut x = 0;
    for i in 1..=33 {
        x = b[a[x] as usize] as usize;
        if x == 0 {
            return 2 * i;
        }
    }
    panic!("invalid matching")
}
struct Engine {
    n: usize,
    f: usize,
    layers: usize,
    rows: Vec<Row>,
    adj: [Mask; 66],
    // At orbit depth k, ends[k][row][x] is the opposite open endpoint in
    // the union of a committed row and the partial candidate, for free x.
    ends: Vec<Vec<Row>>,
    partial: Vec<Row>,
    nodes: Vec<u64>,
    accepted: Vec<u64>,
    total: u64,
    count: u64,
    prefix: String,
    stop: bool,
    max_rows: usize,
    budget: u64,
    end: u64,
}
impl Engine {
    fn new(words: &[usize], prefix: String, budget: u64, end: u64) -> Self {
        let (n, f) = (words[0], words[1]);
        assert!(n <= 66 && n >= 6 && n % 6 == 0 && f >= 2 && f < n - 1 && (n - 1 - f) % 3 == 0);
        assert_eq!(words.len(), 2 + n * f);
        let layers = (n - 1 - f) / 3;
        let mut rows = vec![[255; 66]; n - 1];
        let mut adj = [0; 66];
        for x in 0..n {
            adj[x] = (bit(n) - 1) ^ bit(x);
        }
        for a in 0..f {
            for x in 0..n {
                let y = words[2 + a * n + x];
                assert!(y < n && x != y && words[2 + a * n + y] == x && adj[x] & bit(y) != 0);
                rows[a][x] = y as u8;
                adj[x] ^= bit(y);
            }
            assert_eq!(rotate(&rows[a], n), rows[a]);
            for b in 0..a {
                assert_eq!(length(&rows[a], &rows[b]), n);
            }
        }
        Self {
            n,
            f,
            layers,
            rows,
            adj,
            ends: (0..layers).map(|k| vec![[0; 66]; f + 3 * k]).collect(),
            partial: vec![[255; 66]; layers],
            nodes: vec![0; layers],
            accepted: vec![0; layers],
            total: 0,
            count: 0,
            prefix,
            stop: false,
            max_rows: 0,
            budget,
            end,
        }
    }
    fn export(&self, r: usize) -> String {
        let n = self.n;
        let mut out = Vec::new();
        let mut hit = [0u128; 66];
        for a in 0..r {
            let mut row = Vec::new();
            let f = &self.rows[a];
            for x in 0..n {
                let y = f[x] as usize;
                assert!(x != y && f[y] == x as u8 && hit[x] & bit(y) == 0);
                hit[x] |= bit(y);
                if x < y {
                    row.push([x, y]);
                }
            }
            for b in 0..a {
                assert_eq!(length(f, &self.rows[b]), n);
            }
            out.push(row);
        }
        let key = if r == n - 1 { "factors" } else { "partial" };
        format!(
            "{{\"order\":{},\"fixed_count\":{},\"rows\":{},\"{}\":{:?}}}\n",
            n, self.f, r, key, out
        )
    }
    // Both new edges, e and T(e), may have closed a component.
    fn short_cycle(row: &Row, root: usize, red: bool) -> bool {
        let mut x = root;
        let mut first = red;
        loop {
            let y = row[if first { x } else { prev(x) }] as usize;
            if y == 255 {
                return false;
            }
            x = if first { y } else { next(y) };
            if x == root {
                return true;
            }
            first = !first;
        }
    }
    #[inline(always)]
    fn toggle(&mut self, mut x: usize, mut y: usize) {
        for _ in 0..3 {
            self.adj[x] ^= bit(y);
            self.adj[y] ^= bit(x);
            x = next(x);
            y = next(y);
        }
    }
    fn choose(&mut self, k: usize, rem: Mask, x: usize, y: usize) {
        self.total += 1;
        self.nodes[k] += 1;
        if self.budget != 0 && self.total > self.budget
            || (self.total & 65535 == 0 && self.end != 0 && now() >= self.end)
        {
            self.stop = true;
            return;
        }
        let left = rem ^ bit(x) ^ bit(y);
        let h = &mut self.partial[k];
        h[x] = y as u8;
        h[y] = x as u8;
        let ready = if left == 0 {
            length(h, &rotate(h, self.n)) == self.n
        } else {
            !self.ends[k].iter().any(|a| a[x] == y as u8)
                && !Self::short_cycle(h, x, true)
                && !Self::short_cycle(h, next(x), false)
        };
        if ready {
            self.toggle(x, y);
            if left == 0 {
                self.accepted[k] += 1;
                let r = self.f + 3 * k;
                self.rows[r] = self.partial[k];
                self.rows[r + 1] = rotate(&self.rows[r], self.n);
                self.rows[r + 2] = rotate(&self.rows[r + 1], self.n);
                self.search(k + 1);
            } else {
                for a in &mut self.ends[k] {
                    let u = a[x] as usize;
                    let v = a[y] as usize;
                    a[u] = v as u8;
                    a[v] = u as u8;
                }
                let z = left.trailing_zeros() as usize;
                let mut moves = self.adj[z] & left;
                while moves != 0 && !self.stop {
                    let w = moves.trailing_zeros() as usize;
                    moves &= moves - 1;
                    self.choose(k, left, z, w);
                }
                for a in &mut self.ends[k] {
                    let u = a[x] as usize;
                    let v = a[y] as usize;
                    a[u] = x as u8;
                    a[v] = y as u8;
                }
            }
            self.toggle(x, y);
        }
        self.partial[k][x] = 255;
        self.partial[k][y] = 255;
    }
    fn search(&mut self, k: usize) {
        let h = self.f + 3 * k;
        if h > self.max_rows {
            let output = self.export(h);
            let suffix = if k == self.layers {
                "solution"
            } else {
                "partial"
            };
            if !self.prefix.is_empty() {
                std::fs::write(format!("{}.{}.json", self.prefix, suffix), output).unwrap();
            }
            self.max_rows = h;
        }
        if k == self.layers {
            self.count += 1;
            return;
        }
        if self.end != 0 && now() >= self.end {
            self.stop = true;
            return;
        }
        self.ends[k].copy_from_slice(&self.rows[..h]);
        let y = self.adj[0].trailing_zeros() as usize;
        assert!(y < self.n);
        // Each completion has exactly one factor containing the least uncovered
        // edge. Fix it as representative of the next orbit, removing both
        // the ordering of free orbits and the independent three-way rotations.
        self.choose(k, bit(self.n) - 1, 0, y);
    }
}

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(
        args.len(),
        5,
        "voltage frames.json.txt prefix node_budget_per_frame_or_0 deadline_unix_or_0"
    );
    let data = std::fs::read_to_string(&args[1]).unwrap();
    let limit = args[3].parse().unwrap();
    let deadline = args[4].parse().unwrap();
    for (i, line) in data.lines().enumerate() {
        if deadline != 0 && now() >= deadline {
            break;
        }
        let words = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect::<Vec<_>>();
        let mut solver = Engine::new(&words, format!("{}-{:02}", args[2], i), limit, deadline);
        solver.search(0);
        println!("{{\"frame\":{},\"order\":{},\"fixed\":{},\"nodes\":{:?},\"orbits_accepted\":{:?},\"max_rows\":{},\"solutions\":{},\"exhausted\":{}}}",
            i,solver.n,solver.f,solver.nodes,solver.accepted,solver.max_rows,solver.count,!solver.stop);
        std::io::stdout().flush().unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn catalogue_replay() {
        // Public K18 catalogue #9632, relabelled so T=(0 1 2)(3 4 5)...
        let raw = include_str!("../results/round2/voltage_catalogue18_f2.json");
        let nums: Vec<usize> = raw
            .split_once("\"factors\":")
            .unwrap()
            .1
            .split(|c: char| !c.is_ascii_digit())
            .filter(|s| !s.is_empty())
            .map(|s| s.parse().unwrap())
            .collect();
        let mut rows = [[255; 66]; 17];
        assert_eq!(nums.len(), 306);
        for (i, row) in nums.chunks(18).enumerate() {
            for e in row.chunks(2) {
                rows[i][e[0]] = e[1] as u8;
                rows[i][e[1]] = e[0] as u8;
            }
        }
        let mut words = vec![18, 2];
        for a in &rows[..2] {
            words.extend(a[..18].iter().map(|&x| x as usize));
        }
        let mut e = Engine::new(&words, String::new(), 0, 0);
        for k in 0..4 {
            let y = e.adj[0].trailing_zeros() as u8;
            let row = rows.iter().find(|a| a[0] == y).unwrap();
            let mut partial = [255; 66];
            let mut step = 0;
            for x in 0..18 {
                let u = row[x] as usize;
                if x > u {
                    continue;
                }
                assert!(e.adj[x] & bit(u) != 0);
                e.toggle(x, u);
                partial[x] = u as u8;
                partial[u] = x as u8;
                step += 1;
                if step < 9 {
                    assert!(!Engine::short_cycle(&partial, x, true));
                    assert!(!Engine::short_cycle(&partial, next(x), false));
                }
            }
            let h = 2 + 3 * k;
            e.rows[h] = *row;
            e.rows[h + 1] = rotate(row, 18);
            e.rows[h + 2] = rotate(&e.rows[h + 1], 18);
        }
        e.search(4);
        assert!(e.count > 0 && !e.stop);
        assert_eq!(e.max_rows, 17);
    }
}
