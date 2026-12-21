// Common scoring and persistence for odd cyclic starters. Bit x-1 labels x.
use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

pub fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
}
pub fn save(path: &str, s: &str) {
    let tmp = format!("{path}.tmp");
    fs::write(&tmp, s).unwrap();
    for _ in 0..20 {
        if fs::rename(&tmp, path).is_ok() {
            return;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    fs::rename(tmp, path).unwrap();
}
pub fn pair(m: &mut [u8; 130], q: usize, x: usize, y: usize) {
    m[x] = y as u8;
    m[y] = x as u8;
    m[x + q] = y as u8;
    m[y + q] = x as u8;
}
pub fn pattern(q: usize) -> [u8; 130] {
    let mut m = [0u8; 130];
    for i in 1..=q / 2 {
        pair(&mut m, q, i, q - i);
    }
    m
}

// Trace ∞ --F0--> 0 --Fd--> ... . Value zero in the mate table
// stands for the missing vertex (the next step would arrive at ∞).
#[inline(always)]
pub fn length(m: &[u8; 130], q: usize, d: usize) -> usize {
    let mut x = 0;
    for i in 1..=(q + 1) / 2 {
        let y = m[x + q - d] as usize;
        if y == 0 {
            return i * 2;
        }
        x = m[y + d] as usize;
    }
    panic!("bad matching")
}
pub fn score(m: &[u8; 130], q: usize) -> usize {
    (1..=q / 2).filter(|&d| length(m, q, d) == q + 1).count()
}
pub fn candidate(m: &[u8; 130], q: usize) -> String {
    let edges = (1..q)
        .filter(|&x| x < (m[x] as usize))
        .map(|x| format!("[{},{}]", x, m[x]))
        .collect::<Vec<_>>();
    let bad = (1..=q / 2)
        .filter(|&d| length(m, q, d) != q + 1)
        .collect::<Vec<_>>();
    format!(
        "{{\"order\":{},\"starter\":[{}],\"good_shifts\":{},\"bad_shifts\":{:?}}}\n",
        q + 1,
        edges.join(","),
        q / 2 - bad.len(),
        bad
    )
}
pub fn check(m: &[u8; 130], q: usize) {
    let mut diff = 0u64;
    for x in 1..q {
        let y = m[x] as usize;
        assert!(y != 0 && x != y && y < q && m[y] == x as u8);
        assert_eq!(m[x], m[x + q]);
        diff |= 1 << ((x + q - y) % q - 1);
    }
    assert_eq!(diff.count_ones() as usize, q - 1);
}
pub fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}
pub fn norm(x: usize, q: usize) -> usize {
    let r = x % q;
    r.min(q - r)
}
