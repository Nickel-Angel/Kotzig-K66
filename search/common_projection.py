"""Check H of order five on one shared projection, with independent lifts."""
import argparse
import io
import subprocess
import hashlib
import json
from pathlib import Path
import sqlite3
import time
import zlib

from multistarter import changed_starts, check_families, lifts, save, spec


def fast(exe, ds, variants, start, tick):
    for i in range(start, len(variants), 32):
        tick()
        batch = variants[i:i+32]
        data = bytes(ds) + b"".join(bytes(v) for v in batch)
        proc = subprocess.run([exe], input=data, stdout=subprocess.PIPE, check=True)
        stream = io.BytesIO(proc.stdout)
        for _ in batch:
            header = list(map(int, stream.readline().split()))
            nodes, full, n = header[:3]
            assert len(header) in (17, 30)
            rows = [stream.read(65)*2 for _ in range(n)]
            assert all(len(r) == 130 for r in rows)
            if header[16]:
                from multistarter import all_factors, verify, ROOT
                candidate = all_factors([rows[k] for k in header[17:]])
                assert verify(candidate, invariants=False)["perfect"]
                save(ROOT / "results/multistarter_solution.json", candidate)
                raise RuntimeError("verified P1F found")
            yield rows, dict(nodes=nodes, full=full, self_ok=n, prefixes=header[3:17])
        assert not stream.read()


def run(prefix, seed, radius, end, engine=None):
    ds, xs = spec(seed, 13)
    base = tuple(x % 13 for x in xs)
    variants = sorted(v for k in range(radius+1)
                      for v in changed_starts(ds, base, 13, k)
                      if any(x for x, d in zip(v, ds) if d % 13 == 0))
    assert len(set(variants)) == len(variants)
    digest = hashlib.sha256(json.dumps([seed, ds, variants]).encode()).hexdigest()
    prefix.parent.mkdir(exist_ok=True, parents=True)
    db = sqlite3.connect(str(prefix) + ".sqlite")
    db.execute("CREATE TABLE IF NOT EXISTS runs(id TEXT PRIMARY KEY)")
    db.execute("INSERT OR IGNORE INTO runs VALUES (?)", (digest,))
    if db.execute("SELECT * FROM runs").fetchall() != [(digest,)]:
        raise ValueError("use a new prefix for a different experiment")
    db.execute("CREATE TABLE IF NOT EXISTS templates(id INTEGER PRIMARY KEY, "
               "starts BLOB, pool BLOB, summary TEXT)")
    db.commit()
    stats = dict(seed=seed, radius=radius, common_projection=True, digest=digest,
                 templates=len(variants), processed=0, active=0, nodes=0, full=0,
                 self_ok=0, prefixes=[0]*14, complete=False)
    path = Path(str(prefix) + ".json")

    def tick():
        if time.time() >= end:
            raise TimeoutError

    def merge(i, entry):
        assert i == stats["processed"]
        stats["processed"] += 1
        stats["active"] += bool(entry["self_ok"])
        for key in ("nodes", "full", "self_ok"):
            stats[key] += entry[key]
        stats["prefixes"] = [x+y for x, y in zip(stats["prefixes"], entry["prefixes"])]

    for i, v, data in db.execute("SELECT id,starts,summary FROM templates ORDER BY id"):
        assert v == bytes(variants[i])
        merge(i, json.loads(data))
    last = time.time()
    if engine:
        stream = fast(engine, ds, variants, stats["processed"], tick)
    try:
        for i in range(stats["processed"], len(variants)):
            tick()
            if engine:
                rows, summary = next(stream)
            else:
                rows, summary = lifts(variants[i], ds, 13, tick)
                if rows:
                    test, = check_families([[i]*13], {i: rows}, 13, tick)
                    summary["prefixes"] = test["prefixes"]
                else:
                    summary["prefixes"] = [0]*14
            packed = zlib.compress(b"".join(r[:65] for r in rows))
            db.execute("INSERT INTO templates VALUES(?, ?, ?, ?)",
                       (i, bytes(variants[i]), packed, json.dumps(summary)))
            merge(i, summary)
            if time.time()-last >= 25 or i == 0:
                db.commit()
                save(path, stats)
                last = time.time()
        stats["complete"] = True
    except TimeoutError:
        pass
    db.commit()
    db.close()
    save(path, stats)
    print(json.dumps(stats))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("prefix", type=Path)
    ap.add_argument("--seed", choices=["translation28", "orbit16"], default="translation28")
    ap.add_argument("--radius", type=int, choices=[2, 3, 4], default=4)
    ap.add_argument("--until", type=int, required=True, help="absolute Unix deadline")
    ap.add_argument("--engine", type=Path, help="compiled projection_lifts executable")
    ns = ap.parse_args()
    run(ns.prefix, ns.seed, ns.radius, ns.until, ns.engine)
