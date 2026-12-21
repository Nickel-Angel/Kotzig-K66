"""Verify the coverage ledger for the order-5 subgroup projection runs."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sqlite3


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare_pools(folder, reference, native):
    """Compare every committed Python pool against the Rust copy, read-only."""
    with sqlite3.connect((folder / reference).resolve().as_uri()+"?mode=ro", uri=True,
                         timeout=45) as a, sqlite3.connect(
                         (folder / native).resolve().as_uri()+"?mode=ro", uri=True) as b:
        count = 0
        for row in a.execute("SELECT * FROM templates ORDER BY id"):
            assert row[0] == count
            assert row == b.execute("SELECT * FROM templates WHERE id=?", (count,)).fetchone()
            count += 1
    return count


def collect(folder):
    census = read(folder / "mixed_counts.json")
    common = read(folder / "trans4_native.json")
    screen = read(folder / "mixed_screen.json")
    assert all(x["complete"] for x in (census, common, screen))
    assert census["digest"] == common["digest"] == screen["digest"]
    assert len(screen["rows"]) == common["processed"] == common["templates"]
    assert sum(row[0] for row in screen["rows"]) == common["self_ok"]
    assert common["prefixes"][-1] == 0 and census["next"] == census["roots"]
    results = {}
    for span in ("10", "11to13"):
        projection = folder / f"mixed_p{span}.json"
        p = read(projection)
        assert p["complete"] and p["next"] == p["config"]["roots"] == census["roots"]
        assert p["config"]["digest"] == census["digest"]
        lo, hi = p["config"].get("floor", 2), p["config"]["cap"]
        assert (lo, hi) == ((2, 10) if span == "10" else (11, 13))
        counts = Counter(len(set(w)) for w in p["words"])
        assert sum(counts.values()) == sum(census["counts"][lo:hi+1])
        assert all(counts[n] == census["counts"][n] for n in range(lo, hi+1))
        del p
        path = folder / f"mixed_join{span}.json"
        join = read(path)
        cfg = join["config"]
        assert cfg["digest"] == census["digest"] and (cfg.get("floor", 2), cfg["cap"]) == (lo, hi)
        assert len(join["tests"]) <= len(join["words"])
        if join["complete"]:
            assert len(join["tests"]) == len(join["words"])
        assert join["compressed"] == sum(counts.values())
        by_type = {n: dict(compressed=counts[n], words=0, tested=0, prefixes=[0]*14)
                   for n in range(lo, hi+1)}
        for i, w in enumerate(join["words"]):
            assert len(w) == 13 and (not i or join["words"][i-1] < w)
            row = by_type[len(set(w))]
            row["words"] += 1
            if i < len(join["tests"]):
                test = join["tests"][i]
                assert len(test) == 14 and test[-1] == 0 and test[0] == 1
                row["tested"] += 1
                for j, c in enumerate(test):
                    row["prefixes"][j] += c
        results[span] = dict(complete=join["complete"], words=len(join["words"]),
                             tested=len(join["tests"]), by_type=by_type,
                             projection_sha256=digest(projection), join_sha256=digest(path))
        del join
    return dict(census=census, screen=screen["sizes"], constant=common, intervals=results,
                reference_checked=compare_pools(folder, "trans4.sqlite", "trans4_native.sqlite"),
                all_complete=all(r["complete"] for r in results.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=Path, default=Path("runs"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("please enable Python assertions")
    data = collect(args.runs)
    if args.output:
        args.output.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    print("Python pools cross-checked:", data["reference_checked"])
    for k, v in data["intervals"].items():
        print(k, v["tested"], "/", v["words"], v["complete"])
