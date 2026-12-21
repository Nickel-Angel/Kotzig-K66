"""Count compressed mixed projections per number of distinct templates."""
import argparse
import json
from pathlib import Path
import subprocess

from mixed_projection import catalogue, ordered_inputs, save


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--engine", type=Path, required=True)
    ap.add_argument("--until", type=int, required=True)
    ap.add_argument("--output", type=Path, required=True)
    ns = ap.parse_args()
    _, off, groups, digest = catalogue()
    packed, roots, pairs = ordered_inputs(off, groups)
    data = dict(digest=digest, roots=len(roots), next=0, counts=[0]*14, nodes=0, complete=False)
    if ns.output.exists():
        data = json.loads(ns.output.read_text())
        assert data["digest"] == digest and data["roots"] == len(roots)
    header = [len(packed), len(roots), pairs, data["next"], len(roots), ns.until, 13]
    payload = " ".join(map(str, header)) + "\n" + "\n".join(
        " ".join(map(str, [root, bad, same, i, *row])) for root, bad, same, i, row in packed)
    with subprocess.Popen([ns.engine, "count"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        proc.stdin.write(payload)
        proc.stdin.close()
        for line in proc.stdout:
            pos, nodes, *counts = map(int, line.split())
            assert pos == data["next"] and len(counts) == 14
            data["next"] += 1
            data["nodes"] += nodes
            data["counts"] = [x+y for x,y in zip(data["counts"], counts)]
            save(ns.output, data)
        assert proc.wait() == 0
    data["complete"] = data["next"] == len(roots)
    save(ns.output, data)
    print(json.dumps(data))


if __name__ == "__main__":
    main()
