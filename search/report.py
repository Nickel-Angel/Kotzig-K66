"""Reconcile this timed experiment's checkpoints and archive the raw counters."""
import argparse
from collections import Counter
from datetime import datetime
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from search.support_counts import counts
from verify_k66 import verify


def translation_counts(starter):
    # Independently derive all component constraints as connected components,
    # then count k-element sets hitting all of them, using subset DP.
    edges = [*starter, (0, 65)]
    constraints = []
    for shift in range(1, 33):
        adj = [set() for _ in range(66)]
        for d in (0, shift):
            for a, b in edges:
                x, y = ((z+d) % 65 if z != 65 else z for z in (a, b))
                adj[x].add(y)
                adj[y].add(x)
        unseen = set(range(66))
        components = []
        while unseen:
            todo = [unseen.pop()]
            labels = set()
            while todo:
                x = todo.pop()
                for y in adj[x]:
                    if y in unseen:
                        unseen.remove(y)
                        todo.append(y)
                    if 65 not in (x, y):
                        labels.add(min((x-y) % 65, (y-x) % 65))
            components.append(labels)
        if len(components) > 1:
            constraints.extend(components)
    assert len(constraints) == 9
    dp = Counter({(0, 0): 1})
    for label in range(1, 33):
        bits = sum(1 << i for i, c in enumerate(constraints) if label in c)
        add = Counter()
        for (k, seen), n in dp.items():
            add[k+1, seen | bits] += n
        dp.update(add)
    return {k: dict.fromkeys(("eligible", "representatives"), dp[k, (1 << len(constraints))-1])
            for k in range(1, 33)}


def read_json(p):
    return json.loads(p.read_text(encoding="utf-8-sig"))


def collect(root):
    raw = {}
    def state(name):
        raw[name] = (root / name).read_text(encoding="ascii").strip()
        return list(map(int, raw[name].split()))

    targets = {"pattern": counts(False), "repair": counts(True),
               "translation": translation_counts(read_json(ROOT / "results/k66_translation28.json")["starter"])}
    rows = []
    def layer(kind, k, files):
        zs = [state(f) for f in files if (root / f).is_file()]
        if not zs:
            return
        total = comb(32, k)
        ref = targets[kind.split("-")[0]][k]
        for z in zs:
            assert len(z) == 44 and z[:2] == [65, k] and z[3] == len(files)
            assert z[8] == (z[5]+z[3]-1-z[2])//z[3]
            assert z[5] <= total and (z[4] >= 2**32) == (z[5] == total)
            assert z[7] == max([0] + [i for i, x in enumerate(z[11:]) if x])
            assert z[43] == 0, "perfect score requires separate inspection"
        assert len({z[2] for z in zs}) == len(zs) and all(0 <= z[2] < len(files) for z in zs)
        cols = list(map(sum, zip(*zs)))
        done = cols[8] == total
        for observed, expected in [(cols[9], ref["eligible"]), (cols[10], ref["representatives"])]:
            assert observed <= expected and (not done or observed == expected), (kind, k, observed, expected)
        rows.append(dict(mode=kind, k=k, complete=done, masks_tested=cols[8], masks_total=total,
                         eligible=cols[9], eligible_total=ref["eligible"],
                         representatives=cols[10], representatives_total=ref["representatives"],
                         nodes=cols[6], scored=sum(cols[11:]), histogram=cols[11:],
                         best=max(z[7] for z in zs) if sum(cols[11:]) else None,
                         next_rank_by_shard={z[2]: z[5] for z in zs}))
    for k in range(7, 15):
        layer("pattern", k, [f"p{k:02}.state"] if k <= 10 else [f"p{k}-{s}.state" for s in "ab"])
    for k in range(1, 14):
        layer("repair", k, [f"repair{k}.repair"])
        layer("repair-filtered", k, [f"f{k}.repair-filtered"])
        layer("translation-filtered", k, [f"t28_{k}.translation-filtered"])
    for k in range(7, 12):
        layer("pattern-light", k, [f"light{k}.light"])
    layer("pattern-reverse", 14, ["tail14.light-reverse"])
    fwd = next((r for r in rows if r["mode"] == "pattern" and r["k"] == 14), None)
    rev = next((r for r in rows if r["mode"] == "pattern-reverse"), None)
    separate = not fwd or not rev or max(fwd["next_rank_by_shard"].values()) + rev["masks_tested"] <= comb(32,14)

    seven = [state(f"seven{i}.state") for i in (0, 1)]
    assert all(z[:4] == [i, 2, 291776, 145888] and z[9] < 32 for i, z in enumerate(seven))
    sev = dict(zip(("tasks","residuals","retained","cores","tested","nodes"),
                   map(sum, zip(*(z[3:9] for z in seven)))))
    z = state("overlap.state")
    assert z[:3] == [0, 1, 7934] and z[3] <= z[2] and z[9] < 32
    boundary = dict(zip(("total","tasks","residuals","retained","cores","tested","nodes"), z[2:9]))
    z = state("overlap.external.state")
    assert z[:3] == [0, 1, 7934] and z[3] <= z[2] and z[9] < 32
    external = dict(zip(("total","tasks","residuals","retained","cores","tested","nodes"), z[2:9]))
    exact = state("defect2.exact")
    assert exact[0] == exact[2] == 671 and exact[4] == sum(exact[7:]) == 1868043277 and exact[5] < 32
    orbit = state("orbit16.state")
    walk = state("walk_open.state")
    assert walk[2] == sum(walk[8:41]) and walk[5] < 32
    even = (root / "even0.state").read_text(encoding="ascii").strip()
    raw["even0.state"] = even
    e = list(map(int, even.split()[1:]))
    ranks, quat = state("symbolic.state"), state("q64.state")
    assert ranks[5] == ranks[2] * 32768 and quat[6] == quat[3] * 4194304
    assert not any((root / f"{n}.solution.json").exists() for n in ["symbolic", "q64"])
    quotient = {}
    for p in [5, 13]:
        z = state(f"q65i{p}.state")
        quotient[p] = dict(threshold=z[2], restarts=z[4], nodes=z[5], pruned=z[6], leaves=z[7], deepest=z[9])
    snapshots = {}
    for name in ["walk_open","q64","even0","orbit16","defect2","p13-a","p13-b","p14-a","p14-b","tail14","t28_13","f13"]:
        f = root / ("even0.json" if name == "even0" else name+".best.json")
        if f.exists():
            data = read_json(f)
            v = verify(data, invariants=False)
            assert not v["perfect"], f"inspect new solution {f}"
            snapshots[name] = dict(pairs=v["hamiltonian_pairs"], candidate=data)
    local = {}
    python12 = read_json(ROOT / "results/multistarter13.json")
    for seed in ("orbit16", "translation28"):
        local[seed] = {}
        previous = None
        for k in range(12, 19):
            name = f"h13-{seed}-{k}"
            # A separately scheduled translation28 radius-17 run may have
            # completed further than the serial queue. Never add their counts.
            if seed == "translation28" and k == 17:
                candidates = [name, f"h13-alt-{seed}-{k}"]
                def progress(key):
                    raw_path = root / (key + ".local")
                    if not raw_path.exists():
                        return (False, -1)
                    with raw_path.open(encoding="ascii") as stream:
                        return ((root / (key + ".json")).exists(), int(stream.readline().split()[2]))
                name = max(candidates, key=progress)
            file = root / (name + ".json")
            partial = root / (name + ".local")
            if not partial.exists():
                continue
            with partial.open(encoding="ascii") as stream:
                src, radius, next_i, nodes = stream.readline().split()
                both = list(map(int, stream.readline().split()))
                kept = sum(1 for row in stream if row.strip())
            assert src == seed and int(radius) == k and len(both) == 66 and kept == sum(both[33:])
            if not file.exists():
                local[seed][k] = dict(complete=False, prefix=name, next_label=int(next_i), checkpoint_nodes=int(nodes))
                continue
            x = read_json(file)
            assert int(next_i) == 32 and x["full"] + x["self_ok"] == both and x["nodes"] == int(nodes)
            assert x["prefixes"][1] == kept and x["prefixes"][-1] == 0
            if previous:
                for key in ("full", "self_ok"):
                    assert previous[key][:k] == x[key][:k]
            if k == 12:
                py = python12[seed]
                for key in ("full", "self_ok"):
                    assert [py[key].get(str(i), 0) for i in range(33)] == x[key]
                assert x["prefixes"] == py["prefixes"] and x["nodes"] == py["nodes"]
            previous = x
            local[seed][k] = dict(complete=True, prefix=name, **x)
    if any(p.name != "qsmall.solution.json" for p in root.glob("*.solution.json")):
        raise RuntimeError("inspect a new solution before publishing search statistics")
    return dict(window=read_json(root / "timing.json"), layers=rows, forward_reverse_disjoint=separate, order13_multistarter=local,
                seven=sev, overlap=boundary, overlap_external=external, eight=dict(templates=exact[0], scored=exact[4], best=exact[5]),
                invariant=dict(scored=orbit[4], best=orbit[5]), five_vertices=state("interface5.state"),
                walk=dict(scored=walk[2], iterations=walk[3], restarts=walk[4], best=walk[5]),
                quotient=quotient, gray=dict(paths=e[3], lifted=e[4], best_pairs=96+64*(e[5]-1)),
                symbolic=dict(paths=ranks[2], representatives=ranks[3], tests=ranks[4], covered=ranks[5]),
                quaternion=dict(paths=quat[3], representatives=quat[4], tests=quat[5], covered=quat[6],
                                forced=quat[7], contradictory=quat[8], diagnostic_best=quat[9], sampled=quat[10]),
                independently_checked=snapshots, checkpoints=raw)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--runs", type=Path, default=ROOT / "runs")
    ap.add_argument("--output", type=Path)
    ns = ap.parse_args()
    if not __debug__:
        ap.error("please enable Python assertions")
    data = collect(ns.runs)
    if ns.output:
        ns.output.write_text(json.dumps(data, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    print(datetime.now().isoformat(timespec="seconds"), len(data["layers"]),
          "layers checked,", len(data["independently_checked"]), "samples checked")
    print("Separated k=14 support ranges:", data["forward_reverse_disjoint"])


if __name__ == "__main__":
    main()
