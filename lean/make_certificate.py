"""Generate a kernel-checkable Lean certificate from an explicit family or a starter."""
import argparse
from collections import deque
import json
from pathlib import Path


def bounded(x, n):
    if type(x) is not int or not 0 <= x < n:
        raise ValueError(f"invalid label {x!r}, expected 0..{n - 1}")
    return x


def edges(row, m):
    if type(row) is not list:
        raise ValueError("expected a list of edges")
    for edge in row:
        if type(edge) is not list or len(edge) != 2:
            raise ValueError(f"invalid edge {edge!r}")
        yield bounded(edge[0], m), bounded(edge[1], m)


def tables(data, n):
    if type(n) is not int or n % 2 or not 4 <= n <= 256:
        raise ValueError("order must be even and in 4..256")
    if type(data) is not dict:
        raise ValueError("expected a JSON object")
    if "order" in data and (type(data["order"]) is not int or data["order"] != n):
        raise ValueError("input order does not match --order")
    m = n - 1
    if ("starter" in data) == ("factors" in data):
        raise ValueError("supply exactly one of starter and factors")
    if "starter" in data:
        base = list(edges(data["starter"], m))
        factors = [[[i, m]] + [[(x + i) % m, (y + i) % m] for x, y in base]
                   for i in range(m)]
    else:
        factors = data["factors"]
    if type(factors) is not list or len(factors) != m:
        raise ValueError(f"expected {m} factors")
    mates = [[None] * n for _ in range(m)]
    colors = [[None] * n for _ in range(n)]
    for x in range(n):
        colors[x][x] = 0
    for i, row in enumerate(factors):
        for x, y in edges(row, n):
            if x == y or mates[i][x] is not None or mates[i][y] is not None:
                raise ValueError(f"factor {i} is not a matching at edge {x},{y}")
            if colors[x][y] is not None:
                raise ValueError(f"edge {x},{y} occurs in two factors")
            mates[i][x] = y
            mates[i][y] = x
            colors[x][y] = colors[y][x] = i
        if None in mates[i]:
            raise ValueError(f"factor {i} is not spanning")
    if any(None in row for row in colors):
        raise ValueError("some edge has no colour")
    return mates, colors


def witness(a, b):
    """BFS distances for a connected union, or a two-colouring of components."""
    distances = [None] * len(a)
    distances[0] = 0
    q = deque([0])
    while q:
        x = q.popleft()
        for y in (a[x], b[x]):
            if distances[y] is None:
                q.append(y)
                distances[y] = distances[x] + 1
    if None in distances:
        return False, [int(d is None) for d in distances]
    return True, distances


def pack(row):
    return hex(int.from_bytes(bytes(row), "little"))


def lean_list(row):
    return "[" + ",\n  ".join(row) + "]"


def certificate(data, n, assess):
    mates, colors = tables(data, n)
    m = n - 1
    masks, rank_rows = [], []
    failure = None
    for i in range(m):
        mask, ranks = 0, []
        for j in range(i):
            ok, ranks_ij = witness(mates[i], mates[j])
            ranks.append(pack(ranks_ij))
            if ok:
                mask |= 1 << j
            elif failure is None:
                failure = (i, j)
        masks.append(mask)
        rank_rows.append(lean_list(ranks))
    count = sum(mask.bit_count() for mask in masks)
    total = m * (m - 1) // 2
    if failure and not assess:
        raise ValueError(f"disconnected pair {failure}, {count}/{total} pass. "
                         "Use --assess to certify the exact score.")
    lines = [
        "import Assessment" if failure else "import PerfectOneFactorizationK66",
        *(["import Cyclic"] if "starter" in data else []),
        "", "open Kotzig Kotzig.Certificate", f"namespace Candidate{n}",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        "", *[f"noncomputable def ranks{i} : List Nat := {row}" for i, row in enumerate(rank_rows)],
        "", "noncomputable def cert : Certificate where",
        "  mates := " + lean_list(list(map(pack, mates))),
        "  colours := " + lean_list(list(map(pack, colors))),
        "  ranks := " + lean_list([f"ranks{i}" for i in range(m)]),
        "",
        f"theorem partition : cert.checkPartition {n} = true := by decide +kernel",
    ]
    if failure:
        lines.extend([
            "def marks : Marks := " + lean_list(list(map(hex, masks))),
            f"theorem row0 : cert.Report {n} marks 0 := report_zero _ _ _",
        ])
        for i in range(m):
            lines.append(f"theorem row{i+1} : cert.Report {n} marks {i+1} := "
                         f"report_succ row{i} (by decide +kernel)")
        i, j = failure
        lines.extend([
            f"theorem result : ExactScore (cert.family {n}) {count} :=",
            f"  score_sound (by decide) partition row{m} (by decide +kernel)",
            f"theorem imperfect : ¬ P1F (cert.family {n}) := by",
            "  intro h",
            f"  exact cut_sound (c := cert) (n := {n}) (i := {i}) (j := {j})",
            f"    (by decide) (by decide +kernel) (h.perfect {i} {j} (by decide))",
            "#print axioms imperfect",
        ])
    else:
        lines.append(f"theorem row0 : cert.Rows {n} 0 := rows_zero _ _")
        for i in range(m):
            lines.append(f"theorem row{i+1} : cert.Rows {n} {i+1} := "
                         f"rows_succ row{i} (by decide +kernel)")
        lines.extend([
            f"theorem verified : P1F (cert.family {n}) :=",
            f"  certify (by decide) (by decide) partition row{m}",
            f"theorem result : HasP1F {n} := ⟨_, verified⟩",
            "#print axioms verified",
        ])
    lines.append("#print axioms result")
    if "starter" in data:
        base = ", ".join(f"({x}, {y})" for x, y in data["starter"])
        lines.extend([
            "",
            f"def starter : Cyclic.Starter := [{base}]",
            f"theorem ag0 : Cyclic.Agrees {n} starter cert 0 := Cyclic.agrees_zero _ _ _",
            *[f"theorem ag{i+1} : Cyclic.Agrees {n} starter cert {i+1} := "
              f"Cyclic.agrees_succ ag{i} (by decide +kernel)" for i in range(m)],
            f"theorem agreement : cert.family {n} = Cyclic.develop {n} starter :=",
            f"  Cyclic.agrees_sound ag{m}",
        ])
        if failure:
            lines.extend([
                f"theorem fromStarter : ExactScore (Cyclic.develop {n} starter) {count} ∧",
                f"    ¬ P1F (Cyclic.develop {n} starter) := by",
                "  rw [← agreement]",
                "  exact ⟨result, imperfect⟩",
            ])
        else:
            lines.extend([
                f"theorem fromStarter : P1F (Cyclic.develop {n} starter) := by",
                "  rw [← agreement]",
                "  exact verified",
            ])
        lines.append("#print axioms fromStarter")
    lines.extend([f"end Candidate{n}", ""])
    return "\n".join(lines), count, total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--order", type=int, default=66)
    parser.add_argument("--assess", action="store_true",
                        help="allow imperfect families and prove their exact score")
    args = parser.parse_args()
    if args.output.suffix != ".lean" or args.input.resolve() == args.output.resolve():
        parser.error("supply a separate .lean output")
    try:
        data = json.loads(args.input.read_text(encoding="utf-8-sig"))
        source, count, total = certificate(data, args.order, args.assess)
        args.output.write_text(source, encoding="utf-8", newline="\n")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(f"K{args.order} {count}/{total} computed. Run Lean on {args.output} for proof.")


if __name__ == "__main__":
    main()
