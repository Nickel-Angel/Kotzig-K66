"""Prove a compatible prefix in a full one-factorization using Lean's kernel."""
import argparse
import json
from pathlib import Path

if __package__:
    from .make_certificate import lean_list, pack, tables, witness
else:
    from make_certificate import lean_list, pack, tables, witness


def selection(spec, n):
    """Read distinct original row numbers, allowing inclusive ranges 0-31,64."""
    values = []
    for token in spec.split(","):
        first, dash, last = token.strip().partition("-")
        if not first.isdecimal() or (dash and not last.isdecimal()):
            raise ValueError(f"invalid index or inclusive range {token!r}")
        a, b = int(first), int(last) if dash else int(first)
        if not 0 <= a <= b < n-1:
            raise ValueError(f"indices must lie in 0..{n-2}")
        values.extend(range(a, b+1))
    if len(values) != len(set(values)):
        raise ValueError("selected indices must be distinct")
    return values


def partial_certificate(data, n, count=None, indices=None):
    """Return Lean source for a full partition with k compatible first rows."""
    orig, colours = tables(data, n)
    if (count is None) == (indices is None):
        raise ValueError("specify either the prefix length or the selected rows")
    if indices is not None:
        if any(type(i) is not int or not 0 <= i < n-1 for i in indices):
            raise ValueError("invalid selected index")
        if len(set(indices)) != len(indices):
            raise ValueError("selected indices must be distinct")
        count = len(indices)
    if type(count) is not int or not 0 <= count <= n-1:
        raise ValueError(f"prefix length must be in 0..{n-1}")
    selected = list(range(count)) if indices is None else list(indices)
    used = set(selected)
    order = selected + [i for i in range(n-1) if i not in used]
    mates = [orig[i] for i in order]
    inverse = {old: new for new, old in enumerate(order)}
    colours = [[inverse[c] if x != y else 0 for y, c in enumerate(row)]
               for x, row in enumerate(colours)]
    ranks = []
    for i in range(count):
        row = []
        for j in range(i):
            ok, distances = witness(mates[i], mates[j])
            if not ok:
                raise ValueError(f"disconnected pair of input rows {order[j]},{order[i]}")
            row.append(pack(distances))
        ranks.append(lean_list(row))
    ns = f"Partial{n}x{count}"
    lines = [
        "import Partial",
        "",
        f"-- Packed colour order in the input, starting at 0: {order}",
        "open Kotzig Kotzig.Certificate",
        f"namespace {ns}",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        "",
        *[f"noncomputable def ranks{i} : List Nat := {row}" for i, row in enumerate(ranks)],
        "",
        "noncomputable def cert : Certificate where",
        "  mates := " + lean_list(list(map(pack, mates))),
        "  colours := " + lean_list(list(map(pack, colours))),
        "  ranks := " + lean_list([f"ranks{i}" for i in range(count)]),
        "",
        f"theorem partition : cert.checkPartition {n} = true := by decide +kernel",
        f"theorem row0 : cert.Rows {n} 0 := rows_zero _ _",
        *[f"theorem row{i+1} : cert.Rows {n} {i+1} := rows_succ row{i} (by decide +kernel)"
          for i in range(count)],
        f"theorem verified : CompatiblePrefix (cert.family {n}) {count} :=",
        f"  certify_prefix (by decide) (by decide) (by decide) partition row{count}",
        f"theorem result : HasPartialP1F {n} {count} := verified.exists_partial",
        "#print axioms verified",
        "#print axioms result",
    ]
    if count == n-1:
        lines.extend([
            f"theorem perfect : P1F (cert.family {n}) := verified.full",
            f"theorem existence : HasP1F {n} := ⟨_, perfect⟩",
            "#print axioms existence",
        ])
    lines.extend([f"end {ns}", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--order", type=int, default=66)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--count", "--k", type=int, help="check the first k factors")
    group.add_argument("--indices", help="move selected rows to the front, e.g. 0-31,64")
    args = parser.parse_args()
    if args.output.suffix != ".lean" or args.input.resolve() == args.output.resolve():
        parser.error("supply a separate .lean output")
    try:
        data = json.loads(args.input.read_text(encoding="utf-8-sig"))
        indices = selection(args.indices, args.order) if args.indices is not None else None
        source = partial_certificate(data, args.order, args.count, indices)
        args.output.write_text(source, encoding="utf-8", newline="\n")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    k = args.count if indices is None else len(indices)
    print(f"K{args.order}, k={k}, {k*(k-1)//2} compatible pairs computed. "
          f"Run Lean on {args.output} for proof.")


if __name__ == "__main__":
    main()
