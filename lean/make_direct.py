"""Associate a C32 or Q32 two-base formula to an existing explicit Lean proof."""
import argparse
import json
from pathlib import Path
import re

if __package__:
    from .make_certificate import edges, tables, witness
else:
    from make_certificate import edges, tables, witness


def left(group, t, point):
    if point >= 64:
        return point
    copy, y = divmod(point, 32)
    if group == "C32":
        return 32*copy + (t+y) % 32
    a, b = t % 8 + (t // 16)*8, (t // 8) % 2
    c, d = y % 8 + (y // 16)*8, (y // 8) % 2
    u = (a + (-c+8*d if b else c)) % 16
    return 32*copy + u % 8 + 8*(b ^ d) + 16*(u // 8)


def source(data, module, namespace=None, group=None):
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object")
    if namespace is None:
        namespace = module
    for name in (module, namespace):
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
            raise ValueError("expected a simple Lean module and namespace")
    if group is None:
        group = {"Q32xC2": "Q32", "C32xC2": "C32"}.get(data.get("family"))
    if group not in ("C32", "Q32"):
        raise ValueError("specify --group C32 or --group Q32")
    if "bases" in data:
        if "factors" in data or "starter" in data:
            raise ValueError("provide only one representation")
        bases = data["bases"]
        if type(bases) is not list or len(bases) != 2:
            raise ValueError("expected two bases")
        factors = []
        for row in bases:
            base = list(edges(row, 66))
            for t in range(32):
                factors.append([[left(group, t, x), left(group, t, y)] for x, y in base])
        factors.append([[x, x ^ 16] for x in range(64) if x < (x ^ 16)] + [[64, 65]])
        data = {"order": data.get("order", 66), "factors": factors}
    mates, _ = tables(data, 66)
    for start in (0, 32):
        for t in range(32):
            for x, y in enumerate(mates[start]):
                if mates[start+t][left(group, t, x)] != left(group, t, y):
                    raise ValueError(f"development mismatch at row {start+t}, vertex {x}")
    if any(y != (x ^ (16 if x < 64 else 1)) for x, y in enumerate(mates[64])):
        raise ValueError("anchor mismatch")
    score = sum(witness(a, b)[0] for i, a in enumerate(mates) for b in mates[:i])
    kind = "quaternion" if group == "Q32" else "cyclic"
    name = namespace + "Compact"
    lines = [
        "import DirectDevelopment",
        "import " + module,
        "",
        "open Kotzig Kotzig.Certificate Kotzig.Direct",
        f"namespace {name}",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        "",
        f"def group : Kind := .{kind}",
    ]
    for label, index in (("p", 0), ("q", 32)):
        pairs = [f"({x}, {y})" for x, y in enumerate(mates[index]) if x < y]
        body = ",\n    ".join(", ".join(pairs[i:i+6]) for i in range(0, len(pairs), 6))
        lines.append(f"def {label} : Base :=\n  [{body}]")
    cert = namespace + ".cert"
    lines.extend([
        "",
        f"theorem ag0 : Agrees group p q {cert} 0 := agrees_zero _ _ _ _",
        *[f"theorem ag{i+1} : Agrees group p q {cert} {i+1} := "
          f"agrees_succ ag{i} (by decide +kernel)" for i in range(65)],
        "",
        f"theorem agreement : {cert}.family 66 = develop group p q :=",
        "  agrees_sound ag65",
        "#print axioms agreement",
    ])
    if score == 2080:
        lines.extend([
            "theorem fromBases : P1F (develop group p q) := by",
            "  rw [← agreement]",
            f"  exact {namespace}.verified",
            "theorem existence : HasP1F 66 := ⟨_, fromBases⟩",
            "#print axioms existence",
        ])
    else:
        lines.extend([
            f"theorem fromBases : ExactScore (develop group p q) {score} ∧",
            "    ¬ P1F (develop group p q) := by",
            "  rw [← agreement]",
            f"  exact ⟨{namespace}.result, {namespace}.imperfect⟩",
        ])
    lines.extend(["#print axioms fromBases", f"end {name}", ""])
    return "\n".join(lines), score


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--module", required=True, help="name of the explicit certificate module")
    parser.add_argument("--namespace", help="defaults to --module, use Candidate66 if unchanged")
    parser.add_argument("--group", choices=("C32", "Q32"), help="default from JSON family")
    args = parser.parse_args()
    if args.output.suffix != ".lean" or args.output.stem in ("DirectDevelopment", args.module):
        parser.error("choose a distinct .lean output")
    try:
        data = json.loads(args.input.read_text(encoding="utf-8-sig"))
        body, score = source(data, args.module, args.namespace, args.group)
        args.output.write_text(body, encoding="utf-8", newline="\n")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(f"K66, {score}/2080 from two base rows. Run Lean on {args.output} for proof.")


if __name__ == "__main__":
    main()
