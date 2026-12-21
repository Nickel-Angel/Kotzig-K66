"""Produce the single-source proof from the already kernel-checked modules."""
from pathlib import Path
import re

src=Path(__file__).resolve().parent
out=src.parent/"proof"
out.mkdir(exist_ok=True)
blocks=["""import Std

/-!
An explicit perfect one-factorization of the complete graph on 66 vertices.
Lean 4.36.0. Run with lean -j1 K66.lean. No external packages are required.

The mathematical statement is Kotzig.HasP1F 66.
Solution66Compact.p and Solution66Compact.q are the two base matchings.
Solution66Compact.fromBases verifies their development under Q32.
Solution66Compact.existence is the final existence theorem.
-/"""]
for name in ("PerfectOneFactorizationK66", "Cyclic", "DirectDevelopment", "DirectLaws", "Solution66", "Solution66Compact"):
    body=(src/(name+".lean")).read_text(encoding="utf-8-sig")
    body=re.sub(r"^import .*$","",body,flags=re.M).strip()
    if name=="Cyclic":
        body="namespace Kotzig.Cyclic\n\n"+body.split("namespace Kotzig.Cyclic",1)[1].split("/-- The pivot",1)[0].strip()+"\n\nend Kotzig.Cyclic"
    blocks.append("-- "+name+"\n"+body)
blocks.append("""theorem perfect_one_factorization_K66 : Kotzig.HasP1F 66 :=
  Solution66Compact.existence

#print axioms perfect_one_factorization_K66
""")
(out/"K66.lean").write_text("\n\n".join(blocks),encoding="utf-8",newline="\n")
(out/"lean-toolchain").write_bytes((src/"lean-toolchain").read_bytes())
