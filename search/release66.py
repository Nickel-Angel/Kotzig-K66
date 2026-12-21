"""Build two portable, hash-checked archives for the verified solution."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from hashlib import sha256

ROOT=Path(__file__).resolve().parents[1]


def pack(name, files, extra=None):
    target=ROOT/name
    extra=extra or {}
    paths=sorted(set(files)|set(extra))
    if len({n.casefold() for n in paths}) != len(paths):
        raise ValueError("case-insensitive filename collision")
    with ZipFile(target,'w',ZIP_DEFLATED,compresslevel=8) as z:
        manifest=[]
        for path in paths:
            if path in extra:
                data=extra[path].encode("utf-8")
            else:
                file=ROOT/path
                if not file.is_file() or not file.resolve().is_relative_to(ROOT):
                    raise ValueError(path)
                data=file.read_bytes()
            z.writestr(path,data)
            manifest.append(sha256(data).hexdigest()+"  "+path)
        z.writestr("SHA256SUMS.txt","\n".join(manifest)+"\n")
    with ZipFile(target) as z:
        if z.testzip() is not None:
            raise ValueError("CRC mismatch")
        for line in z.read("SHA256SUMS.txt").decode().splitlines():
            h,p=line.split("  ",1)
            if sha256(z.read(p)).hexdigest()!=h:
                raise ValueError(p)
    print(name,len(paths),"files",target.stat().st_size,"bytes",sha256(target.read_bytes()).hexdigest())


def files_under(folders):
    for tree in folders:
        for f in (ROOT/tree).rglob('*'):
            p=f.relative_to(ROOT)
            if (f.is_file() and not set(p.parts)&{'.lake','__pycache__'} and
                    f.suffix not in {'.pyc','.exe','.pdb','.tmp','.olean'}):
                yield p.as_posix()


def main():
    basics=["verify_k66.py","check_solution.py","results/k66_checks.log","results/k66_solution.json",
            "results/k66_solution.compact.json","results/k66_solution.report.json","results/k66_cycles.jsonl",
            "search/direct.py","search/k34_rebuild.py","lean/Solution66Compact.lean","lean/Solution66.lean",
            "lean/audit_solution.py","lean/audit-solution.txt"]
    modules=["PerfectOneFactorizationK66","Cyclic","DirectDevelopment","DirectLaws",
             "Solution66","Solution66Compact"]
    basics+=["lean/"+m+".lean" for m in modules]
    basics+=["lean/lean-toolchain","lean/lake-manifest.json","lean/make_certificate.py",
             "lean/make_direct.py","lean/standalone.py","notes/solution_audit.md","lean/audit-direct.txt"]
    lake='name = "kotzig"\nversion = "0.1.0"\ndefaultTargets = ["Solution66Compact", "DirectLaws"]\n'
    lake+=''.join(f'\n[[lean_lib]]\nname = "{m}"\nmoreLeanArgs = ["-j1"]\n' for m in modules)
    proof=(ROOT/"notes/k66_solution.md").read_text(encoding="utf-8-sig")
    proof=proof.split("[发现过程]")[0]+"本证书只证明 66 点实例。\n"
    readme="""# K₆₆ 完美 1-因子分解

[构造与证明](notes/k66_solution.md) · [English proof](proof/README.md) · [完整匹配表](results/k66_solution.json)

在解压目录运行 python -B check_solution.py 可以交叉核验全部数据。也可只运行 proof/check.py，它不需要任何其他文件。Lean 4.36.0 单文件证明在 proof/K66.lean。在 proof 目录运行 lean -j1 K66.lean，或在 lean 目录运行 lake build。两者各自独立。

Run python -B check_solution.py from the archive root. In the proof directory, run lean -j1 K66.lean with Lean 4.36.0. The final theorem is perfect_one_factorization_K66. No external solver or library is needed.
"""
    pack("K66-proof.zip",list(files_under(["proof"]))+basics,
         {"README.md":readme,"lean/lakefile.toml":lake,"notes/k66_solution.md":proof})
    pack("K66-round2.zip",list(files_under(["proof","lean","search","notes","tests","results"]))+
         ["README.md","verify_k66.py","check_solution.py",".gitignore"])


if __name__=="__main__":
    main()
