"""Build a portable source bundle and the timed run's selected raw checkpoints."""
import hashlib
from pathlib import Path
import json
from zipfile import ZIP_DEFLATED, ZipFile

ROOT = Path(__file__).resolve().parents[1]


def write_bundle(output, paths, manifest_name):
    entries = []
    with ZipFile(ROOT / output, "w", ZIP_DEFLATED, compresslevel=6) as z:
        for name in sorted(set(paths)):
            f = ROOT / name
            assert f.is_file() and f.resolve().is_relative_to(ROOT)
            raw = f.read_bytes()
            z.writestr(name, raw)
            entries.append(hashlib.sha256(raw).hexdigest() + "  " + name)
        z.writestr(manifest_name, "\n".join(entries)+"\n")
    with ZipFile(ROOT / output) as z:
        if z.testzip() is not None:
            raise ValueError("archive verification failed")
        for entry in z.read(manifest_name).decode().splitlines():
            digest, name = entry.split("  ", 1)
            assert hashlib.sha256(z.read(name)).hexdigest() == digest
    print(output, len(entries), "files", (ROOT / output).stat().st_size, "bytes")


def sources():
    files = ["README.md", "verify_k66.py", ".gitignore"]
    for part in ["search", "notes", "results", "tests", "lean"]:
        for f in (ROOT / part).rglob("*"):
            p = f.relative_to(ROOT)
            if f.is_file() and not {".lake", "__pycache__"} & set(p.parts) and f.suffix not in {".pyc", ".pdb", ".exe"}:
                files.append(p.as_posix())
    write_bundle("K66-research.zip", files, "SHA256-research.txt")


def checkpoints():
    raw = json.loads((ROOT / "results/run_summary.json").read_text(encoding="utf-8"))
    files = set(raw["checkpoints"])
    for name in raw["independently_checked"]:
        files.add("even0.json" if name == "even0" else name+".best.json")
    for table in raw["order13_multistarter"].values():
        for data in table.values():
            base = data["prefix"]
            files.add(base + ".local")
            if data["complete"]:
                files.add(base + ".json")
    files.update(["timing.json", "timer.live", "uptime.log", "mixed_counts.json", "mixed_screen.json",
                  "trans4.sqlite", "trans4_native.sqlite", "trans4.json", "trans4_native.json",
                  "mixed_p10.json", "mixed_join10.json", "mixed_p11to13.json", "mixed_join11to13.json"])
    for pat in ["p*.best.json", "f*.best.json", "repair*.best.json", "t28_*.best.json",
                "seven?.prefix.json", "overlap*.prefix.json", "multi4*.json"]:
        files.update(f.name for f in (ROOT / "runs").glob(pat))
    write_bundle("K66-checkpoints.zip", ["runs/"+name for name in files], "SHA256-checkpoints.txt")


if __name__ == "__main__":
    sources()
    checkpoints()
