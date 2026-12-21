"""Build, test and run a portable set of independent Rust search workers."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "search"
NAMES = ("pattern", "orbits", "even", "walk", "quotient", "seven", "rank_search",
         "quaternion", "interface5", "overlap", "projection_lifts", "mixed_projection", "local_projection")
EXT = ".exe" if os.name == "nt" else ""


def binary(out, name):
    return out / "bin" / (name + EXT)


def build(out, test):
    (out / "bin").mkdir(exist_ok=True)
    for name in NAMES:
        base = ["rustc", "--edition=2021", "-O", str(SRC / (name + ".rs"))]
        subprocess.run([*base, "-o", binary(out, name)], check=True)
        if test:
            exe = binary(out, f"test_{name}")
            subprocess.run([*base, "--test", "-o", exe], check=True)
            subprocess.run([exe], check=True)
    if test:
        # Compare overlap's bit-set join with the seeded cross-check in necessary_conditions.py.
        from random import Random
        from necessary_conditions import V
        from common_projection import fast
        from multistarter import spec, lifts, check_families
        ds, xs = spec("translation28", 13)
        template = tuple(x % 13 for x in xs)
        rows, info = lifts(template, ds, 13)
        result, = check_families([[0]*13], {0: rows}, 13)
        info["prefixes"] = result["prefixes"]
        check, = fast(binary(out, "projection_lifts"), ds, [template], 0, lambda: None)
        if check != (rows, info):
            raise RuntimeError("native lift enumeration mismatch")
        rng = Random(23065)
        rows = (" ".join(str(x * rng.choice((1, 16, 61)) % 65) for x in rng.sample(V, 8))
                for _ in range(4096))
        result = subprocess.run([binary(out, "overlap"), "--check-x"], check=True, text=True,
                                input="\n".join(rows), stdout=subprocess.PIPE)
        if result.stdout.split() != ["4096", "524", "775"]:
            raise RuntimeError("residual join cross-check failed")
        subprocess.run([sys.executable, "-B", SRC / "multistarter.py", "--test"], check=True)
        subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", "tests"],
                       cwd=ROOT, check=True)
        subprocess.run([sys.executable, "-B", "-m", "unittest", "test_make_certificate"],
                       cwd=ROOT / "lean", check=True)
        subprocess.run([binary(out, "quotient"), "15", "5", "7", "31", out / "q15", "all"], check=True)
        subprocess.run([sys.executable, "-B", ROOT / "verify_k66.py", "--order", "16",
                        out / "q15.best.json", "--checks-only", "--summary"], check=True)


def launch(out, worker, deadline):
    def run(name, prefix, *args):
        if time.time() >= deadline:
            return
        cmd = [str(binary(out, name)), *map(str, args)]
        with (out / (prefix + ".log")).open("a", encoding="utf-8") as log:
            print("Starting", cmd, file=log, flush=True)
            subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, check=True)

    if worker in (0, 1):
        for k in range(7, 15):
            key = f"pattern_{k}_{worker}"
            run("pattern", key, 65, k, worker, 2, out / key, deadline)
    elif worker == 2:
        run("rank_search", "symbolic", 660728, out / "symbolic", deadline, 0)
    elif worker == 3:
        run("orbits", "core", "core", 6601, out / "core", deadline)
        run("orbits", "exact", "exact", out / "exact", deadline)
        run("seven", "seven", 0, 1, out / "seven", deadline)
    elif worker == 4:
        run("walk", "walk", 65, 668, out / "walk", deadline, ROOT / "results/k66_orbit16.mates.txt")
    elif worker in (5, 6):
        m = 5 if worker == 5 else 13
        key = f"quotient_{m}"
        run("quotient", key, 65, m, 31, 6400+m, out / key, deadline)
    elif worker == 7:
        run("quaternion", "q64", 660904, out / "q64", deadline, 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=ROOT / "runs" / "replay")
    ap.add_argument("--jobs", type=int, choices=range(1, 9), default=5)
    ap.add_argument("--seconds", type=int, default=0, help="run after building, 0 for build only")
    ap.add_argument("--test", action="store_true")
    ap.add_argument("--no-build", action="store_true", help="reuse already built executables")
    args = ap.parse_args()
    if args.seconds < 0 or (args.test and args.no_build):
        ap.error("use nonnegative --seconds and do not combine --test and --no-build")
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    if not args.no_build:
        build(out, args.test)
    if args.seconds:
        # A single worker also visits both residue classes, one bounded slice at a time.
        deadline = int(time.time()) + args.seconds
        with (out / "sessions.jsonl").open("a", encoding="utf-8") as f:
            f.write(json.dumps(dict(start=time.time(), deadline=deadline, jobs=args.jobs))+"\n")
        if args.jobs == 1:
            k = 0
            while time.time() < deadline:
                launch(out, k % 2, min(deadline, int(time.time())+60))
                k += 1
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
                tasks = [pool.submit(launch, out, i, deadline) for i in range(args.jobs)]
                for task in tasks:
                    task.result()


if __name__ == "__main__":
    main()
