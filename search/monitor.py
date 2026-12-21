"""Periodic accounting for this experiment. Run from the repository root."""
from datetime import datetime
from pathlib import Path
import json
import time

RUN = Path("runs")
LOG = Path("notes/checkpoints.md")


def data(name):
    path = RUN / name
    return path.read_text(encoding="ascii").split() if path.is_file() else []


def snapshot():
    p = []
    for k in (11, 12, 13, 14):
        a = [data(f"p{k}-{s}.state") for s in "ab"]
        if all(a):
            done = all(int(v[4]) >= 1 << 32 for v in a)
            count = sum(sum(map(int, v[11:])) for v in a)
            p.append(f"{k}{'✓' if done else ''} {count:,} ({max(int(v[7]) for v in a)})")
    exact = data("defect2.exact")
    sample = data("break.state")
    walk = data("walk_open.state")
    even = data("even0.state")
    fields = [
        datetime.now().strftime("%m-%d %H:%M:%S"),
        " · ".join(p),
        f"{exact[2]}/{exact[0]} · {int(exact[4]):,} ({exact[5]})" if exact else "—",
        f"{int(sample[4]):,} ({sample[5]})" if sample else "—",
        f"{int(walk[2]):,} ({walk[5]})" if walk else "—",
        f"{int(even[5]):,} ({96+64*(int(even[6])-1)})" if even else "—",
    ]
    with LOG.open("a", encoding="utf-8") as out:
        out.write("| " + " | ".join(fields) + " |\n")


def main():
    timing = json.loads((RUN/"timing.json").read_text(encoding="utf-8-sig"))
    stop = datetime.fromisoformat(timing["gather"]).timestamp() + 15
    if not LOG.exists():
        LOG.write_text("""# 长跑检查点

以北京时间记录最近一次完整断点。下列各列计数口径不同，可能重复，不可相加为同构类数。标准配对列的前缀是替换数，✓ 表示两分片均已完成。中间三列分别记录完成余块数与已评分叶、随机评分次数、局部搜索评分次数。前四项实验的括号内是最好通过位移数（满分 32）。最后一项记录偶 starter 提升尝试次数及最佳因子对数（满分 2080）。

| 时间 | 标准配对 | 8 轨道穷举 | 8 轨道抽样 | 局部搜索 | 双极点 |
|---|---|---|---|---|---|
""", encoding="utf-8")
    while True:
        snapshot()
        if time.time() >= stop:
            break
        time.sleep(max(0, min(1800, stop-time.time())))


if __name__ == "__main__":
    main()
