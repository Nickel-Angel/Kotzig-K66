"""Supplement the initial status table with the later algebraic searches."""
import time
from datetime import datetime
from pathlib import Path
import json

base=Path("runs")
note=Path("notes/algebra_checkpoints.md")
def read(name):
    path=base/name
    return list(map(int,path.read_text(encoding="ascii").split())) if path.is_file() else []


def report():
    a,b=read("seven0.state"),read("seven1.state")
    s=read("symbolic.state")
    done=sum(v[3] for v in (a,b) if v)
    checked=sum(v[7] for v in (a,b) if v)
    with note.open("a",encoding="utf-8") as f:
        f.write(f"| {datetime.now():%m-%d %H:%M:%S} | {done:,} | {checked:,} | {s[2]:,} | {s[3]:,} | {s[5]:,} |\n")


if __name__=="__main__":
    if not note.exists():
        note.write_text("""# 后续实验断点

北京时间。七轨道分片合计有 291776 个支撑任务，遇到一个失败位移即淘汰。符号搜索按单条投影路的全部提升为一个批次，路径可能重复。最后一列按成功排除的路径数乘以 32768 计算，和逐一测试次数分开统计。

| 时间 | 七轨道完成任务 | 七轨道候选 | 符号搜索路径 | 代表赋值 | 覆盖的提升 |
|---|---:|---:|---:|---:|---:|
""",encoding="utf-8")
    deadline=datetime.fromisoformat(json.loads((base/"timing.json").read_text(encoding="utf-8-sig"))["gather"]).timestamp()+20
    while True:
        report()
        if time.time()>=deadline:
            break
        time.sleep(min(1800,max(0,deadline-time.time())))
