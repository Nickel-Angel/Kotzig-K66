"""Sample search checkpoints. No subprocess launch or system configuration."""
import argparse
from datetime import datetime
from pathlib import Path
import json
import time

ROOT = Path(__file__).resolve().parents[1]
D = ROOT/"runs"/"round2"
JOBS = ["pt0","pt96","free_main","guide","twist","twofast","qt12"]

def load(p):
    return json.loads(p.read_text(encoding="utf-8-sig"))

def read(name):
    p=D/(name+".state")
    lines=p.read_text().splitlines()
    stamp=datetime.fromtimestamp(p.stat().st_mtime).astimezone()
    if name=="twofast":
        a=list(map(int,lines[1].split()))
        out=dict(attempts=a[1],paths=a[2],tested=a[3],internal=a[4],best=a[5],both=a[6])
    elif name=="free_main":
        s=load(D/(name+".status.json"))
        out=dict(attempts=s["steps"],legal=sum(s["legal"]),eligible=sum(s["eligible"]),
                 accepted=sum(s["accepted"]),best=s["best"]["good"]*13,all5=s["all5"]["good"]*13,
                 overall=s["overall"]["good"]*13,best_E=s["best"]["extra"])
        assert sum(s["attempted"])==s["steps"] and sum(s["hist"])==out["eligible"]
    else:
        a=list(map(int,lines[0].split()))
        if name.startswith("pt"):
            assert a[:2]==[3,65] and sum(a[33:66])==a[6]
            best=max(i for i,n in enumerate(a[33:66]) if n)
            out=dict(steps=a[5],scored=a[6],blocked=a[7],covers=a[8],accepted=a[9:17],
                     exchanges=a[17:24],proposed=a[25:33],best=65*best,good_shifts=best)
        elif name in ("guide","twist"):
            assert a[4]*32768==a[7] and a[4]==a[13]+a[14]==a[8]+a[9]+a[10]+a[12]
            out=dict(paths=a[4],reps=a[5],checks=a[6],covered=a[7],twins=a[8],pf=a[9],half=a[10],
                     rank_total=a[11],lifted=a[12],reconnections=a[13],fresh=a[14],best=96+64*a[16])
        elif name=="qt12":
            assert a[4]*8388608==a[7]
            out=dict(paths=a[4],reps=a[5],checks=a[6],covered=a[7],forced=a[8],contradictions=a[9],best=a[10],probes=a[11])
    out["timestamp"]=stamp.isoformat(timespec="seconds")
    return out

def snapshot():
    t=datetime.now().astimezone()
    out={"time":t.isoformat(timespec="seconds"),"jobs":{}}
    for job in JOBS:
        try:
            row=read(job)
            if (D/(job+".solution.json")).exists():
                row["solution_file"]=True
            out["jobs"][job]=row
        except (OSError,ValueError,KeyError,AssertionError) as e:
            out["jobs"][job]=dict(error=repr(e))
    return out

def short(s):
    items=[s["time"]]
    for name,x in s["jobs"].items():
        if "error" in x:
            items.append(f"{name} {x['error']}")
            continue
        value=next((f"{k}={x[k]}" for k in ("scored","paths","eligible") if k in x),"")
        items.append(f"{name} {value} best={x['best']} stamp={x['timestamp'][11:19]}")
    return "\n".join(items)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--monitor",action="store_true")
    args=ap.parse_args()
    if not args.monitor:
        print(short(snapshot()))
        return
    until=datetime.fromisoformat(load(D/"timing.json")["end"]).timestamp()-300
    with (D/"history.jsonl").open("a",encoding="utf-8",buffering=1) as f:
        while True:
            s=snapshot()
            print(json.dumps(s,separators=(',',':')),file=f)
            winners=[k for k,r in s['jobs'].items() if r.get('best')==2080 or r.get('solution_file')]
            if winners:
                (D/"possible_solution.json").write_text(json.dumps(winners))
                print("verify now",winners,flush=True)
                return
            if time.time()>=until:return
            time.sleep(min(300,max(0,until-time.time())))
if __name__=="__main__":
    main()
