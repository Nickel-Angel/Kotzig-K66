"""Six-hour round with an independent monitor and a nonpersistent sleep guard."""
from datetime import datetime,timedelta
import ctypes,json,time,sys
from pathlib import Path
root=Path("runs/round2")
root.mkdir(parents=True,exist_ok=True)
path=root/"timing.json"
if not path.exists():
    start=datetime.now().astimezone()
    end=start+timedelta(hours=6)
    timing=dict(start=start.isoformat(),end=end.isoformat(),gather=(end-timedelta(minutes=15)).isoformat(),stop_unix=int(end.timestamp())-420)
    path.write_text(json.dumps(timing,indent=2))
timing=json.loads(path.read_text())
print(timing,flush=True)
deadline=datetime.fromisoformat(timing["end"]).timestamp()
if sys.platform=="win32":
    kernel=ctypes.WinDLL("kernel32",use_last_error=True)
    state=kernel.SetThreadExecutionState
    state.argtypes=[ctypes.c_uint32]
    state.restype=ctypes.c_uint32
    ticks=ctypes.c_uint64()
else:
    state=lambda arg: 0
with (root/"uptime.log").open("a",buffering=1) as log:
    print("start",datetime.now().isoformat(),"accepted",bool(state(0x80000001)),file=log)
    try:
        while True:
            stamp=datetime.now().astimezone()
            remain=max(0,deadline-stamp.timestamp())
            if sys.platform=="win32" and kernel.QueryUnbiasedInterruptTime(ctypes.byref(ticks)):
                elapsed=ticks.value/1e7
            else:
                elapsed=time.monotonic()
            print(stamp.isoformat(),elapsed,round(remain,2),file=log)
            (root/"timer.live").write_text(f"{stamp.isoformat()}  remaining_s={remain:.1f}")
            if not remain: break
            time.sleep(min(60,remain))
    finally:
        state(0x80000000)
        print("end",datetime.now().isoformat(),file=log)
