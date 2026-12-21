"""Keep this run awake while the timer is active, without changing power plans."""
import ctypes
from datetime import datetime
import json
from pathlib import Path
import time

timing = json.loads(Path("runs/timing.json").read_text(encoding="utf-8-sig"))
deadline = datetime.fromisoformat(timing["end"]).timestamp()
kernel = ctypes.WinDLL("kernel32", use_last_error=True)
state = kernel.SetThreadExecutionState
state.argtypes = [ctypes.c_uint32]
state.restype = ctypes.c_uint32
ticks = ctypes.c_uint64()
with Path("runs/uptime.log").open("a", buffering=1) as log:
    # ES_CONTINUOUS | ES_SYSTEM_REQUIRED. The display may power down normally.
    previous = state(0x80000001)
    print("start", datetime.now().isoformat(), "accepted", bool(previous), file=log)
    try:
        while time.time() < deadline:
            if not kernel.QueryUnbiasedInterruptTime(ctypes.byref(ticks)):
                raise ctypes.WinError(ctypes.get_last_error())
            print(datetime.now().isoformat(), ticks.value / 1e7, file=log)
            time.sleep(max(0, min(60, deadline-time.time())))
    finally:
        state(0x80000000)
        print("end", datetime.now().isoformat(), file=log)
