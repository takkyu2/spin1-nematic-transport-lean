#!/usr/bin/env python3
"""Optional Linux resource log for a single build or comparator invocation.

Read only the launched process and its descendants. The PSS readings are
samples, not hard upper bounds. PSS comes from /proc/PID/smaps_rollup.
"""
import json
from pathlib import Path
import subprocess
import sys
import time


def read(path):
    try:
        return path.read_text(errors="replace")
    except OSError:  # A child may exit between enumeration and sampling.
        return ""


def members(parent):
    todo = [str(parent)]
    seen = set()
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        proc = Path("/proc") / key
        name = read(proc / "comm").strip()
        if not name:
            continue
        try:
            for task in (proc / "task").iterdir():
                todo.extend(read(task / "children").split())
        except OSError:
            pass
        yield key, proc, name


def counters(parent, pss):
    entries = []
    for key, proc, name in members(parent):
        rec = {}
        for path in (["status", "smaps_rollup"] if pss else ["status"]):
            for line in read(proc / path).splitlines():
                if line.startswith(("VmHWM:", "VmRSS:", "Pss:", "Pss_Anon:")):
                    rec[line.split(":")[0]] = int(line.split()[1])
        entries.append((name, key, rec))
    return entries


def measure(cmd, path):
    start = time.monotonic()

    def elapsed():
        return round(time.monotonic() - start, 2)

    print("Start", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), " ".join(cmd), flush=True)
    peak = dict(VmRSS=0, Pss=0, Pss_Anon=0)
    largest = {}
    intervals = {}
    count = 0
    with Path(path).open("x", encoding="utf-8") as out:
        child = subprocess.Popen(cmd)
        while child.poll() is None:
            now = elapsed()
            entries = counters(child.pid, count % 5 == 0)
            count += 1
            for name, pid, rec in entries:
                rss = rec.get("VmHWM", 0)
                largest[name] = max(rss, largest.get(name, 0))
                if name in ("leanexport", "comparator", "con-ron"):
                    slot = intervals.setdefault((pid, name), [now, now, 0])
                    slot[1], slot[2] = now, max(slot[2], rss)
            for key in peak:
                total = sum(rec.get(key, 0) for _, _, rec in entries)
                peak[key] = max(peak[key], total)
            print(json.dumps([now, entries], separators=(",", ":")), file=out, flush=True)
            try:
                child.wait(timeout=1.95)
            except subprocess.TimeoutExpired:
                pass
    print("Status", child.returncode, "elapsed", elapsed(), "s")
    print("Sampled process tree maxima (KiB)", json.dumps(peak, sort_keys=True))
    print("Largest observed per-process HWM (KiB)", json.dumps(largest, sort_keys=True))
    for (_, name), (lo, hi, rss) in intervals.items():
        print("Observed", name, "from", lo, "to", hi, "s, duration", round(hi-lo, 2), "s, HWM", rss, "KiB")
    return child.returncode


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("usage: measure.py samples.jsonl command [args ...]")
    sys.exit(measure(sys.argv[2:], sys.argv[1]))
