#!/usr/bin/env python3
"""Run one sandboxed experiment operation with a disk-usage ceiling."""
import json
import os
import pathlib
import shutil
import signal
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
BUDGET = json.loads((ROOT / "PROVENANCE.json").read_text())["disk_budget_bytes"]


def allocated():
    # Lake and curl atomically rename temporary files during a directory scan.
    # Retry a transient disappearing-file error, then fail closed.
    for attempt in range(5):
        result = subprocess.run(["du", "-sk", str(ROOT)], capture_output=True, text=True)
        if result.returncode == 0:
            return int(result.stdout.split()[0]) * 1024
        if "No such file or directory" not in result.stderr:
            raise RuntimeError(result.stderr)
        time.sleep(0.1)
    raise RuntimeError("unable to sample disk usage after five attempts")


def check_space():
    used = allocated()
    if used >= BUDGET:
        raise RuntimeError(f"experiment disk ceiling exceeded: {used} / {BUDGET}")
    if shutil.disk_usage(ROOT).free < 5 * 1024**3:
        raise RuntimeError("less than 5 GiB free on experiment filesystem")
    return used


def main(args):
    peak = check_space()
    proc = subprocess.Popen(args, start_new_session=True)
    try:
        while proc.poll() is None:
            time.sleep(1)
            peak = max(peak, check_space())
    except BaseException:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGTERM)
        proc.wait()
        raise
    peak = max(peak, check_space())
    print(f"DISK_PEAK_SAMPLED_BYTES={peak} BUDGET_BYTES={BUDGET}", flush=True)
    return proc.returncode


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("usage: budget_run.py COMMAND [ARG ...]")
    raise SystemExit(main(sys.argv[1:]))

