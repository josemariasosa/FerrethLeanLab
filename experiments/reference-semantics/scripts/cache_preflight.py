#!/usr/bin/env python3
"""Verify targeted cache object metadata, record archive digests, and bound extraction."""
import concurrent.futures
import hashlib
import json
import pathlib
import re
import subprocess
import sys
from budget_run import BUDGET, check_space
from prepare_sources import PINS, ROOT

URL = "https://cache.mathlib.org/mathlib4-master/f/"
RECEIPTS = ROOT / "receipts"
ARCHIVES = ROOT / ".cache/mathlib"


def inventory():
    records = []
    for line in (RECEIPTS / "logs/cache-inventory.log").read_text().splitlines():
        match = re.fullmatch(r"CACHE_OBJECT (\S+) ([0-9a-f]{16}\.ltar)", line)
        if match is None:
            raise RuntimeError(f"unexpected cache inventory record: {line!r}")
        records.append({"module": match[1], "file": match[2]})
    if not records or len({r["module"] for r in records}) != len(records):
        raise RuntimeError("empty or duplicate cache module inventory")
    if not set(PINS["cache"]["roots"]) <= {r["module"] for r in records}:
        raise RuntimeError("cache root missing")
    if "Mathlib" in {r["module"] for r in records}:
        raise RuntimeError("full Mathlib cache requested")
    return records


def head(row):
    url = URL + row["file"]
    output = subprocess.check_output(["curl", "-fsSIL", "--retry", "2", "--max-time", "20", url],
                                     text=True)
    matches = re.findall(r"(?im)^content-length:\s*(\d+)\s*$", output)
    if not matches:
        raise RuntimeError(f"no Content-Length for {url}")
    return {**row, "url": url, "compressed_bytes": int(matches[-1])}


def preflight():
    records = inventory()
    with concurrent.futures.ThreadPoolExecutor(max_workers=20) as pool:
        results = list(pool.map(head, records))
    total = sum(r["compressed_bytes"] for r in results)
    # Before acquisition reserve a generous 50x expansion plus 2 GiB for model
    # builds and a later sequential reproduction workspace.
    estimated = check_space() + total * 51 + 2 * 1024**3
    if estimated >= BUDGET:
        raise RuntimeError(f"cache peak conservative estimate exceeds budget: {estimated}")
    report = {"modules": len(results), "compressed_bytes": total,
              "conservative_initial_peak_bytes": estimated, "objects": results}
    (RECEIPTS / "cache-preflight.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k != "objects"}, indent=2))


def verify_archives():
    preflight = json.loads((RECEIPTS / "cache-preflight.json").read_text())
    expected = {r["file"]: r for r in preflight["objects"]}
    actual = {p.name for p in ARCHIVES.glob("*.ltar")}
    if actual != set(expected):
        raise RuntimeError(f"cache inventory mismatch: missing={len(set(expected)-actual)}, extra={len(actual-set(expected))}")
    records = []
    for name, row in expected.items():
        path = ARCHIVES / name
        data = path.read_bytes()
        if len(data) != row["compressed_bytes"]:
            raise RuntimeError(f"inconsistent archive byte count: {name}")
        records.append({**row, "sha256": hashlib.sha256(data).hexdigest()})
    receipt = RECEIPTS / "cache-archives.json"
    if receipt.exists():
        if records != json.loads(receipt.read_text()):
            raise RuntimeError("archive digests changed")
    else:
        receipt.write_text(json.dumps(records, indent=2)+"\n")
    return records


def pilot():
    records = verify_archives()
    ordered = sorted(records, key=lambda r: r["compressed_bytes"])
    sample = {r["file"]: r for r in ordered[-12:]}
    for i in range(12):
        row = ordered[i * (len(ordered)-1) // 11]
        sample[row["file"]] = row
    pilot_base = ROOT / ".cache/pilot"
    pilot_base.mkdir(parents=True, exist_ok=True)
    tool = ROOT / ".toolchains/toolchains/leanprover--lean4---v4.36.0/bin/leantar"
    ratios = []
    for row in sample.values():
        dest = pilot_base / row["file"]
        dest.mkdir(exist_ok=True)
        subprocess.run([str(tool), "-C", str(dest), "-x", str(ARCHIVES / row["file"])], check=True)
        expanded = sum(p.stat().st_size for p in dest.rglob("*") if p.is_file())
        if expanded <= 0:
            raise RuntimeError("empty pilot extraction")
        ratios.append(expanded / row["compressed_bytes"])
        check_space()
    # Use the worst observed expansion ratio, with 25% margin plus build space.
    total = sum(r["compressed_bytes"] for r in records)
    estimated = check_space() + int(total * max(ratios) * 1.25) + 2 * 1024**3
    report = {"samples": len(ratios), "max_expansion_ratio": max(ratios),
              "estimated_peak_bytes": estimated, "budget_bytes": BUDGET}
    (RECEIPTS / "cache-pilot.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))
    if estimated >= BUDGET:
        raise RuntimeError("pilot expansion peak exceeds disk budget")


if __name__ == "__main__":
    if sys.argv[1:] == ["head"]:
        preflight()
    elif sys.argv[1:] == ["pilot"]:
        pilot()
    elif sys.argv[1:] == ["verify"]:
        verify_archives()
    else:
        raise SystemExit("usage: cache_preflight.py head|pilot|verify")

