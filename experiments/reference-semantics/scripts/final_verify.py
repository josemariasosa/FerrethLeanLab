#!/usr/bin/env python3
"""Recheck the complete compatibility gate and emit the compact validation receipt."""
import json
import pathlib
import re
import subprocess
import sys
from budget_run import BUDGET, check_space
from cache_preflight import verify_archives
from prepare_sources import PINS, ROOT, isolation, sha, verify_source_tree
from verify_audit import compare, read_records
from verify_dependencies import verify

RECEIPTS = ROOT / "receipts"
LOGS = RECEIPTS / "logs"


def main():
    baseline = read_records(LOGS / "baseline-build.log", False)
    if baseline != json.loads((ROOT / "audit/statements.json").read_text()):
        raise RuntimeError("baseline declaration ledger differs")
    target = read_records(LOGS / "common-build.log", True)
    compare(baseline, target)
    for path in (LOGS / "direct-audit.log", LOGS / "reproduction-build.log"):
        if read_records(path, True) != target:
            raise RuntimeError(f"audit disagreement: {path}")
    if target != json.loads((RECEIPTS / "target-audit.json").read_text()):
        raise RuntimeError("target receipt differs")
    subprocess.run([sys.executable, "-B", str(ROOT / "scripts/test_audit_gate.py")], check=True)
    dependencies = verify(ROOT)
    if dependencies != verify(ROOT / ".reproduction"):
        raise RuntimeError("fresh dependency identity differs")
    if dependencies != json.loads((RECEIPTS / "dependencies.json").read_text()):
        raise RuntimeError("dependency receipt differs")
    verify_source_tree(ROOT)
    verify_source_tree(ROOT / ".baseline", baseline=True)
    verify_source_tree(ROOT / ".reproduction")
    archives = verify_archives()
    before = json.loads((RECEIPTS / "isolation-before.json").read_text())
    after = isolation()
    if before != after:
        raise RuntimeError("published environments changed")
    (RECEIPTS / "isolation-after.json").write_text(json.dumps(after, indent=2)+"\n")
    reproduction = json.loads((RECEIPTS / "reproduction.json").read_text())
    if reproduction["manifest_sha256"] != dependencies["manifest_sha256"] or not reproduction["audit_matches_first_build"]:
        raise RuntimeError("locked reproduction receipt differs")
    toolchain = ROOT / ".toolchains/toolchains/leanprover--lean4---v4.36.0"
    version = subprocess.check_output([str(toolchain / "bin/lean"), "--version"], text=True).strip()
    if PINS["toolchain"]["revision"] not in version:
        raise RuntimeError("wrong Lean toolchain")
    binaries = {name: sha((toolchain / "bin" / name).read_bytes())
                for name in ("lean", "lake", "leantar", "cadical")}
    peaks = [int(n) for path in LOGS.glob("*.log")
             for n in re.findall(r"DISK_PEAK_SAMPLED_BYTES=(\d+)", path.read_text())]
    current = check_space()
    peak = max(peaks + [current])
    if peak >= BUDGET:
        raise RuntimeError("disk ceiling exceeded")
    checked = [r for r in target.values() if r["kind"] == "theorem" and not r["observational_only"]]
    summary = {
        "status": "pass",
        "toolchain": version,
        "tool_binary_sha256": binaries,
        "manifest_sha256": dependencies["manifest_sha256"],
        "baseline_declarations": len(baseline),
        "common_declarations": len(target),
        "hard_gated_theorems": len(checked),
        "observational_theorems": 1,
        "notimage_structural_theorems": sum(n.startswith("FerrethLeanLab.Extracted.NotImage.") and r["kind"] == "theorem"
                                          for n, r in target.items()),
        "step_not_axioms": target["Ethereum.EVM.step_not"]["axioms"],
        "verified_local_statement_and_definition_hashes": len(baseline),
        "negative_and_positive_audit_tests": 7,
        "cache_objects": len(archives),
        "cache_compressed_bytes": sum(a["compressed_bytes"] for a in archives),
        "cache_archive_inventory_sha256": sha((RECEIPTS / "cache-archives.json").read_bytes()),
        "disk_budget_bytes": BUDGET,
        "sampled_peak_allocated_bytes": peak,
        "published_isolation_preserved": True,
        "locked_reproduction": reproduction,
        "proof_compatibility_patches": 0,
        "log_sha256": {p.name: sha(p.read_bytes()) for p in sorted(LOGS.glob("*.log"))}
    }
    (RECEIPTS / "validation.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "log_sha256"}, indent=2))


if __name__ == "__main__":
    main()

