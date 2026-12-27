#!/usr/bin/env python3
"""Fetch and verify pinned external Sail Lean sources for `experiments/sail-rv64-spike`.

Populates `vendor/lean-sail` and `vendor/jolt-qed` (sparse `LeanRV64D` only, no
Mathlib) at the exact commits recorded in `PROVENANCE.toml`, then verifies
canonical sorted-file SHA-256 tree digests.
"""

from __future__ import annotations

import argparse
import hashlib
import shutil
import subprocess
import sys
from pathlib import Path

SPIKE_ROOT = Path(__file__).resolve().parent.parent
VENDOR_DIR = SPIKE_ROOT / "vendor"

LEAN_SAIL_REPO = "https://github.com/rems-project/lean-sail.git"
LEAN_SAIL_TAG = "v8"
LEAN_SAIL_COMMIT = "1e5b216bf881ef08da160db63b44ecda430802d6"
LEAN_SAIL_COUNT = 15
LEAN_SAIL_SHA256 = "b4f8029340bd20e4a41487699733ebeaaf578605496594d88661eb3dc2bdec48"

JOLT_QED_REPO = "https://github.com/LayerZero-Labs/jolt-qed.git"
JOLT_QED_COMMIT = "40b42a12feebf42e6022003f208e605f73f4a197"
JOLT_QED_COUNT = 116
JOLT_QED_SHA256 = "f7811997cf0526b8dbf61057402a45576218999c2e55bd985af7656f287c05c9"


def tree_sha256(root: Path, rel_paths: list[Path]) -> str:
    h = hashlib.sha256()
    for rel in sorted(rel_paths):
        data = (root / rel).read_bytes()
        h.update(rel.as_posix().encode("utf-8") + b"\0")
        h.update(hashlib.sha256(data).hexdigest().encode("ascii") + b"\n")
    return h.hexdigest()


def verify_vendor() -> None:
    ls_root = VENDOR_DIR / "lean-sail"
    jq_root = VENDOR_DIR / "jolt-qed"
    if not ls_root.is_dir():
        raise RuntimeError(f"missing {ls_root}")
    if not (jq_root / "LeanRV64D").is_dir() or not (jq_root / "LeanRV64D.lean").is_file():
        raise RuntimeError(f"missing LeanRV64D in {jq_root}")

    ls_head = subprocess.check_output(
        ["git", "-C", str(ls_root), "rev-parse", "HEAD"], text=True
    ).strip()
    if ls_head != LEAN_SAIL_COMMIT:
        raise RuntimeError(f"lean-sail HEAD {ls_head} != pinned {LEAN_SAIL_COMMIT}")

    jq_head = subprocess.check_output(
        ["git", "-C", str(jq_root), "rev-parse", "HEAD"], text=True
    ).strip()
    if jq_head != JOLT_QED_COMMIT:
        raise RuntimeError(f"jolt-qed HEAD {jq_head} != pinned {JOLT_QED_COMMIT}")

    ls_files = [
        p.relative_to(ls_root)
        for p in ls_root.rglob("*")
        if p.is_file() and ".git" not in p.parts and ".lake" not in p.parts
    ]
    ls_digest = tree_sha256(ls_root, ls_files)
    if len(ls_files) != LEAN_SAIL_COUNT or ls_digest != LEAN_SAIL_SHA256:
        raise RuntimeError(
            f"lean-sail tree mismatch: count={len(ls_files)} (expected {LEAN_SAIL_COUNT}), "
            f"sha256={ls_digest} (expected {LEAN_SAIL_SHA256})"
        )

    jq_files = [Path("LeanRV64D.lean")] + [
        p.relative_to(jq_root) for p in (jq_root / "LeanRV64D").rglob("*") if p.is_file()
    ]
    jq_digest = tree_sha256(jq_root, jq_files)
    if len(jq_files) != JOLT_QED_COUNT or jq_digest != JOLT_QED_SHA256:
        raise RuntimeError(
            f"LeanRV64D tree mismatch: count={len(jq_files)} (expected {JOLT_QED_COUNT}), "
            f"sha256={jq_digest} (expected {JOLT_QED_SHA256})"
        )

    print(
        f"Verified pinned Sail vendor trees:\n"
        f"  lean-sail@{LEAN_SAIL_COMMIT[:12]}: {len(ls_files)} files, sha256={ls_digest}\n"
        f"  LeanRV64D@{JOLT_QED_COMMIT[:12]}: {len(jq_files)} files, sha256={jq_digest}"
    )


def fetch_vendor(force: bool) -> None:
    VENDOR_DIR.mkdir(parents=True, exist_ok=True)
    ls_root = VENDOR_DIR / "lean-sail"
    jq_root = VENDOR_DIR / "jolt-qed"

    if force:
        shutil.rmtree(ls_root, ignore_errors=True)
        shutil.rmtree(jq_root, ignore_errors=True)

    if not ls_root.exists():
        subprocess.run(
            ["git", "clone", "--depth", "1", "--branch", LEAN_SAIL_TAG, LEAN_SAIL_REPO, str(ls_root)],
            check=True,
        )
        subprocess.run(
            ["git", "-C", str(ls_root), "checkout", "--detach", LEAN_SAIL_COMMIT],
            check=True,
        )

    if not jq_root.exists():
        subprocess.run(
            ["git", "clone", "--depth", "1", "--filter=blob:none", "--sparse", JOLT_QED_REPO, str(jq_root)],
            check=True,
        )
        subprocess.run(
            ["git", "-C", str(jq_root), "fetch", "--depth", "1", "origin", JOLT_QED_COMMIT],
            check=True,
        )
        subprocess.run(
            ["git", "-C", str(jq_root), "checkout", "--detach", JOLT_QED_COMMIT],
            check=True,
        )
        subprocess.run(
            ["git", "-C", str(jq_root), "sparse-checkout", "set", "LeanRV64D"],
            check=True,
        )

    verify_vendor()


def main() -> int:
    parser = argparse.ArgumentParser(description="Fetch or verify pinned Sail Lean vendor trees.")
    parser.add_argument("--check", action="store_true", help="Verify existing vendor trees only.")
    parser.add_argument("--force", action="store_true", help="Re-clone vendor trees from scratch.")
    args = parser.parse_args()

    try:
        if args.check:
            verify_vendor()
        else:
            fetch_vendor(force=args.force)
    except Exception as exc:
        print(f"fetch_sail_model error: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
