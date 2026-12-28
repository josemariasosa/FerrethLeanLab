#!/usr/bin/env python3
"""Rebuild from the approved manifest without resolving dependencies again."""
import json
import os
import pathlib
import shutil
import subprocess
from cache_preflight import verify_archives
from prepare_sources import ROOT, PINS, sha, verify_source_tree
from verify_dependencies import verify
from verify_audit import compare, read_records


def main():
    baseline = json.loads((ROOT / "audit/statements.json").read_text())
    accepted = read_records(ROOT / "receipts/logs/common-build.log", True)
    compare(baseline, accepted)
    verify(ROOT)
    verify_source_tree(ROOT)
    verify_archives()
    dest = ROOT / ".reproduction"
    dest.mkdir()  # Fail if this is not a fresh workspace.
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "ReferenceSemantics.lean", "AuditCommon.lean"):
        shutil.copyfile(ROOT / name, dest / name)
    shutil.copytree(ROOT / "audit", dest / "audit")
    shutil.copytree(ROOT / "vendor", dest / "vendor", ignore=shutil.ignore_patterns(".lake"))
    packages = dest / ".lake/packages"
    packages.mkdir(parents=True)
    for pin in PINS["dependencies"]:
        name = pin["name"]
        shutil.copytree(ROOT / ".lake/packages" / name, packages / name,
                        symlinks=True, ignore=shutil.ignore_patterns(".lake"))
    verify(dest)
    verify_source_tree(dest)
    lock_hash = sha((dest / "lake-manifest.json").read_bytes())
    env = {k: v for k, v in os.environ.items() if not k.startswith("MATHLIB_CACHE_")}
    env.update({"ELAN_HOME": str(ROOT / ".toolchains"),
                "MATHLIB_NO_CACHE_ON_UPDATE": "1",
                "MATHLIB_CACHE_DIR": str(ROOT / ".cache/mathlib")})
    roots = PINS["cache"]["roots"]
    logs = ROOT / "receipts/logs"

    def run(label, *args):
        path = logs / f"reproduction-{label}.log"
        with path.open("w") as out:
            subprocess.run(["python3", "-B", str(ROOT / "scripts/budget_run.py"), *args],
                           cwd=dest, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)
        if sha((dest / "lake-manifest.json").read_bytes()) != lock_hash:
            raise RuntimeError("locked manifest changed")
        print(f"reproduction: {label} passed", flush=True)
        return path

    run("version", "lake", "env", "lean", "--version")
    run("cache-tool", "lake", "--no-cache", "build", "@mathlib/cache")
    run("cache", "lake", "--no-cache", "exe", "cache", "get",
        "--repo=leanprover-community/mathlib4", "--cache-from=master", *roots)
    run("cache-readiness", "lake", "--no-cache", "--no-build", "build",
        *["+" + r for r in roots])
    path = run("build", "lake", "--no-cache", "build",
               "+Ethereum.Theory.OpcodeLemmas", "ReferenceSemantics")
    records = read_records(path, True)
    compare(baseline, records)
    if records != accepted:
        raise RuntimeError("fresh audit records differ from original build")
    verify(dest)
    verify_source_tree(dest)
    verify_archives()
    run("up-to-date", "lake", "--no-cache", "--no-build", "build", "ReferenceSemantics")
    result = {"manifest_sha256": lock_hash, "declarations": len(records),
              "audit_matches_first_build": True, "immutable_inputs_verified": True}
    (ROOT / "receipts/reproduction.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

