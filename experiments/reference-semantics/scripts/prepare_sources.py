#!/usr/bin/env python3
"""Materialize and verify source-only checkpoint inputs."""
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LAB = ROOT.parents[1]
PINS = json.loads((ROOT / "PROVENANCE.json").read_text())
SPIKE = LAB / "experiments/sail-rv64-spike"
SOURCES = [
    "FerrethLeanLab.lean", "FerrethLeanLab/Basic.lean",
    "FerrethLeanLab/FirstTheorem.lean", "FerrethLeanLab/NotExpansion.lean",
    "FerrethLeanLab/Extracted/NotImage.lean",
    "experiments/sail-rv64-spike/SailRv64Spike.lean",
    "experiments/sail-rv64-spike/SailRv64Spike/XoriSpike.lean",
    "experiments/sail-rv64-spike/SailRv64Spike/LimbNotTriplet.lean",
]


def git(repo, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(repo), *args])


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tree_digest(files):
    digest = hashlib.sha256()
    for rel, data in sorted(files.items(), key=lambda item: pathlib.PurePosixPath(item[0])):
        digest.update(rel.encode() + b"\0" + sha(data).encode() + b"\n")
    return digest.hexdigest()


def write_exact(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != data:
            raise RuntimeError(f"unexpected existing file: {path}")
    else:
        path.write_bytes(data)


def git_files(repo, rev, paths=()):
    entries = git(repo, "ls-tree", "-r", "-z", "--name-only", rev, "--", *paths)
    return {p: git(repo, "show", f"{rev}:{p}")
            for p in entries.decode().split("\0") if p}


def external_files(key, repo, paths=()):
    pin = PINS[key]
    if not repo.is_dir():
        repo = ROOT / ".cache/sources" / key
        if not repo.exists():
            repo.mkdir(parents=True)
            subprocess.run(["git", "init", "--quiet", str(repo)], check=True)
            subprocess.run(["git", "-C", str(repo), "remote", "add", "origin", pin["url"]], check=True)
            subprocess.run(["git", "-C", str(repo), "fetch", "--depth", "1", "origin", pin["rev"]], check=True)
            subprocess.run(["git", "-C", str(repo), "checkout", "--detach", pin["rev"]], check=True)
    if git(repo, "rev-parse", "HEAD").decode().strip() != pin["rev"]:
        raise RuntimeError(f"{key}: HEAD mismatch")
    files = git_files(repo, pin["rev"], paths)
    if len(files) != pin["file_count"] or tree_digest(files) != pin["tree_sha256"]:
        raise RuntimeError(f"{key}: canonical tree mismatch")
    return files


def published_files():
    rev = PINS["checkpoint"]["rev"]
    return {p: git(LAB, "show", f"{rev}:{p}") for p in SOURCES}


def checkpoint_path(name):
    return name.removeprefix("experiments/sail-rv64-spike/")


def materialize(dest, *, baseline=False):
    sources = published_files()
    for name, data in sources.items():
        write_exact(dest / "vendor/checkpoint" / checkpoint_path(name), data)
    jolt = external_files("jolt", SPIKE / "vendor/jolt-qed", ("LeanRV64D", "LeanRV64D.lean"))
    for name, data in jolt.items():
        write_exact(dest / "vendor/jolt-qed" / name, data)
    if baseline:
        sail = external_files("sail", SPIKE / "vendor/lean-sail")
        for name, data in sail.items():
            write_exact(dest / "vendor/lean-sail" / name, data)
    artifact_files = git_files(LAB, PINS["checkpoint"]["rev"], ("artifacts/not",))
    for name, data in artifact_files.items():
        if (LAB / name).read_bytes() != data:
            raise RuntimeError(f"published artifact drift: {name}")
    for name, data in sources.items():
        if (LAB / name).read_bytes() != data:
            raise RuntimeError(f"published source drift: {name}")
    return {"published_sources": {p: sha(b) for p, b in sources.items()},
            "artifacts": {p: sha(b) for p, b in artifact_files.items()},
            "jolt_tree_sha256": tree_digest(jolt)}


def verify_source_tree(dest, *, baseline=False):
    sources = published_files()
    expected = {checkpoint_path(p): b for p, b in sources.items()}
    path = dest / "vendor/checkpoint"
    actual = {p.relative_to(path).as_posix(): p.read_bytes()
              for p in path.rglob("*.lean") if p.is_file()}
    if actual != expected:
        raise RuntimeError("checkpoint source snapshot drift (no compatibility patches approved)")
    jolt_path = dest / "vendor/jolt-qed"
    paths = [jolt_path / "LeanRV64D.lean"] + sorted((jolt_path / "LeanRV64D").rglob("*"))
    jolt = {p.relative_to(jolt_path).as_posix(): p.read_bytes() for p in paths if p.is_file()}
    if len(jolt) != PINS["jolt"]["file_count"] or tree_digest(jolt) != PINS["jolt"]["tree_sha256"]:
        raise RuntimeError("generated Sail source drift")
    if baseline:
        path = dest / "vendor/lean-sail"
        files = {p.relative_to(path).as_posix(): p.read_bytes() for p in path.rglob("*")
                 if p.is_file() and ".lake" not in p.parts}
        if len(files) != PINS["sail"]["file_count"] or tree_digest(files) != PINS["sail"]["tree_sha256"]:
            raise RuntimeError("baseline Sail runtime source drift")


def isolation():
    # Never include the new experiment itself or mutable Git metadata.
    files = {}
    roots = [LAB / ".lake", SPIKE / ".lake", SPIKE / "vendor",
             LAB / "FerrethLeanLab", SPIKE / "SailRv64Spike", LAB / "artifacts/not"]
    for root in roots:
        for p in sorted(root.rglob("*")):
            if p.is_file() and ".git" not in p.relative_to(LAB).parts:
                files[p.relative_to(LAB).as_posix()] = sha(p.read_bytes())
    for p in [LAB / "lean-toolchain", LAB / "lakefile.toml", LAB / "lake-manifest.json",
              SPIKE / "lean-toolchain", SPIKE / "lakefile.toml", SPIKE / "lake-manifest.json"]:
        files[p.relative_to(LAB).as_posix()] = sha(p.read_bytes())
    return {"count": len(files), "sha256": sha(json.dumps(files, sort_keys=True).encode()),
            "lab_head": git(LAB, "rev-parse", "HEAD").decode().strip(),
            "ferreth_head": git(LAB.parent / "ferreth", "rev-parse", "HEAD").decode().strip(),
            "ferrum_head": git(LAB.parent / "ferrum-rv", "rev-parse", "HEAD").decode().strip()}


def prepare():
    (ROOT / "receipts/logs").mkdir(parents=True, exist_ok=True)
    report = materialize(ROOT)
    baseline = ROOT / ".baseline"
    materialize(baseline, baseline=True)
    config = """
name = "ReferenceBaseline"
defaultTargets = ["Baseline"]
moreLeanArgs = ["--tstack=400000"]
[leanOptions]
pp.unicode.fun = true
[[require]]
name = "Sail"
path = "vendor/lean-sail"
[[lean_lib]]
name = "LeanRV64D"
srcDir = "vendor/jolt-qed"
leanOptions.weak.linter.style.nameCheck = false
moreLeancArgs = ["-fbracket-depth=500"]
[[lean_lib]]
name = "FerrethLeanLab"
srcDir = "vendor/checkpoint"
[[lean_lib]]
name = "SailRv64Spike"
srcDir = "vendor/checkpoint"
[[lean_lib]]
name = "AuditCommon"
[[lean_lib]]
name = "Baseline"
""".lstrip()
    write_exact(baseline / "lakefile.toml", config.encode())
    write_exact(baseline / "lean-toolchain", (PINS["baseline_toolchain"] + "\n").encode())
    # Audit helper changes are separate from immutable proof sources.
    shutil.copyfile(ROOT / "AuditCommon.lean", baseline / "AuditCommon.lean")
    (baseline / "audit").mkdir(exist_ok=True)
    shutil.copyfile(ROOT / "audit/declarations.json", baseline / "audit/declarations.json")
    write_exact(baseline / "Baseline.lean", b"import AuditCommon\nrun_cmd ReferenceAudit.emit false\n")
    (ROOT / "receipts/source-inputs.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    before = ROOT / "receipts/isolation-before.json"
    if not before.exists():
        before.write_text(json.dumps(isolation(), indent=2)+"\n")
    verify_source_tree(ROOT)
    verify_source_tree(baseline, baseline=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--verify-isolation"]:
        after = isolation()
        (ROOT / "receipts/isolation-after.json").write_text(json.dumps(after, indent=2)+"\n")
        if after != json.loads((ROOT / "receipts/isolation-before.json").read_text()):
            raise SystemExit("published environments changed")
        print("Published environments unchanged.")
    elif sys.argv[1:] == ["--verify-sources"]:
        verify_source_tree(ROOT)
        verify_source_tree(ROOT / ".baseline", baseline=True)
        print("Verified immutable source snapshots.")
    elif not sys.argv[1:]:
        prepare()
    else:
        raise SystemExit("usage: prepare_sources.py [--verify-isolation|--verify-sources]")

