#!/usr/bin/env python3
"""Fail if the manifest or checkout content differs from the approved pins."""
import json
import pathlib
import subprocess
import sys
from prepare_sources import PINS, ROOT, sha, tree_digest, git


def verify(root):
    manifest_path = root / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    expected = {p["name"]: p for p in PINS["dependencies"]}
    actual = {p["name"]: p for p in manifest["packages"]}
    if len(actual) != len(manifest["packages"]) or set(actual) != set(expected):
        raise RuntimeError("unexpected or missing dependency")
    records = []
    for name, pin in expected.items():
        entry = actual[name]
        if entry["rev"] != pin["rev"] or entry["url"] != pin["url"] or entry["type"] != "git":
            raise RuntimeError(f"{name}: manifest pin mismatch: {entry}")
        checkout = root / ".lake/packages" / name
        head = git(checkout, "rev-parse", "HEAD").decode().strip()
        url = git(checkout, "remote", "get-url", "origin").decode().strip()
        if head != pin["rev"] or url != pin["url"]:
            raise RuntimeError(f"{name}: checkout pin mismatch")
        status = git(checkout, "status", "--porcelain", "--untracked-files=all").decode().strip()
        if status:
            raise RuntimeError(f"{name}: dirty source tree: {status}")
        tree = git(checkout, "rev-parse", "HEAD^{tree}").decode().strip()
        records.append({"name": name, "url": url, "rev": head, "git_tree": tree})
    sail = root / ".lake/packages/Sail"
    files = {p: (sail / p).read_bytes() for p in git(sail, "ls-files", "-z").decode().split("\0") if p}
    if len(files) != PINS["sail"]["file_count"] or tree_digest(files) != PINS["sail"]["tree_sha256"]:
        raise RuntimeError("Sail canonical source digest mismatch")
    result = {"manifest_sha256": sha(manifest_path.read_bytes()), "dependencies": records,
              "sail_tree_sha256": tree_digest(files)}
    print(json.dumps(result, indent=2))
    return result


if __name__ == "__main__":
    verify(pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT)

