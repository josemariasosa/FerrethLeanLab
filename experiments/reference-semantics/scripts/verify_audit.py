#!/usr/bin/env python3
"""Verify exhaustive declared theorem coverage, axiom policy, and canonical statements."""
import hashlib
import json
import pathlib
import re
import sys
from prepare_sources import published_files, checkpoint_path

ROOT = pathlib.Path(__file__).resolve().parents[1]
AUDIT = ROOT / "audit"
DECLARATIONS = json.loads((AUDIT / "declarations.json").read_text())
POLICY = json.loads((AUDIT / "axiom-policy.json").read_text())
STANDARD_AXIOMS = set(POLICY["allowed_hard_gate"])
OBSERVATIONAL = POLICY["observational_only"][0]
EVM = "Ethereum.EVM.step_not"


def verify_inventory():
    theorems, definitions = [], []
    for path, data in published_files().items():
        module = checkpoint_path(path).removesuffix(".lean").replace("/", ".")
        if module not in {"FerrethLeanLab.FirstTheorem", "FerrethLeanLab.NotExpansion",
                          "FerrethLeanLab.Extracted.NotImage", "SailRv64Spike.XoriSpike",
                          "SailRv64Spike.LimbNotTriplet"}:
            continue
        source = data.decode()
        namespace = re.search(r"^namespace (\S+)", source, re.M)
        prefix = namespace[1] + "." if namespace else ""
        for private, name in re.findall(r"^(private )?theorem (\S+)", source, re.M):
            private_prefix = f"_private.{module}.0." if private else ""
            theorems.append(private_prefix + prefix + name)
        definitions.extend(prefix + n for n in re.findall(r"^(?:def|abbrev|structure) (\w+)", source, re.M))
    if DECLARATIONS != {"theorems": sorted(theorems), "definitions": sorted(definitions)}:
        raise RuntimeError("audit inventory differs from published declarations")
    if (STANDARD_AXIOMS != {"propext", "Classical.choice", "Quot.sound"}
            or POLICY["observational_only"] != ["not_as_xor"]
            or POLICY["forbidden_in_all"] != ["sorryAx"]):
        raise RuntimeError("unexpected axiom policy")


def canonical_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def assert_closed(expr):
    if isinstance(expr, list):
        if expr and expr[0] in ("mvar", "fvar", "unbound-level"):
            raise RuntimeError(f"non-closed serialized expression: {expr[0]}")
        for e in expr:
            assert_closed(e)


def read_records(path, include_evm):
    verify_inventory()
    expected = {n: "theorem" for n in DECLARATIONS["theorems"]}
    expected.update({n: "definition" for n in DECLARATIONS["definitions"]})
    if include_evm:
        expected[EVM] = "theorem"
    records = {}
    for line in path.read_text().splitlines():
        if include_evm and re.search(r"\b(?:Built|Building) (?:Mathlib\.|Batteries\.|Aesop\.|Qq\.|Plausible\.|ProofWidgets\.)", line):
            raise RuntimeError(f"unexpected compilation of a cached dependency: {line}")
        if "REFERENCE_AUDIT " not in line:
            continue
        row = json.loads(line.split("REFERENCE_AUDIT ", 1)[1])
        name = row["name"]
        if name in records or name not in expected:
            raise RuntimeError(f"duplicate or unexpected audited declaration: {name}")
        kind = expected[name]
        if row["kind"] != kind or not isinstance(row["universes"], int):
            raise RuntimeError(f"unexpected declaration kind or universe count: {name}")
        required = {"name", "kind", "universes", "type",
                    "axioms" if kind == "theorem" else "value"}
        if set(row) != required or not isinstance(row["type"], list) or not row["type"]:
            raise RuntimeError(f"malformed declaration record: {name}")
        assert_closed(row["type"])
        digest = {"kind": kind, "type_sha256": canonical_digest([row["universes"], row["type"]])}
        if kind == "theorem":
            axioms = row["axioms"]
            if not isinstance(axioms, list) or not all(isinstance(x, str) for x in axioms):
                raise RuntimeError(f"malformed axiom list: {name}")
            if len(axioms) != len(set(axioms)):
                raise RuntimeError(f"duplicate axiom in {name}")
            if name != OBSERVATIONAL and set(axioms) - STANDARD_AXIOMS:
                raise RuntimeError(f"unexpected axioms in {name}: {axioms}")
            if set(POLICY["forbidden_in_all"]) & set(axioms):
                raise RuntimeError(f"sorryAx in {name}")
            digest["axioms"] = sorted(axioms)
            digest["observational_only"] = name == OBSERVATIONAL
        else:
            assert_closed(row["value"])
            digest["value_sha256"] = canonical_digest(row["value"])
        records[name] = digest
    if set(records) != set(expected):
        raise RuntimeError(f"missing audit declarations: {sorted(set(expected)-set(records))}")
    return records


def compare(base, target):
    if set(target) != set(base) | {EVM}:
        raise RuntimeError("declaration inventory differs")
    failures = []
    for name, prior in base.items():
        current = target[name]
        for key in ("kind", "type_sha256", "value_sha256"):
            if current.get(key) != prior.get(key):
                failures.append(f"{name}: {key}")
    if failures:
        raise RuntimeError("elaborated declaration drift:\n" + "\n".join(failures))


def main():
    mode = sys.argv[1]
    path = pathlib.Path(sys.argv[2])
    if mode == "baseline":
        records = read_records(path, False)
        dest = AUDIT / "statements.json"
        text = json.dumps(records, indent=2, sort_keys=True)+"\n"
        if dest.exists() and dest.read_text() != text:
            raise RuntimeError("baseline ledger changed")
        dest.write_text(text)
    elif mode == "target":
        records = read_records(path, True)
        baseline = json.loads((AUDIT / "statements.json").read_text())
        (ROOT / "receipts/target-audit.json").write_text(json.dumps(records, indent=2, sort_keys=True)+"\n")
        compare(baseline, records)
    else:
        raise SystemExit("usage: verify_audit.py baseline|target LOG")
    hard = sum(r["kind"] == "theorem" and not r["observational_only"] for r in records.values())
    print(f"{mode}: {len(records)} declarations, {hard} hard-gated theorems, one observational theorem")


if __name__ == "__main__":
    main()

