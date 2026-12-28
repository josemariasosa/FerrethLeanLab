#!/usr/bin/env python3
"""Live, versioned audit of the A0 NOT source execution boundary."""
import json
import os
import pathlib
import secrets
import subprocess
import sys

from budget_run import BUDGET, check_space
from cache_preflight import verify_archives
from prepare_sources import LAB, PINS, ROOT, git, git_files, isolation, sha, verify_source_tree
from verify_audit import canonical_digest
from verify_bridge_audit import (
    DECLARATIONS as STEP2A_INVENTORY,
    PERMITTED_LAKEFILE_TOML,
    _assert_regular_non_symlink,
    resolve_inputs,
    validate_axioms,
    validate_compilation_traces,
    validate_expr,
    validate_lake_config,
    validate_local_module_inventory,
    verify_inventory_evidence,
)
from verify_dependencies import verify as verify_dependencies

BASELINE = "662f48c27bb3573ae530ea5ce2f16f678f100878"
RECEIPTS = ROOT / "receipts"
INVENTORY_PATH = "audit/step2b-declarations.json"
CANONICAL_INVENTORY_BYTES = (ROOT / INVENTORY_PATH).read_bytes()
CANONICAL_INVENTORY_DIGEST = canonical_digest(json.loads(CANONICAL_INVENTORY_BYTES))
CONFIG = "lakefile.step2b.toml"
CONFIG_SUFFIX = '''
[[lean_lib]]
name = "SourceSemantics"
roots = ["SourceSemantics.Not", "SourceSemantics.A0NotArtifact"]
allowNonModules = true
'''
ARTIFACT_MODULE = "SourceSemantics/A0NotArtifact.lean"
MANIFEST = "artifacts/not/not.manifest.json"
UPSTREAM_MODULES = [
    "Ethereum.Theory.OpcodeLemmas", "Ethereum.Semantics", "Ethereum.Instr",
    "Ethereum.UInt256", "Ethereum.State", "Ethereum.MachineState",
    "Ethereum.Sat256", "Ethereum.Fork", "Ethereum.GasConstants",
    "Ethereum.Data.Stack", "Ethereum.State.ExecutionEnv",
]
UPSTREAM_NAMES = {
    "Ethereum.EVM.step_not": "theorem",
    "Ethereum.EVM.Xstep": "definition",
    "Ethereum.EVM.decode": "definition",
    "Ethereum.EVM.parseInstr": "definition",
    "Ethereum.EVM.D_J": "definition",
    "GasConstants.Gverylow": "definition",
    "Ethereum.UInt256.lnot": "definition",
    "Ethereum.Sat256.subNat": "definition",
}


def accepted_file(relative):
    return git(LAB, "show", f"{BASELINE}:{ROOT.relative_to(LAB) / relative}")


def artifact_binding(workspace):
    """Check the complete A0 artifact set and derive the exact Lean byte literal."""
    artifacts = git_files(LAB, PINS["checkpoint"]["rev"], ("artifacts/not",))
    if not artifacts or MANIFEST not in artifacts:
        raise RuntimeError("missing published A0 artifact set")
    for path, content in artifacts.items():
        actual = _assert_regular_non_symlink(LAB / path, LAB.resolve())
        if actual.read_bytes() != content or git(LAB, "show", f"{BASELINE}:{path}") != content:
            raise RuntimeError(f"A0 artifact drift: {path}")
    manifest = json.loads(artifacts[MANIFEST])
    if (manifest["schema_version"], manifest["strategy"], manifest["opcode"],
            manifest["evm_bytecode_hex"]) != (1, "A0", "NOT", "19"):
        raise RuntimeError("unexpected A0 NOT source manifest")
    bytecode = bytes.fromhex(manifest["evm_bytecode_hex"])
    literals = ", ".join(f"0x{byte:02x}" for byte in bytecode)
    expected_source = (
        "/- Source bytes recorded by artifacts/not/not.manifest.json (Strategy A0).\n"
        "   The Step 2B verifier checks this exact definition against the pinned manifest. -/\n\n"
        "namespace FerrethLeanLab.SourceSemantics\n\n"
        f"def a0NotBytecode : ByteArray := ⟨#[{literals}]⟩\n\n"
        "end FerrethLeanLab.SourceSemantics\n"
    )
    if (workspace / ARTIFACT_MODULE).read_text() != expected_source:
        raise RuntimeError("Lean artifact bytecode differs from pinned A0 manifest")
    source_receipt = json.loads(accepted_file("receipts/source-inputs.json"))
    hashes = {path: sha(content) for path, content in artifacts.items()}
    if hashes != source_receipt["artifacts"]:
        raise RuntimeError("A0 artifact hashes disagree with accepted Step 1 receipt")
    return {
        "checkpoint": PINS["checkpoint"]["rev"],
        "strategy": manifest["strategy"],
        "opcode": manifest["opcode"],
        "evm_bytecode_hex": bytecode.hex(),
        "compiler_repo_head": manifest["compiler_repo_head"],
        "manifest_path": MANIFEST,
        "manifest_sha256": hashes[MANIFEST],
        "artifacts_sha256": hashes,
        "lean_source": ARTIFACT_MODULE,
        "lean_source_sha256": sha(expected_source.encode()),
    }


def require_canonical_inventory(inventory):
    if canonical_digest(inventory) != CANONICAL_INVENTORY_DIGEST:
        raise RuntimeError("Step 2B policy differs from canonical inventory")
    if (type(inventory["schema_version"]) is not int
            or (inventory["schema_version"], inventory["step"], inventory["baseline_commit"])
            != (2, "2B", BASELINE)):
        raise RuntimeError("unexpected Step 2B inventory version")


def validate_inventory(workspace, inventory, *, check_oleans):
    # The original configuration and its exact Bridge disk inventory stay enforced.
    validate_lake_config(workspace)
    validate_local_module_inventory(workspace, check_oleans=check_oleans)
    real = workspace.resolve()
    for rel in (CONFIG, INVENTORY_PATH):
        _assert_regular_non_symlink(workspace / rel, real)
    if (workspace / CONFIG).read_text() != PERMITTED_LAKEFILE_TOML + "\n" + CONFIG_SUFFIX:
        # Compare the precise base plus one explicitly permitted library stanza.
        raise RuntimeError("unexpected Step 2B Lake configuration")
    if (workspace / INVENTORY_PATH).read_bytes() != CANONICAL_INVENTORY_BYTES:
        raise RuntimeError("workspace Step 2B inventory differs from canonical inventory")
    require_canonical_inventory(inventory)

    for rel in inventory["local_source_files"].values():
        _assert_regular_non_symlink(workspace / rel, real)
    source_dir = workspace / "SourceSemantics"
    if source_dir.is_symlink() or not source_dir.is_dir():
        raise RuntimeError("missing regular SourceSemantics directory")
    sources = {p.relative_to(workspace).as_posix() for p in source_dir.rglob("*.lean")}
    expected = {p for p in inventory["local_source_files"].values() if p.startswith("SourceSemantics/")}
    if sources != expected:
        raise RuntimeError("unexpected SourceSemantics source inventory")
    if check_oleans:
        lib = workspace / ".lake/build/lib/lean"
        root_olean = lib / "SourceSemantics.olean"
        if root_olean.exists() or root_olean.is_symlink():
            raise RuntimeError("unexpected compiled SourceSemantics root module")
        build_dir = lib / "SourceSemantics"
        if build_dir.is_symlink() or not build_dir.is_dir():
            raise RuntimeError("missing regular SourceSemantics build directory")
        actual = {p.relative_to(lib).as_posix() for p in build_dir.rglob("*.olean")}
        expected = {m.replace(".", "/") + ".olean" for m in inventory["modules"]
                    if m.startswith("SourceSemantics.")}
        if actual != expected:
            raise RuntimeError("unexpected SourceSemantics compiled inventory")


def check_records(records, inventory):
    prior = json.loads(accepted_file("receipts/step2a-bridge-audit.json"))
    new = inventory["expected_new_records"]
    overlap = set(prior) & set(new)
    if overlap:
        raise RuntimeError(f"Step 2B inventory overlaps accepted Step 2A records: {sorted(overlap)}")
    require_canonical_inventory(inventory)
    expected = {**prior, **new}
    if records != expected:
        changed = sorted(n for n in set(records) | set(expected)
                         if records.get(n) != expected.get(n))
        raise RuntimeError(f"canonical declaration or axiom inventory differs: {changed}")


def unique_json_fields(pairs):
    row = {}
    for key, value in pairs:
        if key in row:
            raise RuntimeError(f"duplicate upstream evidence JSON field: {key}")
        row[key] = value
    return row


def upstream_evidence(audit_text, inputs, evm_root):
    paths, records, imports = {}, {}, {}
    inventory = json.loads(CANONICAL_INVENTORY_BYTES)
    expected_imports = inventory["upstream_direct_imports"]
    expected_records = inventory["expected_upstream_records"]
    if set(expected_imports) != set(UPSTREAM_MODULES) or set(expected_records) != set(UPSTREAM_NAMES):
        raise RuntimeError("unexpected canonical upstream inventory")
    ended = False
    for line in audit_text.splitlines():
        if line.startswith("BRIDGE_AUDIT_END "):
            if ended:
                raise RuntimeError("duplicate BRIDGE_AUDIT_END before upstream evidence")
            ended = True
            continue
        if not line.startswith("STEP2B_UPSTREAM_"):
            continue
        if not ended:
            raise RuntimeError("upstream evidence must follow BRIDGE_AUDIT_END")
        tag, _, payload = line.partition(" ")
        if tag not in ("STEP2B_UPSTREAM_INPUT", "STEP2B_UPSTREAM_AXIOMS"):
            raise RuntimeError(f"unexpected upstream evidence tag: {tag}")
        try:
            row = json.loads(payload, object_pairs_hook=unique_json_fields)
        except json.JSONDecodeError as exc:
            raise RuntimeError(f"malformed upstream evidence JSON: {tag}") from exc
        if tag == "STEP2B_UPSTREAM_INPUT":
            if (not isinstance(row, dict)
                    or set(row) != {"module", "lean_realpath", "olean_realpath", "direct_imports"}):
                raise RuntimeError("malformed upstream input record keys")
            mod = row["module"]
            if not isinstance(mod, str) or mod in paths or mod not in expected_imports:
                raise RuntimeError(f"duplicate or unexpected upstream input: {mod!r}")
            for key in ("lean_realpath", "olean_realpath"):
                if not isinstance(row[key], str) or not row[key]:
                    raise RuntimeError(f"malformed upstream path for {mod}: {key}")
            direct = row["direct_imports"]
            if not isinstance(direct, list) or not all(isinstance(m, str) and m for m in direct):
                raise RuntimeError(f"malformed upstream direct imports for {mod}")
            if direct != expected_imports[mod]:
                raise RuntimeError(f"upstream direct import inventory mismatch for {mod}")
            # Lake omits these pinned Init imports from its legacy dependency trace.
            imports[mod] = [m for m in expected_imports[mod] if m not in ("Init", "Init.Data.Nat.Div")]
            paths[mod] = {key: row[key] for key in ("lean_realpath", "olean_realpath")}
        else:
            if (not isinstance(row, dict)
                    or set(row) != {"name", "kind", "universes", "type", "axioms"}):
                raise RuntimeError("malformed upstream axiom record keys")
            name = row["name"]
            if (not isinstance(name, str) or name in records or name not in UPSTREAM_NAMES
                    or UPSTREAM_NAMES[name] != row["kind"]):
                raise RuntimeError(f"duplicate or unexpected upstream declaration: {name!r}")
            universes = row["universes"]
            if type(universes) is not int or universes < 0:
                raise RuntimeError(f"invalid upstream universe count for {name}: {universes!r}")
            validate_expr(row["type"], universes)
            record = {
                "kind": row["kind"],
                "axioms": validate_axioms(name, row["axioms"]),
                "type_sha256": canonical_digest([universes, row["type"]]),
            }
            if record != expected_records[name]:
                raise RuntimeError(f"canonical upstream declaration or axiom inventory differs for {name}")
            records[name] = record
    expected_paths = {mod: {k: v for k, v in inp.items() if k.endswith("_realpath")}
                      for mod, inp in inputs.items()}
    if (not ended or set(paths) != set(UPSTREAM_MODULES)
            or paths != expected_paths or set(records) != set(UPSTREAM_NAMES)):
        raise RuntimeError("incomplete or redirected upstream execution inputs")
    validate_compilation_traces(
        evm_root, inputs, {m: m.replace(".", "/") + ".lean" for m in UPSTREAM_MODULES},
        imports, package="evmlean", lean_args="#[-DautoImplicit=false, -s, 65536]",
        expected_options=[],
    )
    prior = json.loads(accepted_file("receipts/target-audit.json"))["Ethereum.EVM.step_not"]
    if records["Ethereum.EVM.step_not"] != {k: prior[k] for k in ("kind", "axioms", "type_sha256")}:
        raise RuntimeError("upstream step_not differs from Step 1 canonical audit")
    return records


def portable_inputs(inputs, workspace):
    return {mod: {key.replace("_realpath", "_path"): str(pathlib.Path(value).relative_to(workspace))
                  if key.endswith("_realpath") else value for key, value in record.items()}
            for mod, record in inputs.items()}


def trace_receipts(inputs, workspace):
    records = {}
    for mod, info in inputs.items():
        olean = pathlib.Path(info["olean_realpath"])
        trace = olean.with_suffix(".trace")
        lake_hash = olean.with_suffix(".olean.hash")
        records[mod] = {
            "trace_path": str(trace.relative_to(workspace)),
            "trace_sha256": sha(trace.read_bytes()),
            "olean_hash_file_sha256": sha(lake_hash.read_bytes()),
            "lake_olean_hash": lake_hash.read_text().strip(),
        }
    return records


def run_live_verification(workspace=ROOT, *, write_receipts=True):
    workspace = pathlib.Path(workspace).resolve()
    inventory = json.loads(CANONICAL_INVENTORY_BYTES)
    validate_inventory(workspace, inventory, check_oleans=False)
    artifact = artifact_binding(workspace)

    # Retain exact accepted sources, policies, and receipts. The shared Python
    # verifier is intentionally factored into fixed-inventory entry points.
    accepted_inputs = [
        *STEP2A_INVENTORY["local_source_files"].values(),
        "scripts/AuditBridge.lean", "audit/step2a-declarations.json",
        "audit/axiom-policy.json", "receipts/step2a-bridge-audit.json",
        "receipts/step2a-validation.json", "lakefile.toml", "lake-manifest.json",
        "lean-toolchain", "PROVENANCE.json", "audit/declarations.json",
        "audit/statements.json", "receipts/target-audit.json",
        "receipts/source-inputs.json", "receipts/cache-archives.json",
        "receipts/isolation-before.json", "scripts/prepare_sources.py",
        "scripts/verify_dependencies.py", "scripts/cache_preflight.py",
        "scripts/budget_run.py", "scripts/verify_audit.py",
    ]
    for rel in accepted_inputs:
        if (workspace / rel).read_bytes() != accepted_file(rel):
            raise RuntimeError(f"accepted Step 2A input drift: {rel}")

    for rel in ("scripts/AuditStep2BInputs.lean", "scripts/verify_bridge_audit.py",
                "scripts/verify_step2b_audit.py"):
        if (workspace / rel).read_bytes() != (ROOT / rel).read_bytes():
            raise RuntimeError(f"workspace Step 2B audit input differs from trusted copy: {rel}")

    logs = workspace / "receipts/logs/step2b"
    logs.mkdir(parents=True, exist_ok=True)
    toolchain = workspace / ".toolchains/toolchains/leanprover--lean4---v4.36.0"
    version = subprocess.check_output([str(toolchain / "bin/lean"), "--version"], text=True).strip()
    if PINS["toolchain"]["revision"] not in version:
        raise RuntimeError("wrong Lean toolchain")
    env = {k: v for k, v in os.environ.items() if not k.startswith("MATHLIB_CACHE_")}
    env.update(PATH=f"{toolchain / 'bin'}:{env.get('PATH', '')}",
               ELAN_HOME=str(workspace / ".toolchains"), MATHLIB_NO_CACHE_ON_UPDATE="1",
               MATHLIB_CACHE_DIR=str(workspace / ".cache/mathlib"))
    evm_root = workspace / ".lake/packages/evmlean"
    upstream_files = {m: m.replace(".", "/") + ".lean" for m in UPSTREAM_MODULES}
    monitored = sorted({
        *accepted_inputs, *inventory["local_source_files"].values(), CONFIG, INVENTORY_PATH,
        "scripts/AuditStep2BInputs.lean", "scripts/verify_bridge_audit.py",
        "scripts/verify_step2b_audit.py",
        *(str((evm_root / rel).relative_to(workspace)) for rel in upstream_files.values()),
    })
    def source_hashes():
        return {rel: sha((workspace / rel).read_bytes()) for rel in monitored}
    pre = source_hashes()
    deps = verify_dependencies(workspace)
    verify_source_tree(workspace)
    start_iso = isolation()

    build = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts/budget_run.py"),
         "lake", "-f", CONFIG, "--no-cache", "--rehash", "build", "SourceSemantics"],
        cwd=workspace, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    build_log = logs / "build.log"
    build_log.write_text(build.stdout)
    if build.returncode:
        raise RuntimeError(f"Step 2B build failed, see {build_log}")
    validate_inventory(workspace, inventory, check_oleans=True)
    inputs = resolve_inputs(workspace, inventory["local_source_files"])
    upstream = resolve_inputs(evm_root, upstream_files)

    # Trace files are part of the live evidence and must remain stable across
    # elaboration. Use the canonical package root for the upstream paths.
    traces = trace_receipts(inputs, workspace)
    upstream_traces = trace_receipts(upstream, evm_root.resolve())

    # Instantiate the existing exhaustive Lean emitter for the new import root.
    emitter = (workspace / "scripts/AuditBridge.lean").read_text()
    if emitter.count("import Bridge\n") != 1:
        raise RuntimeError("unexpected accepted audit emitter import")
    audit_source = emitter.replace("import Bridge\n", "import SourceSemantics.Not\n", 1)
    audit_source += "\n" + (workspace / "scripts/AuditStep2BInputs.lean").read_text()
    generated = logs / "AuditStep2B.generated.lean"
    generated.write_text(audit_source)
    nonce = secrets.token_hex(16)
    audit = subprocess.run(
        ["lake", "-f", CONFIG, "env", "lean", str(generated)],
        cwd=workspace, env=dict(env, BRIDGE_AUDIT_NONCE=nonce),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    audit_log = logs / "audit.log"
    audit_log.write_text(audit.stdout)
    if (pre != source_hashes() or generated.read_text() != audit_source
            or artifact != artifact_binding(workspace)
            or inputs != resolve_inputs(workspace, inventory["local_source_files"])
            or upstream != resolve_inputs(evm_root, upstream_files)
            or traces != trace_receipts(inputs, workspace)
            or upstream_traces != trace_receipts(upstream, evm_root.resolve())):
        raise RuntimeError("Step 2B inputs changed during live verification")
    records, meta = verify_inventory_evidence(
        audit.stdout, build.stdout, build_rc=build.returncode, audit_rc=audit.returncode,
        expected_nonce=nonce, expected_inputs=inputs, inventory=inventory,
    )
    validate_compilation_traces(workspace, meta["resolved_inputs"],
                                inventory["local_source_files"], inventory["trace_imports"])
    check_records(records, inventory)
    upstream_records = upstream_evidence(audit.stdout, upstream, evm_root)
    if verify_dependencies(workspace) != deps:
        raise RuntimeError("dependency identity changed during build")
    verify_source_tree(workspace)
    archives = verify_archives()
    before_iso = json.loads(accepted_file("receipts/isolation-before.json"))
    current_iso = isolation()
    if any(current_iso[k] != before_iso[k] for k in ("count", "sha256")):
        raise RuntimeError("original Lean 4.37.1 environment files changed")
    if current_iso != start_iso:
        raise RuntimeError("original environment or repository HEAD changed during verification")
    summary = {
        "status": "pass", "step": "2B", "inventory_schema_version": inventory["schema_version"],
        "baseline_commit": BASELINE, "toolchain": version, "manifest_sha256": deps["manifest_sha256"],
        "artifact_binding": artifact, "local_modules": inventory["modules"],
        "direct_imports": inventory["direct_imports"],
        "resolved_inputs": portable_inputs(inputs, workspace),
        "upstream_package_root": ".lake/packages/evmlean",
        "upstream_resolved_inputs": portable_inputs(upstream, evm_root.resolve()),
        "local_compilation_traces": traces,
        "upstream_compilation_traces": upstream_traces,
        "upstream_axioms": upstream_records,
        "hard_gated_theorems": sum(r["kind"] == "theorem" for r in records.values()),
        "hard_gated_definitions": sum(r["kind"] == "definition" for r in records.values()),
        "compiler_generated_extras": sum(r["kind"] == "compiler_extra" for r in records.values()),
        "observational_theorems": 0,
        "accepted_step2a_records_matched": len(json.loads(accepted_file("receipts/step2a-bridge-audit.json"))),
        "original_4371_files_count": current_iso["count"], "original_4371_files_sha256": current_iso["sha256"],
        "external_repo_heads": {k: current_iso[k] for k in ("ferreth_head", "ferrum_head")},
        "cache_objects": len(archives), "disk_budget_bytes": BUDGET, "allocated_bytes": check_space(),
        "source_and_audit_sha256": pre,
        "generated_audit_sha256": sha(generated.read_bytes()),
        "build_log_sha256": sha(build_log.read_bytes()), "audit_log_sha256": sha(audit_log.read_bytes()),
    }
    if write_receipts:
        (RECEIPTS / "step2b-source-audit.json").write_text(json.dumps(records, indent=2, sort_keys=True) + "\n")
        (RECEIPTS / "step2b-validation.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return summary, records


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: verify_step2b_audit.py (fresh build and audit only)")
    summary, _ = run_live_verification()
    print(json.dumps(summary, indent=2))
