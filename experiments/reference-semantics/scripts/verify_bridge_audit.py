#!/usr/bin/env python3
"""Fail-closed live verifier for Verification Expansion Step 2A (UInt256–BitVec bridge).

Minimal, explicitly constrained boundary:
- Exact permitted `lakefile.toml` (no `lakefile.lean`, no `srcDir`/option redirections).
- Complete local module & direct import inventory enforced both on disk and from
  Lean's elaborated `env.header.moduleNames` / `moduleData.imports`.
- Actual resolved compilation inputs cross-checked across Lake `.trace` files,
  `.olean.hash`, Lean's `findLean`/`findOLean` canonical realpaths, and SHA-256s.
"""
import json
import os
import pathlib
import re
import secrets
import subprocess
import sys

from budget_run import BUDGET, check_space
from cache_preflight import verify_archives
from prepare_sources import PINS, ROOT, isolation, sha, verify_source_tree
from verify_audit import AUDIT, POLICY, STANDARD_AXIOMS, canonical_digest
from verify_dependencies import verify as verify_dependencies

RECEIPTS = ROOT / "receipts"
STEP2A_LOGS = RECEIPTS / "logs/step2a"
DECLARATIONS = json.loads((AUDIT / "step2a-declarations.json").read_text())
EXPECTED_MODULES = DECLARATIONS["modules"]
EXPECTED_IMPORTS = DECLARATIONS["direct_imports"]
LOCAL_SOURCE_FILES = DECLARATIONS["local_source_files"]
SOURCE_FILES = tuple(LOCAL_SOURCE_FILES[m] for m in EXPECTED_MODULES)
EXPECTED_TOP_LEVEL_LEAN = {"AuditCommon.lean", "ReferenceSemantics.lean", "Bridge.lean"}
FORBIDDEN_AXIOMS = set(POLICY["forbidden_in_all"])
FORBIDDEN_CONSTS = FORBIDDEN_AXIOMS | {"Lean.ofReduceBool", "Lean.trustCompiler"}
VALID_BINDER_INFOS = {
    "Lean.BinderInfo.default",
    "Lean.BinderInfo.implicit",
    "Lean.BinderInfo.strictImplicit",
    "Lean.BinderInfo.instImplicit",
}
PREFIX = "FerrethLeanLab.Bridge.UInt256BitVec."

# Exact permitted Lake configuration for Step 2A (Step 1 config + isolated `Bridge` lib).
PERMITTED_LAKEFILE_TOML = """\
name = "ReferenceSemantics"
defaultTargets = ["ReferenceSemantics"]
moreLeanArgs = ["--tstack=400000"]

[leanOptions]
pp.unicode.fun = true

[[require]]
name = "evmlean"
git = "https://github.com/lefterislazar/EVMLean.git"
rev = "771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

[[require]]
name = "Sail"
git = "https://github.com/rems-project/lean-sail"
rev = "1e5b216bf881ef08da160db63b44ecda430802d6"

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
name = "ReferenceSemantics"
allowNonModules = true

[[lean_lib]]
name = "Bridge"
allowNonModules = true
"""


def _const(name, levels=()):
    return ["const", name, list(levels)]


def _app(fn, *args):
    out = fn
    for arg in args:
        out = ["app", out, arg]
    return out


def _nat_lit(n):
    return _app(_const("OfNat.ofNat", [["zero"]]), _const("Nat"), ["nat", n],
                _app(_const("instOfNatNat"), ["nat", n]))


def _forall(ty, body, bi="Lean.BinderInfo.default"):
    return ["forall", bi, ty, body]


def _lam(ty, body, bi="Lean.BinderInfo.default"):
    return ["lam", bi, ty, body]


def _eq(ty, lhs, rhs):
    return _app(_const("Eq", [["succ", ["zero"]]]), ty, lhs, rhs)


def _ne(ty, lhs, rhs):
    return _app(_const("Ne", [["succ", ["zero"]]]), ty, lhs, rhs)


_BV256 = _app(_const("BitVec"), _nat_lit(256))
_UINT256 = _const("Ethereum.UInt256")
_TO_BV = _const(PREFIX + "toBitVec")
_OF_BV = _const(PREFIX + "ofBitVec")
_LNOT = _const("Ethereum.UInt256.lnot")
_BV_NOT = lambda e: _app(_const("Complement.complement", [["zero"]]), _BV256,
                         _app(_const("BitVec.instComplement"), _nat_lit(256)), e)
_BV_NEG = lambda e: _app(_const("Neg.neg", [["zero"]]), _BV256,
                         _app(_const("BitVec.instNeg"), _nat_lit(256)), e)
_U256_ZERO = _app(_const("Ethereum.UInt256.ofNat"), _nat_lit(0))

# Exact structural AST specifications for every core Step 2A bridge obligation.
REQUIRED_TYPES = {
    PREFIX + "toBitVec": _forall(_UINT256, _BV256),
    PREFIX + "ofBitVec": _forall(_BV256, _UINT256),
    PREFIX + "ofBitVec_toBitVec": _forall(
        _UINT256, _eq(_UINT256, _app(_OF_BV, _app(_TO_BV, ["bvar", 0])), ["bvar", 0])
    ),
    PREFIX + "toBitVec_ofBitVec": _forall(
        _BV256, _eq(_BV256, _app(_TO_BV, _app(_OF_BV, ["bvar", 0])), ["bvar", 0])
    ),
    PREFIX + "toBitVec_lnot": _forall(
        _UINT256,
        _eq(_BV256, _app(_TO_BV, _app(_LNOT, ["bvar", 0])), _BV_NOT(_app(_TO_BV, ["bvar", 0]))),
    ),
    PREFIX + "ofBitVec_not": _forall(
        _BV256,
        _eq(_UINT256, _app(_OF_BV, _BV_NOT(["bvar", 0])), _app(_LNOT, _app(_OF_BV, ["bvar", 0]))),
    ),
    PREFIX + "counterexample_lnot_ne_neg_zero": _ne(
        _BV256,
        _app(_TO_BV, _app(_LNOT, _U256_ZERO)),
        _BV_NEG(_app(_TO_BV, _U256_ZERO)),
    ),
    PREFIX + "not_forall_toBitVec_lnot_eq_neg": _app(
        _const("Not"),
        _forall(
            _UINT256,
            _eq(_BV256, _app(_TO_BV, _app(_LNOT, ["bvar", 0])), _BV_NEG(_app(_TO_BV, ["bvar", 0]))),
        ),
    ),
}

REQUIRED_VALUES = {
    PREFIX + "toBitVec": _lam(
        _UINT256,
        _app(_const("BitVec.ofNat"), _nat_lit(256), _app(_const("Ethereum.UInt256.toNat"), ["bvar", 0])),
    ),
    PREFIX + "ofBitVec": _lam(
        _BV256,
        _app(_const("Ethereum.UInt256.ofNat"), _app(_const("BitVec.toNat"), _nat_lit(256), ["bvar", 0])),
    ),
}


def verify_policy():
    if (STANDARD_AXIOMS != {"propext", "Classical.choice", "Quot.sound"}
            or POLICY["observational_only"] != ["not_as_xor"]
            or FORBIDDEN_AXIOMS != {"sorryAx"}):
        raise RuntimeError("step 1 axiom policy weakened or altered")


def _assert_regular_non_symlink(path, workspace_real):
    if path.is_symlink():
        raise RuntimeError(f"symlink not permitted for verified input: {path}")
    if not path.is_file():
        raise RuntimeError(f"missing regular file: {path}")
    resolved = path.resolve()
    try:
        resolved.relative_to(workspace_real)
    except ValueError as exc:
        raise RuntimeError(f"resolved path escapes workspace: {resolved}") from exc
    return resolved


def validate_lake_config(workspace=ROOT):
    workspace_real = workspace.resolve()
    if (workspace / "lakefile.lean").exists() or (workspace / "lakefile.lean").is_symlink():
        raise RuntimeError("unpermitted lakefile.lean shadows lakefile.toml")
    lakefile = _assert_regular_non_symlink(workspace / "lakefile.toml", workspace_real)
    _assert_regular_non_symlink(workspace / "lake-manifest.json", workspace_real)
    toolchain_file = _assert_regular_non_symlink(workspace / "lean-toolchain", workspace_real)
    if toolchain_file.read_text().strip() != PINS["toolchain"]["name"]:
        raise RuntimeError(f"unexpected lean-toolchain: {toolchain_file.read_text().strip()!r}")
    if lakefile.read_text().strip() != PERMITTED_LAKEFILE_TOML.strip():
        raise RuntimeError("lakefile.toml differs from permitted Step 2A Lake configuration")


def validate_local_module_inventory(workspace=ROOT, *, check_oleans=True):
    workspace_real = workspace.resolve()
    bridge_dir = workspace / "Bridge"
    if bridge_dir.is_symlink() or not bridge_dir.is_dir():
        raise RuntimeError("Bridge directory missing or is a symlink")
    for rel in SOURCE_FILES:
        _assert_regular_non_symlink(workspace / rel, workspace_real)

    top_lean = {p.name for p in workspace.iterdir() if p.suffix == ".lean"}
    if top_lean != EXPECTED_TOP_LEVEL_LEAN:
        raise RuntimeError(f"unexpected top-level .lean files: {sorted(top_lean)}")

    bridge_lean = {
        p.relative_to(workspace).as_posix()
        for p in bridge_dir.rglob("*.lean")
    }
    expected_bridge_sub = {rel for rel in SOURCE_FILES if rel.startswith("Bridge/")}
    if bridge_lean != expected_bridge_sub:
        raise RuntimeError(
            f"unexpected local Bridge modules on disk: actual={sorted(bridge_lean)}, "
            f"expected={sorted(expected_bridge_sub)}"
        )

    if check_oleans:
        lib_dir = workspace / ".lake/build/lib/lean"
        actual_oleans = set()
        if (lib_dir / "Bridge.olean").exists() or (lib_dir / "Bridge.olean").is_symlink():
            _assert_regular_non_symlink(lib_dir / "Bridge.olean", workspace_real)
            actual_oleans.add("Bridge.olean")
        bridge_build_dir = lib_dir / "Bridge"
        if bridge_build_dir.is_symlink() or not bridge_build_dir.is_dir():
            raise RuntimeError("missing compiled Bridge build directory")
        for p in bridge_build_dir.rglob("*.olean"):
            _assert_regular_non_symlink(p, workspace_real)
            actual_oleans.add(p.relative_to(lib_dir).as_posix())
        expected_oleans = {mod.replace(".", "/") + ".olean" for mod in EXPECTED_MODULES}
        if actual_oleans != expected_oleans:
            raise RuntimeError(
                f"unexpected compiled Bridge .olean artifacts: actual={sorted(actual_oleans)}, "
                f"expected={sorted(expected_oleans)}"
            )


def expected_resolved_inputs(workspace=ROOT):
    return resolve_inputs(workspace, LOCAL_SOURCE_FILES)


def resolve_inputs(workspace, source_files):
    workspace_real = workspace.resolve()
    lib_dir = workspace / ".lake/build/lib/lean"
    out = {}
    for mod, source_file in source_files.items():
        lean_path = _assert_regular_non_symlink(workspace / source_file, workspace_real)
        olean_path = _assert_regular_non_symlink(lib_dir / (mod.replace(".", "/") + ".olean"), workspace_real)
        out[mod] = {
            "lean_realpath": str(lean_path),
            "lean_sha256": sha(lean_path.read_bytes()),
            "olean_realpath": str(olean_path),
            "olean_sha256": sha(olean_path.read_bytes()),
        }
    return out


def validate_lake_traces(workspace=ROOT, resolved_inputs=None):
    validate_compilation_traces(workspace, resolved_inputs, LOCAL_SOURCE_FILES, {
        "Bridge": ["Bridge.UInt256BitVec"],
        "Bridge.UInt256BitVec": ["Ethereum.UInt256"],
    })


def validate_compilation_traces(
    workspace, resolved_inputs, source_files, expected_trace_imports, *,
    package="ReferenceSemantics",
    lean_args="#[--tstack=400000]",
    expected_options=["-Dpp.unicode.fun=true"],
):
    workspace_real = workspace.resolve()
    lib_dir = workspace / ".lake/build/lib/lean"
    for mod, source_file in source_files.items():
        rel_stem = mod.replace(".", "/")
        trace_path = _assert_regular_non_symlink(lib_dir / (rel_stem + ".trace"), workspace_real)
        olean_hash_path = _assert_regular_non_symlink(lib_dir / (rel_stem + ".olean.hash"), workspace_real)
        trace = json.loads(trace_path.read_text())
        if trace.get("synthetic") is not False:
            raise RuntimeError(f"synthetic Lake trace not permitted for {mod}")
        expected_o = [olean_hash_path.read_text().strip() + ".olean"]
        if trace.get("outputs", {}).get("o") != expected_o:
            raise RuntimeError(f"Lake trace output hash mismatch for {mod}")

        inputs = trace.get("inputs")
        if not isinstance(inputs, list):
            raise RuntimeError(f"malformed Lake trace inputs for {mod}")
        by_key = {entry[0]: entry[1] for entry in inputs if isinstance(entry, list) and len(entry) == 2}

        lean_entries = [k for k in by_key if isinstance(k, str) and k.endswith(".lean")]
        if len(lean_entries) != 1:
            raise RuntimeError(f"expected exactly one compiled .lean source in trace for {mod}: {lean_entries}")
        compiled_src = pathlib.Path(lean_entries[0]).resolve()
        expected_src = (workspace / source_file).resolve()
        if compiled_src != expected_src:
            raise RuntimeError(
                f"Lake compiled unexpected source for {mod}: compiled={compiled_src}, expected={expected_src}"
            )
        if resolved_inputs is not None and str(compiled_src) != resolved_inputs[mod]["lean_realpath"]:
            raise RuntimeError(f"Lake trace source disagrees with AuditBridge resolved source for {mod}")

        if not any(isinstance(k, str) and PINS["toolchain"]["revision"] in k for k in by_key):
            raise RuntimeError(f"Lake trace missing pinned Lean revision for {mod}")
        if f"Module.name: {mod}" not in by_key:
            raise RuntimeError(f"Lake trace module name mismatch for {mod}")
        if f"Package.id?: (some {package})" not in by_key:
            raise RuntimeError(f"Lake trace package mismatch for {mod}")
        if f"Module.leanArgs: {lean_args}" not in by_key:
            raise RuntimeError(f"Lake trace leanArgs mismatch for {mod}")
        opts = by_key.get("options")
        if expected_options == [] and opts == "00000000000006bb":
            opts = []
        if not isinstance(opts, list) or [o[0] for o in opts if isinstance(o, list) and o] != expected_options:
            raise RuntimeError(f"Lake trace lean options mismatch for {mod}: {opts!r}")

        deps = dict(by_key.get("deps", []))
        imports = deps.get("imports", [])
        # Lake records the empty import set as its empty dependency hash.
        if expected_trace_imports[mod] == [] and imports == "00000000000006bb":
            imports = []
        if not isinstance(imports, list):
            raise RuntimeError(f"malformed Lake trace imports for {mod}")
        imp_entries = [e[0] for e in imports if isinstance(e, list) and e]
        expected_imp_keys = [
            key
            for expected_imp in expected_trace_imports[mod]
            for key in (f"{expected_imp} transitive imports (legacy)", f"{expected_imp}:importAllArts")
        ]
        if imp_entries != expected_imp_keys:
            raise RuntimeError(
                f"Lake trace imports mismatch for {mod}: actual={imp_entries}, expected={expected_imp_keys}"
            )


def validate_level(level, num_universes):
    if not isinstance(level, list) or not level or not isinstance(level[0], str):
        raise RuntimeError(f"malformed universe level: {level!r}")
    tag = level[0]
    if tag == "zero":
        if len(level) != 1:
            raise RuntimeError(f"malformed level zero: {level!r}")
    elif tag == "succ":
        if len(level) != 2:
            raise RuntimeError(f"malformed level succ: {level!r}")
        validate_level(level[1], num_universes)
    elif tag in ("max", "imax"):
        if len(level) != 3:
            raise RuntimeError(f"malformed level {tag}: {level!r}")
        validate_level(level[1], num_universes)
        validate_level(level[2], num_universes)
    elif tag == "param":
        if len(level) != 2 or type(level[1]) is not int or not (0 <= level[1] < num_universes):
            raise RuntimeError(f"invalid or out-of-range universe param: {level!r}")
    else:
        raise RuntimeError(f"forbidden or unknown universe level tag: {tag!r}")


def validate_expr(expr, num_universes, binder_depth=0):
    if not isinstance(expr, list) or not expr or not isinstance(expr[0], str):
        raise RuntimeError(f"malformed serialized expression: {expr!r}")
    tag = expr[0]
    if tag == "bvar":
        if len(expr) != 2 or type(expr[1]) is not int or not (0 <= expr[1] < binder_depth):
            raise RuntimeError(f"unbound or invalid bvar index {expr!r} at depth {binder_depth}")
    elif tag == "sort":
        if len(expr) != 2:
            raise RuntimeError(f"malformed sort: {expr!r}")
        validate_level(expr[1], num_universes)
    elif tag == "const":
        if len(expr) != 3 or not isinstance(expr[1], str) or not expr[1] or not isinstance(expr[2], list):
            raise RuntimeError(f"malformed const: {expr!r}")
        const_name = expr[1]
        if const_name in FORBIDDEN_CONSTS or "._native." in const_name:
            raise RuntimeError(f"forbidden constant referenced in expression: {const_name}")
        for lvl in expr[2]:
            validate_level(lvl, num_universes)
    elif tag == "app":
        if len(expr) != 3:
            raise RuntimeError(f"malformed app: {expr!r}")
        validate_expr(expr[1], num_universes, binder_depth)
        validate_expr(expr[2], num_universes, binder_depth)
    elif tag in ("lam", "forall"):
        if len(expr) != 4 or expr[1] not in VALID_BINDER_INFOS:
            raise RuntimeError(f"malformed {tag}: {expr!r}")
        validate_expr(expr[2], num_universes, binder_depth)
        validate_expr(expr[3], num_universes, binder_depth + 1)
    elif tag == "let":
        if len(expr) != 5 or type(expr[4]) is not bool:
            raise RuntimeError(f"malformed let: {expr!r}")
        validate_expr(expr[1], num_universes, binder_depth)
        validate_expr(expr[2], num_universes, binder_depth)
        validate_expr(expr[3], num_universes, binder_depth + 1)
    elif tag == "nat":
        if len(expr) != 2 or type(expr[1]) is not int or expr[1] < 0:
            raise RuntimeError(f"malformed nat literal: {expr!r}")
    elif tag == "str":
        if len(expr) != 2 or not isinstance(expr[1], str):
            raise RuntimeError(f"malformed str literal: {expr!r}")
    elif tag == "proj":
        if (len(expr) != 4 or not isinstance(expr[1], str) or not expr[1]
                or type(expr[2]) is not int or expr[2] < 0):
            raise RuntimeError(f"malformed proj: {expr!r}")
        validate_expr(expr[3], num_universes, binder_depth)
    else:
        raise RuntimeError(f"forbidden or unknown expression tag: {tag!r}")


def validate_axioms(name, axioms):
    if not isinstance(axioms, list) or not all(isinstance(x, str) and x for x in axioms):
        raise RuntimeError(f"malformed axiom list for {name}: {axioms!r}")
    if len(axioms) != len(set(axioms)):
        raise RuntimeError(f"duplicate axiom in {name}: {axioms!r}")
    if FORBIDDEN_AXIOMS & set(axioms):
        raise RuntimeError(f"forbidden axiom in {name}: {axioms!r}")
    if set(axioms) - STANDARD_AXIOMS:
        raise RuntimeError(f"unauthorized axioms in {name}: {axioms!r}")
    return sorted(axioms)


def validate_build_log(build_text, build_rc):
    if type(build_rc) is not int or build_rc != 0:
        raise RuntimeError(f"bridge build failed with exit code {build_rc!r}")
    if not build_text or not build_text.strip():
        raise RuntimeError("empty build log")
    saw_success = False
    for line in build_text.splitlines():
        if re.search(r"\b(?:Built|Building) (?:Mathlib\.|Batteries\.|Aesop\.|Qq\.|Plausible\.|ProofWidgets\.)", line):
            raise RuntimeError(f"unexpected compilation of a cached dependency: {line}")
        if re.match(r"^(?:error:|.*:\d+:\d+: error:)", line):
            raise RuntimeError(f"build log contains error: {line}")
        if re.search(r"^(?:Build completed successfully|All targets up-to-date)\b", line):
            saw_success = True
    if not saw_success:
        raise RuntimeError("build log lacks Lake success completion marker")


def verify_evidence(
    audit_text,
    build_text,
    *,
    build_rc=0,
    audit_rc=0,
    expected_nonce,
    expected_inputs=None,
    workspace=ROOT,
):
    if expected_inputs is None:
        expected_inputs = expected_resolved_inputs(workspace)
    return verify_inventory_evidence(
        audit_text, build_text, build_rc=build_rc, audit_rc=audit_rc,
        expected_nonce=expected_nonce, expected_inputs=expected_inputs,
        inventory=DECLARATIONS,
    )


def verify_inventory_evidence(
    audit_text, build_text, *, expected_nonce, expected_inputs, inventory,
    build_rc=0, audit_rc=0,
):
    """Validate live audit evidence for a caller's fixed, versioned inventory."""
    verify_policy()
    validate_build_log(build_text, build_rc)
    if type(audit_rc) is not int or audit_rc != 0:
        raise RuntimeError(f"bridge audit failed with exit code {audit_rc!r}")
    if not audit_text or not audit_text.strip():
        raise RuntimeError("empty audit log")
    if not isinstance(expected_nonce, str) or not expected_nonce:
        raise RuntimeError("non-empty audit nonce is required")
    expected_theorems = set(inventory["theorems"])
    expected_defs = set(inventory["definitions"])
    expected_extras = set(inventory["compiler_extras"])

    meta = None
    end_marker = None
    records = {}
    extras = {}
    per_module_consts = {m: 0 for m in inventory['modules']}
    per_module_extras = {m: 0 for m in inventory['modules']}

    for line in audit_text.splitlines():
        if re.match(r"^(?:error:|.*:\d+:\d+: error:)", line):
            raise RuntimeError(f"audit log contains error: {line}")
        if line.startswith("BRIDGE_AUDIT_META "):
            if meta is not None:
                raise RuntimeError("duplicate BRIDGE_AUDIT_META")
            if records or extras or end_marker is not None:
                raise RuntimeError("BRIDGE_AUDIT_META must appear before records")
            meta = json.loads(line.split("BRIDGE_AUDIT_META ", 1)[1])
            if not isinstance(meta, dict):
                raise RuntimeError("malformed BRIDGE_AUDIT_META")
            expected_meta_keys = {
                "lean_version", "lean_githash", "nonce",
                "local_modules", "direct_imports", "resolved_inputs", "modules",
            }
            if set(meta) != expected_meta_keys:
                raise RuntimeError(f"unexpected BRIDGE_AUDIT_META fields: {sorted(meta)}")
            if meta["lean_githash"] != PINS["toolchain"]["revision"]:
                raise RuntimeError(f"unexpected Lean revision in audit: {meta['lean_githash']}")
            if meta["nonce"] != expected_nonce:
                raise RuntimeError("audit nonce mismatch (possible stale replay)")
            if meta["local_modules"] != inventory['modules']:
                raise RuntimeError(
                    f"unexpected local module inventory: actual={meta['local_modules']!r}, "
                    f"expected={inventory['modules']!r}"
                )
            if meta["direct_imports"] != inventory['direct_imports']:
                raise RuntimeError(
                    f"unexpected direct imports: actual={meta['direct_imports']!r}, "
                    f"expected={inventory['direct_imports']!r}"
                )
            if meta["resolved_inputs"] != expected_inputs:
                raise RuntimeError(
                    "resolved compilation inputs (canonical source/olean paths or SHA-256s) mismatch"
                )
            if not isinstance(meta["modules"], dict) or set(meta["modules"]) != set(inventory['modules']):
                raise RuntimeError(f"unexpected audited module set: {meta['modules']!r}")
            for mod_name, counts in meta["modules"].items():
                if (not isinstance(counts, dict)
                        or set(counts) != {"const_count", "extra_count"}
                        or type(counts["const_count"]) is not int or counts["const_count"] < 0
                        or type(counts["extra_count"]) is not int or counts["extra_count"] < 0):
                    raise RuntimeError(f"malformed module counts for {mod_name}: {counts!r}")
        elif line.startswith("BRIDGE_AUDIT "):
            if meta is None or end_marker is not None:
                raise RuntimeError("BRIDGE_AUDIT record outside META..END envelope")
            row = json.loads(line.split("BRIDGE_AUDIT ", 1)[1])
            if not isinstance(row, dict) or "name" not in row or "kind" not in row:
                raise RuntimeError("malformed BRIDGE_AUDIT row")
            name = row["name"]
            mod = row.get("module")
            if not isinstance(name, str) or not name or mod not in per_module_consts:
                raise RuntimeError(f"unexpected declaration or module: {row!r}")
            if name in records or name in extras:
                raise RuntimeError(f"duplicate declaration in audit: {name}")
            kind = row["kind"]
            if kind not in ("theorem", "definition"):
                raise RuntimeError(f"forbidden declaration kind {kind!r} for {name}")
            universes = row.get("universes")
            if type(universes) is not int or universes < 0:
                raise RuntimeError(f"invalid universe count for {name}: {universes!r}")
            required_keys = {"module", "name", "kind", "universes", "type", "axioms"}
            if kind == "definition":
                required_keys.add("value")
            if set(row) != required_keys:
                raise RuntimeError(f"malformed record keys for {name}: {sorted(row)}")
            validate_expr(row["type"], universes, 0)
            axioms = validate_axioms(name, row["axioms"])
            if name in REQUIRED_TYPES and row["type"] != REQUIRED_TYPES[name]:
                raise RuntimeError(f"required statement structure mismatch for {name}")
            digest = {
                "module": mod,
                "kind": kind,
                "type_sha256": canonical_digest([universes, row["type"]]),
                "axioms": axioms,
                "hard_gated": True,
            }
            if kind == "definition":
                validate_expr(row["value"], universes, 0)
                if name in REQUIRED_VALUES and row["value"] != REQUIRED_VALUES[name]:
                    raise RuntimeError(f"required definition value mismatch for {name}")
                digest["value_sha256"] = canonical_digest(row["value"])
            records[name] = digest
            per_module_consts[mod] += 1
        elif line.startswith("BRIDGE_AUDIT_EXTRA "):
            if meta is None or end_marker is not None:
                raise RuntimeError("BRIDGE_AUDIT_EXTRA outside META..END envelope")
            row = json.loads(line.split("BRIDGE_AUDIT_EXTRA ", 1)[1])
            if (not isinstance(row, dict)
                    or set(row) != {"module", "name", "in_env", "axioms"}
                    or row["module"] not in per_module_extras
                    or not isinstance(row["name"], str) or not row["name"]
                    or row["in_env"] is not False):
                raise RuntimeError(f"malformed BRIDGE_AUDIT_EXTRA row: {row!r}")
            name = row["name"]
            if name in extras or name in records:
                raise RuntimeError(f"duplicate extra declaration in audit: {name}")
            axioms = validate_axioms(name, row["axioms"])
            extras[name] = {
                "module": row["module"],
                "kind": "compiler_extra",
                "in_env": False,
                "axioms": axioms,
                "hard_gated": True,
            }
            per_module_extras[row["module"]] += 1
        elif line.startswith("BRIDGE_AUDIT_END "):
            if meta is None or end_marker is not None:
                raise RuntimeError("unexpected BRIDGE_AUDIT_END")
            end_marker = json.loads(line.split("BRIDGE_AUDIT_END ", 1)[1])
            if (not isinstance(end_marker, dict)
                    or set(end_marker) != {"total_consts", "total_extras"}
                    or type(end_marker["total_consts"]) is not int
                    or type(end_marker["total_extras"]) is not int):
                raise RuntimeError(f"malformed BRIDGE_AUDIT_END: {end_marker!r}")

    if meta is None or end_marker is None:
        raise RuntimeError("incomplete audit transcript (missing META or END marker)")
    for mod_name, counts in meta["modules"].items():
        if per_module_consts[mod_name] != counts["const_count"]:
            raise RuntimeError(f"constant count mismatch for {mod_name}")
        if per_module_extras[mod_name] != counts["extra_count"]:
            raise RuntimeError(f"extra constant count mismatch for {mod_name}")
    if len(records) != end_marker["total_consts"] or len(extras) != end_marker["total_extras"]:
        raise RuntimeError("total declaration count mismatch with BRIDGE_AUDIT_END")

    actual_theorems = {n for n, r in records.items() if r["kind"] == "theorem"}
    actual_defs = {n for n, r in records.items() if r["kind"] == "definition"}
    if actual_theorems != expected_theorems:
        raise RuntimeError(
            f"elaborated theorem set mismatch: missing={sorted(expected_theorems - actual_theorems)}, "
            f"extra={sorted(actual_theorems - expected_theorems)}"
        )
    if actual_defs != expected_defs:
        raise RuntimeError(
            f"elaborated definition set mismatch: missing={sorted(expected_defs - actual_defs)}, "
            f"extra={sorted(actual_defs - expected_defs)}"
        )
    if set(extras) != expected_extras:
        raise RuntimeError(
            f"compiler-generated extra set mismatch: missing={sorted(expected_extras - set(extras))}, "
            f"extra={sorted(set(extras) - expected_extras)}"
        )
    return {**records, **extras}, meta


def run_live_verification(workspace=ROOT, *, write_receipts=True, check_isolation=True):
    workspace = pathlib.Path(workspace)
    verify_policy()
    validate_lake_config(workspace)
    validate_local_module_inventory(workspace, check_oleans=False)

    logs_dir = workspace / "receipts/logs/step2a"
    logs_dir.mkdir(parents=True, exist_ok=True)
    toolchain = workspace / ".toolchains/toolchains/leanprover--lean4---v4.36.0"
    version = subprocess.check_output([str(toolchain / "bin/lean"), "--version"], text=True).strip()
    if PINS["toolchain"]["revision"] not in version:
        raise RuntimeError(f"wrong Lean toolchain: {version}")

    monitored = list(SOURCE_FILES) + [
        "lakefile.toml", "lake-manifest.json", "lean-toolchain",
        "scripts/AuditBridge.lean", "audit/axiom-policy.json", "audit/step2a-declarations.json",
    ]
    pre_hashes = {rel: sha((workspace / rel).read_bytes()) for rel in monitored}

    env = {k: v for k, v in os.environ.items() if not k.startswith("MATHLIB_CACHE_")}
    env["PATH"] = f"{toolchain / 'bin'}:{env.get('PATH', '')}"
    env["ELAN_HOME"] = str(workspace / ".toolchains")
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    env["MATHLIB_CACHE_DIR"] = str(workspace / ".cache/mathlib")

    build_log = logs_dir / "bridge-build.log"
    build_proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts/budget_run.py"),
         "lake", "--no-cache", "build", "Bridge"],
        cwd=workspace, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    build_log.write_text(build_proc.stdout)

    validate_local_module_inventory(workspace, check_oleans=True)

    nonce = secrets.token_hex(16)
    audit_env = dict(env, BRIDGE_AUDIT_NONCE=nonce)
    audit_log = logs_dir / "bridge-audit.log"
    audit_proc = subprocess.run(
        ["lake", "env", "lean", "scripts/AuditBridge.lean"],
        cwd=workspace, env=audit_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    audit_log.write_text(audit_proc.stdout)

    post_hashes = {rel: sha((workspace / rel).read_bytes()) for rel in monitored}
    if post_hashes != pre_hashes:
        raise RuntimeError("source or audit inputs changed during verification")

    expected_inputs = expected_resolved_inputs(workspace)
    all_records, meta = verify_evidence(
        audit_proc.stdout,
        build_proc.stdout,
        build_rc=build_proc.returncode,
        audit_rc=audit_proc.returncode,
        expected_nonce=nonce,
        expected_inputs=expected_inputs,
        workspace=workspace,
    )
    validate_lake_traces(workspace, meta["resolved_inputs"])

    deps = verify_dependencies(workspace)
    verify_source_tree(workspace)
    archives = verify_archives()
    allocated_bytes = check_space()

    iso_count, iso_sha = None, None
    if check_isolation:
        before_iso = json.loads((RECEIPTS / "isolation-before.json").read_text())
        current_iso = isolation()
        if (current_iso["count"] != before_iso["count"]
                or current_iso["sha256"] != before_iso["sha256"]):
            raise RuntimeError("original Lean 4.37.1 environment files changed")
        iso_count, iso_sha = current_iso["count"], current_iso["sha256"]

    theorems = [r for r in all_records.values() if r["kind"] == "theorem"]
    defs = [r for r in all_records.values() if r["kind"] == "definition"]
    extras = [r for r in all_records.values() if r["kind"] == "compiler_extra"]
    portable_inputs = {
        mod: {
            "source_path": LOCAL_SOURCE_FILES[mod],
            "source_sha256": expected_inputs[mod]["lean_sha256"],
            "olean_path": ".lake/build/lib/lean/" + mod.replace(".", "/") + ".olean",
            "olean_sha256": expected_inputs[mod]["olean_sha256"],
        }
        for mod in EXPECTED_MODULES
    }
    summary = {
        "status": "pass",
        "step": "2A",
        "baseline_commit": "71d0163e6c10daf56d4b246dc4feacf823799236",
        "toolchain": version,
        "manifest_sha256": deps["manifest_sha256"],
        "lakefile_sha256": pre_hashes["lakefile.toml"],
        "local_modules": EXPECTED_MODULES,
        "direct_imports": EXPECTED_IMPORTS,
        "resolved_inputs": portable_inputs,
        "declarations": len(theorems) + len(defs),
        "hard_gated_theorems": len(theorems),
        "hard_gated_definitions": len(defs),
        "compiler_generated_extras": len(extras),
        "observational_theorems": 0,
        "allowed_axioms": sorted(STANDARD_AXIOMS),
        "required_statements_verified": sorted(REQUIRED_TYPES),
        "required_definitions_verified": sorted(REQUIRED_VALUES),
        "original_4371_files_count": iso_count,
        "original_4371_files_sha256": iso_sha,
        "cache_objects": len(archives),
        "disk_budget_bytes": BUDGET,
        "allocated_bytes": allocated_bytes,
        "audit_log_sha256": sha(audit_log.read_bytes()),
        "build_log_sha256": sha(build_log.read_bytes()),
    }
    if write_receipts:
        (RECEIPTS / "step2a-bridge-audit.json").write_text(json.dumps(all_records, indent=2, sort_keys=True) + "\n")
        (RECEIPTS / "step2a-validation.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary, all_records


def main():
    if len(sys.argv) != 1:
        raise SystemExit("usage: verify_bridge_audit.py (runs fresh build and live audit; external logs are not accepted)")
    summary, _ = run_live_verification(ROOT, write_receipts=True, check_isolation=True)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
