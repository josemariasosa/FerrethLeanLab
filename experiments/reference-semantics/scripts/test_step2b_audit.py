#!/usr/bin/env python3
"""Regression controls for the versioned Step 2B execution audit."""
import copy
import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from test_bridge_audit import make_isolated_workspace
from verify_audit import canonical_digest
from verify_bridge_audit import (
    resolve_inputs, validate_compilation_traces, verify_evidence, verify_inventory_evidence,
)
from verify_step2b_audit import (
    ARTIFACT_MODULE, CONFIG, INVENTORY_PATH, ROOT, UPSTREAM_MODULES, UPSTREAM_NAMES,
    artifact_binding, check_records, run_live_verification, upstream_evidence, validate_inventory,
)


def make_step2b_workspace(tmp):
    workspace = make_isolated_workspace(tmp)
    shutil.copyfile(ROOT / CONFIG, workspace / CONFIG)
    shutil.copytree(ROOT / "SourceSemantics", workspace / "SourceSemantics")
    (workspace / "receipts").mkdir()
    for path in (ROOT / "receipts").glob("*.json"):
        shutil.copyfile(path, workspace / "receipts" / path.name)
    return workspace


class Step2BAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inventory = json.loads((ROOT / INVENTORY_PATH).read_text())
        logs = ROOT / "receipts/logs/step2b"
        cls.audit = (logs / "audit.log").read_text()
        cls.build = (logs / "build.log").read_text()
        cls.nonce = next(json.loads(line.split(" ", 1)[1])["nonce"]
                         for line in cls.audit.splitlines()
                         if line.startswith("BRIDGE_AUDIT_META "))
        cls.inputs = resolve_inputs(ROOT, cls.inventory["local_source_files"])
        cls.evm_root = ROOT / ".lake/packages/evmlean"
        cls.upstream_inputs = resolve_inputs(
            cls.evm_root, {m: m.replace(".", "/") + ".lean" for m in UPSTREAM_MODULES},
        )

    def verify(self, audit):
        records, _ = verify_inventory_evidence(
            audit, self.build, expected_nonce=self.nonce, expected_inputs=self.inputs,
            inventory=self.inventory,
        )
        check_records(records, self.inventory)
        return records

    def change_theorem(self, field, value):
        lines = []
        for line in self.audit.splitlines():
            if line.startswith("BRIDGE_AUDIT "):
                row = json.loads(line.split(" ", 1)[1])
                if row["name"] == "FerrethLeanLab.SourceSemantics.a0_not_step":
                    row[field] = value
                    line = "BRIDGE_AUDIT " + json.dumps(row)
            lines.append(line)
        return "\n".join(lines)

    def test_live_records_match_fixed_step2b_inventory(self):
        self.assertEqual(len(self.verify(self.audit)), 21)

    def test_step2a_gate_rejects_expanded_module_inventory(self):
        with self.assertRaisesRegex(RuntimeError, "unexpected local module inventory"):
            verify_evidence(self.audit, self.build, expected_nonce=self.nonce)

    def test_weakened_execution_statement_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "canonical declaration or axiom inventory differs"):
            self.verify(self.change_theorem("type", ["const", "True", []]))

    def test_forbidden_axiom_rejected(self):
        for axiom in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "unapproved"):
            with self.subTest(axiom=axiom):
                with self.assertRaisesRegex(RuntimeError, "forbidden axiom|unauthorized axioms"):
                    self.verify(self.change_theorem("axioms", [axiom]))

    def test_wrong_artifact_byte_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = pathlib.Path(tmp)
            source = workspace / ARTIFACT_MODULE
            source.parent.mkdir()
            source.write_text((ROOT / ARTIFACT_MODULE).read_text().replace("0x19", "0x18"))
            with self.assertRaisesRegex(RuntimeError, "bytecode differs"):
                artifact_binding(workspace)

    def test_unexpected_unimported_local_source_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            (workspace / "SourceSemantics/Unused.lean").write_text("def unused : Nat := 0\n")
            with self.assertRaisesRegex(RuntimeError, "unexpected SourceSemantics source inventory"):
                validate_inventory(workspace, self.inventory, check_oleans=False)

    def test_real_sorry_in_execution_theorem_rejected(self):
        # Exercise Lean and the live gate against an actual compiled admission.
        # Only the disposable workspace is mutated.
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            source = workspace / "SourceSemantics/Not.lean"
            text = source.read_text()
            start = text.index("  have hdecode")
            end = text.index("\n/-- The actual successful result", start)
            source.write_text(text[:start] + "  sorry\n" + text[end:])
            with self.assertRaisesRegex(RuntimeError, "forbidden axiom"):
                run_live_verification(workspace, write_receipts=False)


    def change_upstream_row(self, tag, identifier, transform):
        lines = []
        key = "module" if tag == "STEP2B_UPSTREAM_INPUT" else "name"
        for line in self.audit.splitlines():
            if line.startswith(tag + " "):
                row = json.loads(line.split(" ", 1)[1])
                if row[key] == identifier:
                    line = tag + " " + json.dumps(transform(row))
            lines.append(line)
        return "\n".join(lines)

    def verify_upstream(self, audit):
        return upstream_evidence(audit, self.upstream_inputs, self.evm_root)

    def test_live_upstream_records_match_fixed_inventory(self):
        self.assertEqual(
            self.verify_upstream(self.audit), self.inventory["expected_upstream_records"],
        )

    def test_upstream_record_schemas_are_closed(self):
        for tag, identifier, key in (
            ("STEP2B_UPSTREAM_AXIOMS", "Ethereum.EVM.Xstep", "type"),
            ("STEP2B_UPSTREAM_INPUT", "Ethereum.Theory.OpcodeLemmas", "direct_imports"),
        ):
            for transform in (
                lambda row: {**row, "evil_extra_key": "injected"},
                lambda row: {k: v for k, v in row.items() if k != key},
                lambda row: [row],
            ):
                with self.subTest(tag=tag, transform=transform):
                    audit = self.change_upstream_row(tag, identifier, transform)
                    with self.assertRaisesRegex(RuntimeError, "malformed upstream (axiom|input) record keys"):
                        self.verify_upstream(audit)

    def test_duplicate_upstream_json_fields_rejected(self):
        for tag, field, value in (
            ("STEP2B_UPSTREAM_AXIOMS ", "universes", "true"),
            ("STEP2B_UPSTREAM_INPUT ", "direct_imports", '["Init.SpoofedModule"]'),
        ):
            with self.subTest(tag=tag):
                lines = self.audit.splitlines()
                index = next(i for i, line in enumerate(lines) if line.startswith(tag))
                payload = lines[index][len(tag):]
                lines[index] = tag + "{" + json.dumps(field) + ": " + value + ", " + payload[1:]
                with self.assertRaisesRegex(RuntimeError, "duplicate upstream evidence JSON field"):
                    self.verify_upstream("\n".join(lines))

    def test_upstream_universe_counts_rejected(self):
        for universes in (True, -1, "0", 0.0):
            with self.subTest(universes=universes):
                audit = self.change_upstream_row(
                    "STEP2B_UPSTREAM_AXIOMS", "Ethereum.EVM.Xstep",
                    lambda row: {**row, "universes": universes},
                )
                with self.assertRaisesRegex(RuntimeError, "invalid upstream universe count"):
                    self.verify_upstream(audit)

    def test_all_upstream_signatures_are_pinned(self):
        for name in UPSTREAM_NAMES:
            with self.subTest(name=name):
                audit = self.change_upstream_row(
                    "STEP2B_UPSTREAM_AXIOMS", name,
                    lambda row: {**row, "type": ["const", "True", []]},
                )
                with self.assertRaisesRegex(RuntimeError, "canonical upstream declaration or axiom inventory differs"):
                    self.verify_upstream(audit)

    def test_upstream_axiom_policy_and_pinned_inventory(self):
        for axioms, reason in (
            (["sorryAx"], "forbidden axiom"),
            (["unapproved"], "unauthorized axioms"),
            ([], "canonical upstream declaration or axiom inventory differs"),
        ):
            with self.subTest(axioms=axioms):
                audit = self.change_upstream_row(
                    "STEP2B_UPSTREAM_AXIOMS", "Ethereum.EVM.Xstep",
                    lambda row: {**row, "axioms": axioms},
                )
                with self.assertRaisesRegex(RuntimeError, reason):
                    self.verify_upstream(audit)

    def test_upstream_direct_imports_are_exact(self):
        mod = "Ethereum.Theory.OpcodeLemmas"
        direct = self.inventory["upstream_direct_imports"][mod]
        for imports, reason in (
            (direct + ["Init.SpoofedModule"], "upstream direct import inventory mismatch"),
            (direct[1:], "upstream direct import inventory mismatch"),
            (list(reversed(direct)), "upstream direct import inventory mismatch"),
            (direct + [None], "malformed upstream direct imports"),
            ("Init", "malformed upstream direct imports"),
        ):
            with self.subTest(imports=imports):
                audit = self.change_upstream_row(
                    "STEP2B_UPSTREAM_INPUT", mod,
                    lambda row: {**row, "direct_imports": imports},
                )
                with self.assertRaisesRegex(RuntimeError, reason):
                    self.verify_upstream(audit)

    def test_upstream_records_must_follow_end_marker(self):
        lines = self.audit.splitlines()
        for tag in ("STEP2B_UPSTREAM_INPUT ", "STEP2B_UPSTREAM_AXIOMS "):
            with self.subTest(tag=tag):
                row = next(line for line in lines if line.startswith(tag))
                misplaced = lines.copy()
                misplaced.remove(row)
                end = next(i for i, line in enumerate(misplaced) if line.startswith("BRIDGE_AUDIT_END "))
                misplaced.insert(end, row)
                with self.assertRaisesRegex(RuntimeError, "upstream evidence must follow BRIDGE_AUDIT_END"):
                    self.verify_upstream("\n".join(misplaced))
        missing_end = "\n".join(line for line in lines if not line.startswith("BRIDGE_AUDIT_END "))
        with self.assertRaisesRegex(RuntimeError, "upstream evidence must follow BRIDGE_AUDIT_END"):
            self.verify_upstream(missing_end)

    def test_overwrite_of_accepted_step2a_record_rejected(self):
        inv = copy.deepcopy(self.inventory)
        records = self.verify(self.audit)
        name = "FerrethLeanLab.Bridge.UInt256BitVec.toBitVec_lnot"
        records[name]["type_sha256"] = "0" * 64
        inv["expected_new_records"][name] = records[name]
        with self.assertRaisesRegex(RuntimeError, "overlaps accepted Step 2A records"):
            check_records(records, inv)

    def test_modified_caller_policy_rejected(self):
        inv = copy.deepcopy(self.inventory)
        name = "FerrethLeanLab.SourceSemantics.a0_not_step"
        records = self.verify(self.audit)
        records[name]["type_sha256"] = "0" * 64
        inv["expected_new_records"][name] = records[name]
        with self.assertRaisesRegex(RuntimeError, "Step 2B policy differs from canonical inventory"):
            check_records(records, inv)

    def test_e2e_workspace_policy_rewrite_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            source = workspace / "SourceSemantics/Not.lean"
            source.write_text(
                "import Ethereum.Theory.OpcodeLemmas\nimport Bridge\n"
                "import SourceSemantics.A0NotArtifact\n"
                "namespace FerrethLeanLab.SourceSemantics\n"
                "theorem a0_not_step : True := True.intro\n"
                "end FerrethLeanLab.SourceSemantics\n"
            )
            inv = copy.deepcopy(self.inventory)
            name = "FerrethLeanLab.SourceSemantics.a0_not_step"
            removed = {
                "FerrethLeanLab.SourceSemantics.a0_not_decode",
                "FerrethLeanLab.SourceSemantics.a0_not_step_bitvec",
                "FerrethLeanLab.SourceSemantics.a0_not_step_negative_control",
            }
            inv["theorems"] = [n for n in inv["theorems"] if n not in removed]
            for n in removed:
                del inv["expected_new_records"][n]
            inv["expected_new_records"][name]["type_sha256"] = canonical_digest(
                [0, ["const", "True", []]],
            )
            inv["expected_new_records"][name]["axioms"] = []
            (workspace / INVENTORY_PATH).write_text(json.dumps(inv))
            with self.assertRaisesRegex(RuntimeError, "workspace Step 2B inventory differs from canonical inventory"):
                run_live_verification(workspace, write_receipts=False)
            self.assertFalse((workspace / "receipts/logs/step2b/build.log").exists())

    def test_e2e_workspace_audit_emitter_rewrite_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            emitter = workspace / "scripts/AuditStep2BInputs.lean"
            emitter.write_text(emitter.read_text() + "\n-- workspace-controlled audit input\n")
            with self.assertRaisesRegex(RuntimeError, "workspace Step 2B audit input differs from trusted copy"):
                run_live_verification(workspace, write_receipts=False)
            self.assertFalse((workspace / "receipts/logs/step2b/build.log").exists())

    def test_e2e_clean_workspace_passes(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            summary, records = run_live_verification(workspace, write_receipts=False)
            self.assertEqual(summary["status"], "pass")
            self.assertEqual(records, self.verify(self.audit))
            self.assertEqual(len(records), 21)
            self.assertEqual(summary["accepted_step2a_records_matched"], 15)
            self.assertEqual(summary["upstream_axioms"], self.inventory["expected_upstream_records"])
            self.assertEqual(summary["upstream_package_root"], ".lake/packages/evmlean")
            for mod, inputs in summary["upstream_resolved_inputs"].items():
                self.assertEqual(inputs["lean_path"], mod.replace(".", "/") + ".lean")
                self.assertEqual(inputs["olean_path"], ".lake/build/lib/lean/" + mod.replace(".", "/") + ".olean")

    def test_e2e_stray_compiled_root_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            stray = workspace / ".lake/build/lib/lean/SourceSemantics.olean"
            stray.parent.mkdir(parents=True)
            stray.write_bytes(b"stray compiled root")
            with self.assertRaisesRegex(RuntimeError, "unexpected compiled SourceSemantics root module"):
                run_live_verification(workspace, write_receipts=False)
            # Also reject dangling symlinks at the same path.
            stray.unlink()
            stray.symlink_to(pathlib.Path(tmp) / "missing.olean")
            with self.assertRaisesRegex(RuntimeError, "unexpected compiled SourceSemantics root module"):
                run_live_verification(workspace, write_receipts=False)

    def test_e2e_unexpected_imported_local_module_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            (workspace / "SourceSemantics/Sneaky.lean").write_text("axiom sneaky_false : False\n")
            source = workspace / "SourceSemantics/Not.lean"
            source.write_text("import SourceSemantics.Sneaky\n" + source.read_text())
            with self.assertRaisesRegex(RuntimeError, "unexpected SourceSemantics source inventory"):
                run_live_verification(workspace, write_receipts=False)

    def test_e2e_srcdir_redirection_rejected_by_configuration_and_trace(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            shutil.copytree(workspace / "SourceSemantics", workspace / "alt_src/SourceSemantics")
            config = workspace / CONFIG
            config.write_text(config.read_text().replace(
                'name = "SourceSemantics"\n', 'name = "SourceSemantics"\nsrcDir = "alt_src"\n',
            ))
            with self.assertRaisesRegex(RuntimeError, "unexpected Step 2B Lake configuration"):
                run_live_verification(workspace, write_receipts=False)
            # With the configuration gate bypassed, Lake still records the actual
            # alternate tree in its compilation traces.
            toolchain = workspace / ".toolchains/toolchains/leanprover--lean4---v4.36.0/bin"
            env = dict(os.environ, PATH=f"{toolchain}:{os.environ.get('PATH', '')}",
                       ELAN_HOME=str(workspace / ".toolchains"),
                       MATHLIB_NO_CACHE_ON_UPDATE="1",
                       MATHLIB_CACHE_DIR=str(workspace / ".cache/mathlib"))
            build = subprocess.run(
                ["lake", "-f", CONFIG, "--no-cache", "build", "SourceSemantics"],
                cwd=workspace, env=env, text=True, capture_output=True,
            )
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
            with self.assertRaisesRegex(RuntimeError, "Lake compiled unexpected source for SourceSemantics"):
                validate_compilation_traces(
                    workspace, None, self.inventory["local_source_files"], self.inventory["trace_imports"],
                )

    def test_e2e_symlinked_source_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            source = workspace / "SourceSemantics/Not.lean"
            outside = pathlib.Path(tmp) / "outside.lean"
            shutil.copyfile(source, outside)
            source.unlink()
            source.symlink_to(outside)
            with self.assertRaisesRegex(RuntimeError, "symlink not permitted.*SourceSemantics/Not.lean"):
                run_live_verification(workspace, write_receipts=False)

    def test_e2e_top_level_source_module_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            (workspace / "SourceSemantics.lean").write_text("import SourceSemantics.Not\n")
            with self.assertRaisesRegex(RuntimeError, "unexpected top-level .lean files"):
                run_live_verification(workspace, write_receipts=False)

    def test_e2e_annotated_extra_theorem_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            source = workspace / "SourceSemantics/Not.lean"
            end = "end FerrethLeanLab.SourceSemantics"
            source.write_text(source.read_text().replace(
                end, "@[simp] theorem defensive_probe : True := True.intro\n\n" + end,
            ))
            with self.assertRaisesRegex(RuntimeError, "elaborated theorem set mismatch:.*defensive_probe"):
                run_live_verification(workspace, write_receipts=False)
            audit = (workspace / "receipts/logs/step2b/audit.log").read_text()
            names = {json.loads(line.split(" ", 1)[1])["name"]
                     for line in audit.splitlines() if line.startswith("BRIDGE_AUDIT ")}
            self.assertIn("FerrethLeanLab.SourceSemantics.defensive_probe", names)
            self.assertIn("FerrethLeanLab.SourceSemantics.defensive_probe._simp_1", names)

    def test_e2e_native_decide_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            workspace = make_step2b_workspace(tmp)
            source = workspace / "SourceSemantics/Not.lean"
            source.write_text(source.read_text().replace("  rfl\n", "  native_decide\n", 1))
            with self.assertRaisesRegex(RuntimeError, "unauthorized axioms|forbidden axiom"):
                run_live_verification(workspace, write_receipts=False)
            audit = (workspace / "receipts/logs/step2b/audit.log").read_text()
            row = next(json.loads(line.split(" ", 1)[1])
                       for line in audit.splitlines() if line.startswith("BRIDGE_AUDIT ")
                       and json.loads(line.split(" ", 1)[1])["name"]
                       == "FerrethLeanLab.SourceSemantics.a0_not_decode")
            self.assertTrue(any("._native." in axiom for axiom in row["axioms"]))


if __name__ == "__main__":
    unittest.main()
