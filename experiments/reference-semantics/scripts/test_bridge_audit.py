#!/usr/bin/env python3
"""Fail-closed unit and end-to-end regression tests for Step 2A audit enforcement."""
import copy
import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from verify_bridge_audit import (
    PREFIX,
    ROOT,
    STEP2A_LOGS,
    expected_resolved_inputs,
    run_live_verification,
    validate_lake_traces,
    verify_evidence,
)


def make_isolated_workspace(base_dir):
    """Create a minimal isolated workspace sharing pinned read-only packages and toolchain."""
    ws = pathlib.Path(base_dir) / "ws"
    ws.mkdir()
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "PROVENANCE.json", "Bridge.lean", "AuditCommon.lean", "ReferenceSemantics.lean"):
        shutil.copyfile(ROOT / name, ws / name)
    shutil.copytree(ROOT / "Bridge", ws / "Bridge")
    shutil.copytree(ROOT / "audit", ws / "audit")
    shutil.copytree(ROOT / "scripts", ws / "scripts")
    for linked in (".toolchains", ".cache", "vendor"):
        os.symlink(ROOT / linked, ws / linked)
    (ws / ".lake").mkdir()
    os.symlink(ROOT / ".lake/packages", ws / ".lake/packages")
    return ws


class BridgeAuditUnitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.build_text = (STEP2A_LOGS / "bridge-build.log").read_text()
        cls.audit_text = (STEP2A_LOGS / "bridge-audit.log").read_text()
        cls.meta = None
        cls.consts = []
        cls.extras = []
        cls.end = None
        for line in cls.audit_text.splitlines():
            if line.startswith("BRIDGE_AUDIT_META "):
                cls.meta = json.loads(line.split("BRIDGE_AUDIT_META ", 1)[1])
            elif line.startswith("BRIDGE_AUDIT "):
                cls.consts.append(json.loads(line.split("BRIDGE_AUDIT ", 1)[1]))
            elif line.startswith("BRIDGE_AUDIT_EXTRA "):
                cls.extras.append(json.loads(line.split("BRIDGE_AUDIT_EXTRA ", 1)[1]))
            elif line.startswith("BRIDGE_AUDIT_END "):
                cls.end = json.loads(line.split("BRIDGE_AUDIT_END ", 1)[1])
        assert cls.meta is not None and cls.end is not None
        cls.nonce = cls.meta["nonce"]
        cls.expected_inputs = expected_resolved_inputs(ROOT)

    def render(self, *, meta=None, consts=None, extras=None, end=None, extra_lines=()):
        m = self.meta if meta is None else meta
        cs = self.consts if consts is None else consts
        es = self.extras if extras is None else extras
        en = self.end if end is None else end
        lines = []
        if m is not False:
            lines.append("BRIDGE_AUDIT_META " + json.dumps(m))
        for r in cs:
            lines.append("BRIDGE_AUDIT " + json.dumps(r))
        for r in es:
            lines.append("BRIDGE_AUDIT_EXTRA " + json.dumps(r))
        if en is not False:
            lines.append("BRIDGE_AUDIT_END " + json.dumps(en))
        lines.extend(extra_lines)
        return "\n".join(lines)

    def run_gate(self, audit_text=None, build_text=None, **kwargs):
        return verify_evidence(
            self.audit_text if audit_text is None else audit_text,
            self.build_text if build_text is None else build_text,
            expected_nonce=kwargs.pop("expected_nonce", self.nonce),
            expected_inputs=kwargs.pop("expected_inputs", self.expected_inputs),
            **kwargs,
        )

    def test_valid_evidence_passes(self):
        recs, _ = self.run_gate()
        self.assertEqual(len(recs), 15)

    # --- Strict AST, expression, and statement validation ---

    def test_null_definition_value_rejected(self):
        cs = copy.deepcopy(self.consts)
        next(r for r in cs if r["name"] == PREFIX + "toBitVec")["value"] = None
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(consts=cs))

    def test_unknown_expr_tag_rejected(self):
        for field, target in (("type", "uint256_size_eq_pow"), ("value", "toBitVec")):
            cs = copy.deepcopy(self.consts)
            next(r for r in cs if r["name"] == PREFIX + target)[field] = ["bogus", "x"]
            with self.assertRaises(RuntimeError):
                self.run_gate(self.render(consts=cs))

    def test_unbound_bvar_rejected(self):
        for bad in (
            ["bvar", 0],
            ["forall", "Lean.BinderInfo.default", ["const", "Nat", []], ["bvar", 1]],
        ):
            cs = copy.deepcopy(self.consts)
            next(r for r in cs if r["name"] == PREFIX + "uint256_size_eq_pow")["type"] = bad
            with self.assertRaises(RuntimeError):
                self.run_gate(self.render(consts=cs))

    def test_definition_value_referencing_sorryAx_rejected(self):
        cs = copy.deepcopy(self.consts)
        next(r for r in cs if r["name"] == PREFIX + "toBitVec")["value"] = [
            "const", "sorryAx", [["zero"]]
        ]
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(consts=cs))

    def test_replaced_or_weakened_lnot_rejected(self):
        lnot_x = ["app", ["const", "Ethereum.UInt256.lnot", []], ["bvar", 0]]
        taut = [
            "forall", "Lean.BinderInfo.default", ["const", "Ethereum.UInt256", []],
            ["app", ["app", ["app", ["const", "Eq", [["succ", ["zero"]]]],
                             ["const", "Ethereum.UInt256", []]], lnot_x], lnot_x],
        ]
        for bad in (["const", "Ethereum.UInt256.lnot", []], taut):
            cs = copy.deepcopy(self.consts)
            next(r for r in cs if r["name"] == PREFIX + "toBitVec_lnot")["type"] = bad
            with self.assertRaises(RuntimeError):
                self.run_gate(self.render(consts=cs))

    def test_altered_conversion_definition_value_rejected(self):
        cs = copy.deepcopy(self.consts)
        zero_fn = [
            "lam", "Lean.BinderInfo.default", ["const", "Ethereum.UInt256", []],
            ["app", ["app", ["const", "BitVec.ofNat", []], ["nat", 256]], ["nat", 0]],
        ]
        next(r for r in cs if r["name"] == PREFIX + "toBitVec")["value"] = zero_fn
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(consts=cs))

    def test_mvar_fvar_level_and_universe_checks(self):
        for bad_type in (
            ["mvar", "m"], ["fvar", "f"],
            ["sort", ["unbound-level", "u"]], ["sort", ["param", 0]],
        ):
            cs = copy.deepcopy(self.consts)
            next(r for r in cs if r["name"] == PREFIX + "uint256_size_eq_pow")["type"] = bad_type
            with self.assertRaises(RuntimeError):
                self.run_gate(self.render(consts=cs))
        for bad_u in (True, -1):
            cs = copy.deepcopy(self.consts)
            cs[0]["universes"] = bad_u
            with self.assertRaises(RuntimeError):
                self.run_gate(self.render(consts=cs))

    # --- Declaration, module, import, and axiom coverage ---

    def test_unexpected_local_module_or_import_in_meta_rejected(self):
        m1 = copy.deepcopy(self.meta)
        m1["local_modules"].append("Bridge.Sneaky")
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(meta=m1))

        m2 = copy.deepcopy(self.meta)
        m2["direct_imports"]["Bridge"].append("Bridge.Sneaky")
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(meta=m2))

    def test_unexpected_simp_theorem_and_definition_axioms_rejected(self):
        cs = copy.deepcopy(self.consts)
        m = copy.deepcopy(self.meta)
        en = copy.deepcopy(self.end)
        cs.append({
            "module": "Bridge.UInt256BitVec",
            "name": PREFIX + "sneaky_simp_theorem",
            "kind": "theorem",
            "universes": 0,
            "type": ["const", "True", []],
            "axioms": [],
        })
        m["modules"]["Bridge.UInt256BitVec"]["const_count"] += 1
        en["total_consts"] += 1
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(meta=m, consts=cs, end=en))

        for target, bad_ax in (("ofBitVec", "Lean.ofReduceBool"), ("toBitVec", "sorryAx")):
            cs2 = copy.deepcopy(self.consts)
            next(r for r in cs2 if r["name"] == PREFIX + target)["axioms"].append(bad_ax)
            with self.assertRaises(RuntimeError):
                self.run_gate(self.render(consts=cs2))

        es = copy.deepcopy(self.extras)
        es[0]["axioms"].append("Lean.trustCompiler")
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(extras=es))

        cs3 = copy.deepcopy(self.consts)
        cs3[0]["kind"] = "axiom"
        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(consts=cs3))

    def test_missing_or_duplicate_declaration_rejected(self):
        for label, audit_text, expected_error in (
            ("missing declaration", self.render(consts=self.consts[:-1]),
             "constant count mismatch"),
            ("duplicate declaration", self.render(consts=self.consts + [self.consts[0]]),
             "duplicate declaration in audit"),
            ("missing compiler extra", self.render(extras=self.extras[:-1]),
             "extra constant count mismatch"),
            ("duplicate compiler extra", self.render(extras=self.extras + [self.extras[0]]),
             "duplicate extra declaration in audit"),
        ):
            with self.subTest(label=label):
                with self.assertRaisesRegex(RuntimeError, expected_error):
                    self.run_gate(audit_text=audit_text)

    # --- Fresh build, resolved input, and trace binding ---

    def test_stale_resolved_input_and_build_failures_rejected(self):
        altered = copy.deepcopy(self.expected_inputs)
        altered["Bridge.UInt256BitVec"]["lean_sha256"] = "0" * 64
        with self.assertRaises(RuntimeError):
            self.run_gate(expected_inputs=altered)

        altered_path = copy.deepcopy(self.expected_inputs)
        altered_path["Bridge.UInt256BitVec"]["lean_realpath"] = "/tmp/other/UInt256BitVec.lean"
        with self.assertRaises(RuntimeError):
            self.run_gate(expected_inputs=altered_path)

        for kwargs in (
            {"build_text": ""},
            {"build_text": "warning: no completion marker\n"},
            {"build_rc": 1},
            {"audit_rc": 1},
            {"expected_nonce": "wrong-nonce"},
            {"build_text": "✔ [1/10] Built Mathlib.Data.BitVec\n" + self.build_text},
        ):
            with self.assertRaises(RuntimeError):
                self.run_gate(**kwargs)

        with self.assertRaises(RuntimeError):
            self.run_gate(self.render(end=False))

    def test_error_line_in_logs_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "audit log contains error"):
            self.run_gate(self.render(extra_lines=("error: audit failed",)), audit_rc=0)
        with self.assertRaisesRegex(RuntimeError, "build log contains error"):
            self.run_gate(build_text=self.build_text + "\nerror: build failed\n", build_rc=0)


class BridgeAuditEndToEndBypassTests(unittest.TestCase):
    """End-to-end Lake + Lean regression tests reproducing both reviewer bypasses."""

    def test_e2e_clean_workspace_passes(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            ws = make_isolated_workspace(tmp)
            summary, records = run_live_verification(ws, write_receipts=False, check_isolation=False)
            self.assertEqual(summary["status"], "pass")
            self.assertEqual(len(records), 15)

    def test_e2e_annotated_theorem_rejected(self):
        """A real attribute-prefixed theorem must be enumerated and rejected by the live gate."""
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            ws = make_isolated_workspace(tmp)
            bridge = ws / "Bridge/UInt256BitVec.lean"
            source = bridge.read_text()
            namespace_end = "end FerrethLeanLab.Bridge.UInt256BitVec"
            self.assertEqual(source.count(namespace_end), 1)
            bridge.write_text(source.replace(
                namespace_end,
                "@[simp] theorem defensive_probe : True := True.intro\n\n" + namespace_end,
            ))

            with self.assertRaisesRegex(RuntimeError, "elaborated theorem set mismatch:.*defensive_probe"):
                run_live_verification(ws, write_receipts=False, check_isolation=False)

            audit_text = (ws / "receipts/logs/step2a/bridge-audit.log").read_text()
            rows = [
                json.loads(line.split("BRIDGE_AUDIT ", 1)[1])
                for line in audit_text.splitlines()
                if line.startswith("BRIDGE_AUDIT ")
            ]
            theorems = {row["name"] for row in rows if row["kind"] == "theorem"}
            self.assertIn(PREFIX + "defensive_probe", theorems)
            self.assertIn(PREFIX + "defensive_probe._simp_1", theorems)

    def test_e2e_bypass1_unexpected_imported_local_module_rejected(self):
        """Bypass 1a: adding an unexpected local module imported by Bridge fails closed."""
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            ws = make_isolated_workspace(tmp)
            (ws / "Bridge/Sneaky.lean").write_text("axiom sneaky_false : False\n")
            (ws / "Bridge.lean").write_text("import Bridge.UInt256BitVec\nimport Bridge.Sneaky\n")
            with self.assertRaises(RuntimeError):
                run_live_verification(ws, write_receipts=False, check_isolation=False)

            # Also prove AuditBridge.lean itself detects Bridge.Sneaky in Lean's env
            # even if the disk inventory check were skipped.
            toolchain = ws / ".toolchains/toolchains/leanprover--lean4---v4.36.0/bin"
            env = dict(os.environ, PATH=f"{toolchain}:{os.environ.get('PATH', '')}",
                       ELAN_HOME=str(ws / ".toolchains"),
                       MATHLIB_NO_CACHE_ON_UPDATE="1",
                       MATHLIB_CACHE_DIR=str(ws / ".cache/mathlib"),
                       BRIDGE_AUDIT_NONCE="e2e-bypass1")
            build = subprocess.run(["lake", "--no-cache", "build", "Bridge"],
                                   cwd=ws, env=env, text=True, capture_output=True, check=True)
            audit = subprocess.run(["lake", "env", "lean", "scripts/AuditBridge.lean"],
                                   cwd=ws, env=env, text=True, capture_output=True, check=True)
            meta_line = next(l for l in audit.stdout.splitlines() if l.startswith("BRIDGE_AUDIT_META "))
            meta = json.loads(meta_line.split("BRIDGE_AUDIT_META ", 1)[1])
            self.assertIn("Bridge.Sneaky", meta["local_modules"])
            self.assertIn("Bridge.Sneaky", meta["direct_imports"]["Bridge"])
            with self.assertRaises(RuntimeError):
                verify_evidence(audit.stdout, build.stdout, expected_nonce="e2e-bypass1", workspace=ws)

    def test_e2e_bypass1_unexpected_unimported_local_module_rejected(self):
        """Bypass 1b: adding an unexpected unimported local module in Bridge/ fails closed."""
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            ws = make_isolated_workspace(tmp)
            (ws / "Bridge/Unused.lean").write_text("def unused : Nat := 0\n")
            with self.assertRaises(RuntimeError):
                run_live_verification(ws, write_receipts=False, check_isolation=False)

    def test_e2e_bypass2_lakefile_srcdir_redirection_rejected(self):
        """Bypass 2a: redirecting Bridge `srcDir` in lakefile.toml while preserving presumed files fails closed."""
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            ws = make_isolated_workspace(tmp)
            # Presumed Bridge.lean and Bridge/UInt256BitVec.lean stay untouched at root;
            # redirect Bridge target to `alt_src` with an alternate source tree.
            alt = ws / "alt_src"
            (alt / "Bridge").mkdir(parents=True)
            shutil.copyfile(ws / "Bridge.lean", alt / "Bridge.lean")
            shutil.copyfile(ws / "Bridge/UInt256BitVec.lean", alt / "Bridge/UInt256BitVec.lean")
            (ws / "lakefile.toml").write_text(
                (ws / "lakefile.toml").read_text().replace(
                    '[[lean_lib]]\nname = "Bridge"\nallowNonModules = true',
                    '[[lean_lib]]\nname = "Bridge"\nsrcDir = "alt_src"\nallowNonModules = true',
                )
            )
            with self.assertRaises(RuntimeError):
                run_live_verification(ws, write_receipts=False, check_isolation=False)

            # Even bypassing validate_lake_config and running Lake directly, Lake's own `.trace`
            # exposes that `alt_src/Bridge/UInt256BitVec.lean` was compiled instead of canonical root.
            toolchain = ws / ".toolchains/toolchains/leanprover--lean4---v4.36.0/bin"
            env = dict(os.environ, PATH=f"{toolchain}:{os.environ.get('PATH', '')}",
                       ELAN_HOME=str(ws / ".toolchains"),
                       MATHLIB_NO_CACHE_ON_UPDATE="1",
                       MATHLIB_CACHE_DIR=str(ws / ".cache/mathlib"))
            subprocess.run(["lake", "--no-cache", "build", "Bridge"],
                           cwd=ws, env=env, text=True, capture_output=True, check=True)
            with self.assertRaises(RuntimeError):
                validate_lake_traces(ws)

    def test_e2e_bypass2_symlinked_source_and_lakefile_lean_rejected(self):
        """Bypass 2b: symlinking source outside canonical path or shadowing with lakefile.lean fails closed."""
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            ws = make_isolated_workspace(tmp)
            outside = pathlib.Path(tmp) / "outside.lean"
            shutil.copyfile(ws / "Bridge/UInt256BitVec.lean", outside)
            (ws / "Bridge/UInt256BitVec.lean").unlink()
            os.symlink(outside, ws / "Bridge/UInt256BitVec.lean")
            with self.assertRaises(RuntimeError):
                run_live_verification(ws, write_receipts=False, check_isolation=False)

        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as tmp:
            ws = make_isolated_workspace(tmp)
            (ws / "lakefile.lean").write_text("import Lake\n")
            with self.assertRaises(RuntimeError):
                run_live_verification(ws, write_receipts=False, check_isolation=False)


if __name__ == "__main__":
    unittest.main()
