#!/usr/bin/env python3
"""Strategy A0 reproducible extraction pipeline for EVM NOT (0x19).

1. Invokes the isolated Rust extractor (`tools/extract-not`), which compiles
   `[0x19]` strictly through `ferreth_compiler`'s public API.
2. Independently verifies SHA-256 digests and exact slice boundaries across
   `not.bin`, `not_fragment.bin`, `not_body.bin`, and `.text` inside `not.elf`.
3. Cross-checks all 52 emitted RV64I words against an independent RV64
   disassembler (`llvm-objdump --triple=riscv64 -d -M no-aliases --no-print-imm-hex`).
4. Generates `FerrethLeanLab/Extracted/NotImage.lean` directly from the
   extracted binary bytes (zero manual transcription).

In `--check` mode, re-runs extraction into a temporary directory and verifies
bit-for-bit reproducibility and artifact binding against the committed outputs.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

LAB_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_FERRETH_REPO = LAB_ROOT.parent / "ferreth"
DEFAULT_OUT_DIR = LAB_ROOT / "artifacts" / "not"
DEFAULT_LEAN_OUT = LAB_ROOT / "FerrethLeanLab" / "Extracted" / "NotImage.lean"
EXTRACTOR_MANIFEST = LAB_ROOT / "tools" / "extract-not" / "Cargo.toml"

DISASM_LINE_RE = re.compile(
    r"^\s*([0-9a-fA-F]+):\s+([0-9a-fA-F]{8})\s+([a-z0-9.]+)(?:\s+(.*))?$"
)
TARGET_ANNOTATION_RE = re.compile(r"\s+<[^>]+>$")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def find_llvm_objdump(explicit: str | None) -> Path:
    candidates: list[Path] = []
    if explicit:
        candidates.append(Path(explicit))
    try:
        sysroot = subprocess.check_output(
            ["rustc", "--print", "sysroot"], text=True
        ).strip()
        for match in sorted(Path(sysroot).glob("lib/rustlib/*/bin/llvm-objdump")):
            candidates.append(match)
    except (FileNotFoundError, subprocess.CalledProcessError):
        pass
    for name in ("llvm-objdump", "riscv64-unknown-elf-objdump", "riscv64-elf-objdump"):
        found = shutil.which(name)
        if found:
            candidates.append(Path(found))
    for path in (
        Path("/opt/homebrew/opt/llvm/bin/llvm-objdump"),
        Path("/usr/local/opt/llvm/bin/llvm-objdump"),
    ):
        candidates.append(path)

    for candidate in candidates:
        if not candidate.exists():
            continue
        try:
            ver = subprocess.check_output(
                [str(candidate), "--version"], text=True, stderr=subprocess.STDOUT
            )
        except (OSError, subprocess.CalledProcessError):
            continue
        if "riscv64" in ver:
            return candidate
    raise RuntimeError(
        "could not locate an independent RV64 disassembler (llvm-objdump with riscv64 target)"
    )


def run_rust_extractor(
    ferreth_repo: Path, out_dir: Path, allow_dirty: bool, offline: bool
) -> None:
    cmd = [
        "cargo",
        "run",
        "--quiet",
        "--manifest-path",
        str(EXTRACTOR_MANIFEST),
    ]
    if offline:
        cmd.append("--offline")
    cmd.extend(
        [
            "--",
            "--ferreth-repo",
            str(ferreth_repo),
            "--out-dir",
            str(out_dir),
        ]
    )
    if allow_dirty:
        cmd.append("--allow-dirty")
    subprocess.run(cmd, check=True)


def verify_binary_and_manifest(out_dir: Path) -> tuple[dict, bytes, bytes, bytes, str]:
    manifest = json.loads((out_dir / "not.manifest.json").read_text(encoding="utf-8"))
    full_bytes = (out_dir / "not.bin").read_bytes()
    frag_bytes = (out_dir / "not_fragment.bin").read_bytes()
    body_bytes = (out_dir / "not_body.bin").read_bytes()
    elf_bytes = (out_dir / "not.elf").read_bytes()
    asm_text = (out_dir / "not.ferreth.asm").read_text(encoding="utf-8")

    # Independently recompute and check all digests and slice bounds.
    assert manifest["opcode"] == "NOT"
    assert manifest["evm_bytecode_hex"] == "19"
    assert len(full_bytes) == manifest["full_image"]["byte_len"]
    assert len(full_bytes) % 4 == 0
    assert len(full_bytes) // 4 == manifest["full_image"]["word_len"]
    assert sha256_bytes(full_bytes) == manifest["full_image"]["sha256"]

    f_start = manifest["fragment_slice"]["byte_start"]
    f_end = manifest["fragment_slice"]["byte_end"]
    assert frag_bytes == full_bytes[f_start:f_end], "fragment slice bytes mismatch"
    assert len(frag_bytes) == manifest["fragment_slice"]["byte_len"]
    assert sha256_bytes(frag_bytes) == manifest["fragment_slice"]["sha256"]

    b_start = manifest["computational_body_slice"]["byte_start"]
    b_end = manifest["computational_body_slice"]["byte_end"]
    assert body_bytes == full_bytes[b_start:b_end], "computational body bytes mismatch"
    assert len(body_bytes) == manifest["computational_body_slice"]["byte_len"]
    assert sha256_bytes(body_bytes) == manifest["computational_body_slice"]["sha256"]

    assert sha256_bytes(asm_text.encode("utf-8")) == manifest["ferreth_assembly"]["sha256"]

    # Confirm the ELF .text payload carries the exact raw machine-code bytes verbatim.
    text_off = manifest["elf_wrapper"]["text_offset"]
    text_len = manifest["elf_wrapper"]["text_len"]
    assert text_len == len(full_bytes)
    assert elf_bytes[text_off : text_off + text_len] == full_bytes, (
        "ELF .text section does not match not.bin verbatim"
    )
    assert sha256_bytes(elf_bytes) == manifest["elf_wrapper"]["sha256"]

    return manifest, full_bytes, frag_bytes, body_bytes, asm_text


def parse_ferreth_assembly(asm_text: str, entry_pc: int) -> list[tuple[int, str, str]]:
    """Parse Ferreth's symbolic RV64 assembly into `(pc, mnemonic, normalized_operands)`."""
    labels: dict[str, int] = {}
    raw_insns: list[tuple[int, str, str]] = []
    pc = entry_pc
    for raw_line in asm_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.endswith(":"):
            label = line[:-1]
            assert label not in labels, f"duplicate label {label}"
            labels[label] = pc
            continue
        parts = line.split(None, 1)
        mnemonic = parts[0]
        operands = parts[1].strip() if len(parts) > 1 else ""
        raw_insns.append((pc, mnemonic, operands))
        pc += 4

    resolved: list[tuple[int, str, str]] = []
    for insn_pc, mnemonic, operands in raw_insns:
        ops = [op.strip() for op in operands.split(",")] if operands else []
        resolved_ops = [
            f"0x{labels[op]:x}" if op in labels else op for op in ops
        ]
        resolved.append((insn_pc, mnemonic, ", ".join(resolved_ops)))
    return resolved


def run_disassembler_crosscheck(
    llvm_objdump: Path,
    out_dir: Path,
    manifest: dict,
    full_bytes: bytes,
    asm_text: str,
) -> dict:
    version_out = subprocess.check_output(
        [str(llvm_objdump), "--version"], text=True, stderr=subprocess.STDOUT
    )
    version_line = next(
        (line.strip() for line in version_out.splitlines() if "LLVM version" in line),
        version_out.splitlines()[0].strip(),
    )

    elf_path = out_dir / "not.elf"
    disasm_cmd = [
        str(llvm_objdump),
        "--triple=riscv64",
        "-d",
        "-M",
        "no-aliases",
        "--no-print-imm-hex",
        str(elf_path),
    ]
    raw_disasm = subprocess.check_output(disasm_cmd, text=True)
    # Strip host-specific path prefix from the first non-empty line for clean reproducibility.
    normalized_disasm_lines = []
    for line in raw_disasm.splitlines():
        if line.endswith(":\tfile format elf64-littleriscv"):
            normalized_disasm_lines.append("not.elf:\tfile format elf64-littleriscv")
        else:
            normalized_disasm_lines.append(line)
    normalized_disasm = "\n".join(normalized_disasm_lines) + "\n"
    (out_dir / "not.llvm-objdump.txt").write_text(normalized_disasm, encoding="utf-8")

    decoded: list[dict] = []
    for line in raw_disasm.splitlines():
        m = DISASM_LINE_RE.match(line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        word = int(m.group(2), 16)
        mnemonic = m.group(3)
        raw_ops = (m.group(4) or "").strip()
        clean_ops = TARGET_ANNOTATION_RE.sub("", raw_ops)
        norm_ops = ", ".join(op.strip() for op in clean_ops.split(",")) if clean_ops else ""
        decoded.append(
            {
                "pc": addr,
                "word": word,
                "mnemonic": mnemonic,
                "operands": norm_ops,
            }
        )

    entry_pc = int(manifest["entry_pc"], 16)
    expected_words = [
        struct.unpack_from("<I", full_bytes, 4 * i)[0]
        for i in range(len(full_bytes) // 4)
    ]
    ferreth_insns = parse_ferreth_assembly(asm_text, entry_pc)

    if len(decoded) != len(expected_words):
        raise AssertionError(
            f"disassembler decoded {len(decoded)} instructions, expected {len(expected_words)}"
        )
    if len(ferreth_insns) != len(expected_words):
        raise AssertionError(
            f"Ferreth assembly has {len(ferreth_insns)} instructions, expected {len(expected_words)}"
        )

    mismatches = []
    for idx, (d, expected_word, (f_pc, f_mnem, f_ops)) in enumerate(
        zip(decoded, expected_words, ferreth_insns)
    ):
        expected_pc = entry_pc + 4 * idx
        if d["pc"] != expected_pc or f_pc != expected_pc:
            mismatches.append(f"word {idx}: PC mismatch disasm={d['pc']:#x} ferreth={f_pc:#x}")
        if d["word"] != expected_word:
            mismatches.append(
                f"word {idx}: raw word mismatch disasm={d['word']:#010x} bin={expected_word:#010x}"
            )
        if d["mnemonic"] != f_mnem or d["operands"] != f_ops:
            mismatches.append(
                f"word {idx} ({expected_pc:#x}): disasm='{d['mnemonic']} {d['operands']}' "
                f"!= ferreth='{f_mnem} {f_ops}'"
            )

    if mismatches:
        raise AssertionError("Disassembly cross-check failed:\n" + "\n".join(mismatches))

    # Independently verify the computational body slice contains strictly straight-line
    # limb load/xori(-1)/store operations and zero control transfers.
    b_start = manifest["computational_body_slice"]["word_start"]
    b_end = manifest["computational_body_slice"]["word_end"]
    body_decoded = decoded[b_start:b_end]
    expected_body_pattern = []
    for offset in (-32, -24, -16, -8):
        expected_body_pattern.extend(
            [
                ("ld", f"t0, {offset}(s1)"),
                ("xori", "t0, t0, -1"),
                ("sd", f"t0, {offset}(s1)"),
            ]
        )
    actual_body_pattern = [(d["mnemonic"], d["operands"]) for d in body_decoded]
    if actual_body_pattern != expected_body_pattern:
        raise AssertionError(
            f"computational body slice [{b_start}..{b_end}) mismatch:\n"
            f"  actual:   {actual_body_pattern}\n"
            f"  expected: {expected_body_pattern}"
        )

    report = {
        "disassembler": "llvm-objdump",
        "disassembler_version": version_line,
        "flags": ["--triple=riscv64", "-d", "-M", "no-aliases", "--no-print-imm-hex"],
        "full_image_sha256": manifest["full_image"]["sha256"],
        "instructions_checked": len(decoded),
        "mismatches": 0,
        "computational_body_verified": True,
        "computational_body_words": [b_start, b_end],
        "instructions": [
            {
                "word_index": idx,
                "pc": f"0x{d['pc']:08x}",
                "word": f"0x{d['word']:08x}",
                "disassembly": f"{d['mnemonic']} {d['operands']}".strip(),
            }
            for idx, d in enumerate(decoded)
        ],
    }
    (out_dir / "not.disasm-crosscheck.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return report


def format_bitvec8_list(data: bytes, per_line: int = 8) -> str:
    lines = []
    for i in range(0, len(data), per_line):
        chunk = ", ".join(f"0x{b:02x}#8" for b in data[i : i + per_line])
        lines.append(f"  {chunk}")
    return "[\n" + ",\n".join(lines) + "\n]"


def format_bitvec32_list(data: bytes, per_line: int = 4) -> str:
    words = [struct.unpack_from("<I", data, 4 * i)[0] for i in range(len(data) // 4)]
    lines = []
    for i in range(0, len(words), per_line):
        chunk = ", ".join(f"0x{w:08x}#32" for w in words[i : i + per_line])
        lines.append(f"  {chunk}")
    return "[\n" + ",\n".join(lines) + "\n]"


def render_lean_fixture(
    manifest: dict,
    full_bytes: bytes,
    frag_bytes: bytes,
    body_bytes: bytes,
    disasm_report: dict,
) -> str:
    entry_pc = int(manifest["entry_pc"], 16)
    exit_pc = int(manifest["exit_pc"], 16)
    norm_pc = int(manifest["termination_entry_pcs"][0], 16)
    uf_pc = int(manifest["termination_entry_pcs"][1], 16)
    oog_pc = int(manifest["termination_entry_pcs"][2], 16)

    f_w_start = manifest["fragment_slice"]["word_start"]
    f_w_end = manifest["fragment_slice"]["word_end"]
    f_b_start = manifest["fragment_slice"]["byte_start"]
    f_b_end = manifest["fragment_slice"]["byte_end"]

    b_w_start = manifest["computational_body_slice"]["word_start"]
    b_w_end = manifest["computational_body_slice"]["word_end"]
    b_b_start = manifest["computational_body_slice"]["byte_start"]
    b_b_end = manifest["computational_body_slice"]["byte_end"]

    full_words_len = manifest["full_image"]["word_len"]
    full_bytes_len = manifest["full_image"]["byte_len"]
    frag_words_len = manifest["fragment_slice"]["word_len"]
    frag_bytes_len = manifest["fragment_slice"]["byte_len"]
    body_words_len = manifest["computational_body_slice"]["word_len"]
    body_bytes_len = manifest["computational_body_slice"]["byte_len"]

    return f"""/-
AUTO-GENERATED BY `scripts/extract_not.py` (Strategy A0) — DO NOT EDIT MANUALLY.

Source artifact:
  EVM bytecode:         0x{manifest['evm_bytecode_hex']} ({manifest['opcode']})
  Ferreth HEAD:         {manifest['compiler_repo_head']}
  Ferreth dirty:        {str(manifest['compiler_repo_dirty']).lower()}
  Full image SHA-256:   {manifest['full_image']['sha256']}
  Fragment SHA-256:     {manifest['fragment_slice']['sha256']}
  Body slice SHA-256:   {manifest['computational_body_slice']['sha256']}
  Disassembler check:   {disasm_report['disassembler']} ({disasm_report['disassembler_version']}), {disasm_report['instructions_checked']}/{full_words_len} words matched

Scope: Strategy A0 artifact fixture and structural byte/slice binding only.
No RV64 interpreter and no semantic equivalence proofs are included here.
-/

namespace FerrethLeanLab.Extracted.NotImage

def compilerHead : String := "{manifest['compiler_repo_head']}"
def compilerDirty : Bool := {str(manifest['compiler_repo_dirty']).lower()}
def evmOpcodeName : String := "{manifest['opcode']}"
def evmBytecode : List (BitVec 8) := [0x{manifest['evm_bytecode_hex']}#8]

def fullImageSha256 : String := "{manifest['full_image']['sha256']}"
def fragmentSha256 : String := "{manifest['fragment_slice']['sha256']}"
def bodySliceSha256 : String := "{manifest['computational_body_slice']['sha256']}"

def entryPc : BitVec 64 := 0x{entry_pc:08x}#64
def exitPc : BitVec 64 := 0x{exit_pc:08x}#64
def normalExitPc : BitVec 64 := 0x{norm_pc:08x}#64
def underflowExitPc : BitVec 64 := 0x{uf_pc:08x}#64
def outOfGasExitPc : BitVec 64 := 0x{oog_pc:08x}#64

def fragmentWordStart : Nat := {f_w_start}
def fragmentWordEnd : Nat := {f_w_end}
def bodyWordStart : Nat := {b_w_start}
def bodyWordEnd : Nat := {b_w_end}

/-- Exact emitted RV64 machine-code bytes from `compile_evm_bytecode(&[0x19])`. -/
def fullImageBytes : List (BitVec 8) :=
{format_bitvec8_list(full_bytes)}

/-- Little-endian 32-bit RV64 instruction words derived directly from `not.bin`. -/
def fullImageWords : List (BitVec 32) :=
{format_bitvec32_list(full_bytes)}

/-- Complete NOT fragment bytes (gas prologue + guard + body + tail, words [{f_w_start}..{f_w_end})). -/
def fragmentBytes : List (BitVec 8) :=
{format_bitvec8_list(frag_bytes)}

/-- Complete NOT fragment words (words [{f_w_start}..{f_w_end})). -/
def fragmentWords : List (BitVec 32) :=
{format_bitvec32_list(frag_bytes)}

/-- Computational body bytes (4 × {{ld, xori -1, sd}}, words [{b_w_start}..{b_w_end})). -/
def bodyBytes : List (BitVec 8) :=
{format_bitvec8_list(body_bytes)}

/-- Computational body words (words [{b_w_start}..{b_w_end})). -/
def bodyWords : List (BitVec 32) :=
{format_bitvec32_list(body_bytes)}

/-- Pure little-endian serialization of an instruction-word list into bytes. -/
def encodeWordsLE : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws =>
      w.extractLsb' 0 8 ::
      w.extractLsb' 8 8 ::
      w.extractLsb' 16 8 ::
      w.extractLsb' 24 8 ::
      encodeWordsLE ws

theorem encodeWordsLE_length :
    ∀ ws : List (BitVec 32), (encodeWordsLE ws).length = 4 * ws.length
  | [] => rfl
  | _ :: ws => by
      simp [encodeWordsLE, encodeWordsLE_length ws]
      omega

theorem fullImageWords_length : fullImageWords.length = {full_words_len} := rfl
theorem fragmentBytes_length : fragmentBytes.length = {frag_bytes_len} := rfl
theorem fragmentWords_length : fragmentWords.length = {frag_words_len} := rfl
theorem bodyBytes_length : bodyBytes.length = {body_bytes_len} := rfl
theorem bodyWords_length : bodyWords.length = {body_words_len} := rfl

theorem fragmentBytes_eq_slice :
    fragmentBytes = (fullImageBytes.drop {f_b_start}).take {frag_bytes_len} := rfl

theorem fragmentWords_eq_slice :
    fragmentWords = (fullImageWords.drop fragmentWordStart).take (fragmentWordEnd - fragmentWordStart) := rfl

theorem bodyBytes_eq_slice :
    bodyBytes = (fullImageBytes.drop {b_b_start}).take {body_bytes_len} := rfl

theorem bodyWords_eq_slice :
    bodyWords = (fullImageWords.drop bodyWordStart).take (bodyWordEnd - bodyWordStart) := rfl

theorem fullImageWords_encode_bytes :
    encodeWordsLE fullImageWords = fullImageBytes := rfl

theorem fragmentWords_encode_bytes :
    encodeWordsLE fragmentWords = fragmentBytes := rfl

theorem bodyWords_encode_bytes :
    encodeWordsLE bodyWords = bodyBytes := rfl

theorem fullImageBytes_length : fullImageBytes.length = {full_bytes_len} := by
  rw [← fullImageWords_encode_bytes, encodeWordsLE_length, fullImageWords_length]

theorem normalExitPc_matches_fragment_end :
    normalExitPc = entryPc + BitVec.ofNat 64 (fragmentWordEnd * 4) := rfl

theorem image_ends_before_exitPc :
    entryPc + BitVec.ofNat 64 fullImageBytes.length < exitPc := by
  rw [fullImageBytes_length]
  decide

end FerrethLeanLab.Extracted.NotImage
"""


def execute_pipeline(
    ferreth_repo: Path,
    out_dir: Path,
    lean_out: Path,
    llvm_objdump: Path,
    allow_dirty: bool,
    offline: bool,
) -> tuple[dict, dict]:
    run_rust_extractor(ferreth_repo, out_dir, allow_dirty=allow_dirty, offline=offline)
    manifest, full_bytes, frag_bytes, body_bytes, asm_text = verify_binary_and_manifest(
        out_dir
    )
    disasm_report = run_disassembler_crosscheck(
        llvm_objdump, out_dir, manifest, full_bytes, asm_text
    )
    lean_source = render_lean_fixture(
        manifest, full_bytes, frag_bytes, body_bytes, disasm_report
    )
    lean_out.parent.mkdir(parents=True, exist_ok=True)
    lean_out.write_text(lean_source, encoding="utf-8")
    return manifest, disasm_report


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Extract EVM NOT (0x19) from Ferreth, cross-check disassembly, and generate Lean fixture."
    )
    parser.add_argument("--ferreth-repo", type=Path, default=DEFAULT_FERRETH_REPO)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--lean-out", type=Path, default=DEFAULT_LEAN_OUT)
    parser.add_argument("--llvm-objdump", type=str, default=None)
    parser.add_argument("--allow-dirty", action="store_true")
    parser.add_argument(
        "--online",
        action="store_true",
        help="Allow Cargo network access instead of --offline.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Re-run extraction into a temp dir and assert bit-for-bit match with on-disk artifacts.",
    )
    args = parser.parse_args()

    llvm_objdump = find_llvm_objdump(args.llvm_objdump)
    offline = not args.online

    if args.check:
        with tempfile.TemporaryDirectory(prefix="ferreth-a0-check-") as tmp:
            tmp_root = Path(tmp)
            tmp_out = tmp_root / "artifacts"
            tmp_lean = tmp_root / "NotImage.lean"
            manifest, disasm_report = execute_pipeline(
                ferreth_repo=args.ferreth_repo,
                out_dir=tmp_out,
                lean_out=tmp_lean,
                llvm_objdump=llvm_objdump,
                allow_dirty=args.allow_dirty,
                offline=offline,
            )
            compared = [
                ("not.bin", args.out_dir / "not.bin", tmp_out / "not.bin"),
                (
                    "not_fragment.bin",
                    args.out_dir / "not_fragment.bin",
                    tmp_out / "not_fragment.bin",
                ),
                ("not_body.bin", args.out_dir / "not_body.bin", tmp_out / "not_body.bin"),
                (
                    "not.ferreth.asm",
                    args.out_dir / "not.ferreth.asm",
                    tmp_out / "not.ferreth.asm",
                ),
                ("not.elf", args.out_dir / "not.elf", tmp_out / "not.elf"),
                (
                    "not.manifest.json",
                    args.out_dir / "not.manifest.json",
                    tmp_out / "not.manifest.json",
                ),
                (
                    "not.llvm-objdump.txt",
                    args.out_dir / "not.llvm-objdump.txt",
                    tmp_out / "not.llvm-objdump.txt",
                ),
                (
                    "not.disasm-crosscheck.json",
                    args.out_dir / "not.disasm-crosscheck.json",
                    tmp_out / "not.disasm-crosscheck.json",
                ),
                ("NotImage.lean", args.lean_out, tmp_lean),
            ]
            diffs = []
            for label, existing, fresh in compared:
                if not existing.exists():
                    diffs.append(f"{label}: missing on disk ({existing})")
                elif existing.read_bytes() != fresh.read_bytes():
                    diffs.append(
                        f"{label}: drift detected (disk={sha256_bytes(existing.read_bytes())[:12]}, "
                        f"fresh={sha256_bytes(fresh.read_bytes())[:12]})"
                    )
            if diffs:
                print("Strategy A0 --check FAILED:", file=sys.stderr)
                for diff in diffs:
                    print(f"  - {diff}", file=sys.stderr)
                return 1
            print(
                f"Strategy A0 --check PASSED: all {len(compared)} artifacts match bit-for-bit "
                f"(ferreth@{manifest['compiler_repo_head'][:12]}, "
                f"sha256={manifest['full_image']['sha256']}, "
                f"disasm={disasm_report['instructions_checked']}/{manifest['full_image']['word_len']})"
            )
            return 0

    manifest, disasm_report = execute_pipeline(
        ferreth_repo=args.ferreth_repo,
        out_dir=args.out_dir,
        lean_out=args.lean_out,
        llvm_objdump=llvm_objdump,
        allow_dirty=args.allow_dirty,
        offline=offline,
    )
    print(
        f"Strategy A0 extraction complete:\n"
        f"  Ferreth HEAD:       {manifest['compiler_repo_head']}\n"
        f"  Full image:         {manifest['full_image']['word_len']} words ({manifest['full_image']['byte_len']} bytes), sha256={manifest['full_image']['sha256']}\n"
        f"  Fragment slice:     words [{manifest['fragment_slice']['word_start']}..{manifest['fragment_slice']['word_end']}), sha256={manifest['fragment_slice']['sha256']}\n"
        f"  Body slice:         words [{manifest['computational_body_slice']['word_start']}..{manifest['computational_body_slice']['word_end']}), sha256={manifest['computational_body_slice']['sha256']}\n"
        f"  Independent disasm: {disasm_report['disassembler']} ({disasm_report['disassembler_version']}), {disasm_report['instructions_checked']} words matched (0 mismatches)\n"
        f"  Generated Lean:     {args.lean_out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
