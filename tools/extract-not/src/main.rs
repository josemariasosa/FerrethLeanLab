//! Isolated Strategy A0 extractor for EVM NOT (0x19).
//!
//! Compiles `[0x19]` strictly through `ferreth_compiler`'s public API and emits
//! raw machine-code binaries, a minimal ELF64 RISC-V wrapper for independent
//! disassembly, and a JSON provenance manifest. Performs no RV64 interpretation
//! or semantic proving.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use ferreth_compiler::compiler::compile_evm_bytecode;
use ferreth_compiler::{decode_detailed, DecodedInstruction, WordOp};

const EVM_NOT_BYTECODE: &[u8] = &[0x19];
const RV64_WORD_BYTES: usize = 4;
// ADR-002 / rv64/opcodes/{gas,word}.rs layout for NOT:
//   words 0..8   : 8-word static gas metering prologue
//   word  8      : 1-word unary stack-underflow guard
//   words 9..21  : 12-word straight-line computational body (4x ld/xori/sd)
//   words 21..23 : 2-word continuation + underflow JAL tail
const GAS_PROLOGUE_WORDS: usize = 8;
const STACK_GUARD_WORDS: usize = 1;
const TAIL_TRANSFER_WORDS: usize = 2;

struct Config {
    ferreth_repo: PathBuf,
    out_dir: PathBuf,
    allow_dirty: bool,
}

fn parse_args() -> Result<Config, String> {
    let mut ferreth_repo = PathBuf::from("../ferreth");
    let mut out_dir = PathBuf::from("artifacts/not");
    let mut allow_dirty = false;

    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--ferreth-repo" => {
                let value = args
                    .next()
                    .ok_or_else(|| "--ferreth-repo requires a path".to_owned())?;
                ferreth_repo = PathBuf::from(value);
            }
            "--out-dir" => {
                let value = args
                    .next()
                    .ok_or_else(|| "--out-dir requires a path".to_owned())?;
                out_dir = PathBuf::from(value);
            }
            "--allow-dirty" => {
                allow_dirty = true;
            }
            other => {
                return Err(format!("unknown argument: {other}"));
            }
        }
    }

    Ok(Config {
        ferreth_repo,
        out_dir,
        allow_dirty,
    })
}

fn git_metadata(repo: &Path) -> Result<(String, bool), String> {
    let head_out = Command::new("git")
        .arg("-C")
        .arg(repo)
        .args(["rev-parse", "HEAD"])
        .output()
        .map_err(|e| format!("failed to run git rev-parse HEAD: {e}"))?;
    if !head_out.status.success() {
        return Err(format!(
            "git rev-parse HEAD failed: {}",
            String::from_utf8_lossy(&head_out.stderr)
        ));
    }
    let head = String::from_utf8(head_out.stdout)
        .map_err(|e| format!("non-UTF-8 git HEAD: {e}"))?
        .trim()
        .to_owned();
    if head.len() != 40 || !head.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("unexpected git HEAD format: {head}"));
    }

    let status_out = Command::new("git")
        .arg("-C")
        .arg(repo)
        .args(["status", "--porcelain"])
        .output()
        .map_err(|e| format!("failed to run git status --porcelain: {e}"))?;
    if !status_out.status.success() {
        return Err(format!(
            "git status --porcelain failed: {}",
            String::from_utf8_lossy(&status_out.stderr)
        ));
    }
    let dirty = !status_out.stdout.is_empty();
    Ok((head, dirty))
}

/// Pure-std FIPS 180-4 SHA-256 (avoids adding third-party crates).
fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).checked_mul(8).expect("message length fits u64 bits");
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for (i, word) in chunk.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes(word.try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn hex_lower(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        write!(&mut s, "{b:02x}").unwrap();
    }
    s
}

/// Wraps raw RV64 machine-code bytes verbatim in a minimal ELF64 little-endian
/// RISC-V container with a single executable `.text` section mapped at `entry_pc`.
/// This allows independent tools like `llvm-objdump` to disassemble at true guest PCs.
fn build_minimal_rv64_elf(text_bytes: &[u8], entry_pc: u64) -> Vec<u8> {
    const EHDR_SIZE: usize = 64;
    const SHDR_SIZE: usize = 64;
    const SHSTRTAB: &[u8] = b"\0.text\0.shstrtab\0";

    let text_offset = EHDR_SIZE;
    let shstrtab_offset = text_offset + text_bytes.len();
    let shoff = (shstrtab_offset + SHSTRTAB.len() + 7) & !7;
    let total_len = shoff + 3 * SHDR_SIZE;

    let mut elf = vec![0u8; total_len];

    // ELF64 header
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[7] = 0; // ELFOSABI_NONE
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&243u16.to_le_bytes()); // EM_RISCV
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&entry_pc.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&0u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes()); // e_shoff
    elf[48..52].copy_from_slice(&0u32.to_le_bytes()); // e_flags (RV64I, no RVC)
    elf[52..54].copy_from_slice(&(EHDR_SIZE as u16).to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&0u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&0u16.to_le_bytes()); // e_phnum
    elf[58..60].copy_from_slice(&(SHDR_SIZE as u16).to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum (null, .text, .shstrtab)
    elf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    // .text payload (exact verbatim machine-code bytes)
    elf[text_offset..text_offset + text_bytes.len()].copy_from_slice(text_bytes);

    // .shstrtab payload
    elf[shstrtab_offset..shstrtab_offset + SHSTRTAB.len()].copy_from_slice(SHSTRTAB);

    // Section 0: SHT_NULL (already zeroed)

    // Section 1: .text
    let s1 = shoff + SHDR_SIZE;
    elf[s1..s1 + 4].copy_from_slice(&1u32.to_le_bytes()); // sh_name = ".text"
    elf[s1 + 4..s1 + 8].copy_from_slice(&1u32.to_le_bytes()); // SHT_PROGBITS
    elf[s1 + 8..s1 + 16].copy_from_slice(&6u64.to_le_bytes()); // SHF_ALLOC | SHF_EXECINSTR
    elf[s1 + 16..s1 + 24].copy_from_slice(&entry_pc.to_le_bytes()); // sh_addr
    elf[s1 + 24..s1 + 32].copy_from_slice(&(text_offset as u64).to_le_bytes()); // sh_offset
    elf[s1 + 32..s1 + 40].copy_from_slice(&(text_bytes.len() as u64).to_le_bytes()); // sh_size
    elf[s1 + 48..s1 + 56].copy_from_slice(&4u64.to_le_bytes()); // sh_addralign

    // Section 2: .shstrtab
    let s2 = shoff + 2 * SHDR_SIZE;
    elf[s2..s2 + 4].copy_from_slice(&7u32.to_le_bytes()); // sh_name = ".shstrtab"
    elf[s2 + 4..s2 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
    elf[s2 + 24..s2 + 32].copy_from_slice(&(shstrtab_offset as u64).to_le_bytes()); // sh_offset
    elf[s2 + 32..s2 + 40].copy_from_slice(&(SHSTRTAB.len() as u64).to_le_bytes()); // sh_size
    elf[s2 + 48..s2 + 56].copy_from_slice(&1u64.to_le_bytes()); // sh_addralign

    elf
}

fn run() -> Result<(), String> {
    // Self-check our pure-std SHA-256 against the NIST FIPS 180-4 test vector for "abc".
    let abc_hash = hex_lower(&sha256(b"abc"));
    if abc_hash != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" {
        return Err(format!("internal SHA-256 self-test failed: {abc_hash}"));
    }

    let config = parse_args()?;
    let (compiler_head, compiler_dirty) = git_metadata(&config.ferreth_repo)?;
    if compiler_dirty && !config.allow_dirty {
        return Err(format!(
            "ferreth repository at {} has uncommitted changes; pass --allow-dirty to override",
            config.ferreth_repo.display()
        ));
    }

    // Confirm frontend decoding through Ferreth's public API.
    let decoded = decode_detailed(EVM_NOT_BYTECODE)
        .map_err(|e| format!("ferreth decode_detailed failed: {e}"))?;
    if decoded != [DecodedInstruction::Word { op: WordOp::Not, offset: 0 }] {
        return Err(format!("unexpected decoded instruction list: {decoded:?}"));
    }

    // Compile through Ferreth's canonical public API (runs independent VerifiedImage checks).
    let program = compile_evm_bytecode(EVM_NOT_BYTECODE)
        .map_err(|e| format!("ferreth compile_evm_bytecode failed: {e}"))?;

    let full_bytes = program.machine_code();
    if full_bytes.is_empty() || full_bytes.len() % RV64_WORD_BYTES != 0 {
        return Err(format!(
            "emitted machine code length {} is invalid",
            full_bytes.len()
        ));
    }
    let full_words = full_bytes.len() / RV64_WORD_BYTES;
    let entry_pc = program.entry_pc();
    let exit_pc = program.exit_pc();
    let termination_pcs = program.termination_entry_pcs();

    if termination_pcs.len() != 3 {
        return Err(format!(
            "expected 3 publishers (Normal, Underflow, OutOfGas), found {}",
            termination_pcs.len()
        ));
    }
    let normal_exit_pc = termination_pcs[0];
    let underflow_exit_pc = termination_pcs[1];
    let oog_exit_pc = termination_pcs[2];

    let fragment_byte_end = usize::try_from(
        normal_exit_pc
            .checked_sub(entry_pc)
            .ok_or_else(|| "normal_exit_pc precedes entry_pc".to_owned())?,
    )
    .map_err(|_| "fragment size overflow".to_owned())?;
    if fragment_byte_end % RV64_WORD_BYTES != 0 || fragment_byte_end > full_bytes.len() {
        return Err(format!(
            "invalid fragment boundary {fragment_byte_end} for image length {}",
            full_bytes.len()
        ));
    }
    let fragment_word_end = fragment_byte_end / RV64_WORD_BYTES;

    let body_word_start = GAS_PROLOGUE_WORDS + STACK_GUARD_WORDS;
    let body_word_end = fragment_word_end
        .checked_sub(TAIL_TRANSFER_WORDS)
        .ok_or_else(|| "fragment shorter than tail transfers".to_owned())?;
    if body_word_start >= body_word_end {
        return Err(format!(
            "empty or inverted computational body range [{body_word_start}, {body_word_end})"
        ));
    }
    let body_byte_start = body_word_start * RV64_WORD_BYTES;
    let body_byte_end = body_word_end * RV64_WORD_BYTES;

    let fragment_bytes = &full_bytes[0..fragment_byte_end];
    let body_bytes = &full_bytes[body_byte_start..body_byte_end];
    let assembly = program.assembly();
    let elf_bytes = build_minimal_rv64_elf(full_bytes, entry_pc);

    let full_sha256 = hex_lower(&sha256(full_bytes));
    let fragment_sha256 = hex_lower(&sha256(fragment_bytes));
    let body_sha256 = hex_lower(&sha256(body_bytes));
    let assembly_sha256 = hex_lower(&sha256(assembly.as_bytes()));
    let elf_sha256 = hex_lower(&sha256(&elf_bytes));

    fs::create_dir_all(&config.out_dir)
        .map_err(|e| format!("could not create {}: {e}", config.out_dir.display()))?;
    fs::write(config.out_dir.join("not.bin"), full_bytes)
        .map_err(|e| format!("could not write not.bin: {e}"))?;
    fs::write(config.out_dir.join("not_fragment.bin"), fragment_bytes)
        .map_err(|e| format!("could not write not_fragment.bin: {e}"))?;
    fs::write(config.out_dir.join("not_body.bin"), body_bytes)
        .map_err(|e| format!("could not write not_body.bin: {e}"))?;
    fs::write(config.out_dir.join("not.ferreth.asm"), assembly)
        .map_err(|e| format!("could not write not.ferreth.asm: {e}"))?;
    fs::write(config.out_dir.join("not.elf"), &elf_bytes)
        .map_err(|e| format!("could not write not.elf: {e}"))?;

    let manifest = format!(
        r#"{{
  "schema_version": 1,
  "strategy": "A0",
  "opcode": "NOT",
  "evm_bytecode_hex": "{}",
  "compiler_repo_head": "{compiler_head}",
  "compiler_repo_dirty": {compiler_dirty},
  "entry_pc": "0x{entry_pc:08x}",
  "exit_pc": "0x{exit_pc:08x}",
  "termination_entry_pcs": [
    "0x{normal_exit_pc:08x}",
    "0x{underflow_exit_pc:08x}",
    "0x{oog_exit_pc:08x}"
  ],
  "instruction_limit": {},
  "normal_termination_instructions": {},
  "exceptional_termination_instructions": {},
  "full_image": {{
    "file": "not.bin",
    "byte_len": {},
    "word_len": {full_words},
    "sha256": "{full_sha256}"
  }},
  "fragment_slice": {{
    "file": "not_fragment.bin",
    "word_start": 0,
    "word_end": {fragment_word_end},
    "byte_start": 0,
    "byte_end": {fragment_byte_end},
    "word_len": {fragment_word_end},
    "byte_len": {},
    "sha256": "{fragment_sha256}"
  }},
  "computational_body_slice": {{
    "file": "not_body.bin",
    "word_start": {body_word_start},
    "word_end": {body_word_end},
    "byte_start": {body_byte_start},
    "byte_end": {body_byte_end},
    "word_len": {},
    "byte_len": {},
    "sha256": "{body_sha256}"
  }},
  "ferreth_assembly": {{
    "file": "not.ferreth.asm",
    "sha256": "{assembly_sha256}"
  }},
  "elf_wrapper": {{
    "file": "not.elf",
    "text_offset": 64,
    "text_len": {},
    "sha256": "{elf_sha256}"
  }}
}}
"#,
        hex_lower(EVM_NOT_BYTECODE),
        program.instruction_limit(),
        program.normal_termination_instructions(),
        program.exceptional_termination_instructions(),
        full_bytes.len(),
        fragment_bytes.len(),
        body_word_end - body_word_start,
        body_bytes.len(),
        full_bytes.len(),
    );

    fs::write(config.out_dir.join("not.manifest.json"), manifest)
        .map_err(|e| format!("could not write not.manifest.json: {e}"))?;

    println!(
        "Extracted NOT (0x19) from ferreth@{}: {} words ({} bytes), body words [{}..{}), sha256={}",
        &compiler_head[..12],
        full_words,
        full_bytes.len(),
        body_word_start,
        body_word_end,
        full_sha256
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("extract-not error: {err}");
            ExitCode::FAILURE
        }
    }
}
