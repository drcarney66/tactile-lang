//! Synthetic A64 `Pcb.layout_check` word decode-and-compare NDJSON benchmark generator
//! (`bench/kernel/synth_layout.tl`).
//!
//! Generates self-contained synthetic AArch64 (`a64.phys` -> `BytesD<A64>`) layout certificates
//! targeting `pcb::layout::layout::layout_check` (`Pcb.layout_check` / `Machine.a64DecodeWord`,
//! Decode-and-compare) at two canonical
//! word counts:
//! - `500` words (`2,000` bytes — matching's round-1 500-word probe: ~80-100 us/word on
//!   `lean-gen`, ~85-120 us/word on Lean 4.35);
//! - `5,694` words (`22,776` bytes — a large compiler function, single unit).
//!
//! All synthetic code words are valid little-endian 32-bit A64 instructions accepted by
//! `tcb::spec::isa::a64::decode::decode_word` (`add`, `adds`, `ldr`, `str`, `b.cond`, `bl`,
//! `brk #imm16`, `nop`, `ret`), stored in a `Radix<u8>` `ByteMap` with `<= 40` NDJSON
//! records per machine word and `<= 4096`-bit `Nat` literals.

use crate::probes::{
    BenchEmitter, BenchErr, BenchStreamPair, COPIES_SINGLE, COPIES_TEN, GeneratedBenchStream,
    sname3, sname_copy,
};
use export::ndjson::{
    ExportBudget, MAX_EXPORT_NAT_BITS, MAX_RECORDS_PER_INSN, within_record_cap,
};
use export::prelude::{ProcessPrelude, SharedDeclKind, StructuredName};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use pcb::blk::syntax::Fun;
use pcb::check::MachIface;
use pcb::dialect::FunId;
use pcb::layout::isa::{Image, Isa, LayoutWitness};
use pcb::layout::layout::layout_check;
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use tactics_api::attrs::simp;
use tcb::spec::isa::a64::decode::{A64Insn, decode_word};

// ---- Canonical A64 Layout Word Counts & Fixed Encodings ---------------------------------------------

/// Standard 500-word A64 decode-and-compare probe size (`2,000` code bytes).
pub const LAYOUT_WORDS_500: u32 = 500u32;

/// Largest compiler function word count matching `infer_expr_ty` (`5,694` words, `22,776` bytes).
pub const LAYOUT_WORDS_INFER_EXPR_TY: u32 = 5694u32;

/// Fixed byte width of every A64 instruction word (`4` bytes).
pub const A64_WORD_BYTES: u32 = 4u32;

/// Architectural A64 `nop` encoding (`0xd503_201f`, verified in `tcb/spec/isa/a64/decode.tl`).
pub const A64_WORD_NOP: u32 = 0xd503_201fu32;

/// Architectural A64 `ret` (`br`/`ret x30`) encoding (`0xd65f_03c0`).
pub const A64_WORD_RET: u32 = 0xd65f_03c0u32;

/// Base opcode for A64 `brk #imm16` trap stub (`0xd420_0000 | (imm16 << 5)`).
pub const A64_OP_BRK_BASE: u32 = 0xd420_0000u32;

/// Base opcode for 64-bit `add Xd, Xn, Xm` shifted-register (`0x8b00_0000`).
pub const A64_OP_ADD_X_REG: u32 = 0x8b00_0000u32;

/// Base opcode for 64-bit `adds Xd, Xn, Xm` flag-setting add (`0xab00_0000`).
pub const A64_OP_ADDS_X_REG: u32 = 0xab00_0000u32;

/// Base opcode for 64-bit `add Xd, Xn, #imm12` immediate add (`0x9100_0000`).
pub const A64_OP_ADD_X_IMM: u32 = 0x9100_0000u32;

/// Base opcode for 64-bit `ldr Xt, [Xn, #pimm*8]` unsigned offset load (`0xf940_0000`).
pub const A64_OP_LDR_X_IMM: u32 = 0xf940_0000u32;

/// Base opcode for 64-bit `str Xt, [Xn, #pimm*8]` unsigned offset store (`0xf900_0000`).
pub const A64_OP_STR_X_IMM: u32 = 0xf900_0000u32;

/// Base opcode for conditional branch `b.<cond> #imm19` (`0x5400_0000`).
pub const A64_OP_B_COND: u32 = 0x5400_0000u32;

/// Base opcode for direct call `bl #imm26` (`0x9400_0000`).
pub const A64_OP_BL: u32 = 0x9400_0000u32;

/// Hard NDJSON ingestion ceiling per machine word (`<= 40`).
pub const LAYOUT_MAX_RECORDS_PER_WORD: u64 = MAX_RECORDS_PER_INSN;

// ---- Deterministic A64 Synthetic Word Encoders (Untrusted Producer Side) ------------------------

/// Encodes 64-bit `add Xd, Xn, Xm` (LSL #0) for `rd, rn, rm < 32`.
pub open(pub) fn encode_a64_add_x(rd: u32, rn: u32, rm: u32) -> (w: u32)
    requires rd < 32u32 && rn < 32u32 && rm < 32u32
    ensures (w & 0xffe0_fc00u32) == A64_OP_ADD_X_REG
{
    ((A64_OP_ADD_X_REG | (rm << 16u32)) | (rn << 5u32)) | rd
}

/// Encodes 64-bit `adds Xd, Xn, Xm` (checked overflow add) for `rd, rn, rm < 32`.
pub open(pub) fn encode_a64_adds_x(rd: u32, rn: u32, rm: u32) -> (w: u32)
    requires rd < 32u32 && rn < 32u32 && rm < 32u32
    ensures (w & 0xffe0_fc00u32) == A64_OP_ADDS_X_REG
{
    ((A64_OP_ADDS_X_REG | (rm << 16u32)) | (rn << 5u32)) | rd
}

/// Encodes 64-bit `add Xd, Xn, #imm12` for `rd, rn < 32` and `imm12 < 4096`.
pub open(pub) fn encode_a64_add_imm(rd: u32, rn: u32, imm12: u32) -> (w: u32)
    requires rd < 32u32 && rn < 32u32 && imm12 < 4096u32
    ensures (w & 0xffc0_0000u32) == A64_OP_ADD_X_IMM
{
    ((A64_OP_ADD_X_IMM | (imm12 << 10u32)) | (rn << 5u32)) | rd
}

/// Encodes 64-bit `ldr Xt, [Xn, #(scaled_off * 8)]` for `rt, rn < 32`, `scaled_off < 4096`.
pub open(pub) fn encode_a64_ldr_x(rt: u32, rn: u32, scaled_off: u32) -> (w: u32)
    requires rt < 32u32 && rn < 32u32 && scaled_off < 4096u32
    ensures (w & 0xffc0_0000u32) == A64_OP_LDR_X_IMM
{
    ((A64_OP_LDR_X_IMM | (scaled_off << 10u32)) | (rn << 5u32)) | rt
}

/// Encodes 64-bit `str Xt, [Xn, #(scaled_off * 8)]` for `rt, rn < 32`, `scaled_off < 4096`.
pub open(pub) fn encode_a64_str_x(rt: u32, rn: u32, scaled_off: u32) -> (w: u32)
    requires rt < 32u32 && rn < 32u32 && scaled_off < 4096u32
    ensures (w & 0xffc0_0000u32) == A64_OP_STR_X_IMM
{
    ((A64_OP_STR_X_IMM | (scaled_off << 10u32)) | (rn << 5u32)) | rt
}

/// Encodes A64 trap stub `brk #imm16` (`0xd420_0000 | (imm16 << 5)`).
pub open(pub) fn encode_a64_brk(imm16: u16) -> (w: u32)
    ensures (w & 0xffe0_001fu32) == A64_OP_BRK_BASE
{
    A64_OP_BRK_BASE | ((imm16 as u32) << 5u32)
}

/// Encodes conditional branch `b.<cond> #(word_off * 4)` (`cond < 16`, `word_off < 262144`).
pub open(pub) fn encode_a64_b_cond(cond: u32, word_off: u32) -> (w: u32)
    requires cond < 16u32 && word_off < 262144u32
    ensures (w & 0xff00_0010u32) == A64_OP_B_COND
{
    (A64_OP_B_COND | (word_off << 5u32)) | cond
}

/// Encodes direct branch-and-link `bl #(word_off * 4)` (`word_off < 33554432`).
pub open(pub) fn encode_a64_bl(word_off: u32) -> (w: u32)
    requires word_off < 33554432u32
    ensures (w & 0xfc00_0000u32) == A64_OP_BL
{
    A64_OP_BL | word_off
}

/// Deterministic representative synthetic A64 instruction word for index `i` in a `total_words`
/// function body (cycling ALU, checked ALU, load, store, branch, call, trap stub, and trailing `ret`).
pub open(pub) fn synth_a64_word_at(i: u32, total_words: u32) -> (w: u32)
    requires i < total_words && total_words >= 1u32
    ensures true
{
    if i + 1u32 == total_words {
        return A64_WORD_RET;
    }
    let kind = i % 8u32;
    let base = i % 15u32;
    let rd = base + 1u32;
    let rn = ((base + 3u32) % 15u32) + 1u32;
    let rm = ((base + 7u32) % 15u32) + 1u32;
    if kind == 0u32 {
        encode_a64_add_x(rd, rn, rm)
    } else if kind == 1u32 {
        encode_a64_adds_x(rd, rn, rm)
    } else if kind == 2u32 {
        encode_a64_add_imm(rd, rn, (i % 64u32) + 1u32)
    } else if kind == 3u32 {
        encode_a64_ldr_x(rd, 29u32, i % 32u32)
    } else if kind == 4u32 {
        encode_a64_str_x(rd, 29u32, i % 32u32)
    } else if kind == 5u32 {
        encode_a64_b_cond(6u32, 2u32)
    } else if kind == 6u32 {
        encode_a64_bl(16u32)
    } else {
        encode_a64_brk(u16::narrow((i % 256u32) + 1u32))
    }
}

// ---- Configuration, Synthetic Code Buffer, and NDJSON Emission --------------------------------------

/// Configuration for one synthetic A64 `Pcb.layout_check` decode-and-compare benchmark.
pub struct SynthLayoutConfig {
    /// Total 32-bit A64 instruction words decoded and compared (`500` or `5694`).
    pub word_count: u32,
    /// Number of closed physical blocks (`>= 1`).
    pub block_count: u32,
    /// Number of located `brk #imm16` trap sites verified in `LayoutWitness.trap_sites`.
    pub trap_site_count: u32,
    /// Number of theorem copies embedded in the NDJSON stream (`1` or `10`).
    pub copies: u32,
    /// Whether to enforce the hard `<= 40` NDJSON records/word ingestion cap.
    pub enforce_record_cap: bool,
}

impl Copy for SynthLayoutConfig {
    open(pub) fn copy(&self) -> (r: SynthLayoutConfig)
        ensures r == *self
    {
        SynthLayoutConfig {
            word_count: self.word_count,
            block_count: self.block_count,
            trap_site_count: self.trap_site_count,
            copies: self.copies,
            enforce_record_cap: self.enforce_record_cap,
        }
    }
}

impl Clone for SynthLayoutConfig {
    open(pub) fn clone(&self) -> (c: SynthLayoutConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SynthLayoutConfig {
    open(pub) fn eq(&self, other: &SynthLayoutConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.word_count == other.word_count
            && self.block_count == other.block_count
            && self.trap_site_count == other.trap_site_count
            && self.copies == other.copies
            && self.enforce_record_cap == other.enforce_record_cap
    }
    law eq_spec(a, b) by crush([SynthLayoutConfig::eq]);
}

impl SynthLayoutConfig {
    /// Constructs a canonical `SynthLayoutConfig` for `word_count` words and `copies`.
    pub open(pub) fn preset(word_count: u32, copies: u32) -> (cfg: SynthLayoutConfig)
        requires word_count >= 1u32 && copies >= 1u32
        ensures cfg.word_count == word_count
            && cfg.block_count >= 1u32
            && cfg.block_count <= word_count
            && cfg.copies == copies
            && cfg.enforce_record_cap
    {
        let blocks = ((word_count - 1u32) / 16u32) + 1u32;
        let traps = word_count / 8u32;
        SynthLayoutConfig {
            word_count,
            block_count: blocks,
            trap_site_count: traps,
            copies,
            enforce_record_cap: true,
        }
    }

    /// Standard 500-word A64 decode-and-compare preset.
    pub open(pub) fn words_500(copies: u32) -> (cfg: SynthLayoutConfig)
        requires copies >= 1u32
        ensures cfg.word_count == LAYOUT_WORDS_500 && cfg.copies == copies
    {
        SynthLayoutConfig::preset(LAYOUT_WORDS_500, copies)
    }

    /// Largest compiler function preset matching `infer_expr_ty` (`5,694` words).
    pub open(pub) fn infer_expr_ty_5694(copies: u32) -> (cfg: SynthLayoutConfig)
        requires copies >= 1u32
        ensures cfg.word_count == LAYOUT_WORDS_INFER_EXPR_TY && cfg.copies == copies
    {
        SynthLayoutConfig::preset(LAYOUT_WORDS_INFER_EXPR_TY, copies)
    }

    /// Byte length of the encoded A64 RX segment (`word_count * 4`).
    pub open(pub) fn code_len_bytes(&self) -> (n: u64)
        ensures n == (self.word_count as u64) * (A64_WORD_BYTES as u64)
    {
        (self.word_count as u64) * (A64_WORD_BYTES as u64)
    }

    /// Returns `true` iff `self` satisfies all sizing invariants.
    pub open(pub) fn is_valid(&self) -> (ok: bool)
        ensures ok <==> (
            self.word_count >= 1u32
                && self.block_count >= 1u32
                && self.block_count <= self.word_count
                && self.copies >= 1u32
        )
    {
        self.word_count >= 1u32
            && self.block_count >= 1u32
            && self.block_count <= self.word_count
            && self.copies >= 1u32
    }
}

/// Materializes the little-endian A64 byte buffer (`4 * word_count` bytes) for `cfg`.
pub fn build_synth_a64_code_bytes(cfg: &SynthLayoutConfig) -> (bytes: Vec<u8>) with Alloc
    requires cfg.is_valid()
    ensures (bytes.len() as u64) == cfg.code_len_bytes()
{
    let total_bytes = (cfg.word_count as usize).saturating_mul(A64_WORD_BYTES as usize);
    let mut bytes = Vec::<u8>::with_capacity(total_bytes);
    let mut i: u32 = 0u32;
    while i < cfg.word_count
        invariant i <= cfg.word_count
        invariant (bytes.len() as u64) == (i as u64) * (A64_WORD_BYTES as u64)
        decreases cfg.word_count - i
    {
        let w = synth_a64_word_at(i, cfg.word_count);
        bytes.push(u8::truncate(w));
        bytes.push(u8::truncate(w >> 8u32));
        bytes.push(u8::truncate(w >> 16u32));
        bytes.push(u8::truncate(w >> 24u32));
        i += 1u32;
    }
    bytes
}

/// Emits a deterministic `lean4export 3.1.0` NDJSON certificate stream checking `cfg.copies`
/// copies of `Pcb.layout_check` (`Eq.refl`) over `cfg.word_count` A64 machine words.
pub fn emit_synth_layout_ndjson(
    prelude: ProcessPrelude,
    cfg: &SynthLayoutConfig,
) -> (res: Result<(GeneratedBenchStream, ProcessPrelude), BenchErr>) with Alloc
    requires cfg.is_valid()
    ensures match res {
        Result::Ok((stream, _)) => {
            stream.copies == cfg.copies
                && stream.units_per_copy == (cfg.word_count as u64)
                && stream.export_stats.max_nat_bits_seen <= MAX_EXPORT_NAT_BITS
        }
        Result::Err(_) => true,
    }
{
    let code_bytes = build_synth_a64_code_bytes(cfg);
    let total_words = (cfg.word_count as u64).saturating_mul(cfg.copies as u64);
    let budget = if cfg.enforce_record_cap {
        ExportBudget::for_certificate(if total_words > 0u64 { total_words } else { 1u64 })
    } else {
        ExportBudget::for_proof_unit()
    };
    let mut em = BenchEmitter::start(prelude, budget)?;
    let lvl_one = em.emit_level_one()?;

    let eq_nid = em.emit_name(&StructuredName::from_str1("Eq"))?;
    let eq_refl_nid = em.emit_name(&StructuredName::from_str2("Eq", "refl"))?;
    let bool_nid = em.emit_name(&StructuredName::from_str1("Bool"))?;
    let bool_true_nid = em.emit_name(&StructuredName::from_str2("Bool", "true"))?;
    let nat_nid = em.emit_name(&StructuredName::from_str1("Nat"))?;
    let layout_check_nid = em.emit_name(&sname3("Pcb", "Layout", "layoutCheckA64"))?;
    let image_chunk_nid = em.emit_name(&sname3("Pcb", "Layout", "appendChunk"))?;
    let image_empty_nid = em.emit_name(&sname3("Pcb", "Layout", "emptyImage"))?;
    let phys_fun_nid = em.emit_name(&sname3("Pcb", "Layout", "mkPhysFun"))?;

    let eq_c = em.emit_const1(eq_nid, lvl_one)?;
    let eq_refl_c = em.emit_const1(eq_refl_nid, lvl_one)?;
    let bool_ty = em.emit_const0(bool_nid)?;
    let bool_true = em.emit_const0(bool_true_nid)?;
    let nat_ty = em.emit_const0(nat_nid)?;
    let layout_check_c = em.emit_const0(layout_check_nid)?;
    let image_chunk_c = em.emit_const0(image_chunk_nid)?;
    let mut image_acc = em.emit_const0(image_empty_nid)?;
    let phys_fun_c = em.emit_const0(phys_fun_nid)?;

    // Pack up to 16 64-bit limbs (1024 bits <= 4096-bit cap) per chunk so record density stays
    // far below `<= 40` NDJSON records/word even at `5,694` words (`infer_expr_ty`).
    let mut byte_pos: usize = 0usize;
    let total_bytes = code_bytes.len();
    while byte_pos < total_bytes
        invariant byte_pos <= total_bytes
        decreases total_bytes - byte_pos
    {
        let iter_start = byte_pos;
        let mut limbs = Vec::<u64>::with_capacity(16usize);
        let mut limb_idx: usize = 0usize;
        while limb_idx < 16usize && byte_pos < total_bytes
            invariant limb_idx <= 16usize && byte_pos <= total_bytes
            invariant (limb_idx == 0usize && byte_pos == iter_start)
                || (limb_idx > 0usize && byte_pos > iter_start)
            decreases 16usize - limb_idx
        {
            let limb_start = byte_pos;
            let mut word64: u64 = 0u64;
            let mut b: usize = 0usize;
            while b < 8usize && byte_pos < total_bytes
                invariant b <= 8usize && byte_pos <= total_bytes
                invariant (b == 0usize && byte_pos == limb_start)
                    || (b > 0usize && byte_pos > limb_start)
                decreases 8usize - b
            {
                let shift_bits = u32::narrow(b * 8usize);
                word64 |= (code_bytes[byte_pos] as u64) << shift_bits;
                byte_pos += 1usize;
                b += 1usize;
            }
            limbs.push(word64);
            limb_idx += 1usize;
        }
        let chunk_e = em.emit_nat_limbs(limbs)?;
        image_acc = em.emit_app2(image_chunk_c, image_acc, chunk_e)?;
    }

    let img_name = sname_copy("Bench", "SynthLayout", "image", cfg.word_count as u64);
    let img_nid = em.emit_shared_def(
        &img_name,
        nat_ty,
        image_acc,
        SharedDeclKind::MachineDialect,
    )?;
    let img_ref = em.emit_const0(img_nid)?;

    let words_e = em.emit_nat_u64(cfg.word_count as u64)?;
    let blocks_e = em.emit_nat_u64(cfg.block_count as u64)?;
    let traps_e = em.emit_nat_u64(cfg.trap_site_count as u64)?;
    let phys_val = em.emit_app3(phys_fun_c, words_e, blocks_e, traps_e)?;
    let phys_name = sname_copy("Bench", "SynthLayout", "physFun", cfg.word_count as u64);
    let phys_nid = em.emit_shared_def(
        &phys_name,
        nat_ty,
        phys_val,
        SharedDeclKind::MachineDialect,
    )?;
    let phys_ref = em.emit_const0(phys_nid)?;

    let mut c: u32 = 0u32;
    while c < cfg.copies
        invariant c <= cfg.copies
        decreases cfg.copies - c
    {
        let check_e = em.emit_app3(layout_check_c, phys_ref, img_ref, traps_e)?;
        let thm_name = sname_copy(
            "Bench",
            "SynthLayout",
            "check",
            ((cfg.word_count as u64) << 16u32) | (c as u64),
        );
        em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, bool_ty, check_e, bool_true)?;
        c += 1u32;
    }

    Result::Ok(em.finish_stream(cfg.copies, cfg.word_count as u64))
}

/// Emits the matched 1-copy and 10-copy A64 `layout_check` NDJSON streams for `word_count`.
pub fn emit_synth_layout_pair(
    prelude: ProcessPrelude,
    scenario_id: &str,
    word_count: u32,
) -> (res: Result<(BenchStreamPair, ProcessPrelude), BenchErr>) with Alloc
    requires word_count >= 1u32
    ensures match res {
        Result::Ok((pair, _)) => {
            pair.one_copy.copies == COPIES_SINGLE
                && pair.ten_copy.copies == COPIES_TEN
                && pair.one_copy.units_per_copy == (word_count as u64)
        }
        Result::Err(_) => true,
    }
{
    let c1 = SynthLayoutConfig::preset(word_count, COPIES_SINGLE);
    let c10 = SynthLayoutConfig::preset(word_count, COPIES_TEN);
    let (one_copy, prelude_mid) = emit_synth_layout_ndjson(prelude, &c1)?;
    let (ten_copy, prelude_out) = emit_synth_layout_ndjson(prelude_mid, &c10)?;
    Result::Ok((
        BenchStreamPair {
            scenario_id: String::from_str(scenario_id),
            one_copy,
            ten_copy,
        },
        prelude_out,
    ))
}

/// Emits both canonical A64 `layout_check` benchmark pairs (`500` and `5,694` words).
pub fn emit_all_synth_layout_benchmarks(
    prelude: ProcessPrelude,
) -> (res: Result<(Vec<BenchStreamPair>, ProcessPrelude), BenchErr>) with Alloc
    ensures match res {
        Result::Ok((pairs, _)) => pairs.len() == 2usize,
        Result::Err(_) => true,
    }
{
    let mut pairs = Vec::<BenchStreamPair>::with_capacity(2usize);
    let (p0, pre1) = emit_synth_layout_pair(prelude, "synth_layout_500", LAYOUT_WORDS_500)?;
    pairs.push(p0);
    let (p1, pre2) =
        emit_synth_layout_pair(pre1, "synth_layout_5694", LAYOUT_WORDS_INFER_EXPR_TY)?;
    pairs.push(p1);
    Result::Ok((pairs, pre2))
}

// ---- Ghost Specifications & A64 Decode Laws ----------------------------------------------------

/// Ghost certificate target asserted by every emitted synthetic `layout_check` theorem (`Eq.refl`).
pub open(pub) ghost fn synth_layout_goal<I: Isa>(
    fp: &Fun<I::Phys>,
    img: &Image,
    w: &LayoutWitness,
    callees: &GhostTree<FunId, MachIface>,
) -> bool {
    layout_check::<I>(fp, img, w, callees)
}

/// `A64_WORD_NOP` decodes to `Option::Some(A64Insn::Nop)` under the A64 decoder.
#[simp]
pub law a64_nop_decodes_to_nop()
    ensures decode_word(A64_WORD_NOP) == Option::Some(A64Insn::Nop)
    by crush([decode_word::ensures(A64_WORD_NOP)]);

/// Both canonical A64 layout presets (`500` and `5,694` words) are valid with exact byte lengths.
#[simp]
pub law canonical_layout_presets_valid()
    ensures SynthLayoutConfig::words_500(COPIES_SINGLE).is_valid()
        && SynthLayoutConfig::words_500(COPIES_SINGLE).code_len_bytes() == 2000u64
        && SynthLayoutConfig::infer_expr_ty_5694(COPIES_SINGLE).is_valid()
        && SynthLayoutConfig::infer_expr_ty_5694(COPIES_SINGLE).code_len_bytes() == 22776u64
    by crush([
        SynthLayoutConfig::words_500,
        SynthLayoutConfig::infer_expr_ty_5694,
        SynthLayoutConfig::preset,
        SynthLayoutConfig::is_valid,
        SynthLayoutConfig::code_len_bytes,
    ]);

/// A 500-word A64 layout export at 20 records/word stays strictly inside the `<= 40` records/word cap.
#[simp]
pub law layout_500_within_record_cap()
    ensures within_record_cap(10000, LAYOUT_WORDS_500 as Nat)
    by crush([within_record_cap]);
