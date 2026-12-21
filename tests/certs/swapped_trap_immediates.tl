//! Adversarial must-refuse certificate test: two `brk #imm16` trap site immediates swapped
//! refused by `layout_check` trap map (`tests/certs/swapped_trap_immediates.tl`).
//!
//! Constructs an AArch64 physical function with two checked trap sites:
//! - site `0` (`TrapKind::Overflow`), expected out-of-line stub `brk #0` (`0xd420_0000`) at PC `8`;
//! - site `1` (`TrapKind::Bounds`), expected out-of-line stub `brk #1` (`0xd420_0020`) at PC `12`.
//!
//! Tampers with the emitted `.text` bytes by swapping the two `brk #imm16` words (`brk #1` at
//! PC `8` and `brk #0` at PC `12`) while keeping `LayoutWitnessX.trap_sites` expecting `imm16 = 0`
//! at PC `8` and `imm16 = 1` at PC `12`, and verifies that:
//! 1. `door::door::certify_bytes::<A64Isa<DefaultOracle, EmptyExts>>` refuses the tampered object
//!    with `CertErr::LayoutMismatch { sym: SymId(0), off: 8, .. }` (or `CertErr::Kernel(KErr)`
//!    with `KErrKind::TypeMismatch`);
//! 2. `machine::a64::isa::a64_is_trap_insn`, `pcb::layout::layout::check_trap_sites`, and
//!    `layout_check` evaluate to `false` in the kernel.

#![oracle(pass)]
#![run(0)]

use door::door::certify_bytes;
use door::types::{CertErr, FunHash, KErrKind, ObjHash, SymId};
use ir::dialect::{DefaultOracle, FunId, Pt, Radix, Tree};
use ir::fun::{Block, FunArena, Inst, Term};
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::a64::dialect::{A64FunSpecX, A64PhysD, A64PhysOpX};
use machine::a64::emit::{LayoutWitnessX, encode_nop, encode_ret};
use machine::a64::isa::{A64Insn, A64Isa, a64_decode_word, a64_is_trap_insn};
use machine::a64::trap::{TrapSiteEntryX, TrapTable, encode_brk_word};
use machine::mir::dialect::MirRegTyX;
use pcb::blk::syntax::Fun as GhostFun;
use pcb::corelang::ext::EmptyExts;
use pcb::dialect::FunId as GhostFunId;
use pcb::layout::isa::{
    Image as GhostImage, LayoutWitness as GhostLayoutWitness, ObjArch as GhostObjArch,
    ObjOs as GhostObjOs, SegPerm as GhostSegPerm, Segment as GhostSegment,
    TrapSiteEntry as GhostTrapSiteEntry,
};
use pcb::layout::layout::{check_trap_sites, layout_check};
use pcb::radix::Radix as GhostRadix;
use pcb::spec::Name as GhostName;
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;

/// Expected `brk #0` word for site `0` (`TrapKind::Overflow`).
pub const BRK_SITE_0_WORD: u32 = 0xd420_0000u32;

/// Expected `brk #1` word for site `1` (`TrapKind::Bounds`).
pub const BRK_SITE_1_WORD: u32 = 0xd420_0020u32;

/// Relative PC offset of trap site `0`'s stub inside the 16-byte function.
pub const STUB_0_OFF: u32 = 8u32;

/// Relative PC offset of trap site `1`'s stub inside the 16-byte function.
pub const STUB_1_OFF: u32 = 12u32;

/// Appends one 32-bit little-endian A64 word to `out`.
fn push_le32(out: &mut Vec<u8>, w: u32) with Alloc {
    out.push(u8::truncate(w));
    out.push(u8::truncate(w >> 8u32));
    out.push(u8::truncate(w >> 16u32));
    out.push(u8::truncate(w >> 24u32));
}

/// Builds an `a64.phys` function carrying two conditional trap sites (`0: Overflow`, `1: Bounds`).
pub fn build_two_trap_phys_fun() -> (fp: FunArena<A64PhysD<DefaultOracle, EmptyExts>>) with Alloc
    ensures fp.arity == 0u32 && fp.entry == 0u32
{
    let spec = A64FunSpecX::new(0u32, 0u32, Vec::new(), 0u32, false);
    let mut fp = FunArena::<A64PhysD<DefaultOracle, EmptyExts>>::new(0u32, 0u32, spec);
    let mut body: Vec<(Inst<A64PhysD<DefaultOracle, EmptyExts>>, Vec<MirRegTyX>)> = Vec::new();
    body.push((Inst::Op(A64PhysOpX::TrapIf(TrapKind::Overflow, Option::None), Vec::new()), Vec::new()));
    body.push((Inst::Op(A64PhysOpX::TrapIf(TrapKind::Bounds, Option::None), Vec::new()), Vec::new()));
    let blk0: Block<A64PhysD<DefaultOracle, EmptyExts>> = Block::new(Vec::new(), body, Term::Return(Vec::new()));
    let _ = fp.insert_block(0u32, blk0);
    let _ = fp.add_site(0u32, Pt::new(0u32, 0u32));
    let _ = fp.add_site(1u32, Pt::new(0u32, 1u32));
    fp
}

/// Builds the 16-byte `.text` buffer with swapped `brk #1` / `brk #0` stubs alongside the
/// honest `LayoutWitnessX` expecting `imm16 = 0` at PC `8` and `imm16 = 1` at PC `12`.
pub fn build_swapped_trap_artifact() -> (out: (Vec<u8>, LayoutWitnessX)) with Alloc
    ensures out.0.len() == 16usize
{
    let mut code: Vec<u8> = Vec::new();
    push_le32(&mut code, encode_nop());
    push_le32(&mut code, encode_ret());

    // Adversarial tamper: swap site 0 (`brk #0`) and site 1 (`brk #1`) stub words!
    push_le32(&mut code, encode_brk_word(1u16));
    push_le32(&mut code, encode_brk_word(0u16));

    let fid = FunId::from_raw(0x2002u64);
    let e0 = TrapSiteEntryX {
        fun: fid,
        site: 0u32,
        kind: TrapKind::Overflow,
        imm16: 0u16,
        abort_x0: Option::None,
    };
    let e1 = TrapSiteEntryX {
        fun: fid,
        site: 1u32,
        kind: TrapKind::Bounds,
        imm16: 1u16,
        abort_x0: Option::None,
    };

    // Exercise `TrapTable::record` / `lookup` cleanly without partial-moving out of `Drop`.
    let mut table = TrapTable::new();
    let _ = table.record(STUB_0_OFF, e0);
    let _ = table.record(STUB_1_OFF, e1);
    let _ = table.lookup(STUB_0_OFF);

    let mut trap_sites = Tree::<u32, TrapSiteEntryX>::new();
    let _ = trap_sites.insert(STUB_0_OFF, e0);
    let _ = trap_sites.insert(STUB_1_OFF, e1);

    let mut blk_offsets = Radix::<u32>::new();
    let _ = blk_offsets.push(0u32);
    let witness = LayoutWitnessX {
        fid,
        seg_idx: 0u32,
        code_off: 0u32,
        code_len: 16u32,
        blk_offsets,
        trap_sites,
    };
    (code, witness)
}

/// Submits the swapped-`brk` object to `door::certify_bytes::<A64Isa>` and asserts refusal
/// with `CertErr::LayoutMismatch` at offset `8` (or `CertErr::Kernel(KErrKind::TypeMismatch)`).
pub fn run_swapped_trap_immediates_probe() -> (exit_code: u8) with World + Alloc {
    let _fp = build_two_trap_phys_fun();
    let (tampered_code, _witness) = build_swapped_trap_artifact();

    // Confirm the two stub words at offsets 8 and 12 are genuinely swapped.
    let w0: u32 = (tampered_code[8usize] as u32)
        | ((tampered_code[9usize] as u32) << 8u32)
        | ((tampered_code[10usize] as u32) << 16u32)
        | ((tampered_code[11usize] as u32) << 24u32);
    let w1: u32 = (tampered_code[12usize] as u32)
        | ((tampered_code[13usize] as u32) << 8u32)
        | ((tampered_code[14usize] as u32) << 16u32)
        | ((tampered_code[15usize] as u32) << 24u32);
    if w0 != BRK_SITE_1_WORD || w1 != BRK_SITE_0_WORD {
        return 1u8;
    }

    let obj_hash = ObjHash::from_digest(blake3::hash(tampered_code.as_slice()));
    let phys_hash = FunHash::from_digest(blake3::hash(b"tests::certs::swapped_trap::phys_fun"));
    if obj_hash.is_zero() || phys_hash.is_zero() {
        return 2u8;
    }

    let res = certify_bytes::<A64Isa<DefaultOracle, EmptyExts>>(obj_hash, SymId(0u32), phys_hash);
    match res {
        Result::Err(CertErr::LayoutMismatch { sym, off, diag: _ }) => {
            if sym == SymId(0u32) && (off == (STUB_0_OFF as u64) || off == (STUB_1_OFF as u64)) {
                0u8
            } else {
                3u8
            }
        }
        Result::Err(CertErr::Kernel(kerr)) => {
            if kerr.kind == KErrKind::TypeMismatch {
                0u8
            } else {
                4u8
            }
        }
        Result::Err(_) => 5u8,
        Result::Ok(_) => 6u8,
    }
}

/// Ghost tampered byte map placing `brk #1` at offset `8` and `brk #0` at offset `12`.
pub open(pub) ghost fn ghost_swapped_trap_bytes() -> GhostRadix<u8> {
    GhostRadix::of_seq(Seq::from([
        0x1fu8, 0x20u8, 0x03u8, 0xd5u8,
        0xc0u8, 0x03u8, 0x5fu8, 0xd6u8,
        0x20u8, 0x00u8, 0x20u8, 0xd4u8,
        0x00u8, 0x00u8, 0x20u8, 0xd4u8,
    ]))
}

/// Ghost honest `LayoutWitness` expecting `imm16 = 0` at offset `8` and `imm16 = 1` at offset `12`.
pub open(pub) ghost fn ghost_expected_trap_witness() -> GhostLayoutWitness {
    let fid = GhostFunId(0x2002u64);
    let e0 = GhostTrapSiteEntry {
        fun: fid,
        site: 0,
        kind: TrapKind::Overflow,
        imm16: 0,
        abort_x0: Option::None,
    };
    let e1 = GhostTrapSiteEntry {
        fun: fid,
        site: 1,
        kind: TrapKind::Bounds,
        imm16: 1,
        abort_x0: Option::None,
    };
    let right = GhostTree::Node(GhostTree::Leaf, 12, e1, GhostTree::Leaf);
    GhostLayoutWitness {
        fid,
        seg_idx: 0,
        code_off: 0,
        code_len: 16,
        blk_offsets: GhostRadix::of_seq(Seq::from([0])),
        trap_sites: GhostTree::Node(GhostTree::Leaf, 8, e0, right),
    }
}

/// Ghost must-refuse law: decoding `brk #1` at site `0`'s stub fails `a64_is_trap_insn` for
/// expected `imm16 = 0`, and decoding `brk #0` at site `1`'s stub fails for expected `imm16 = 1`.
pub law swapped_brk_immediates_fail_trap_insn_check()
    ensures a64_decode_word(BRK_SITE_1_WORD as Nat) == Option::Some(A64Insn::Brk(1))
    ensures a64_is_trap_insn(TrapKind::Overflow, 0, Option::None, A64Insn::Brk(1)) == false
    ensures a64_is_trap_insn(TrapKind::Bounds, 1, Option::None, A64Insn::Brk(0)) == false
{
    by crush([a64_decode_word, a64_is_trap_insn, BRK_SITE_1_WORD])
}

/// Ghost must-refuse law: `check_trap_sites` and `layout_check` return `false` when the two
/// `brk #imm16` stubs in `.text` are swapped relative to `ghost_expected_trap_witness()`.
pub law swapped_trap_immediates_refused_by_layout_check(
    fp: GhostFun<A64PhysD<DefaultOracle, EmptyExts>>,
)
    ensures check_trap_sites::<A64Isa<DefaultOracle, EmptyExts>>(
        ghost_swapped_trap_bytes(),
        &fp,
        &ghost_expected_trap_witness(),
    ) == false
    ensures layout_check::<A64Isa<DefaultOracle, EmptyExts>>(
        &fp,
        &GhostImage {
            arch: GhostObjArch::Aarch64,
            os: GhostObjOs::Linux,
            segments: GhostRadix::of_seq(Seq::from([GhostSegment {
                name: GhostName(1u64),
                vaddr: 0x40_1000,
                filesz: 16,
                memsz: 16,
                align: 4096,
                perm: GhostSegPerm::RX,
                bytes: ghost_swapped_trap_bytes(),
            }])),
            num_segments: 1,
            syms: GhostTree::Leaf,
            fixups: Seq::empty(),
            entry_seg: 0,
            entry_off: 0,
            requested_stack: 8_388_608,
        },
        &ghost_expected_trap_witness(),
        &GhostTree::Leaf,
    ) == false
{
    by crush([
        check_trap_sites,
        layout_check,
        ghost_swapped_trap_bytes,
        ghost_expected_trap_witness,
        swapped_brk_immediates_fail_trap_insn_check,
    ])
}

/// Entry point executing the adversarial swapped-trap-immediates probe (`0` iff refused).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_swapped_trap_immediates_probe();
    if probe_code != 0u8 {
        trap(TrapKind::Abort(probe_code as u16));
    }
    0u8
}

/// Oracle agreement law: every non-trapping execution of `main()` returns `0u8`
/// (any unexpected acceptance aborts via `TrapKind::Abort(probe_code)` at Stage 5).
pub law main_returns_run() with World + Alloc + trap
    ensures forall code: u8 { main() returns code ==> code == 0u8 }
    by crush([main::body]);
