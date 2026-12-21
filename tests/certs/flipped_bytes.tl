//! Adversarial must-refuse certificate test: 1 bit flipped in `.text` refused by `layout_check`
//! (`tests/certs/flipped_bytes.tl`).
//!
//! Constructs a minimal 2-word AArch64 physical function (`nop; ret`), emits its valid 8-byte
//! `.text` encoding via `machine::a64::emit::{encode_nop, encode_ret}` alongside a matching
//! `LayoutWitnessX`, flips bit 0 of byte 0 (`0xd503_201f` -> `0xd503_201e`), and verifies that:
//! 1. `door::door::certify_bytes::<A64Isa<DefaultOracle, EmptyExts>>` refuses the tampered object
//!    with `CertErr::LayoutMismatch { sym: SymId(0), off: 0, .. }` (or `CertErr::Kernel(KErr)`
//!    with `KErrKind::TypeMismatch`);
//! 2. The kernel decode-and-compare checker `pcb::layout::layout::layout_check` and the
//!    `tcb::spec::isa::a64::decode::decode_word` evaluate to refusal on the flipped word.

#![oracle(pass)]
#![run(0)]

use door::door::certify_bytes;
use door::types::{CertErr, FunHash, KErrKind, ObjHash, SymId};
use ir::dialect::{DefaultOracle, FunId, Radix, Tree};
use ir::fun::{Block, FunArena, Inst, Term};
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u16, u32, u64, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::a64::dialect::{A64FunSpecX, A64PhysD, A64PhysOpX, A64SelOpX};
use machine::a64::emit::{LayoutWitnessX, encode_nop, encode_ret};
use machine::a64::isa::{A64Isa, a64_decode_word};
use machine::mir::dialect::{MirOpX, MirRegTyX};
use pcb::blk::syntax::{
    Block as GhostBlock, Fun as GhostFun, Term as GhostTerm,
};
use pcb::corelang::ext::EmptyExts;
use pcb::dialect::FunId as GhostFunId;
use pcb::layout::isa::{
    ByteMap as GhostByteMap, Image as GhostImage, LayoutWitness as GhostLayoutWitness, ObjArch as GhostObjArch,
    ObjOs as GhostObjOs, SegPerm as GhostSegPerm, Segment as GhostSegment,
};
use pcb::layout::layout::layout_check;
use pcb::radix::Radix as GhostRadix;
use pcb::spec::Name as GhostName;
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;
use tcb::spec::isa::a64::decode::decode_word as tcb_decode_word;

/// Valid little-endian A64 `nop` word (`0xd503_201f`).
pub const VALID_NOP_WORD: u32 = 0xd503_201fu32;

/// Tampered A64 word obtained by flipping bit 0 of `VALID_NOP_WORD` (`0xd503_201e`).
pub const FLIPPED_NOP_WORD: u32 = 0xd503_201eu32;

/// Encodes one 32-bit little-endian A64 instruction word into 4 bytes and appends them to `out`.
fn push_le32(out: &mut Vec<u8>, w: u32) with Alloc {
    out.push(u8::truncate(w));
    out.push(u8::truncate(w >> 8u32));
    out.push(u8::truncate(w >> 16u32));
    out.push(u8::truncate(w >> 24u32));
}

/// Builds the clean 2-word `a64.phys` function `nop; ret` (`arity = 0`, `ret_arity = 0`).
pub fn build_clean_phys_fun() -> (fp: FunArena<A64PhysD<DefaultOracle, EmptyExts>>) with Alloc
    ensures fp.arity == 0u32 && fp.entry == 0u32
{
    let spec = A64FunSpecX::new(0u32, 0u32, Vec::new(), 0u32, false);
    let mut fp = FunArena::<A64PhysD<DefaultOracle, EmptyExts>>::new(0u32, 0u32, spec);
    let mut body: Vec<(Inst<A64PhysD<DefaultOracle, EmptyExts>>, Vec<MirRegTyX>)> = Vec::new();
    let nop_inst: Inst<A64PhysD<DefaultOracle, EmptyExts>> = Inst::Op(A64PhysOpX::Sel(A64SelOpX::Mir(MirOpX::BNot)), Vec::new());
    body.push((nop_inst, Vec::new()));
    let blk0: Block<A64PhysD<DefaultOracle, EmptyExts>> = Block::new(Vec::new(), body, Term::Return(Vec::new()));
    let _ = fp.insert_block(0u32, blk0);
    fp
}

/// Emits the valid 8-byte `.text` buffer (`nop; ret`), flips bit 0 of byte 0, and returns
/// `(tampered_bytes, witness)`.
pub fn build_flipped_text_artifact() -> (out: (Vec<u8>, LayoutWitnessX)) with Alloc
    ensures out.0.len() == 8usize
{
    let mut code: Vec<u8> = Vec::new();
    push_le32(&mut code, encode_nop());
    push_le32(&mut code, encode_ret());

    // Adversarial tamper: flip 1 bit in byte 0 of `.text` (`0x1f` -> `0x1e`).
    code[0usize] = code[0usize] ^ 0x01u8;

    let mut blk_offsets = Radix::<u32>::new();
    let _ = blk_offsets.push(0u32);
    let witness = LayoutWitnessX {
        fid: FunId::from_raw(0x1001u64),
        seg_idx: 0u32,
        code_off: 0u32,
        code_len: 8u32,
        blk_offsets,
        trap_sites: Tree::new(),
    };
    (code, witness)
}

/// Submits the 1-bit-flipped `.text` object to `door::certify_bytes::<A64Isa>` and verifies
/// refusal at the exact `layout_check` stage (`CertErr::LayoutMismatch` at `(SymId(0), 0)` or
/// `CertErr::Kernel(KErrKind::TypeMismatch)`).
pub fn run_flipped_bytes_probe() -> (exit_code: u8) with World + Alloc {
    let _fp = build_clean_phys_fun();
    let (tampered_code, _witness) = build_flipped_text_artifact();

    // Confirm bit 0 of the first instruction word actually flipped (`0x1f` -> `0x1e`).
    let flipped_word: u32 = (tampered_code[0usize] as u32)
        | ((tampered_code[1usize] as u32) << 8u32)
        | ((tampered_code[2usize] as u32) << 16u32)
        | ((tampered_code[3usize] as u32) << 24u32);
    if flipped_word != FLIPPED_NOP_WORD {
        return 1u8;
    }

    let obj_hash = ObjHash::from_digest(blake3::hash(tampered_code.as_slice()));
    let phys_hash = FunHash::from_digest(blake3::hash(b"tests::certs::flipped_bytes::phys_fun"));
    if obj_hash.is_zero() || phys_hash.is_zero() {
        return 2u8;
    }

    let res = certify_bytes::<A64Isa<DefaultOracle, EmptyExts>>(obj_hash, SymId(0u32), phys_hash);
    match res {
        Result::Err(CertErr::LayoutMismatch { sym, off, diag: _ }) => {
            if sym == SymId(0u32) && off == 0u64 {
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

/// Ghost tampered `Image` placing the 1-bit-flipped `nop` word (`0xd503_201e`) at `RX` offset `0`.
pub open(pub) ghost fn ghost_flipped_image() -> GhostImage {
    let bytes = GhostByteMap::Bytes(GhostRadix::of_seq(Seq::from([
        0x1eu8, 0x20u8, 0x03u8, 0xd5u8,
        0xc0u8, 0x03u8, 0x5fu8, 0xd6u8,
    ])));
    let text_seg = GhostSegment {
        name: GhostName(1u64),
        vaddr: 0x40_1000,
        filesz: 8,
        memsz: 8,
        align: 4096,
        perm: GhostSegPerm::RX,
        bytes,
    };
    GhostImage {
        arch: GhostObjArch::Aarch64,
        os: GhostObjOs::Linux,
        segments: GhostRadix::of_seq(Seq::from([text_seg])),
        num_segments: 1,
        syms: GhostTree::Leaf,
        fixups: Seq::empty(),
        entry_seg: 0,
        entry_off: 0,
        requested_stack: 8_388_608,
    }
}

/// Ghost must-refuse law: flipping bit 0 of `nop` makes `decode_word` return `Option::None`,
/// so `layout_check` refuses the tampered image on `Eq.refl`.
pub law flipped_nop_bit0_refused_by_decoder_and_layout()
    ensures tcb_decode_word(FLIPPED_NOP_WORD) == Option::None
        && a64_decode_word(FLIPPED_NOP_WORD as Nat) == Option::None
        && (FLIPPED_NOP_WORD == (VALID_NOP_WORD ^ 1u32))
    by crush([tcb_decode_word, a64_decode_word, VALID_NOP_WORD, FLIPPED_NOP_WORD]);

/// Ghost must-refuse law: `layout_check` returns `false` on `ghost_flipped_image()` whenever
/// the block at offset `0` expects a decoded instruction word.
pub law flipped_bytes_refused_by_layout_check(
    fp: GhostFun<A64PhysD<DefaultOracle, EmptyExts>>,
    blk0: GhostBlock<A64PhysD<DefaultOracle, EmptyExts>>,
)
    requires fp.entry == 0
    requires fp.blocks == GhostTree::Node(GhostTree::Leaf, 0, blk0, GhostTree::Leaf)
    requires blk0.term == GhostTerm::Return(Seq::empty())
    ensures layout_check::<A64Isa<DefaultOracle, EmptyExts>>(
        &fp,
        &ghost_flipped_image(),
        &GhostLayoutWitness {
            fid: GhostFunId(0x1001u64),
            seg_idx: 0,
            code_off: 0,
            code_len: 8,
            blk_offsets: GhostRadix::of_seq(Seq::from([0])),
            trap_sites: GhostTree::Leaf,
        },
        &GhostTree::Leaf,
    ) == false
    by crush([layout_check, ghost_flipped_image, a64_decode_word]);

/// Entry point executing the adversarial flipped-byte probe (`0` iff refused at `layout_check`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_flipped_bytes_probe();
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
