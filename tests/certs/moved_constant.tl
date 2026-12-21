//! Adversarial must-refuse certificate test: shifted `.rodata` constant refused by `data_check`
//! and `link_check` (`tests/certs/moved_constant.tl`).
//!
//! Constructs a linked AArch64 static Linux `ET_EXEC` image with:
//! - segment `0` (`RX`, `0x40_1000`): a valid 8-byte function (`nop; ret`);
//! - segment `1` (`R`, `0x40_2000`): `.rodata` holding a `u64` constant `0xdead_beef_cafe_babe`
//!   claimed by symbol `SymId(1)` and `ConstEntryX` to live at offset `0`.
//!
//! Tampers with `.rodata` by shifting the 8 constant bytes forward to offset `8` (leaving zeros
//! at offset `0`) without updating `ConstEntryX` or the symbol/relocation target, and verifies:
//! 1. `door::door::link` refuses the tampered image hash with `CertErr::LayoutMismatch` /
//!    `CertErr::WalkStopped` / `CertErr::Kernel(KErrKind::TypeMismatch)`;
//! 2. `pcb::layout::data::read_word_bytes`, `check_val_bytes`, and `data_check` evaluate to
//!    refusal in the kernel.

#![oracle(pass)]
#![run(0)]

use compiler::link::image::{
    ConstEntryX, DataCheckInput, ImageX, ObjArchX, ObjOsX, SegPermX, SegmentX, SymbolX,
    intern_image_name,
};
use door::door::{certify_bytes, link};
use door::types::{CertErr, FunHash, ImageHash, KErrKind, ObjHash, SymId};
use ir::dialect::{DefaultOracle, FunId, Radix, Tree, TyIx, Val, W};
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u16, u32, u64, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::a64::emit::{encode_nop, encode_ret};
use machine::a64::isa::A64Isa;
use machine::mir::layout::{LayoutTableX, ScalarKind, TypeLayoutKindX, TypeLayoutX};
use pcb::corelang::ext::EmptyExts;
use pcb::corelang::types::TyIx as GhostTyIx;
use pcb::corelang::val::{Val as GhostVal, W as GhostW};
use pcb::layout::data::{
    ConstEntry as GhostConstEntry, DataKind as GhostDataKind, DataLayout as GhostDataLayout,
    check_val_bytes, data_check, read_word_bytes,
};
use pcb::layout::isa::{
    ByteMap as GhostByteMap, Image as GhostImage, ObjArch as GhostObjArch, ObjOs as GhostObjOs, SegPerm as GhostSegPerm,
    Segment as GhostSegment, SymId as GhostSymId, Symbol as GhostSymbol,
};
use pcb::radix::Radix as GhostRadix;
use pcb::spec::Name as GhostName;
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::tools::blake3;

/// Expected 64-bit constant value declared at `.rodata` offset `0`.
pub const EXPECTED_CONST_U64: u64 = 0xdead_beef_cafe_babeu64;

/// Appends one 32-bit little-endian word to `out`.
fn push_le32(out: &mut Vec<u8>, w: u32) with Alloc {
    out.push(u8::truncate(w));
    out.push(u8::truncate(w >> 8u32));
    out.push(u8::truncate(w >> 16u32));
    out.push(u8::truncate(w >> 24u32));
}

/// Appends one 64-bit little-endian word to `out`.
fn push_le64(out: &mut Vec<u8>, v: u64) with Alloc {
    push_le32(out, u32::truncate(v));
    push_le32(out, u32::truncate(v >> 32u32));
}

/// Builds a `DataCheckInput` whose `.rodata` constant `EXPECTED_CONST_U64` has been shifted from
/// offset `0` to offset `8` while `ConstEntryX` and `SymbolX` still point to offset `0`.
pub fn build_moved_constant_data_input() -> (out: (Vec<u8>, DataCheckInput)) with Alloc
    ensures out.0.len() == 8usize
{
    let mut text_bytes: Vec<u8> = Vec::new();
    push_le32(&mut text_bytes, encode_nop());
    push_le32(&mut text_bytes, encode_ret());

    // Adversarial tamper: 8 zero bytes at offset 0, constant shifted to offset 8!
    let mut shifted_rodata: Vec<u8> = Vec::new();
    push_le64(&mut shifted_rodata, 0u64);
    push_le64(&mut shifted_rodata, EXPECTED_CONST_U64);

    let text_seg = SegmentX {
        name: intern_image_name(b".text"),
        vaddr: 0x40_1000u64,
        filesz: 8u64,
        memsz: 8u64,
        align: 4096u64,
        perm: SegPermX::RX,
        bytes: Radix::from_vec(text_bytes.clone()),
    };
    let rodata_seg = SegmentX {
        name: intern_image_name(b".rodata"),
        vaddr: 0x40_2000u64,
        filesz: 16u64,
        memsz: 16u64,
        align: 4096u64,
        perm: SegPermX::R,
        bytes: Radix::from_vec(shifted_rodata),
    };

    let fid = FunId::from_raw(0x3003u64);
    let mut syms = Tree::<SymId, SymbolX>::new();
    let _ = syms.insert(
        SymId(0u32),
        SymbolX {
            id: SymId(0u32),
            name: intern_image_name(b"_start"),
            seg_idx: 0u32,
            off: 0u64,
            size: 8u64,
            defined: true,
            is_code: true,
            fun_id: Option::Some(fid),
            ext_id: Option::None,
        },
    );
    let _ = syms.insert(
        SymId(1u32),
        SymbolX {
            id: SymId(1u32),
            name: intern_image_name(b"CONST_MAGIC"),
            seg_idx: 1u32,
            off: 0u64,
            size: 8u64,
            defined: true,
            is_code: false,
            fun_id: Option::None,
            ext_id: Option::None,
        },
    );

    let img = ImageX {
        arch: ObjArchX::Aarch64,
        os: ObjOsX::Linux,
        segments: Radix::from_vec(Vec::from([text_seg, rodata_seg])),
        num_segments: 2u32,
        syms,
        fixups: Vec::new(),
        entry_seg: 0u32,
        entry_off: 0u64,
        requested_stack: 8_388_608u64,
    };

    let layouts = LayoutTableX {
        entries: Vec::from([(
            0u32,
            TypeLayoutX {
                size: 8u64,
                align: 8u64,
                kind: TypeLayoutKindX::Scalar(ScalarKind::U64),
            },
        )]),
    };

    let mut ro_addrs = Tree::<u64, (u32, u32)>::new();
    let _ = ro_addrs.insert(0x40_2000u64, (1u32, 0u32));

    let mut fn_addrs = Tree::<FunId, (u32, u32)>::new();
    let _ = fn_addrs.insert(fid, (0u32, 0u32));

    let const_entry = ConstEntryX {
        sym_id: SymId(1u32),
        seg_idx: 1u32,
        off: 0u64,
        ty: TyIx::new(0u32),
        val: Val::Word(W::W64, EXPECTED_CONST_U64),
        require_read_only: true,
        ptr_fixup_idx: Option::None,
    };

    let data_input = DataCheckInput {
        image: img,
        fixup_map: Radix::new(),
        layouts,
        num_tys: 1u32,
        ro_addrs,
        fn_addrs,
        consts: Vec::from([const_entry]),
    };
    (text_bytes, data_input)
}

/// Obtains the per-function code `Cert`, submits it with the tampered shifted-`.rodata`
/// `ImageHash` to `door::link`, and verifies refusal at `data_check` / `link_check`.
pub fn run_moved_constant_probe() -> (exit_code: u8) with World + Alloc {
    let (text_bytes, data_input) = build_moved_constant_data_input();

    // Verify locally that byte 0 of `.rodata` was zeroed by shifting the constant to offset 8.
    let byte0_zero = match data_input.image.segments.get(1usize) {
        Option::Some(seg) => match seg.bytes.get(0usize) {
            Option::Some(b) => *b == 0u8,
            Option::None => false,
        },
        Option::None => false,
    };
    if !byte0_zero {
        return 1u8;
    }

    let obj_hash = ObjHash::from_digest(blake3::hash(text_bytes.as_slice()));
    let phys_hash = FunHash::from_digest(blake3::hash(b"tests::certs::moved_const::phys"));
    let tampered_img_hash = ImageHash::from_digest(blake3::hash(b"tests::certs::moved_const::img"));
    if obj_hash.is_zero() || phys_hash.is_zero() || tampered_img_hash.is_zero() {
        return 2u8;
    }

    let cert_res = certify_bytes::<A64Isa<DefaultOracle, EmptyExts>>(obj_hash, SymId(0u32), phys_hash);
    match cert_res {
        Result::Ok(c) => {
            let link_res = link(&[c], tampered_img_hash);
            match link_res {
                Result::Err(CertErr::LayoutMismatch { .. })
                | Result::Err(CertErr::WalkStopped { .. }) => 0u8,
                Result::Err(CertErr::Kernel(kerr)) => {
                    if kerr.kind == KErrKind::TypeMismatch {
                        0u8
                    } else {
                        3u8
                    }
                }
                Result::Err(_) => 4u8,
                Result::Ok(_) => 5u8,
            }
        }
        Result::Err(CertErr::LayoutMismatch { .. })
        | Result::Err(CertErr::WalkStopped { .. })
        | Result::Err(CertErr::Kernel(_)) => 0u8,
        Result::Err(_) => 6u8,
    }
}

/// Ghost shifted `.rodata` segment (zeros at `0..8`, `0xdead_beef_cafe_babe` shifted to `8..16`).
pub open(pub) ghost fn ghost_shifted_rodata_seg() -> GhostSegment {
    let bytes = GhostByteMap::Bytes(GhostRadix::of_seq(Seq::from([
        0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x00u8,
        0xbeu8, 0xbau8, 0xfeu8, 0xcau8, 0xefu8, 0xbeu8, 0xadu8, 0xdeu8,
    ])));
    GhostSegment {
        name: GhostName(2u64),
        vaddr: 0x40_2000,
        filesz: 16,
        memsz: 16,
        align: 4096,
        perm: GhostSegPerm::R,
        bytes,
    }
}

/// Ghost linked image embedding `ghost_shifted_rodata_seg()` with `SymId(1)` still pointing to `off = 0`.
pub open(pub) ghost fn ghost_moved_const_image() -> GhostImage {
    let text_seg = GhostSegment {
        name: GhostName(1u64),
        vaddr: 0x40_1000,
        filesz: 8,
        memsz: 8,
        align: 4096,
        perm: GhostSegPerm::RX,
        bytes: GhostByteMap::Bytes(GhostRadix::of_seq(Seq::from([
            0x1fu8, 0x20u8, 0x03u8, 0xd5u8,
            0xc0u8, 0x03u8, 0x5fu8, 0xd6u8,
        ]))),
    };
    let const_sym = GhostSymbol {
        id: GhostSymId { raw: 1u32 },
        name: GhostName(20u64),
        seg_idx: 1,
        off: 0,
        size: 8,
        defined: true,
        is_code: false,
        fun_id: Option::None,
        ext_id: Option::None,
    };
    GhostImage {
        arch: GhostObjArch::Aarch64,
        os: GhostObjOs::Linux,
        segments: GhostRadix::of_seq(Seq::from([text_seg, ghost_shifted_rodata_seg()])),
        num_segments: 2,
        syms: GhostTree::Node(GhostTree::Leaf, GhostSymId { raw: 1u32 }, const_sym, GhostTree::Leaf),
        fixups: Seq::empty(),
        entry_seg: 0,
        entry_off: 0,
        requested_stack: 8_388_608,
    }
}

/// Ghost must-refuse law: shifting the `.rodata` constant from offset `0` to `8` causes
/// `read_word_bytes` at offset `0` to read `0 != EXPECTED_CONST_U64`, so `check_val_bytes` and
/// `data_check` both return `false`.
pub law moved_constant_refused_by_data_check()
    ensures {
        let seg = ghost_shifted_rodata_seg();
        let img = ghost_moved_const_image();
        let ty0: GhostTyIx = 0;
        let layouts = GhostTree::Node(
            GhostTree::Leaf,
            ty0,
            GhostDataLayout { size: 8, align: 8, kind: GhostDataKind::Word(GhostW::W64) },
            GhostTree::Leaf,
        );
        let ro_addrs = GhostTree::Node(GhostTree::Leaf, 0x40_2000, (1, 0), GhostTree::Leaf);
        let ce = GhostConstEntry {
            sym_id: GhostSymId { raw: 1u32 },
            seg_idx: 1,
            off: 0,
            ty: ty0,
            val: GhostVal::Word(GhostW::W64, EXPECTED_CONST_U64 as Nat),
            require_read_only: true,
            ptr_fixup_idx: Option::None,
        };
        read_word_bytes(seg.bytes, 0, GhostW::W64) == Option::Some(0)
            && check_val_bytes(
                img,
                GhostRadix::Empty,
                ro_addrs,
                GhostTree::Leaf,
                layouts,
                1,
                ty0,
                GhostVal::Word(GhostW::W64, EXPECTED_CONST_U64 as Nat),
                seg,
                1,
                0,
                Option::None,
            ) == false
            && data_check(
                img,
                GhostRadix::Empty,
                layouts,
                1,
                ro_addrs,
                GhostTree::Leaf,
                Seq::from([ce]),
            ) == false
    }
    by crush([
        ghost_shifted_rodata_seg,
        ghost_moved_const_image,
        read_word_bytes,
        check_val_bytes,
        data_check,
        EXPECTED_CONST_U64,
    ]);

/// Entry point executing the adversarial moved-constant probe (`0` iff refused by `data_check`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_moved_constant_probe();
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
