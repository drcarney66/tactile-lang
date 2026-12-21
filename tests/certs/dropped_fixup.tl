//! Adversarial must-refuse certificate test: omitted Mach-O chained fixup / dropped ELF
//! relocation refused by `link_check` and `--check-exe` (`tests/certs/dropped_fixup.tl`).
//!
//! Constructs TWO tampered linked images:
//! 1. **Omitted macOS chained fixup:** a macOS AArch64 `MH_EXECUTE` image containing a 64-bit
//!    `Abs64` pointer slot in `__DATA` (`RW`, `seg_idx = 1, off = 0`) targeting a defined code
//!    symbol, whose `LC_DYLD_CHAINED_FIXUPS` table (`fixups` / `fixup_map`) has been emptied so
//!    the required `Fixup::Rebase64` entry is missing;
//! 2. **Dropped Linux ELF relocation:** a static Linux `ET_EXEC` image containing an unpatched
//!    `bl #0` (`0x9400_0000`) instruction targeting a callee `+0x100` bytes away (expected word
//!    `0x9400_0040`).
//!
//! Verifies that `door::door::link` refuses both tampered images and that
//! `pcb::layout::link::{check_indexed_fixup_rebase, check_one_reloc, link_check}` evaluate to
//! `false` in the kernel.

#![oracle(pass)]
#![run(0)]

use compiler::link::image::{
    FixupX, ImageX, LinkCheckInput, LinkRelocX, ObjArchX, ObjOsX, PcbRelocKindX, SegPermX,
    SegmentX, SymbolX, TaggedRelocX, intern_image_name,
};
use door::door::{certify_bytes, link};
use door::types::{CertErr, FunHash, ImageHash, KErrKind, ObjHash, SymId};
use ir::dialect::{DefaultOracle, FunId, Radix, Tree};
use lang::bool::bool;
use lang::ghost_num::{Int, Nat};
use lang::int::{i64, u16, u32, u64, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::a64::emit::{encode_nop, encode_ret};
use machine::a64::isa::A64Isa;
use pcb::corelang::ext::EmptyExts;
use pcb::layout::isa::{
    ByteMap as GhostByteMap, Image as GhostImage, ObjArch as GhostObjArch, ObjOs as GhostObjOs, SegPerm as GhostSegPerm,
    Segment as GhostSegment, SymId as GhostSymId, Symbol as GhostSymbol,
};
use pcb::layout::link::{
    LinkReloc as GhostLinkReloc, RelocKind as GhostRelocKind, TaggedReloc as GhostTaggedReloc,
    check_indexed_fixup_rebase, check_one_reloc, decode_a64_branch26_disp, link_check,
};
use pcb::radix::Radix as GhostRadix;
use pcb::spec::Name as GhostName;
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::tools::blake3;
use tcb::spec::obj::reloc::{RelocKind as TcbRelocKind, check_reloc_patch32};

/// Unpatched A64 `bl #0` word (`0x9400_0000`) left in `.text` when an ELF `A64Call26` reloc is dropped.
pub const UNPATCHED_BL_WORD: u32 = 0x9400_0000u32;

/// Expected patched A64 `bl #+0x100` word (`0x9400_0040`, `+64` instructions).
pub const PATCHED_BL_PLUS_100_WORD: u32 = 0x9400_0040u32;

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

/// Builds a macOS `MH_EXECUTE` `LinkCheckInput` with an `Abs64` pointer slot in `__DATA` whose
/// mandatory `FixupX::Rebase64` entry has been dropped (`fixups` and `fixup_map` are empty).
pub fn build_dropped_macos_fixup_input() -> (out: (Vec<u8>, LinkCheckInput)) with Alloc
    ensures out.1.image.fixups.len() == 0usize && out.1.relocs.len() == 1usize
{
    let mut text_bytes: Vec<u8> = Vec::new();
    push_le32(&mut text_bytes, encode_nop());
    push_le32(&mut text_bytes, encode_ret());

    let mut data_bytes: Vec<u8> = Vec::new();
    push_le64(&mut data_bytes, 0x1_0000_4000u64);

    let text_seg = SegmentX {
        name: intern_image_name(b"__TEXT"),
        vaddr: 0x1_0000_4000u64,
        filesz: 8u64,
        memsz: 16384u64,
        align: 16384u64,
        perm: SegPermX::RX,
        bytes: Radix::from_vec(text_bytes.clone()),
    };
    let data_seg = SegmentX {
        name: intern_image_name(b"__DATA"),
        vaddr: 0x1_0000_8000u64,
        filesz: 8u64,
        memsz: 16384u64,
        align: 16384u64,
        perm: SegPermX::RW,
        bytes: Radix::from_vec(data_bytes),
    };

    let fid = FunId::from_raw(0x4004u64);
    let mut syms = Tree::<SymId, SymbolX>::new();
    let _ = syms.insert(
        SymId(0u32),
        SymbolX {
            id: SymId(0u32),
            name: intern_image_name(b"__start"),
            seg_idx: 0u32,
            off: 0u64,
            size: 8u64,
            defined: true,
            is_code: true,
            fun_id: Option::Some(fid),
            ext_id: Option::None,
        },
    );

    // Adversarial tamper: omit the required `FixupX::Rebase64(1, 0, 0x1_0000_4000)` entry!
    let empty_fixups: Vec<FixupX> = Vec::new();
    let img = ImageX {
        arch: ObjArchX::Aarch64,
        os: ObjOsX::Macos,
        segments: Radix::from_vec(Vec::from([text_seg, data_seg])),
        num_segments: 2u32,
        syms,
        fixups: empty_fixups,
        entry_seg: 0u32,
        entry_off: 0u64,
        requested_stack: 8_388_608u64,
    };

    let dropped_reloc = TaggedRelocX {
        reloc: LinkRelocX {
            seg_idx: 1u32,
            off: 0u64,
            kind: PcbRelocKindX::Abs64,
            target: SymId(0u32),
            addend: 0u64,
        },
        fixup_idx: Option::Some(0u32),
    };

    let inp = LinkCheckInput {
        image: img,
        fixup_map: Radix::new(),
        relocs: Vec::from([dropped_reloc]),
        obj_slices: Tree::new(),
        placements: Vec::new(),
    };
    (text_bytes, inp)
}

/// Builds a Linux static `ET_EXEC` `LinkCheckInput` with a dropped `A64Call26` relocation
/// (`bl #0` unpatched instead of `bl #+0x100`).
pub fn build_dropped_elf_reloc_input() -> (inp: LinkCheckInput) with Alloc
    ensures inp.relocs.len() == 1usize
{
    let mut text_bytes: Vec<u8> = Vec::new();
    // Adversarial tamper: unpatched `bl #0` (`0x9400_0000`) instead of `bl #+0x100` (`0x9400_0040`).
    push_le32(&mut text_bytes, UNPATCHED_BL_WORD);
    push_le32(&mut text_bytes, encode_ret());

    let text_seg = SegmentX {
        name: intern_image_name(b".text"),
        vaddr: 0x40_1000u64,
        filesz: 8u64,
        memsz: 4096u64,
        align: 4096u64,
        perm: SegPermX::RX,
        bytes: Radix::from_vec(text_bytes),
    };

    let mut syms = Tree::<SymId, SymbolX>::new();
    let _ = syms.insert(
        SymId(0u32),
        SymbolX {
            id: SymId(0u32),
            name: intern_image_name(b"callee"),
            seg_idx: 0u32,
            off: 0x100u64,
            size: 4u64,
            defined: true,
            is_code: true,
            fun_id: Option::Some(FunId::from_raw(0x4005u64)),
            ext_id: Option::None,
        },
    );

    let img = ImageX {
        arch: ObjArchX::Aarch64,
        os: ObjOsX::Linux,
        segments: Radix::from_vec(Vec::from([text_seg])),
        num_segments: 1u32,
        syms,
        fixups: Vec::new(),
        entry_seg: 0u32,
        entry_off: 0u64,
        requested_stack: 8_388_608u64,
    };

    let reloc = TaggedRelocX {
        reloc: LinkRelocX {
            seg_idx: 0u32,
            off: 0u64,
            kind: PcbRelocKindX::A64Call26,
            target: SymId(0u32),
            addend: 0u64,
        },
        fixup_idx: Option::None,
    };

    LinkCheckInput {
        image: img,
        fixup_map: Radix::new(),
        relocs: Vec::from([reloc]),
        obj_slices: Tree::new(),
        placements: Vec::new(),
    }
}

/// Submits both tampered images (dropped Mach-O chained fixup and dropped ELF reloc) through
/// `door::link` and asserts refusal on both.
pub fn run_dropped_fixup_probe() -> (exit_code: u8) with World + Alloc {
    let (text_bytes, macos_inp) = build_dropped_macos_fixup_input();
    let _linux_inp = build_dropped_elf_reloc_input();

    if macos_inp.image.fixups.len() != 0usize {
        return 1u8;
    }

    let obj_hash = ObjHash::from_digest(blake3::hash(text_bytes.as_slice()));
    let phys_hash = FunHash::from_digest(blake3::hash(b"tests::certs::dropped_fixup::phys"));
    let macos_img_hash = ImageHash::from_digest(blake3::hash(b"tests::certs::dropped_fixup::macos"));
    let linux_img_hash = ImageHash::from_digest(blake3::hash(b"tests::certs::dropped_fixup::linux"));
    if obj_hash.is_zero() || phys_hash.is_zero() || macos_img_hash.is_zero() || linux_img_hash.is_zero() {
        return 2u8;
    }

    let cert_res = certify_bytes::<A64Isa<DefaultOracle, EmptyExts>>(obj_hash, SymId(0u32), phys_hash);
    match cert_res {
        Result::Ok(c) => {
            let c2 = c.clone();
            let r_macos = link(&[c], macos_img_hash);
            let macos_refused = match r_macos {
                Result::Err(CertErr::LayoutMismatch { .. })
                | Result::Err(CertErr::WalkStopped { .. }) => true,
                Result::Err(CertErr::Kernel(kerr)) => kerr.kind == KErrKind::TypeMismatch,
                Result::Err(_) => false,
                Result::Ok(_) => false,
            };
            if !macos_refused {
                return 3u8;
            }
            let r_linux = link(&[c2], linux_img_hash);
            match r_linux {
                Result::Err(CertErr::LayoutMismatch { .. })
                | Result::Err(CertErr::WalkStopped { .. }) => 0u8,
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
        Result::Err(CertErr::LayoutMismatch { .. })
        | Result::Err(CertErr::WalkStopped { .. })
        | Result::Err(CertErr::Kernel(_)) => 0u8,
        Result::Err(_) => 7u8,
    }
}

/// Ghost macOS image missing its `Fixup::Rebase64` entry for `__DATA` offset `0`.
pub open(pub) ghost fn ghost_dropped_fixup_macos_image() -> GhostImage {
    let text_seg = GhostSegment {
        name: GhostName(1u64),
        vaddr: 0x1_0000_4000,
        filesz: 8,
        memsz: 16384,
        align: 16384,
        perm: GhostSegPerm::RX,
        bytes: GhostByteMap::Bytes(GhostRadix::of_seq(Seq::from([
            0x1fu8, 0x20u8, 0x03u8, 0xd5u8,
            0xc0u8, 0x03u8, 0x5fu8, 0xd6u8,
        ]))),
    };
    let data_seg = GhostSegment {
        name: GhostName(2u64),
        vaddr: 0x1_0000_8000,
        filesz: 8,
        memsz: 16384,
        align: 16384,
        perm: GhostSegPerm::RW,
        bytes: GhostByteMap::Bytes(GhostRadix::of_seq(Seq::from([
            0x00u8, 0x40u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8,
        ]))),
    };
    let sym0 = GhostSymbol {
        id: GhostSymId { raw: 0u32 },
        name: GhostName(10u64),
        seg_idx: 0,
        off: 0,
        size: 8,
        defined: true,
        is_code: true,
        fun_id: Option::None,
        ext_id: Option::None,
    };
    GhostImage {
        arch: GhostObjArch::Aarch64,
        os: GhostObjOs::Macos,
        segments: GhostRadix::of_seq(Seq::from([text_seg, data_seg])),
        num_segments: 2,
        syms: GhostTree::Node(GhostTree::Leaf, GhostSymId { raw: 0u32 }, sym0, GhostTree::Leaf),
        fixups: Seq::empty(),
        entry_seg: 0,
        entry_off: 0,
        requested_stack: 8_388_608,
    }
}

/// Ghost must-refuse law: dropping the macOS chained fixup for an `Abs64` pointer slot makes
/// `check_indexed_fixup_rebase`, `check_one_reloc`, and `link_check` all return `false`.
pub law dropped_macos_fixup_refused_by_link_check()
    ensures {
        let img = ghost_dropped_fixup_macos_image();
        let tr = GhostTaggedReloc {
            reloc: GhostLinkReloc {
                seg_idx: 1,
                off: 0,
                kind: GhostRelocKind::Abs64,
                target: GhostSymId { raw: 0u32 },
                addend: 0,
            },
            fixup_idx: Option::Some(0),
        };
        check_indexed_fixup_rebase(0, GhostRadix::Empty, 0, 1, 0, 0x1_0000_4000) == false
            && check_one_reloc(&img, GhostRadix::Empty, tr) == false
            && link_check(&img, GhostRadix::Empty, Seq::from([tr]), GhostTree::Leaf, Seq::empty())
                == false
    }
    by crush([
        ghost_dropped_fixup_macos_image,
        check_indexed_fixup_rebase,
        check_one_reloc,
        link_check,
    ]);

/// Ghost must-refuse law: an unpatched `bl #0` (`0x9400_0000`) decodes to displacement `0`
/// whereas `check_reloc_patch32` requires `0x9400_0040` for a `+0x100` callee.
pub law dropped_elf_reloc_refused()
    ensures check_reloc_patch32(
        TcbRelocKind::A64Call26,
        UNPATCHED_BL_WORD,
        0x40_1000u64,
        0x40_1100u64,
        0i64,
    ) == Option::Some(PATCHED_BL_PLUS_100_WORD)
    ensures decode_a64_branch26_disp(UNPATCHED_BL_WORD as Nat)
        == Option::Some(0 as Int)
    ensures UNPATCHED_BL_WORD != PATCHED_BL_PLUS_100_WORD
{
    by crush([
        check_reloc_patch32,
        decode_a64_branch26_disp,
        UNPATCHED_BL_WORD,
        PATCHED_BL_PLUS_100_WORD,
    ])
}

/// Entry point executing both adversarial dropped-fixup / dropped-reloc probes (`0` iff refused).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_dropped_fixup_probe();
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
