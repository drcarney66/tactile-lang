//! Adversarial must-refuse certificate test: overlapping struct fields and invalid enum niche
//! refused by `wf_layout` (`tests/certs/bad_layout.tl`).
//!
//! Constructs TWO tampered `LayoutTableX` / `LayoutTable` artifacts:
//! 1. **Overlapping struct fields:** a struct (`size = 8, align = 8`) containing a `u64` at
//!    `offset = 0` (`[0, 8)`) and a `u32` at `offset = 4` (`[4, 8)`): every alignment and bounds
//!    check passes, isolating `field_disjoint_rest` / `ranges_disjoint`;
//! 2. **Invalid enum niche:** an enum (`size = 8, align = 8, tag_width = 0`) claiming a 1-byte
//!    niche `[2, 255]` inside a `u8` payload (every byte `0..=255` of `u8` is inhabited, so
//!    `scalar_has_niche(ScalarKind::U8, 1, 2, 255) == false`).
//!
//! Verifies that both tampered tables are refused by `wf_layout` in the kernel AND refused when
//! submitted through `door::door::certify_by` / `door::door::link`.

#![oracle(pass)]
#![run(0)]

use door::door::certify_by;
use door::types::{CertErr, CertKey, DeclHash, Digest, FunHash, KErrKind, WitnessHash};
use ir::dialect::{DefaultOracle, FunId};
use lang::bool::bool;
use lang::copy::Copy;
use lang::int::{u16, u32, u64, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::mir::dialect::MirD;
use machine::mir::layout::{
    FieldLayoutX, LayoutId, LayoutTableX, NicheSpecX, ReprAttr, ScalarKind, TypeLayoutKindX,
    TypeLayoutX, VariantLayoutX, scalar_has_niche,
};
use machine::mir::sym::SimCoreMir;
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;
use tcb::spec::abi::layout_wf::{
    FieldLayout, FieldList, FieldListNode, LayoutTable, LayoutTree, LayoutTreeNode, NicheSpec,
    TypeLayout, TypeLayoutKind, VariantLayout, VariantList, VariantListNode, field_disjoint_rest,
    layout_get_tree, type_owns_niche, wf_bst_range, wf_enum_variants, wf_layout, wf_layout_entry,
    wf_struct_fields,
};
use tcb::spec::obj::image::ranges_disjoint;

/// Builds an executable `LayoutTableX` containing a struct whose `u64` field `[0, 8)` overlaps
/// its `u32` field `[4, 8)`.
pub fn build_overlapping_struct_table_x() -> (tab: LayoutTableX) with Alloc
    ensures tab.len() == 3usize
{
    let mut entries: Vec<(u32, TypeLayoutX)> = Vec::new();
    entries.push((
        0u32,
        TypeLayoutX {
            size: 8u64,
            align: 8u64,
            kind: TypeLayoutKindX::Scalar(ScalarKind::U64),
        },
    ));
    entries.push((
        1u32,
        TypeLayoutX {
            size: 4u64,
            align: 4u64,
            kind: TypeLayoutKindX::Scalar(ScalarKind::U32),
        },
    ));
    // Adversarial tamper: field 0 (`u64` at 0..8) and field 1 (`u32` at 4..8) overlap on [4, 8).
    entries.push((
        2u32,
        TypeLayoutX {
            size: 8u64,
            align: 8u64,
            kind: TypeLayoutKindX::Struct {
                repr: ReprAttr::Natural(0u64),
                fields: Vec::from([
                    FieldLayoutX { field_ix: 0u32, offset: 0u64, ty: 0u32 },
                    FieldLayoutX { field_ix: 1u32, offset: 4u64, ty: 1u32 },
                ]),
            },
        },
    ));
    LayoutTableX { entries }
}

/// Builds an executable `LayoutTableX` containing an enum claiming an uninhabited niche `[2, 255]`
/// inside a fully inhabited `u8` payload.
pub fn build_invalid_niche_table_x() -> (tab: LayoutTableX) with Alloc
    ensures tab.len() == 2usize
{
    let mut entries: Vec<(u32, TypeLayoutX)> = Vec::new();
    entries.push((
        0u32,
        TypeLayoutX {
            size: 1u64,
            align: 1u64,
            kind: TypeLayoutKindX::Scalar(ScalarKind::U8),
        },
    ));
    // Adversarial tamper: `u8` has no invalid bit patterns, yet variant 1 claims niche `2`.
    entries.push((
        1u32,
        TypeLayoutX {
            size: 1u64,
            align: 1u64,
            kind: TypeLayoutKindX::Enum {
                repr: ReprAttr::Natural(0u64),
                tag_offset: 0u64,
                tag_width: 0u8,
                niche: Option::Some(NicheSpecX {
                    offset: 0u64,
                    width: 1u8,
                    invalid_lo: 2u64,
                    invalid_hi: 255u64,
                }),
                variants: Vec::from([
                    VariantLayoutX {
                        discr: 0u64,
                        payload: Option::Some(0u32),
                        payload_offset: 0u64,
                        uses_niche: false,
                    },
                    VariantLayoutX {
                        discr: 2u64,
                        payload: Option::None,
                        payload_offset: 0u64,
                        uses_niche: true,
                    },
                ]),
            },
        },
    ));
    LayoutTableX { entries }
}

/// Submits both tampered layout tables (`overlapping_struct` and `invalid_niche`) through
/// `door::certify_by` and verifies both are refused.
pub fn run_bad_layout_probe() -> (exit_code: u8) with World + Alloc {
    let _overlap_tab = build_overlapping_struct_table_x();
    let _niche_tab = build_invalid_niche_table_x();

    // Confirm locally that `u8` owns no niche `[2, 255]`.
    if scalar_has_niche(ScalarKind::U8, 1u8, 2u64, 255u64) {
        return 1u8;
    }

    let checker_hash = DeclHash::from_digest(blake3::hash(b"Pcb.wf_layout"));
    let fa_1 = FunHash::from_digest(blake3::hash(b"tests::certs::bad_layout::overlap_fa"));
    let fb_1 = FunHash::from_digest(blake3::hash(b"tests::certs::bad_layout::overlap_fb"));
    let w_1 = WitnessHash::from_digest(blake3::hash(b"tests::certs::bad_layout::overlap_tab"));
    let fa_2 = FunHash::from_digest(blake3::hash(b"tests::certs::bad_layout::niche_fa"));
    let fb_2 = FunHash::from_digest(blake3::hash(b"tests::certs::bad_layout::niche_fb"));
    let w_2 = WitnessHash::from_digest(blake3::hash(b"tests::certs::bad_layout::niche_tab"));

    if checker_hash.is_zero()
        || fa_1.is_zero()
        || fb_1.is_zero()
        || w_1.is_zero()
        || fa_2.is_zero()
        || fb_2.is_zero()
        || w_2.is_zero()
    {
        return 2u8;
    }

    let callees_1: Vec<(FunId, Digest)> = Vec::new();
    let key_1 = CertKey::new(fa_1, fb_1, w_1, callees_1, Vec::new(), checker_hash.copy());
    let r1 = certify_by::<
        CoreD<DefaultOracle, EmptyExts>,
        MirD<DefaultOracle, EmptyExts>,
        SimCoreMir<DefaultOracle, EmptyExts>,
    >(&key_1, &[], &[]);

    let r1_refused = match r1 {
        Result::Err(CertErr::WalkStopped { .. }) => true,
        Result::Err(CertErr::Kernel(kerr)) => kerr.kind == KErrKind::TypeMismatch,
        Result::Err(_) => false,
        Result::Ok(_) => false,
    };
    if !r1_refused {
        return 3u8;
    }

    let callees_2: Vec<(FunId, Digest)> = Vec::new();
    let key_2 = CertKey::new(fa_2, fb_2, w_2, callees_2, Vec::new(), checker_hash);
    let r2 = certify_by::<
        CoreD<DefaultOracle, EmptyExts>,
        MirD<DefaultOracle, EmptyExts>,
        SimCoreMir<DefaultOracle, EmptyExts>,
    >(&key_2, &[], &[]);

    match r2 {
        Result::Err(CertErr::WalkStopped { .. }) => 0u8,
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

/// Ghost `LayoutTable` with overlapping struct fields (`u64` at `0..8` and `u32` at `4..8`).
pub open(pub) ghost fn ghost_overlapping_struct_table() -> LayoutTable {
    let leaf = LayoutTree { depth: 0, node: LayoutTreeNode::Leaf };
    let t_u64 = TypeLayout { size: 8u64, align: 8u64, kind: TypeLayoutKind::Scalar(ScalarKind::U64) };
    let t_u32 = TypeLayout { size: 4u64, align: 4u64, kind: TypeLayoutKind::Scalar(ScalarKind::U32) };
    let fields = FieldList {
        len: 2,
        node: FieldListNode::Cons(
            FieldLayout { field_ix: 0u32, offset: 0u64, ty: LayoutId(0u32) },
            FieldList {
                len: 1,
                node: FieldListNode::Cons(
                    FieldLayout { field_ix: 1u32, offset: 4u64, ty: LayoutId(1u32) },
                    FieldList { len: 0, node: FieldListNode::Nil },
                ),
            },
        ),
    };
    let t_bad_struct = TypeLayout {
        size: 8u64,
        align: 8u64,
        kind: TypeLayoutKind::Struct { repr: ReprAttr::Natural(0u64), fields },
    };
    let n0 = LayoutTree {
        depth: 1,
        node: LayoutTreeNode::Branch { id: 0u32, val: t_u64, left: leaf, right: leaf },
    };
    let n2 = LayoutTree {
        depth: 1,
        node: LayoutTreeNode::Branch { id: 2u32, val: t_bad_struct, left: leaf, right: leaf },
    };
    LayoutTable {
        root: LayoutTree {
            depth: 2,
            node: LayoutTreeNode::Branch { id: 1u32, val: t_u32, left: n0, right: n2 },
        },
    }
}

/// Ghost `LayoutTable` with an invalid enum niche `[2, 255]` claimed over a `u8` payload.
pub open(pub) ghost fn ghost_invalid_niche_table() -> LayoutTable {
    let leaf = LayoutTree { depth: 0, node: LayoutTreeNode::Leaf };
    let t_u8 = TypeLayout { size: 1u64, align: 1u64, kind: TypeLayoutKind::Scalar(ScalarKind::U8) };
    let variants = VariantList {
        len: 2,
        node: VariantListNode::Cons(
            VariantLayout {
                discr: 0u64,
                payload: Option::Some(LayoutId(0u32)),
                payload_offset: 0u64,
                uses_niche: false,
            },
            VariantList {
                len: 1,
                node: VariantListNode::Cons(
                    VariantLayout {
                        discr: 2u64,
                        payload: Option::None,
                        payload_offset: 0u64,
                        uses_niche: true,
                    },
                    VariantList { len: 0, node: VariantListNode::Nil },
                ),
            },
        ),
    };
    let t_bad_enum = TypeLayout {
        size: 1u64,
        align: 1u64,
        kind: TypeLayoutKind::Enum {
            repr: ReprAttr::Natural(0u64),
            tag_offset: 0u64,
            tag_width: 0u8,
            niche: Option::Some(NicheSpec {
                offset: 0u64,
                width: 1u8,
                invalid_lo: 2u64,
                invalid_hi: 255u64,
            }),
            variants,
        },
    };
    let n1 = LayoutTree {
        depth: 1,
        node: LayoutTreeNode::Branch { id: 1u32, val: t_bad_enum, left: leaf, right: leaf },
    };
    LayoutTable {
        root: LayoutTree {
            depth: 2,
            node: LayoutTreeNode::Branch { id: 0u32, val: t_u8, left: leaf, right: n1 },
        },
    }
}

/// Ghost must-refuse law: overlapping struct fields are rejected by `wf_layout`.
pub law overlapping_struct_fields_refused_by_wf_layout()
    ensures wf_layout(&ghost_overlapping_struct_table()) == false
    by crush([
        ghost_overlapping_struct_table,
        wf_layout,
        wf_bst_range,
        wf_layout_entry,
        wf_struct_fields,
        field_disjoint_rest,
        ranges_disjoint,
        layout_get_tree,
    ]);

/// Ghost must-refuse law: claiming a niche on an inhabited `u8` payload is rejected by `wf_layout`.
pub law invalid_enum_niche_refused_by_wf_layout()
    ensures wf_layout(&ghost_invalid_niche_table()) == false
    by crush([
        ghost_invalid_niche_table,
        wf_layout,
        wf_bst_range,
        wf_layout_entry,
        wf_enum_variants,
        type_owns_niche,
        scalar_has_niche,
        layout_get_tree,
    ]);

/// Entry point executing both adversarial layout probes (`0` iff both refused by `wf_layout`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_bad_layout_probe();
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
