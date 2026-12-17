//! Ghost decode-and-compare layout checker (`bytes_fun`, `layout_check`, `layout_sound`,
//! and `layout_prog_sound`) (`pcb::layout::layout`).
//!
//! Binds the Lean kernel definitions from `pcb/lean/Layout.lean` (decode-and-compare).
//!
//! 100% ghost-only: zero executable items.

use crate::blk::syntax::{Block, Edge, Fun, Inst, Prog, Term};
use crate::check::{DialectBoundary, MachIface, iface_rel};
use crate::dialect::FunId;
use crate::layout::isa::{
    ByteMap, BytesD, Image, Isa, LayoutWitness, SegPerm, Segment, phys_boundary_coherent,
    slice_bytes_agree,
};
use crate::refine::{FunCert, fun_refines_upto, iface_rel_prog, refines_bwd};
use crate::tree::Tree;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Lift one physical block's instruction list by decoding machine bytes from `seg_bytes`
/// at `w.code_off + pc_off`.
#[kernel("Pcb.decodeBytesInsts")]
pub ghost fn decode_bytes_insts<I: Isa>(
    seg_bytes: ByteMap,
    w: &LayoutWitness,
    pc_off: Nat,
    insts: Seq<(Inst<I::Phys>, Seq<I::Phys::Ty>)>,
) -> Seq<(Inst<BytesD<I>>, Seq<I::Phys::Ty>)>;

/// Lift one physical block `blk_p` at block id `b_id` by decoding its code bytes.
#[kernel("Pcb.decodeBytesBlock")]
pub ghost fn decode_bytes_block<I: Isa>(
    seg_bytes: ByteMap,
    w: &LayoutWitness,
    b_id: Nat,
    blk_p: Block<I::Phys>,
) -> Block<BytesD<I>>;

/// Lift an entire `Tree<Nat, Block<I::Phys>>` structurally, keeping its balanced tree shape.
#[kernel("Pcb.decodeBytesBlockTree")]
pub ghost fn decode_bytes_block_tree<I: Isa>(
    seg_bytes: ByteMap,
    w: &LayoutWitness,
    blocks: Tree<Nat, Block<I::Phys>>,
) -> Tree<Nat, Block<BytesD<I>>>;

/// Reads segment `w.seg_idx` from `img` and decodes its code words into a `Fun<BytesD<I>>`.
#[kernel("Pcb.bytes_fun")]
pub ghost fn bytes_fun<I: Isa>(
    fp: &Fun<I::Phys>,
    img: &Image,
    w: &LayoutWitness,
) -> Fun<BytesD<I>>;

/// Verify every entry in `w.trap_sites`: each `stub_off` lies in `[0, w.code_len)`, names
/// `w.fid` and a valid site in `fp.sites`, has `imm16 < 65536`, and decodes at
/// `w.code_off + stub_off` to a valid trap instruction matching `(kind, imm16, abort_x0)`.
#[kernel("Pcb.checkTrapSites")]
pub ghost fn check_trap_sites<I: Isa>(
    seg_bytes: ByteMap,
    fp: &Fun<I::Phys>,
    w: &LayoutWitness,
) -> bool;

/// Check that every switch target edge in `cases` resolves in `w.blk_offsets` within `w.code_len`.
#[kernel("Pcb.checkSwitchTargets")]
pub ghost fn check_switch_targets<I: Isa>(
    w: &LayoutWitness,
    cases: Tree<Nat, Edge<I::Phys>>,
) -> bool;

/// Check a block terminator decoded at relative byte offset `pc_off`.
#[kernel("Pcb.checkLayoutTerm")]
pub ghost fn check_layout_term<I: Isa>(
    seg_bytes: ByteMap,
    fp: &Fun<I::Phys>,
    w: &LayoutWitness,
    callees: &Tree<FunId, MachIface>,
    b_id: Nat,
    at_idx: Nat,
    pc_off: Nat,
    term: Term<I::Phys>,
) -> bool;

/// Walk a block's instruction sequence, decoding words at `w.code_off + pc_off` and comparing
/// against `I::Phys` ops and `w.trap_sites`.
#[kernel("Pcb.checkLayoutInsts")]
pub ghost fn check_layout_insts<I: Isa>(
    seg_bytes: ByteMap,
    fp: &Fun<I::Phys>,
    w: &LayoutWitness,
    callees: &Tree<FunId, MachIface>,
    b_id: Nat,
    at_idx: Nat,
    pc_off: Nat,
    term: Term<I::Phys>,
    insts: Seq<(Inst<I::Phys>, Seq<I::Phys::Ty>)>,
) -> bool;

/// Check one physical block `(b_id, blk_p)`.
#[kernel("Pcb.checkLayoutBlock")]
pub ghost fn check_layout_block<I: Isa>(
    seg_bytes: ByteMap,
    fp: &Fun<I::Phys>,
    w: &LayoutWitness,
    callees: &Tree<FunId, MachIface>,
    b_id: Nat,
    blk_p: Block<I::Phys>,
) -> bool;

/// Decode-and-compare layout checker:
/// decodes code words from executable (`RX`) segment `w.seg_idx` of `img` at
/// `[w.code_off, w.code_off + w.code_len)`, verifying every physical op (`I::is`),
/// resolved branch target (`w.blk_offsets`), direct callee against `callees`, and
/// trap site (`w.trap_sites`).
#[kernel("Pcb.layout_check")]
pub ghost fn layout_check<I: Isa>(
    fp: &Fun<I::Phys>,
    img: &Image,
    w: &LayoutWitness,
    callees: &Tree<FunId, MachIface>,
) -> bool;

/// Relocation / placement invariance of `layout_check` (`code_run_add`):
/// a per-function `layout_check` verified at offset `0` against an object code slice `obj_img`
/// holds at `base_off` in any linked `Image` whose `RX` segment agrees on
/// `[base_off, base_off + w.code_len)`.
#[kernel("Pcb.layout_check_relocate")]
pub law layout_check_relocate<I: Isa>(
    fp: &Fun<I::Phys>,
    obj_img: &Image,
    linked_img: &Image,
    w: LayoutWitness,
    callees: &Tree<FunId, MachIface>,
    seg_idx_new: Nat,
    base_off: Nat,
    linked_seg: Segment,
)
    requires w.code_off == 0
    requires layout_check::<I>(fp, obj_img, &w, callees)
    requires linked_img.segments.get(seg_idx_new) == Option::Some(linked_seg)
    requires linked_seg.perm == SegPerm::RX
    requires base_off + w.code_len <= linked_seg.filesz && linked_seg.filesz <= linked_seg.memsz
    requires forall obj_seg: Segment {
        obj_img.segments.get(w.seg_idx) == Option::Some(obj_seg)
            ==> slice_bytes_agree(linked_seg.bytes, base_off, obj_seg.bytes, 0, w.code_len)
    }
    ensures layout_check::<I>(fp, linked_img, &w.relocate(seg_idx_new, base_off), callees);

/// Exact lockstep refinement `I::Phys -> BytesD<I>`:
/// whenever `layout_check(fp, img, w, callees)` holds, `bytes_fun(fp, img, w)` refines `fp`
/// under `iface_rel(fi)` at every fuel bound `n`.
#[kernel("Pcb.layout_sound")]
pub law layout_sound<I: Isa>(
    fp: &Fun<I::Phys>,
    img: &Image,
    w: &LayoutWitness,
    fi: &MachIface,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
)
    requires phys_boundary_coherent::<I>()
    requires I::Phys::spec_matches_iface(fp, fi)
    requires layout_check::<I>(fp, img, w, callees)
    ensures fun_refines_upto(
        fp,
        &bytes_fun::<I>(fp, img, w),
        callees,
        &iface_rel::<I::Phys, BytesD<I>>(fi),
        n,
    );

/// Package a verified `layout_check` into a `FunCert<I::Phys, BytesD<I>>` (`certify_bytes<I>`),
/// ready for `refines_link`.
#[kernel("Pcb.layoutToFunCert")]
pub ghost fn layout_to_fun_cert<I: Isa>(
    fp: &Fun<I::Phys>,
    img: &Image,
    w: &LayoutWitness,
    fi: &MachIface,
    callees: &Tree<FunId, MachIface>,
) -> FunCert<I::Phys, BytesD<I>>
    requires phys_boundary_coherent::<I>()
    requires I::Phys::spec_matches_iface(fp, fi)
    requires BytesD::<I>::spec_matches_iface(&bytes_fun::<I>(fp, img, w), fi)
    requires layout_check::<I>(fp, img, w, callees);

/// Lift an entire function tree `Tree<FunId, Fun<I::Phys>>` to `Tree<FunId, Fun<BytesD<I>>>`.
#[kernel("Pcb.decodeBytesFunTree")]
pub ghost fn decode_bytes_fun_tree<I: Isa>(
    img: &Image,
    witnesses: &Tree<FunId, LayoutWitness>,
    funs: Tree<FunId, Fun<I::Phys>>,
) -> Tree<FunId, Fun<BytesD<I>>>;

/// Lift an entire `Prog<I::Phys>` to `Prog<BytesD<I>>` by decoding every function's layout
/// witness from `img`.
#[kernel("Pcb.bytes_prog")]
pub ghost fn bytes_prog<I: Isa>(
    p: &Prog<I::Phys>,
    img: &Image,
    witnesses: &Tree<FunId, LayoutWitness>,
) -> Prog<BytesD<I>>;

/// Whole-program `layout_check` over all functions in `p: &Prog<I::Phys>`.
#[kernel("Pcb.layout_check_prog")]
pub ghost fn layout_check_prog<I: Isa>(
    p: &Prog<I::Phys>,
    img: &Image,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, LayoutWitness>,
) -> bool;

/// Whole-program `layout_prog_sound`: per-function `layout_check` certificates link into
/// `refines_bwd(p, &bytes_prog(p, img, witnesses), &iface_rel_prog(ifaces))`.
#[kernel("Pcb.layout_prog_sound")]
pub law layout_prog_sound<I: Isa>(
    p: &Prog<I::Phys>,
    img: &Image,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, LayoutWitness>,
)
    requires phys_boundary_coherent::<I>()
    requires layout_check_prog::<I>(p, img, ifaces, witnesses)
    requires forall f: FunId, fp: Fun<I::Phys>, fi: MachIface {
        p.funs.get(f) == Option::Some(fp) && ifaces.get(f) == Option::Some(fi)
            ==> I::Phys::spec_matches_iface(&fp, &fi)
                && BytesD::<I>::spec_matches_iface(
                    &Fun {
                        arity: fp.arity,
                        entry: fp.entry,
                        blocks: Tree::Leaf,
                        sites: fp.sites,
                        spec: fp.spec,
                    },
                    &fi,
                )
    }
    ensures refines_bwd(
        p,
        &bytes_prog::<I>(p, img, witnesses),
        &iface_rel_prog::<I::Phys, BytesD<I>>(ifaces),
    );
