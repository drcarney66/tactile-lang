//! `Repr` bridges and internal / AAPCS64 calling-convention placement helpers (`machine/mir/repr.tl`).
//!
//! Connects the `Repr` and `AAPCS64` specification (`tcb::spec::abi::{repr, aapcs64}`) to MIR's
//! `MachIface` boundary placement (`ir::prog::BoundaryLoc`) and untrusted internal calling
//! conventions:
//! - Exported boundaries (`exported == true`, `abi_id == 0`) strictly obey AAPCS64: 1..=8 byte
//!   values in `x0..x7` / `x0`, 9..=16 byte aggregates in register pairs (`x0:x1` return), and
//!   `> 16` byte aggregates via indirect pointer (`x8` return buffer);
//! - Internal conventions (`exported == false`, `abi_id > 0`) are untrusted `AbiCallPlan` values
//!   checked at every call and return by the certificate and composed away at link time
//!   (`refines_link_exported`), supporting three-word results in `x0:x1:x2`, caller-owned indirect
//!   pointers for large by-value aggregates without introducing copies below Core, and erased
//!   linear ghost tokens.

use crate::mir::layout::{LayoutTableX, align_up_u64, layout_entries_sorted};
use derive::copy::derive;
use ir::dialect::BitSet;
use ir::prog::BoundaryLoc;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use pcb::check::{BoundaryLoc as GhostBoundaryLoc, MachIface as GhostMachIface};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::Hash;
use tactics_api::attrs::simp;
pub use tcb::spec::abi::aapcs64::{
    A64_FP, A64_LR, A64_PC, A64_SP, A64_X0, A64_X1, A64_X8, A64_X18, Aapcs64ArgLoc, Aapcs64RetLoc,
    AbiRegs, aapcs64_callee_saved_ok, aapcs64_classify_args, aapcs64_classify_ret,
    aapcs64_entry_ok, aapcs64_return_ok,
};
use tcb::spec::abi::layout_wf::{LayoutId, LayoutTable, layout_get, wf_layout};
pub use tcb::spec::abi::repr::{AbiVal, MemView, Repr, repr_at, repr_in_mem};
pub use tcb::spec::obj::image::ObjOs;

// ============================================================================
// 1. Canonical & Internal Calling-Convention Descriptors
// ============================================================================

/// Canonical platform ABI selector (`abi_id == 0`).
pub const CANONICAL_ABI_ID: u64 = 0u64;

/// Default internal multi-word-return ABI selector (`abi_id == 1`).
pub const INTERNAL_DEFAULT_ABI_ID: u64 = 1u64;

/// Maximum byte size passed directly in registers under AAPCS64 (`16` bytes = 2 words).
pub const AAPCS64_MAX_DIRECT_BYTES: u64 = 16u64;

/// Maximum byte size returned directly in registers under the internal convention (`24` bytes = 3 words).
pub const INTERNAL_MAX_DIRECT_RET_BYTES: u64 = 24u64;

/// Calling convention selector for a MIR function.
pub enum AbiKind {
    /// Exported / foreign C AAPCS64 convention (`abi_id == 0`) parameterized by OS (`Linux` vs `MacOs`).
    Aapcs64(ObjOs),
    /// Exported / foreign C System V AMD64 convention (`abi_id == 0`).
    SysV,
    /// Untrusted internal convention (`abi_id > 0`) checked per call/return and eliminated at link time.
    Internal(u64),
}

impl Eq for AbiKind {
    open(pub) fn eq(&self, other: &AbiKind) -> bool {
        match (self, other) {
            (AbiKind::Aapcs64(a), AbiKind::Aapcs64(b)) => *a == *b,
            (AbiKind::SysV, AbiKind::SysV) => true,
            (AbiKind::Internal(a), AbiKind::Internal(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([Self::eq]);
}

impl AbiKind {
    /// Returns the numeric `MachIface.abi_id` (`0` for canonical platform ABIs, `id` for `Internal(id)`).
    pub open(pub) fn abi_id(&self) -> (id: u64)
        ensures match self {
            AbiKind::Aapcs64(_) | AbiKind::SysV => id == CANONICAL_ABI_ID,
            AbiKind::Internal(k) => id == *k,
        }
    {
        match self {
            AbiKind::Aapcs64(_) | AbiKind::SysV => CANONICAL_ABI_ID,
            AbiKind::Internal(k) => *k,
        }
    }

    /// Whether this convention is a canonical platform ABI eligible for exported symbols.
    pub open(pub) fn is_canonical(&self) -> (ok: bool)
        ensures ok <==> (self.abi_id() == CANONICAL_ABI_ID)
    {
        self.abi_id() == CANONICAL_ABI_ID
    }
}

/// How one logical parameter is passed across a call boundary.
#[derive(Copy, Clone, Eq, Hash)]
pub enum ArgPassMode {
    /// Zero-sized value carrying no runtime bits.
    Zst,
    /// Single 64-bit register `reg` holding `size <= 8` bytes.
    Reg { reg: u32, size: u64 },
    /// Two consecutive registers `(lo_reg, hi_reg)` holding `9..=16` bytes.
    RegPair { lo_reg: u32, hi_reg: u32, size: u64 },
    /// Three consecutive registers `(r0, r1, r2)` holding `17..=24` bytes (internal convention only).
    RegTriple { r0: u32, r1: u32, r2: u32, size: u64 },
    /// Pointer in register `ptr_reg` to a caller-owned slot of `size` bytes (avoids copying large aggregates).
    IndirectPtr { ptr_reg: u32, size: u64 },
    /// Direct caller-stack argument slot at `sp_off` of `size` bytes.
    StackSlot { sp_off: u32, size: u64 },
    /// Pointer stored at caller-stack `ptr_sp_off` pointing to a caller-owned slot of `size` bytes.
    IndirectStack { ptr_sp_off: u32, size: u64 },
    /// Erased linear ghost permission token occupying zero registers and zero stack bytes.
    GhostToken,
}

/// How one logical return value is returned across a call boundary.
#[derive(Copy, Clone, Eq, Hash)]
pub enum RetPassMode {
    /// Zero-sized return (`()`).
    Void,
    /// Single return register `reg` (`x0` in AAPCS64) holding `size <= 8` bytes.
    Reg { reg: u32, size: u64 },
    /// Two return registers `(lo_reg, hi_reg)` (`x0:x1` in AAPCS64) holding `9..=16` bytes.
    RegPair { lo_reg: u32, hi_reg: u32, size: u64 },
    /// Three return registers `(r0, r1, r2)` (`x0:x1:x2` in internal ABI) holding `17..=24` bytes.
    RegTriple { r0: u32, r1: u32, r2: u32, size: u64 },
    /// Caller-supplied indirect return buffer pointed to by `ptr_reg` (`x8` in AAPCS64) of `size` bytes.
    IndirectBuf { ptr_reg: u32, size: u64 },
    /// Erased linear ghost token returned only at the Core/ghost level.
    GhostToken,
}

/// Complete calling-convention placement plan for one function.
pub struct AbiCallPlan {
    /// Calling convention kind (`Aapcs64`, `SysV`, or `Internal`).
    pub abi: AbiKind,
    /// Whether this function is exported under a canonical platform convention.
    pub exported: bool,
    /// Per-parameter placement decisions in logical parameter order.
    pub args: Vec<ArgPassMode>,
    /// Per-return-value placement decisions in logical return order.
    pub rets: Vec<RetPassMode>,
    /// Total 16-byte-aligned caller stack argument area bytes required by `args`.
    pub stack_arg_bytes: u64,
    /// Packed callee-saved register bitset (matching `MachIface.callee_saved`).
    pub callee_saved: BitSet,
}

impl Drop for AbiCallPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let AbiCallPlan { abi: _, exported: _, args, rets, stack_arg_bytes: _, callee_saved } = self;
        let _ = (args, rets, callee_saved);
    }
}

/// Error returned when an ABI placement plan cannot be constructed.
#[derive(Copy, Clone, Eq, Hash)]
pub enum AbiErr {
    /// Parameter or return `LayoutId` was not found in `LayoutTableX`.
    MissingLayout { ty: u32 },
    /// Internal convention was given `abi_id == 0` (reserved for canonical exported ABIs).
    ReservedInternalAbiId,
    /// Stack argument byte offset overflowed `u32::MAX`.
    StackOffsetOverflow,
}

// ============================================================================
// 2. Executable AAPCS64 & Internal ABI Placement Helpers
// ============================================================================

/// Builds the packed `BitSet` of AAPCS64 callee-saved registers (`x19..=x30`, plus `x18` on Darwin
/// `ObjOs::MacOs`, matching `aapcs64_callee_saved_ok` and `Machine.a64CalleeSavedMask`).
pub fn aapcs64_callee_saved_bitset(os: &ObjOs) -> (bs: BitSet) with Alloc
    ensures bs.test(19u32) && bs.test(29u32) && bs.test(30u32)
{
    let mut bs = BitSet::empty();
    for r in 19u32..31u32 {
        bs.set(r);
    }
    if *os == ObjOs::MacOs {
        bs.set(18u32);
    }
    bs
}

/// Computes the canonical exported AAPCS64 placement plan for `(params, ret_ty)` over `table`
/// (mirrors `aapcs64_classify_args` and `aapcs64_classify_ret`).
pub fn aapcs64_plan_call(
    os: ObjOs,
    table: &LayoutTableX,
    params: &[LayoutId],
    ret_ty: LayoutId,
) -> (res: Result<AbiCallPlan, AbiErr>) with Alloc
    requires layout_entries_sorted(table.view())
    ensures match res {
        Result::Ok(plan) => plan.exported
            && plan.abi.abi_id() == CANONICAL_ABI_ID
            && plan.args.len() == params.len()
            && plan.rets.len() == 1usize,
        Result::Err(_) => true,
    }
{
    let ret_e = match table.get(ret_ty) {
        Option::Some(e) => e,
        Option::None => return Result::Err(AbiErr::MissingLayout { ty: ret_ty.0 }),
    };
    let ret_mode = if ret_e.size == 0u64 {
        RetPassMode::Void
    } else if ret_e.size <= 8u64 {
        RetPassMode::Reg { reg: 0u32, size: ret_e.size }
    } else if ret_e.size <= AAPCS64_MAX_DIRECT_BYTES {
        RetPassMode::RegPair { lo_reg: 0u32, hi_reg: 1u32, size: ret_e.size }
    } else {
        RetPassMode::IndirectBuf { ptr_reg: 8u32, size: ret_e.size }
    };
    let mut rets: Vec<RetPassMode> = Vec::with_capacity(1usize);
    rets.push(ret_mode);

    let mut args: Vec<ArgPassMode> = Vec::with_capacity(params.len());
    let mut ngrn: u32 = 0u32;
    let mut nsaa: u64 = 0u64;
    for i in 0usize..params.len()
        invariant args.len() == i
    {
        let p_id = params[i];
        let e = match table.get(p_id) {
            Option::Some(e) => e,
            Option::None => return Result::Err(AbiErr::MissingLayout { ty: p_id.0 }),
        };
        let slot_align: u64 = if os == ObjOs::MacOs {
            if e.align == 0u64 { 1u64 } else { e.align }
        } else if e.align > 8u64 {
            e.align
        } else {
            8u64
        };
        if e.size == 0u64 {
            args.push(ArgPassMode::Zst);
        } else if e.size > AAPCS64_MAX_DIRECT_BYTES {
            if ngrn < 8u32 {
                args.push(ArgPassMode::IndirectPtr { ptr_reg: ngrn, size: e.size });
                ngrn += 1u32;
            } else {
                let off = match align_up_u64(nsaa, 8u64) {
                    Option::Some(a) => a,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                if off > (u32::MAX as u64) {
                    return Result::Err(AbiErr::StackOffsetOverflow);
                }
                nsaa = match off.checked_add(8u64) {
                    Option::Some(n) => n,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                ngrn = 8u32;
                args.push(ArgPassMode::IndirectStack {
                    ptr_sp_off: u32::narrow(off),
                    size: e.size,
                });
            }
        } else if e.size <= 8u64 {
            if ngrn < 8u32 {
                args.push(ArgPassMode::Reg { reg: ngrn, size: e.size });
                ngrn += 1u32;
            } else {
                let off = match align_up_u64(nsaa, slot_align) {
                    Option::Some(a) => a,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                if off > (u32::MAX as u64) {
                    return Result::Err(AbiErr::StackOffsetOverflow);
                }
                let step = if os == ObjOs::MacOs { e.size } else { 8u64 };
                nsaa = match off.checked_add(step) {
                    Option::Some(n) => n,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                ngrn = 8u32;
                args.push(ArgPassMode::StackSlot {
                    sp_off: u32::narrow(off),
                    size: e.size,
                });
            }
        } else {
            let areg = if os != ObjOs::MacOs && e.align == 16u64 && ((ngrn % 2u32) == 1u32) {
                ngrn + 1u32
            } else {
                ngrn
            };
            if areg + 2u32 <= 8u32 {
                args.push(ArgPassMode::RegPair {
                    lo_reg: areg,
                    hi_reg: areg + 1u32,
                    size: e.size,
                });
                ngrn = areg + 2u32;
            } else {
                let al = if slot_align < 8u64 { 8u64 } else { slot_align };
                let off = match align_up_u64(nsaa, al) {
                    Option::Some(a) => a,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                if off > (u32::MAX as u64) {
                    return Result::Err(AbiErr::StackOffsetOverflow);
                }
                nsaa = match off.checked_add(16u64) {
                    Option::Some(n) => n,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                ngrn = 8u32;
                args.push(ArgPassMode::StackSlot {
                    sp_off: u32::narrow(off),
                    size: e.size,
                });
            }
        }
    }

    let stack_arg_bytes = match align_up_u64(nsaa, 16u64) {
        Option::Some(a) => a,
        Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
    };
    let callee_saved = aapcs64_callee_saved_bitset(&os);
    Result::Ok(AbiCallPlan {
        abi: AbiKind::Aapcs64(os),
        exported: true,
        args,
        rets,
        stack_arg_bytes,
        callee_saved,
    })
}

/// Computes an untrusted internal calling-convention placement plan (`abi_id > 0`) over `table`:
/// - erases parameters whose bit is set in `param_token_mask` to `ArgPassMode::GhostToken`;
/// - passes large by-value aggregates (`size > 16`) by `IndirectPtr` to a caller-owned slot so
///   no copy is introduced below Core;
/// - returns up to 3-word (`<= 24`-byte) aggregates directly in `x0:x1:x2`.
pub fn internal_plan_call(
    abi_id: u64,
    table: &LayoutTableX,
    params: &[LayoutId],
    ret_tys: &[LayoutId],
    param_token_mask: &BitSet,
    ret_token_mask: &BitSet,
) -> (res: Result<AbiCallPlan, AbiErr>) with Alloc
    requires layout_entries_sorted(table.view())
    ensures match res {
        Result::Ok(plan) => !plan.exported
            && plan.abi.abi_id() == abi_id
            && abi_id != CANONICAL_ABI_ID
            && plan.args.len() == params.len()
            && plan.rets.len() == ret_tys.len(),
        Result::Err(_) => true,
    }
{
    if abi_id == CANONICAL_ABI_ID {
        return Result::Err(AbiErr::ReservedInternalAbiId);
    }
    let mut args: Vec<ArgPassMode> = Vec::with_capacity(params.len());
    let mut ngrn: u32 = 0u32;
    let mut nsaa: u64 = 0u64;
    for i in 0usize..params.len()
        invariant args.len() == i
    {
        if param_token_mask.test(u32::truncate(i)) {
            args.push(ArgPassMode::GhostToken);
        } else {
            let p_id = params[i];
            let e = match table.get(p_id) {
                Option::Some(e) => e,
                Option::None => return Result::Err(AbiErr::MissingLayout { ty: p_id.0 }),
            };
            if e.size == 0u64 {
                args.push(ArgPassMode::Zst);
            } else if e.size <= 8u64 {
                if ngrn < 8u32 {
                    args.push(ArgPassMode::Reg { reg: ngrn, size: e.size });
                    ngrn += 1u32;
                } else {
                    let off = match align_up_u64(nsaa, 8u64) {
                        Option::Some(a) => a,
                        Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                    };
                    if off > (u32::MAX as u64) {
                        return Result::Err(AbiErr::StackOffsetOverflow);
                    }
                    nsaa = match off.checked_add(8u64) {
                        Option::Some(n) => n,
                        Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                    };
                    args.push(ArgPassMode::StackSlot {
                        sp_off: u32::narrow(off),
                        size: e.size,
                    });
                }
            } else if e.size <= AAPCS64_MAX_DIRECT_BYTES {
                if ngrn + 2u32 <= 8u32 {
                    args.push(ArgPassMode::RegPair {
                        lo_reg: ngrn,
                        hi_reg: ngrn + 1u32,
                        size: e.size,
                    });
                    ngrn += 2u32;
                } else {
                    let off = match align_up_u64(nsaa, 8u64) {
                        Option::Some(a) => a,
                        Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                    };
                    if off > (u32::MAX as u64) {
                        return Result::Err(AbiErr::StackOffsetOverflow);
                    }
                    nsaa = match off.checked_add(16u64) {
                        Option::Some(n) => n,
                        Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                    };
                    ngrn = 8u32;
                    args.push(ArgPassMode::StackSlot {
                        sp_off: u32::narrow(off),
                        size: e.size,
                    });
                }
            } else if ngrn < 8u32 {
                args.push(ArgPassMode::IndirectPtr { ptr_reg: ngrn, size: e.size });
                ngrn += 1u32;
            } else {
                let off = match align_up_u64(nsaa, 8u64) {
                    Option::Some(a) => a,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                if off > (u32::MAX as u64) {
                    return Result::Err(AbiErr::StackOffsetOverflow);
                }
                nsaa = match off.checked_add(8u64) {
                    Option::Some(n) => n,
                    Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
                };
                ngrn = 8u32;
                args.push(ArgPassMode::IndirectStack {
                    ptr_sp_off: u32::narrow(off),
                    size: e.size,
                });
            }
        }
    }

    let mut rets: Vec<RetPassMode> = Vec::with_capacity(ret_tys.len());
    let mut ret_reg: u32 = 0u32;
    for i in 0usize..ret_tys.len()
        invariant rets.len() == i
    {
        if ret_token_mask.test(u32::truncate(i)) {
            rets.push(RetPassMode::GhostToken);
        } else {
            let r_id = ret_tys[i];
            let e = match table.get(r_id) {
                Option::Some(e) => e,
                Option::None => return Result::Err(AbiErr::MissingLayout { ty: r_id.0 }),
            };
            if e.size == 0u64 {
                rets.push(RetPassMode::Void);
            } else if e.size <= 8u64 && ret_reg < 8u32 {
                rets.push(RetPassMode::Reg { reg: ret_reg, size: e.size });
                ret_reg += 1u32;
            } else if e.size <= AAPCS64_MAX_DIRECT_BYTES && ret_reg + 2u32 <= 8u32 {
                rets.push(RetPassMode::RegPair {
                    lo_reg: ret_reg,
                    hi_reg: ret_reg + 1u32,
                    size: e.size,
                });
                ret_reg += 2u32;
            } else if e.size <= INTERNAL_MAX_DIRECT_RET_BYTES && ret_reg + 3u32 <= 8u32 {
                rets.push(RetPassMode::RegTriple {
                    r0: ret_reg,
                    r1: ret_reg + 1u32,
                    r2: ret_reg + 2u32,
                    size: e.size,
                });
                ret_reg += 3u32;
            } else {
                rets.push(RetPassMode::IndirectBuf { ptr_reg: 8u32, size: e.size });
            }
        }
    }

    let stack_arg_bytes = match align_up_u64(nsaa, 16u64) {
        Option::Some(a) => a,
        Option::None => return Result::Err(AbiErr::StackOffsetOverflow),
    };
    let callee_saved = aapcs64_callee_saved_bitset(&ObjOs::Linux);
    Result::Ok(AbiCallPlan {
        abi: AbiKind::Internal(abi_id),
        exported: false,
        args,
        rets,
        stack_arg_bytes,
        callee_saved,
    })
}

/// Lowers an `AbiCallPlan` into flat `(arg_locs, ret_locs)` vectors matching `ir::prog::MachIface`
/// (`BoundaryLoc::Reg`, `StackSlot`, `IndPtr`, `Ghost`).
pub fn plan_to_boundary_locs(plan: &AbiCallPlan) -> (locs: (Vec<BoundaryLoc>, Vec<BoundaryLoc>))
    with Alloc
    ensures true
{
    let mut arg_locs: Vec<BoundaryLoc> = Vec::with_capacity(plan.args.len());
    for i in 0usize..plan.args.len() {
        match plan.args[i] {
            ArgPassMode::Zst | ArgPassMode::GhostToken => {
                arg_locs.push(BoundaryLoc::Ghost);
            }
            ArgPassMode::Reg { reg, size: _ } => {
                arg_locs.push(BoundaryLoc::Reg(reg));
            }
            ArgPassMode::RegPair { lo_reg, hi_reg, size: _ } => {
                arg_locs.push(BoundaryLoc::Reg(lo_reg));
                arg_locs.push(BoundaryLoc::Reg(hi_reg));
            }
            ArgPassMode::RegTriple { r0, r1, r2, size: _ } => {
                arg_locs.push(BoundaryLoc::Reg(r0));
                arg_locs.push(BoundaryLoc::Reg(r1));
                arg_locs.push(BoundaryLoc::Reg(r2));
            }
            ArgPassMode::IndirectPtr { ptr_reg, size } => {
                let sz = if plan.exported { 0u32 } else { u32::truncate(size) };
                arg_locs.push(BoundaryLoc::IndPtr(ptr_reg, sz));
            }
            ArgPassMode::StackSlot { sp_off, size } => {
                arg_locs.push(BoundaryLoc::StackSlot(sp_off, u32::truncate(size)));
            }
            ArgPassMode::IndirectStack { ptr_sp_off, size: _ } => {
                arg_locs.push(BoundaryLoc::StackSlot(ptr_sp_off, 8u32));
            }
        }
    }

    let mut ret_locs: Vec<BoundaryLoc> = Vec::with_capacity(plan.rets.len());
    for i in 0usize..plan.rets.len() {
        match plan.rets[i] {
            RetPassMode::Void => {}
            RetPassMode::GhostToken => {
                ret_locs.push(BoundaryLoc::Ghost);
            }
            RetPassMode::Reg { reg, size: _ } => {
                ret_locs.push(BoundaryLoc::Reg(reg));
            }
            RetPassMode::RegPair { lo_reg, hi_reg, size: _ } => {
                ret_locs.push(BoundaryLoc::Reg(lo_reg));
                ret_locs.push(BoundaryLoc::Reg(hi_reg));
            }
            RetPassMode::RegTriple { r0, r1, r2, size: _ } => {
                ret_locs.push(BoundaryLoc::Reg(r0));
                ret_locs.push(BoundaryLoc::Reg(r1));
                ret_locs.push(BoundaryLoc::Reg(r2));
            }
            RetPassMode::IndirectBuf { ptr_reg, size } => {
                let sz = if plan.exported { 0u32 } else { u32::truncate(size) };
                ret_locs.push(BoundaryLoc::IndPtr(ptr_reg, sz));
            }
        }
    }
    (arg_locs, ret_locs)
}

// ============================================================================
// 3. Ghost Bridges Between `AAPCS64` / `Repr` and `MachIface`
// ============================================================================

/// Projects a `Aapcs64RetLoc` into its canonical `Seq<GhostBoundaryLoc>` for `MachIface.ret_locs`.
pub open(pub) ghost fn aapcs64_ret_to_boundary_locs(loc: Aapcs64RetLoc) -> Seq<GhostBoundaryLoc> {
    match loc {
        Aapcs64RetLoc::Void => Seq::empty(),
        Aapcs64RetLoc::RegX0(_) => Seq::from([GhostBoundaryLoc::Reg(A64_X0)]),
        Aapcs64RetLoc::RegX0X1(_) => {
            Seq::from([GhostBoundaryLoc::Reg(A64_X0), GhostBoundaryLoc::Reg(A64_X1)])
        }
        Aapcs64RetLoc::IndirectX8 => Seq::from([GhostBoundaryLoc::IndPtr(A64_X8, 0)]),
    }
}

/// Projects one `Aapcs64ArgLoc` into its canonical `Seq<GhostBoundaryLoc>` entries.
pub open(pub) ghost fn aapcs64_arg_to_boundary_locs(loc: Aapcs64ArgLoc) -> Seq<GhostBoundaryLoc> {
    match loc {
        Aapcs64ArgLoc::Zst => Seq::from([GhostBoundaryLoc::Ghost]),
        Aapcs64ArgLoc::Reg { reg, .. } => Seq::from([GhostBoundaryLoc::Reg(reg)]),
        Aapcs64ArgLoc::RegPair { lo_reg, hi_reg, .. } => {
            Seq::from([GhostBoundaryLoc::Reg(lo_reg), GhostBoundaryLoc::Reg(hi_reg)])
        }
        Aapcs64ArgLoc::IndirectReg { ptr_reg } => {
            Seq::from([GhostBoundaryLoc::IndPtr(ptr_reg, 0)])
        }
        Aapcs64ArgLoc::Stack { sp_off, size } => {
            Seq::from([GhostBoundaryLoc::StackSlot(sp_off, size as Nat)])
        }
        Aapcs64ArgLoc::IndirectStack { ptr_sp_off } => {
            Seq::from([GhostBoundaryLoc::StackSlot(ptr_sp_off, 8)])
        }
    }
}

/// Ghost specification asserting that an exported `MachIface` `fi` obeys the canonical AAPCS64
/// calling convention (`exported == true`, `abi_id == 0`, valid `LayoutTable`, and return location
/// matching `aapcs64_classify_ret`).
pub open(pub) ghost fn exported_aapcs64_iface_ok(
    _os: ObjOs,
    table: &LayoutTable,
    params: Seq<LayoutId>,
    ret_ty: LayoutId,
    fi: &GhostMachIface,
) -> Prop {
    wf_layout(table) == true
        && fi.exported == true
        && fi.abi_id == CANONICAL_ABI_ID
        && fi.arity == params.len()
        && layout_get(table, ret_ty).is_some()
        && fi.ret_locs == aapcs64_ret_to_boundary_locs(aapcs64_classify_ret(table, ret_ty))
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every canonical `AbiKind::Aapcs64` convention carries `abi_id == 0`.
#[simp]
pub law aapcs64_abi_id_is_zero(os: ObjOs)
    ensures AbiKind::Aapcs64(os).abi_id() == CANONICAL_ABI_ID
        && AbiKind::Aapcs64(os).is_canonical()
    by crush([AbiKind::abi_id, AbiKind::is_canonical]);

/// Two-word (16-byte) AAPCS64 return types lower to two return registers `x0` and `x1`.
pub law aapcs64_two_word_ret_boundary_locs(
    table: LayoutTable,
    ret_ty: LayoutId,
    entry: tcb::spec::abi::layout_wf::TypeLayout,
)
    requires layout_get(&table, ret_ty) == Option::Some(entry) && entry.size == 16u64
    ensures aapcs64_ret_to_boundary_locs(aapcs64_classify_ret(&table, ret_ty))
        == Seq::from([GhostBoundaryLoc::Reg(A64_X0), GhostBoundaryLoc::Reg(A64_X1)])
    by crush([aapcs64_ret_to_boundary_locs, aapcs64_classify_ret]);
