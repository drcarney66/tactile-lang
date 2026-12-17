//! Core primitive-table bridge, branchless `select`, and conversion-domain traits (`lang/prim.tl`).
//! Imports `tcb/spec/prims` directly as `lang`'s sole external dependency.

pub use tcb::spec::prims::{
    ACCELERATED_NAT_OP_COUNT, Digest256, KernelName, NameSeg, PRIM_KEY_COUNT, PrimKey, PrimSafety,
    PinEntry, PinKey, PIN_TOTAL_ENTRIES, WELL_KNOWN_COUNT, WellKnown, prim_entry, prim_key_bytes,
    prim_safety, prim_safety_eq, pin_entry, well_known_at, well_known_entry,
};
use crate::copy::Copy;
use crate::ghost_num::Int;

/// Total branchless conditional value selection (`Pcb.CoreOp.Select`, prim `"select"`).
#[prim("select")]
pub fn select<T: Copy>(cond: bool, then_val: T, else_val: T) -> (r: T)
    ensures r == (if cond { then_val } else { else_val });

/// Source scalar types eligible for lossless `as` widening into machine integers (`bool`, `char`, `u8..isize`).
pub trait WidenSrc: Copy { open(pub) ghost fn to_int_spec(self) -> Int; }

/// Source scalar types eligible for checked `T::narrow(x)` into machine integers (`char`, `u8..isize`).
pub trait NarrowSrc: Copy { open(pub) ghost fn to_int_spec(self) -> Int; }

/// Fixed-width two's-complement machine integer types eligible for `T::truncate(x)` (`u8..isize`).
pub trait MachineInt: Copy { open(pub) ghost fn to_int_spec(self) -> Int; }

/// Source scalar types eligible for lossless widening into `char` (`u8` and `char`).
pub trait CharWidenSrc: Copy { open(pub) ghost fn to_int_spec(self) -> Int; }
