//! Hardware trap kinds, explicit `trap`, checked `unreachable`, and `todo` debt hole (`lang/trap.tl`).
//! `TrapKind` is an exec `Copy + Eq` enum in `lang` shared with `pcb`'s ghost `TrapCode`.

use crate::cmp::Eq;
use crate::copy::Copy;
use crate::option::Option;

/// Static classification of a hardware or contract trap site.
pub enum TrapKind {
    Overflow,
    Bounds,
    DivZero,
    Narrow,
    Unreachable,
    Requires,
    Abort(u16),
}

impl Copy for TrapKind {
    open(pub) fn copy(&self) -> TrapKind {
        match self {
            TrapKind::Overflow => TrapKind::Overflow, TrapKind::Bounds => TrapKind::Bounds,
            TrapKind::DivZero => TrapKind::DivZero, TrapKind::Narrow => TrapKind::Narrow,
            TrapKind::Unreachable => TrapKind::Unreachable, TrapKind::Requires => TrapKind::Requires,
            TrapKind::Abort(code) => TrapKind::Abort(*code),
        }
    }
}

impl Eq for TrapKind {
    open(pub) fn eq(&self, other: &TrapKind) -> bool {
        match (self, other) {
            (TrapKind::Overflow, TrapKind::Overflow) => true, (TrapKind::Bounds, TrapKind::Bounds) => true,
            (TrapKind::DivZero, TrapKind::DivZero) => true, (TrapKind::Narrow, TrapKind::Narrow) => true,
            (TrapKind::Unreachable, TrapKind::Unreachable) => true, (TrapKind::Requires, TrapKind::Requires) => true,
            (TrapKind::Abort(a), TrapKind::Abort(b)) => *a == *b, _ => false,
        }
    }
    law eq_spec(a, b) by crush([TrapKind::eq]);
}

impl TrapKind {
    /// Extracts the user `u16` payload when `self` is `TrapKind::Abort(code)`.
    pub open(pub) fn abort_code(self) -> (code: Option<u16>)
        ensures match self { TrapKind::Abort(c) => code == Option::Some(c), _ => code == Option::None }
    {
        match self { TrapKind::Abort(c) => Option::Some(c), _ => Option::None }
    }
}

/// Unconditionally aborts execution with constant trap classification `kind` (`tcb/spec/prims` `Trap`).
#[lang("trap")]
#[prim("trap")]
pub fn trap(kind: TrapKind) -> ! with trap
    ensures false;

/// Checked unreachable program point (empty row, obligation `false`).
#[lang("unreachable")]
#[prim("unreachable")]
pub fn unreachable() -> !
    requires false
    ensures false;

/// Unfinished skeleton hole listed as open proof debt (`<scope>.todo`) by `tlc --leaves`.
pub fn todo() -> !
    requires false
    ensures false
{
    unreachable()
}
