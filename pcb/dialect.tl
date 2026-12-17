//! Proof-carrying block calculus dialect interface, step outcomes, trap locations, and symbol IDs (`pcb/dialect.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.FunId`, `Pcb.TrapCode`, `Pcb.Step`,
//! `Pcb.Dialect`) and `pcb/lean/Rel.lean` (`Pcb.DialectReq`), reusing `lang::trap::TrapKind` directly
//! for trap classifications.

use crate::blk::syntax::ExternId;
use crate::tree::KeyOrd;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
pub use lang::trap::TrapKind;

/// Stable 64-bit function symbol digest hashing `(crate, item path, instance arguments)` (`Pcb.FunId`).
#[kernel("Pcb.FunId")]
pub ghost struct FunId(pub u64);

impl FunId {
    /// Extracts the underlying 64-bit symbol digest.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }

    /// Strict ordering on `FunId` digests for balanced `Tree<FunId, ..>` lookups (`Pcb.FunId.lt`).
    #[kernel("Pcb.FunId.lt")]
    pub fn lt(self, other: FunId) -> bool;

    /// Boolean equality on `FunId` digests (`Pcb.FunId.beq`).
    #[kernel("Pcb.FunId.beq")]
    pub fn beq(self, other: FunId) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.FunId.eq_of_beq`).
    #[kernel("Pcb.FunId.eq_of_beq")]
    pub law eq_of_beq(a: FunId, b: FunId)
        requires a.beq(b) == true
        ensures a == b;
}

impl KeyOrd for FunId {
    #[kernel("Pcb.FunId.lt")]
    fn lt(a: FunId, b: FunId) -> bool;

    #[kernel("Pcb.FunId.beq")]
    fn eq(a: FunId, b: FunId) -> bool;
}

/// Located runtime or specification trap observation pairing `lang::trap::TrapKind` with its
/// enclosing function and numbered site index (`Pcb.TrapCode`).
#[kernel("Pcb.TrapCode")]
pub ghost struct TrapCode {
    /// Trap classification shared with `lang::trap::TrapKind` (`Overflow`, `Bounds`, `DivZero`, `Narrow`, `Unreachable`, `Requires`, `Abort(u16)`).
    pub kind: TrapKind,
    /// Stable identifier of the function containing the trapping site.
    pub fun: FunId,
    /// Numbered site index in `Fun.sites` mapping back to `Pt { blk, at }`.
    pub site: Nat,
}

/// Single-operation outcome in any `pcb` dialect (`Pcb.Step`).
#[kernel("Pcb.Step")]
pub ghost enum Step<V, S> {
    /// Operation succeeded, producing sequential output values and updated dialect state.
    Next(Seq<V>, S),
    /// Operation trapped with classification `TrapKind` (promoted to `TrapCode` via `Fun.sites`).
    Trap(TrapKind),
    /// Physical stack-guard access (`a64.phys` / `x64.phys` only; no higher dialect has a stack).
    Exhausted,
    /// Undefined / ill-typed configuration (ruled out on requirement-safe runs by `safe_req`).
    Stuck,
}

impl<V, S> Step<V, S> {
    /// Whether this step completed normally with `Step::Next(..)`.
    pub open(pub) fn is_next(self) -> (b: bool)
        ensures b <==> (match self { Step::Next(_, _) => true, _ => false })
    {
        match self {
            Step::Next(_, _) => true,
            _ => false,
        }
    }

    /// Whether this step is `Step::Stuck`.
    pub open(pub) fn is_stuck(self) -> (b: bool)
        ensures b <==> (match self { Step::Stuck => true, _ => false })
    {
        match self {
            Step::Stuck => true,
            _ => false,
        }
    }
}

/// A dialect of the proof-carrying block calculus (`Pcb.Dialect`).
///
/// Every stage from Core down (`CoreD`, `MirD`, `a64.sel`, `a64.phys`, `x64.*`) instantiates
/// `Dialect` so one fuel-indexed evaluator (`run_fun`), one refinement judgment (`refines_bwd`),
/// and one generic simulation checker (`Sim`) cover the entire back end.
#[kernel("Pcb.Dialect")]
pub ghost trait Dialect {
    /// Runtime / symbolic value domain carried in block parameters and instruction results.
    type Val;
    /// Dialect state threaded sequentially through operations and calls (`CoreTrace` in Core; memory + trace below).
    type St;
    /// Straight-line operation syntax inside `Inst::Op`.
    type Op;
    /// Slot type annotation (`TyIx` in Core; register/storage class in lower dialects).
    type Ty;
    /// Per-function specification payload (`FunSpec` in Core; `()` in lower dialects).
    type Spec;

    /// Executes one straight-line dialect operation `o` on `args` in state `s`.
    fn op(o: Self::Op, args: Seq<Self::Val>, s: Self::St) -> Step<Self::Val, Self::St>;

    /// Interprets a `Term::Branch` condition value as `Option<bool>` (`None` steps to `Out::Stuck`).
    fn test(v: Self::Val) -> Option<bool>;

    /// Interprets a `Term::Switch` scrutinee value as `Option<Nat>` (`None` steps to `Out::Stuck`).
    fn key(v: Self::Val) -> Option<Nat>;

    /// Extracts a callee `FunId` from a function value for `Inst::CallInd` (`Pcb.Dialect.fnTarget`).
    fn fn_target(v: Self::Val) -> Option<FunId> {
        let _ = v;
        Option::None
    }

    /// Executes an imported foreign or world call `ext(args)` in state `s` (`Pcb.Dialect.extCall`).
    fn ext_call(ext: ExternId, args: Seq<Self::Val>, s: Self::St) -> Step<Self::Val, Self::St> {
        let _ = (ext, args, s);
        Step::Stuck
    }
}

/// Dialect-level entry requirement interpretation of `Self::Spec` (`Pcb.DialectReq`).
#[kernel("Pcb.DialectReq")]
pub ghost trait DialectReq: Dialect {
    /// Entry precondition proposition required of `(args, s)` under function specification `spec`.
    fn req(spec: Self::Spec, args: Seq<Self::Val>, s: Self::St) -> Prop;
}
