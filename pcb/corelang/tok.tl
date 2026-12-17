//! Linear memory permission tokens, cell radix maps, token primitives, and footprint disjointness (`pcb/corelang/tok.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.ByteCell`, `Pcb.OptVal`,
//! `Pcb.OptValRadix`, `Pcb.Tok`, `Pcb.TokPrim`, `Pcb.valHasTokBool`) and `pcb/lean/Wf.lean`
//! (`Pcb.tokAddr`, `Pcb.valAddr`, `Pcb.listValAddr`, `Pcb.tokDisjoint`, `Pcb.valDisjoint`,
//! `Pcb.twoValsDisj`, `Pcb.valsDisjoint`).
//!
//! Core has no ambient heap: raw memory is accessed exclusively through linear `Tok` values
//! consumed once along every path and erased at Core->MIR.

use crate::corelang::types::TyIx;
use crate::corelang::val::{Val, ValRadix, W};
use crate::radix::Radix;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Ownership and initialization state of one byte slot inside `Tok::Bytes` (`Pcb.ByteCell`).
#[kernel("Pcb.ByteCell")]
pub ghost enum ByteCell {
    /// Split or taken out; not currently owned by this token (`Pcb.ByteCell.carved`).
    Carved,
    /// Owned by this token, currently uninitialized (`Pcb.ByteCell.uninit`).
    Uninit,
    /// Owned by this token, initialized with byte value `b < 256` (`Pcb.ByteCell.init`).
    Init(Nat),
}

/// Ownership and initialization state of one typed cell inside `Tok::Cells` (`Pcb.OptVal`, `numNested == 0`).
#[kernel("Pcb.OptVal")]
pub ghost enum OptVal {
    /// Taken out via `TokPrim::Take(i)`; restored later by `TokPrim::PutElem(i)` (`Pcb.OptVal.carved`).
    Carved,
    /// Owned cell, currently uninitialized (`Pcb.OptVal.none`).
    None,
    /// Owned cell, initialized with runtime value `Val` (`Pcb.OptVal.some`).
    Some(Val),
}

/// Unnested 16-way radix tree specialized to `OptVal` cells (`Pcb.OptValRadix`).
#[kernel("Pcb.OptValRadix")]
pub ghost enum OptValRadix {
    /// Empty cell subtree (`Pcb.OptValRadix.empty`).
    Empty,
    /// Single `OptVal` leaf at local index `0` (`Pcb.OptValRadix.leaf`).
    Leaf(OptVal),
    /// 16-way branching node with O(1) cached cell count `sz` (`Pcb.OptValRadix.node`).
    Node(
        Nat,
        OptValRadix, OptValRadix, OptValRadix, OptValRadix,
        OptValRadix, OptValRadix, OptValRadix, OptValRadix,
        OptValRadix, OptValRadix, OptValRadix, OptValRadix,
        OptValRadix, OptValRadix, OptValRadix, OptValRadix,
    ),
}

impl OptValRadix {
    /// Converts `self` to a polymorphic `Radix<OptVal>` (`Pcb.OptValRadix.toRadix`).
    #[kernel("Pcb.OptValRadix.toRadix")]
    pub fn to_radix(self) -> Radix<OptVal>;

    /// Converts a polymorphic `Radix<OptVal>` to `OptValRadix` (`Pcb.OptValRadix.ofRadix`).
    #[kernel("Pcb.OptValRadix.ofRadix")]
    pub fn of_radix(t: Radix<OptVal>) -> OptValRadix;

    /// O(1) cached cell count (`Pcb.OptValRadix.size`).
    #[kernel("Pcb.OptValRadix.size")]
    pub fn size(self) -> Nat;

    /// O(log_16 N) by-value cell lookup returning `Option<OptVal>` (`Pcb.OptValRadix.get`).
    #[kernel("Pcb.OptValRadix.get")]
    pub fn get(self, idx: Nat) -> Option<OptVal>;

    /// O(log_16 N) path-copying cell update at existing index `idx` (`Pcb.OptValRadix.upd`).
    #[kernel("Pcb.OptValRadix.upd")]
    pub fn upd(self, idx: Nat, v: OptVal) -> Option<OptValRadix>;

    /// `OptValRadix::of_radix(t).to_radix() == t` (`Pcb.OptValRadix.toRadix_ofRadix`).
    #[kernel("Pcb.OptValRadix.toRadix_ofRadix")]
    pub law to_radix_of_radix(t: Radix<OptVal>)
        ensures OptValRadix::of_radix(t).to_radix() == t;

    /// `OptValRadix::of_radix(r.to_radix()) == r` (`Pcb.OptValRadix.ofRadix_toRadix`).
    #[kernel("Pcb.OptValRadix.ofRadix_toRadix")]
    pub law of_radix_to_radix(r: OptValRadix)
        ensures OptValRadix::of_radix(r.to_radix()) == r;
}

/// Linear permission token carried in Core and erased at Core->MIR (`Pcb.Tok`).
#[kernel("Pcb.Tok")]
pub ghost enum Tok {
    /// Typed cell or cell-array permission `(base, elem_ty, cells)` (`PointsTo<T>` / `PointsToArray<T>`).
    Cells(Nat, TyIx, OptValRadix),
    /// Raw byte-region permission `(base, bytes)` (`PointsToBytes`).
    Bytes(Nat, Radix<ByteCell>),
    /// Disjoint conjunction of two tokens (inductive ghost pair, zero heap allocation).
    Pair(Tok, Tok),
    /// Empty zero-footprint permission token.
    Empty,
}

/// Primitive linear token manipulation operations inside `CoreOp::TokOp` (`Pcb.TokPrim`).
#[kernel("Pcb.TokPrim")]
pub ghost enum TokPrim {
    /// Splits `Tok::Cells` at index `k` (or unpacks `Tok::Pair` at `k == 0`) into two disjoint tokens.
    Split(Nat),
    /// Joins two live tokens into `Tok::Pair(t1, t2)`.
    Join,
    /// Carves out single-element token `i` from `Tok::Cells`, marking slot `i` `OptVal::Carved`.
    Take(Nat),
    /// Restores single-element token `i` back into its `OptVal::Carved` slot in `Tok::Cells`.
    PutElem(Nat),
    /// Freezes a mutable token region for shared slice reads.
    Freeze,
    /// Thaws a frozen token region back to exclusive access once loans end.
    Thaw,
}

impl TokPrim {
    /// Boolean equality on `TokPrim` (`Pcb.TokPrim.beq`).
    #[kernel("Pcb.TokPrim.beq")]
    pub fn beq(self, other: TokPrim) -> (eq: bool)
        ensures eq <==> (self == other);
}

/// Decidable structural test checking whether `v: Val` contains any `Val::Tok` (`Pcb.valHasTokBool`).
#[kernel("Pcb.valHasTokBool")]
pub ghost fn val_has_tok_bool(v: Val) -> bool;

/// Decidable structural test checking whether `r: ValRadix` contains any `Val::Tok` (`Pcb.valRadixHasTokBool`).
#[kernel("Pcb.valRadixHasTokBool")]
pub ghost fn val_radix_has_tok_bool(r: ValRadix) -> bool;

/// Decidable structural test checking whether `ov: OptVal` contains any `Val::Tok` (`Pcb.optValHasTokBool`).
#[kernel("Pcb.optValHasTokBool")]
pub ghost fn opt_val_has_tok_bool(ov: OptVal) -> bool;

/// Address footprint predicate `tok_addr(t, addr)`: `addr` belongs to an uncarved slot of `t` (or a nested token inside `t`, `Pcb.tokAddr`).
#[kernel("Pcb.tokAddr")]
pub ghost fn tok_addr(t: Tok, addr: Nat) -> Prop;

/// Address footprint predicate `val_addr(v, addr)` over any tokens nested inside `v` (`Pcb.valAddr`).
#[kernel("Pcb.valAddr")]
pub ghost fn val_addr(v: Val, addr: Nat) -> Prop;

/// Union of token address footprints across every element of `vs` (`Pcb.listValAddr`).
#[kernel("Pcb.listValAddr")]
pub ghost fn list_val_addr(vs: Seq<Val>, addr: Nat) -> Prop;

/// Internal sub-token disjointness of a single `Tok` (`Pcb.tokDisjoint`).
#[kernel("Pcb.tokDisjoint")]
pub ghost fn tok_disjoint(t: Tok) -> Prop;

/// Internal sub-token disjointness of a single `Val` (`Pcb.valDisjoint`).
#[kernel("Pcb.valDisjoint")]
pub ghost fn val_disjoint(v: Val) -> Prop;

/// Pairwise footprint disjointness between two values `v1` and `v2` (`Pcb.twoValsDisj`).
#[kernel("Pcb.twoValsDisj")]
pub ghost fn two_vals_disj(v1: Val, v2: Val) -> Prop;

/// Asserts that every value in `vs` is internally disjoint and distinct elements of `vs` have disjoint footprints (`Pcb.valsDisjoint`).
#[kernel("Pcb.valsDisjoint")]
pub ghost fn vals_disjoint(vs: Seq<Val>) -> Prop;

/// Any token-free value (`val_has_tok_bool(v) == false`) owns zero addresses (`Pcb.valHasTokBool_false_noAddr`).
#[kernel("Pcb.valHasTokBool_false_noAddr")]
pub law val_has_tok_false_no_addr(v: Val, addr: Nat)
    requires val_has_tok_bool(v) == false
    ensures !val_addr(v, addr);

/// Any token-free value (`val_has_tok_bool(v) == false`) is vacuously internally disjoint (`Pcb.valHasTokBool_false_disj`).
#[kernel("Pcb.valHasTokBool_false_disj")]
pub law val_has_tok_false_disj(v: Val)
    requires val_has_tok_bool(v) == false
    ensures val_disjoint(v);

/// Scalar `Val::Word(w, n)` never carries a linear permission token (`val_has_tok_bool == false`).
pub law val_has_tok_word(w: W, n: Nat)
    ensures val_has_tok_bool(Val::Word(w, n)) == false
    by crush([val_has_tok_bool]);
