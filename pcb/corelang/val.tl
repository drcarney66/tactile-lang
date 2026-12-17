//! Core machine word widths, arithmetic operators, `word_view`, and mutual `Val`/`Vals`/`ValRadix` (`pcb/corelang/val.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.W`, `Pcb.Sg`, `Pcb.Bin`,
//! `Pcb.CmpRel`, `Pcb.Val`, `Pcb.Vals`, `Pcb.ValRadix`, `Pcb.word_view_u64_*`).
//! Core integer values are signless masked-`Nat` bit patterns `Val::Word(w, n)` (`n < 2^w`),
//! while `word_view` bridges masked `Nat` words to statement-level `u8`/`u16`/`u32`/`u64`.

use crate::corelang::tok::Tok;
use crate::dialect::FunId;
use crate::radix::Radix;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Machine word widths in the Core dialect (`Pcb.W`).
#[kernel("Pcb.W")]
pub ghost enum W {
    /// 8-bit signless machine word (`modulus == 256`).
    W8,
    /// 16-bit signless machine word (`modulus == 65536`).
    W16,
    /// 32-bit signless machine word (`modulus == 4294967296`).
    W32,
    /// 64-bit signless machine word (`modulus == 18446744073709551616`).
    W64,
}

impl W {
    /// Bit width `8`, `16`, `32`, or `64` (`Pcb.W.bits`).
    #[kernel("Pcb.W.bits")]
    pub fn bits(self) -> (b: Nat)
        ensures b == 8 || b == 16 || b == 32 || b == 64;

    /// Pre-folded word modulus `2^self.bits()` for fast GMP masking (`Pcb.W.modulus`).
    #[kernel("Pcb.W.modulus")]
    pub fn modulus(self) -> (m: Nat)
        ensures m == 2.pow(self.bits()) && m > 0;

    /// Signed sign-bit weight `2^(self.bits() - 1)` (`Pcb.W.half`).
    #[kernel("Pcb.W.half")]
    pub fn half(self) -> (h: Nat)
        ensures h * 2 == self.modulus();

    /// All-ones unsigned mask `2^self.bits() - 1` (`Pcb.W.maxVal`).
    #[kernel("Pcb.W.maxVal")]
    pub fn max_val(self) -> (m: Nat)
        ensures m + 1 == self.modulus();

    /// Boolean equality on `W` (`Pcb.W.beq`).
    #[kernel("Pcb.W.beq")]
    pub fn beq(self, other: W) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `w.modulus() == 2^w.bits()` (`Pcb.W.modulus_eq_pow`).
    #[kernel("Pcb.W.modulus_eq_pow")]
    pub law modulus_eq_pow(w: W)
        ensures w.modulus() == 2.pow(w.bits());

    /// `0 < w.modulus()` (`Pcb.W.modulus_pos`).
    #[kernel("Pcb.W.modulus_pos")]
    pub law modulus_pos(w: W)
        ensures 0 < w.modulus();

    /// `a.beq(b) == true` implies `a == b` (`Pcb.W.eq_of_beq`).
    #[kernel("Pcb.W.eq_of_beq")]
    pub law eq_of_beq(a: W, b: W)
        requires a.beq(b) == true
        ensures a == b;
}

/// Signedness of a Core arithmetic, shift, comparison, or conversion operation (`Pcb.Sg`).
#[kernel("Pcb.Sg")]
pub ghost enum Sg {
    /// Unsigned interpretation `[0, 2^w)`.
    U,
    /// Two's-complement signed interpretation `[-2^(w - 1), 2^(w - 1))`.
    S,
}

impl Sg {
    /// Boolean equality on `Sg` (`Pcb.Sg.beq`).
    #[kernel("Pcb.Sg.beq")]
    pub fn beq(self, other: Sg) -> (eq: bool)
        ensures eq <==> (self == other);
}

/// Binary word arithmetic, bitwise, and shift operators in Core (`Pcb.Bin`).
#[kernel("Pcb.Bin")]
pub ghost enum Bin {
    /// Addition (`+` / `wrapping_add`).
    Add,
    /// Subtraction (`-` / `wrapping_sub`).
    Sub,
    /// Multiplication (`*` / `wrapping_mul`).
    Mul,
    /// Truncating-toward-zero division (`/`).
    Div,
    /// Truncating-toward-zero remainder (`%`).
    Rem,
    /// Bitwise conjunction (`&`).
    And,
    /// Bitwise inclusive disjunction (`|`).
    Or,
    /// Bitwise exclusive disjunction (`^`).
    Xor,
    /// Left shift (`<<` / `wrapping_shl`).
    Shl,
    /// Logical (`Sg::U`) or arithmetic (`Sg::S`) right shift (`>>` / `wrapping_shr`).
    Shr,
}

impl Bin {
    /// Boolean equality on `Bin` (`Pcb.Bin.beq`).
    #[kernel("Pcb.Bin.beq")]
    pub fn beq(self, other: Bin) -> (eq: bool)
        ensures eq <==> (self == other);
}

/// Machine-word comparison relations (`Pcb.CmpRel`).
#[kernel("Pcb.CmpRel")]
pub ghost enum CmpRel {
    /// Bitwise equality (`==`).
    Eq,
    /// Bitwise inequality (`!=`).
    Ne,
    /// Strict unsigned (`Sg::U`) or signed (`Sg::S`) less-than (`<`).
    Lt,
    /// Non-strict unsigned (`Sg::U`) or signed (`Sg::S`) less-or-equal (`<=`).
    Le,
}

impl CmpRel {
    /// Boolean equality on `CmpRel` (`Pcb.CmpRel.beq`).
    #[kernel("Pcb.CmpRel.beq")]
    pub fn beq(self, other: CmpRel) -> (eq: bool)
        ensures eq <==> (self == other);
}

/// Projects a masked `Nat` 8-bit word into `u8` (`UInt8.ofNat`, `Pcb.word_view .W8`).
#[kernel("UInt8.ofNat")]
pub ghost fn word_view_u8(n: Nat) -> (u: u8)
    ensures (u as Nat) == n % 256;

/// Projects a masked `Nat` 16-bit word into `u16` (`UInt16.ofNat`, `Pcb.word_view .W16`).
#[kernel("UInt16.ofNat")]
pub ghost fn word_view_u16(n: Nat) -> (u: u16)
    ensures (u as Nat) == n % 65536;

/// Projects a masked `Nat` 32-bit word into `u32` (`UInt32.ofNat`, `Pcb.word_view .W32`).
#[kernel("UInt32.ofNat")]
pub ghost fn word_view_u32(n: Nat) -> (u: u32)
    ensures (u as Nat) == n % 4294967296;

/// Projects a masked `Nat` 64-bit word into `u64` (`UInt64.ofNat`, `Pcb.word_view .W64`).
#[kernel("UInt64.ofNat")]
pub ghost fn word_view_u64(n: Nat) -> (u: u64)
    ensures (u as Nat) == n % 18446744073709551616;

/// Width-tagged statement-level machine word (`u8`, `u16`, `u32`, `u64`) bridged from `Val::Word(w, n)`.
pub ghost enum WordView {
    /// Statement-level `u8` word.
    W8(u8),
    /// Statement-level `u16` word.
    W16(u16),
    /// Statement-level `u32` word.
    W32(u32),
    /// Statement-level `u64` word.
    W64(u64),
}

impl WordView {
    /// Width `W` of `self`.
    pub open(pub) fn width(self) -> W {
        match self {
            WordView::W8(_) => W::W8,
            WordView::W16(_) => W::W16,
            WordView::W32(_) => W::W32,
            WordView::W64(_) => W::W64,
        }
    }

    /// Underlying unsigned `Nat` bit pattern of `self` (`0 <= n < self.width().modulus()`).
    pub open(pub) fn to_nat(self) -> (n: Nat)
        ensures n < self.width().modulus()
    {
        match self {
            WordView::W8(u) => u as Nat,
            WordView::W16(u) => u as Nat,
            WordView::W32(u) => u as Nat,
            WordView::W64(u) => u as Nat,
        }
    }
}

/// Relates Core's masked-`Nat` representation `Val::Word(w, n)` to statement-level `u8`..`u64`.
pub open(pub) ghost fn word_view(w: W, n: Nat) -> (v: WordView)
    ensures v.width() == w && v.to_nat() == n % w.modulus()
{
    match w {
        W::W8 => WordView::W8(word_view_u8(n)),
        W::W16 => WordView::W16(word_view_u16(n)),
        W::W32 => WordView::W32(word_view_u32(n)),
        W::W64 => WordView::W64(word_view_u64(n)),
    }
}

/// For every in-range masked `Nat` `n < w.modulus()`, `word_view(w, n).to_nat() == n`.
pub law word_view_to_nat(w: W, n: Nat)
    requires n < w.modulus()
    ensures word_view(w, n).to_nat() == n
    by crush([word_view, WordView::to_nat, W::modulus]);

/// Masking `n` modulo `w.modulus()` before `word_view` is idempotent.
pub law word_view_mask(w: W, n: Nat)
    ensures word_view(w, n % w.modulus()) == word_view(w, n)
    by crush([word_view, W::modulus]);

/// Masked-`Nat` 64-bit addition commutes with `word_view_u64` and `u64::wrapping_add` (`Pcb.word_view_u64_add`).
#[kernel("Pcb.word_view_u64_add")]
pub law word_view_u64_add(a: Nat, b: Nat)
    ensures word_view_u64((a + b) % W::W64.modulus())
        == word_view_u64(a).wrapping_add(word_view_u64(b));

/// Masked-`Nat` 64-bit multiplication commutes with `word_view_u64` and `u64::wrapping_mul` (`Pcb.word_view_u64_mul`).
#[kernel("Pcb.word_view_u64_mul")]
pub law word_view_u64_mul(a: Nat, b: Nat)
    ensures word_view_u64((a * b) % W::W64.modulus())
        == word_view_u64(a).wrapping_mul(word_view_u64(b));

/// Core runtime value domain (`Pcb.Val`).
/// Defined mutually with `Vals`, `ValRadix`, `OptVal`, `OptValRadix`, and `Tok` so `numNested == 0`.
#[kernel("Pcb.Val")]
pub ghost enum Val {
    /// Unit value `()`.
    Unit,
    /// Boolean scalar `bool`.
    Bool(bool),
    /// Signless machine word `Word(w, n)` (`wf` enforces `n < 2^w`).
    Word(W, Nat),
    /// By-value aggregate `(tag, fields)`: structs, enums, tuples, closures, and trait dictionaries.
    Agg(Nat, ValRadix),
    /// Fixed-size array `[T; N]` or frozen shared slice `&[T]` value.
    Arr(ValRadix),
    /// Raw virtual address `addr < 2^64`, dereferenceable only with a matching linear `Tok`.
    Ptr(Nat),
    /// First-class function reference (`fn` item or dictionary vtable entry).
    Fn(FunId),
    /// Linear memory permission token (erased at Core->MIR after `wf` and region checking).
    Tok(Tok),
}

/// Unnested sequence of `Val`s (`Pcb.Vals`, `numNested == 0`).
#[kernel("Pcb.Vals")]
pub ghost enum Vals {
    /// Empty `Val` list (`Pcb.Vals.nil`).
    Nil,
    /// Head `Val` followed by tail `Vals` (`Pcb.Vals.cons`).
    Cons(Val, Vals),
}

impl Vals {
    /// Losslessly converts `Vals` to `Seq<Val>` (`Pcb.Vals.toList`).
    #[kernel("Pcb.Vals.toList")]
    pub fn to_seq(self) -> Seq<Val>;

    /// Losslessly packs `Seq<Val>` into `Vals` (`Pcb.Vals.ofList`).
    #[kernel("Pcb.Vals.ofList")]
    pub fn of_seq(xs: Seq<Val>) -> Vals;

    /// Round-trip identity `Vals::of_seq(xs).to_seq() == xs` (`Pcb.Vals.toList_ofList`).
    #[kernel("Pcb.Vals.toList_ofList")]
    pub law to_seq_of_seq(xs: Seq<Val>)
        ensures Vals::of_seq(xs).to_seq() == xs;
}

/// Unnested 16-way radix tree specialized to `Val` elements (`Pcb.ValRadix`).
#[kernel("Pcb.ValRadix")]
pub ghost enum ValRadix {
    /// Empty `ValRadix` subtree (`Pcb.ValRadix.empty`).
    Empty,
    /// Single `Val` leaf at local index `0` (`Pcb.ValRadix.leaf`).
    Leaf(Val),
    /// 16-way branching node with O(1) cached leaf count `sz` (`Pcb.ValRadix.node`).
    Node(
        Nat,
        ValRadix, ValRadix, ValRadix, ValRadix,
        ValRadix, ValRadix, ValRadix, ValRadix,
        ValRadix, ValRadix, ValRadix, ValRadix,
        ValRadix, ValRadix, ValRadix, ValRadix,
    ),
}

impl ValRadix {
    /// Converts `self` to a polymorphic `Radix<Val>` (`Pcb.ValRadix.toRadix`).
    #[kernel("Pcb.ValRadix.toRadix")]
    pub fn to_radix(self) -> Radix<Val>;

    /// Converts a polymorphic `Radix<Val>` to `ValRadix` (`Pcb.ValRadix.ofRadix`).
    #[kernel("Pcb.ValRadix.ofRadix")]
    pub fn of_radix(t: Radix<Val>) -> ValRadix;

    /// O(1) cached populated leaf count (`Pcb.ValRadix.size`).
    #[kernel("Pcb.ValRadix.size")]
    pub fn size(self) -> Nat;

    /// O(log_16 N) structural by-value lookup returning `Option<Val>` (`Pcb.ValRadix.get`).
    #[kernel("Pcb.ValRadix.get")]
    pub fn get(self, idx: Nat) -> Option<Val>;

    /// O(log_16 N) path-copying update at existing index `idx` (`Pcb.ValRadix.upd`).
    #[kernel("Pcb.ValRadix.upd")]
    pub fn upd(self, idx: Nat, v: Val) -> Option<ValRadix>;

    /// `ValRadix::of_radix(t).to_radix() == t` (`Pcb.ValRadix.toRadix_ofRadix`).
    #[kernel("Pcb.ValRadix.toRadix_ofRadix")]
    pub law to_radix_of_radix(t: Radix<Val>)
        ensures ValRadix::of_radix(t).to_radix() == t;

    /// `ValRadix::of_radix(r.to_radix()) == r` (`Pcb.ValRadix.ofRadix_toRadix`).
    #[kernel("Pcb.ValRadix.ofRadix_toRadix")]
    pub law of_radix_to_radix(r: ValRadix)
        ensures ValRadix::of_radix(r.to_radix()) == r;

    /// `r.get(idx)` agrees identically with `r.to_radix().get(idx)` (`Pcb.ValRadix.get_eq_toRadix`).
    #[kernel("Pcb.ValRadix.get_eq_toRadix")]
    pub law get_eq_to_radix(r: ValRadix, idx: Nat)
        ensures r.get(idx) == r.to_radix().get(idx);
}
