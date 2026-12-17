//! Erased proposition-indexed proof witness `Proof[P]` and core logical laws (`lang/proof.tl`).
//! `Proof[P]` is `lang`'s `Proof` applied to a proposition expression `P: Prop`.
//! `LawRef` and `law_ref` live in `lang/reflect.tl` (`#[lang("law_ref")]`).

pub use crate::ghost_num::Prop;

/// Erased proof witness constructor indexed by `P: Prop` (`Proof[P]` in surface syntax; prim `"proof"`).
#[prim("proof")]
pub ghost type Proof;

/// Identity witness carrier for explicit proof-type annotations (`let h: Proof[p] = proof_id(p, pf)`).
pub open(pub) ghost fn proof_id(p: Prop, h: Proof[p]) -> (r: Proof[p]) ensures r == h { h }

/// Canonical truth introduction (`True.intro` in Lean 4 `Init`, `WellKnown::TrueIntro`).
#[kernel("True.intro")]
pub law trivial() ensures true;

/// Propositional extensionality (`propext`, one of Tactile's two permitted axioms; `WellKnown::Propext`).
#[kernel("propext")]
pub law prop_ext(p: Prop, q: Prop) requires p <==> q ensures p == q;

/// Reflexivity of kernel equality on any value type `T` (`Eq.refl`, `WellKnown::EqRefl`).
#[kernel("Eq.refl")]
pub law eq_refl_val<T>(x: T) ensures x == x;

/// Principle of explosion: `false` entails every proposition `p`.
pub law exfalso(p: Prop) requires false ensures p by crush;

/// Modus ponens over `Prop` implication `==>`.
pub law modus_ponens(p: Prop, q: Prop) requires p && (p ==> q) ensures q by crush;
