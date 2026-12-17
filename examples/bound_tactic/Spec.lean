/-
  examples/bound_tactic/Spec.lean

  User-level Lean 4 specifications bound into Tactile via
  `#[kernel("Spec.clamp")]`, `#[kernel("Spec.min2")]`, and `#[kernel("Spec.selectBand")]`.
  Zero `sorry`, zero `axiom`, zero `Classical`.
-/

namespace Spec

def clamp (x lo hi : UInt64) : UInt64 :=
  if x < lo then lo else if x > hi then hi else x

def min2 (a b : UInt64) : UInt64 :=
  if a < b then a else b

def selectBand (x lo mid hi : UInt64) : UInt64 :=
  if x < lo then lo else if x < mid then mid else if x > hi then hi else x

end Spec
