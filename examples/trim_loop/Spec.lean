/-
  examples/trim_loop/Spec.lean

  User-level Lean 4 specification bound into Tactile via
  `#[kernel("TrimSpec.trimLen")]` and `#[kernel("TrimSpec.trimLenPrefix")]`.
  Zero imports, zero `sorry`, zero `axiom`, zero `Classical`.
-/

namespace TrimSpec

/-- Prefix specification: length of `xs.take k` after stripping trailing zero `UInt32` limbs. -/
def trimLenPrefix (xs : List UInt32) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    match xs[k]? with
    | some v => if v.toNat == 0 then trimLenPrefix xs k else k + 1
    | none => 0

/-- Top-level specification of `trim_limbs_len`: strips trailing zero `UInt32` limbs from `xs`. -/
def trimLen (xs : List UInt32) : Nat :=
  trimLenPrefix xs xs.length

end TrimSpec
