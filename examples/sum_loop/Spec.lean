/-
  examples/sum_loop/Spec.lean

  User-level Lean 4 specification bound into Tactile via
  `#[kernel("SumSpec.sumList")]` and `#[kernel("SumSpec.sumPrefix")]`.
  Zero imports, zero `sorry`, zero `axiom`, zero `Classical`.
-/

namespace SumSpec

def sumPrefix (xs : List UInt32) : Nat → UInt64
  | 0 => 0
  | i + 1 =>
    match xs[i]? with
    | some v => sumPrefix xs i + UInt64.ofNat v.toNat
    | none => sumPrefix xs i

def sumList (xs : List UInt32) : UInt64 :=
  sumPrefix xs xs.length

end SumSpec
