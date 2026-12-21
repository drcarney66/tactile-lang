/-
  tests/certs/CertTestSpec.lean

  Lean specifications for the certificate fixtures in this directory (built by gate [5/19]).
-/

namespace CertTestSpec

def min2 (a b : UInt64) : UInt64 :=
  if a < b then a else b

def max2 (a b : UInt64) : UInt64 :=
  if a < b then b else a

end CertTestSpec
