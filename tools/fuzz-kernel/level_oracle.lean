import Lean

/-! Reference results for `kernel/level.tl`, computed with Lean.

For each query of the level case file (see `level_driver.tl`) on kinds 0-5 this prints
`sem lean`: `sem` is the exact answer over all universe assignments, and `lean` is what Lean's own
level algorithm says (`Level.geq` / `Level.isEquiv`, `-` where Lean has no such query).

Exactness: every level expression here is, for each choice of which parameters are zero, a maximum
of constants and `param + offset` terms, so `a ≤ b` for all assignments iff it holds where each
non-zero parameter is 1 and, one at a time, huge. -/
open Lean

set_option autoImplicit false

inductive L where
  | z | s (a : L) | m (a b : L) | i (a b : L) | p (n : Nat)
  deriving Inhabited

def L.eval (σ : Nat → Nat) : L → Nat
  | .z => 0
  | .s a => a.eval σ + 1
  | .m a b => max (a.eval σ) (b.eval σ)
  | .i a b => let bv := b.eval σ; if bv == 0 then 0 else max (a.eval σ) bv
  | .p n => σ n

def L.toLevel : L → Level
  | .z => .zero
  | .s a => .succ a.toLevel
  | .m a b => .max a.toLevel b.toLevel
  | .i a b => .imax a.toLevel b.toLevel
  | .p n => .param (.num `p n)

def huge : Nat := 1000000000
def nparams : Nat := 3

/-- The assignments that decide `≤` (see the module comment). -/
def points : List (Nat → Nat) := Id.run do
  let mut out : List (Nat → Nat) := []
  for mask in [0:2 ^ nparams] do
    let zero := fun j => (mask >>> j) % 2 == 1
    let base : Nat → Nat := fun j => if zero j then 0 else 1
    out := base :: out
    for j in [0:nparams] do
      if !zero j then
        out := (fun k => if k == j then huge else base k) :: out
  return out

def leqSem (a b : L) : Bool := points.all (fun σ => a.eval σ ≤ b.eval σ)
def eqSem (a b : L) : Bool := points.all (fun σ => a.eval σ == b.eval σ)

partial def tokens (bytes : ByteArray) : Array Nat :=
  go 0 0 false #[]
where
  go (i acc : Nat) (inTok : Bool) (out : Array Nat) : Array Nat :=
    if i == bytes.size then (if inTok then out.push acc else out)
    else
      let c := bytes.get! i
      if c ≥ 48 && c ≤ 57 then go (i + 1) (acc * 10 + (c.toNat - 48)) true out
      else go (i + 1) 0 false (if inTok then out.push acc else out)

def b01 (b : Bool) : String := if b then "1" else "0"

partial def loop (t : Array Nat) (i : Nat) (out : IO.FS.Stream) : IO Unit := do
  if i ≥ t.size then return
  let nnodes := t[i]!
  let mut i := i + 1
  let mut nodes : Array L := #[]
  for _ in [0:nnodes] do
    let op := t[i]!
    let a := t[i + 1]!
    let b := t[i + 2]!
    let get := fun k => nodes.getD k L.z
    let n : L := match op with
      | 1 => .s (get a)
      | 2 => .m (get a) (get b)
      | 3 => .i (get a) (get b)
      | 4 => .p a
      | _ => .z
    nodes := nodes.push n
    i := i + 3
  let nq := t[i]!
  i := i + 1
  for _ in [0:nq] do
    let kind := t[i]!
    let x := nodes.getD t[i + 1]! L.z
    let y := nodes.getD t[i + 2]! L.z
    i := i + 4
    match kind with
    | 0 | 2 => out.putStrLn s!"{b01 (leqSem x y)} {b01 (Level.geq y.toLevel x.toLevel)}"
    | 1 | 3 => out.putStrLn s!"{b01 (eqSem x y)} {b01 (Level.isEquiv x.toLevel y.toLevel)}"
    | 4 => out.putStrLn s!"{b01 (leqSem x .z)} -"
    | 5 => out.putStrLn s!"{b01 (leqSem (.s .z) x)} -"
    | _ => pure ()
  loop t i out

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let data ← IO.FS.readBinFile path
  loop (tokens data) 0 (← IO.getStdout)
  return 0
