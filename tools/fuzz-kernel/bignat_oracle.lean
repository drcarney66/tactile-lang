/-! Reference results for `kernel/bignat.tl`, computed with Lean's own `Nat` operations.

Reads the same case file as `bignat_driver.tl` and prints the same result lines. The kernel
returns `None` when a result would not fit in `MAX_NAT_LIMBS` (2^25 limbs, 2^30 bits); this
oracle does the same for the `shl` and `pow` shapes the generator produces. -/

set_option autoImplicit false

def radix : Nat := 4294967296
def maxBits : Nat := 1073741824 -- MAX_NAT_LIMBS * 32

def limbsToNat (a : Array Nat) : Nat := a.foldr (fun l acc => acc * radix + l) 0

partial def natToLimbs (n : Nat) : Array Nat :=
  go n #[]
where
  go (x : Nat) (acc : Array Nat) : Array Nat :=
    if x == 0 then acc else go (x >>> 32) (acc.push (x % radix))

def showLimbs (n : Nat) : String :=
  let l := natToLimbs n
  l.foldl (fun s x => s ++ " " ++ toString x) (toString l.size)

def emitNat (n : Nat) : String := "V " ++ showLimbs n
def emitOpt : Option Nat → String
  | some n => emitNat n
  | none => "NONE"
def emitBool (b : Bool) : String := if b then "B 1" else "B 0"

def bitLen (n : Nat) : Nat := if n == 0 then 0 else n.log2 + 1

def shlOracle (a s : Nat) : Option Nat :=
  if a == 0 then some 0
  else if s == 0 then some a
  else if s > maxBits then none
  else if (bitLen a + s + 31) / 32 > 33554432 then none
  else some (a <<< s)

def powOracle (b e : Nat) : Option Nat :=
  if e == 0 then some 1
  else if b == 0 then some 0
  else if b == 1 then some 1
  else if b == 2 then shlOracle 1 e
  else if e ≥ 18446744073709551616 then none
  else if e > maxBits / (bitLen b - 1) then none
  else some (b ^ e)

def runCase (op : Nat) (al bl : Array Nat) : String :=
  if op == 19 then
    if al.isEmpty || !al.all (fun c => 48 ≤ c && c ≤ 57) then "NONE"
    else emitNat (al.foldl (fun acc c => acc * 10 + (c - 48)) 0)
  else if op == 21 then
    emitNat (al.getD 0 0 + al.getD 1 0 * radix)
  else
    let a := limbsToNat al
    let b := limbsToNat bl
    match op with
    | 0 => emitNat (a + b)
    | 1 => emitNat (a - b)
    | 2 => emitOpt (some (a * b))
    | 3 => emitOpt (some (a / b))
    | 4 => emitOpt (some (a % b))
    | 5 => emitOpt (some (Nat.gcd a b))
    | 6 => emitNat (a &&& b)
    | 7 => emitNat (a ||| b)
    | 8 => emitNat (a ^^^ b)
    | 9 => emitOpt (shlOracle a b)
    | 10 => emitNat (if a == 0 then 0 else if b ≥ maxBits * 4 then 0 else a >>> b)
    | 11 => emitOpt (powOracle a b)
    | 12 => if a < b then "O -1" else if a == b then "O 0" else "O 1"
    | 13 => emitBool (Nat.beq a b)
    | 14 => emitBool (Nat.ble a b)
    | 15 => emitBool (decide (a < b))
    | 16 => emitNat (Nat.succ a)
    | 17 => emitNat (Nat.pred a)
    | 18 => "S " ++ toString a
    | 20 => if a < 18446744073709551616 then "U " ++ toString a else "NONE"
    | 22 => "P " ++ showLimbs (a / b) ++ " " ++ showLimbs (a % b)
    | 23 => emitBool (a == 0)
    | _ => "BADOP"

partial def tokens (bytes : ByteArray) : Array Nat :=
  go 0 0 false #[]
where
  go (i acc : Nat) (inTok : Bool) (out : Array Nat) : Array Nat :=
    if i == bytes.size then (if inTok then out.push acc else out)
    else
      let c := bytes.get! i
      if c ≥ 48 && c ≤ 57 then go (i + 1) (acc * 10 + (c.toNat - 48)) true out
      else go (i + 1) 0 false (if inTok then out.push acc else out)

partial def loop (t : Array Nat) (i : Nat) (out : IO.FS.Stream) : IO Unit := do
  if i < t.size then
    let op := t[i]!
    let na := t[i + 1]!
    let al := t.extract (i + 2) (i + 2 + na)
    let nb := t[i + 2 + na]!
    let bl := t.extract (i + 3 + na) (i + 3 + na + nb)
    out.putStrLn (runCase op al bl)
    loop t (i + 3 + na + nb) out

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let data ← IO.FS.readBinFile path
  loop (tokens data) 0 (← IO.getStdout)
  return 0
