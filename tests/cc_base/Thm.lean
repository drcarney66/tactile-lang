/- `lean --run Thm.lean STREAM.ndjson NAME` prints the type of the theorem NAME in a
   lean4export 3.1.0 stream, so that the tests can pin what a proof run actually proved. -/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  let [path, target] := args | IO.eprintln "usage: Thm STREAM NAME"; return 2
  let mut names : Array Name := #[.anonymous]
  let mut levels : Array Level := #[.zero]
  let mut exprs : Array Expr := #[]
  let fail (m : String) : IO Nat := throw <| IO.userError m
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let j ← IO.ofExcept (Json.parse line)
    let nat (o : Json) (k : String) : IO Nat := IO.ofExcept (o.getObjValAs? Nat k)
    let obj (k : String) : Option Json := (j.getObjVal? k).toOption
    let name (i : Nat) : IO Name := do
      let some n := names[i]? | let _ ← fail s!"unknown name {i}"; return .anonymous
      return n
    let level (i : Nat) : IO Level := do
      let some l := levels[i]? | let _ ← fail s!"unknown level {i}"; return .zero
      return l
    let expr (i : Nat) : IO Expr := do
      let some e := exprs[i]? | let _ ← fail s!"unknown expr {i}"; return default
      return e
    if let some i := obj "in" then
      unless (← IO.ofExcept (fromJson? i : Except String Nat)) == names.size do
        let _ ← fail "name ids out of order"
      if let some s := obj "str" then
        names := names.push (.str (← name (← nat s "pre")) (← IO.ofExcept (s.getObjValAs? String "str")))
      else
        let some s := obj "num" | let _ ← fail "bad name"
        names := names.push (.num (← name (← nat s "pre")) (← nat s "i"))
    else if let some i := obj "il" then
      unless (← IO.ofExcept (fromJson? i : Except String Nat)) == levels.size do
        let _ ← fail "level ids out of order"
      if let some s := obj "succ" then
        levels := levels.push (.succ (← level (← IO.ofExcept (fromJson? s))))
      else if let some m := obj "max" then
        let a ← IO.ofExcept (fromJson? m : Except String (Array Nat))
        levels := levels.push (.max (← level a[0]!) (← level a[1]!))
      else if let some m := obj "imax" then
        let a ← IO.ofExcept (fromJson? m : Except String (Array Nat))
        levels := levels.push (.imax (← level a[0]!) (← level a[1]!))
      else
        let some p := obj "param" | let _ ← fail "bad level"
        levels := levels.push (.param (← name (← IO.ofExcept (fromJson? p))))
    else if let some i := obj "ie" then
      unless (← IO.ofExcept (fromJson? i : Except String Nat)) == exprs.size do
        let _ ← fail "expr ids out of order"
      let e ← do
        if let some b := obj "bvar" then pure (.bvar (← IO.ofExcept (fromJson? b)))
        else if let some s := obj "sort" then pure (.sort (← level (← IO.ofExcept (fromJson? s))))
        else if let some c := obj "const" then
          let us ← IO.ofExcept (c.getObjValAs? (Array Nat) "us")
          pure (.const (← name (← nat c "name")) (← us.toList.mapM level))
        else if let some a := obj "app" then pure (.app (← expr (← nat a "fn")) (← expr (← nat a "arg")))
        else if let some b := obj "lam" then
          pure (.lam (← name (← nat b "name")) (← expr (← nat b "type")) (← expr (← nat b "body")) .default)
        else if let some b := obj "forallE" then
          pure (.forallE (← name (← nat b "name")) (← expr (← nat b "type")) (← expr (← nat b "body")) .default)
        else if let some b := obj "letE" then
          pure (.letE (← name (← nat b "name")) (← expr (← nat b "type")) (← expr (← nat b "value"))
            (← expr (← nat b "body")) false)
        else if let some p := obj "proj" then
          pure (.proj (← name (← nat p "typeName")) (← nat p "idx") (← expr (← nat p "struct")))
        else if let some v := obj "natVal" then
          let s ← IO.ofExcept (fromJson? v : Except String String)
          let some n := s.toNat? | let _ ← fail "bad natVal"; pure default
          pure (.lit (.natVal n))
        else if let some v := obj "strVal" then pure (.lit (.strVal (← IO.ofExcept (fromJson? v))))
        else
          let _ ← fail s!"unknown expression record {line}"
          pure default
      exprs := exprs.push e
    else if let some t := obj "thm" then
      let decls := match t with
        | .arr a => a
        | o => #[o]
      for d in decls do
        if (← name (← nat d "name")).toString == target then
          IO.println (toString (← expr (← nat d "type")))
          return 0
  IO.eprintln s!"no theorem {target}"
  return 1
