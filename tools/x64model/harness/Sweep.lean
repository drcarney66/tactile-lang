/- Flips every bit of the accepted sum, one at a time.  The checker either refuses the result,
   or the flip is listed with the instruction it changed and the model runs the flipped code on
   several slices with the same observable outcome as the sum.
   Usage: x64sweep OUT   (writes OUT/accepted.txt, one "byte bit value" line per flip, and
   OUT/sum.bin) -/
import machine.lean.X64.Load
import machine.lean.X64.SumCode
open Pcb X64 X64.Chk X64.Examples

/-! `CoreD` itself is noncomputable (its operations are only specified), so the checker is run on a
dialect with the same syntax and no semantics.  The checker reads only the syntax and the view,
and `run.sh sweep` has the kernel repeat every verdict with `coreView`. -/

def CheckD : Dialect :=
  { Val := Pcb.Val, St := Unit, Op := Tagged, Ty := TyIx, Spec := FunSpec,
    op := fun _ _ _ => .Stuck, test := fun _ => none, key := fun _ => none }

def checkView : View CheckD := { op := fun t => some t.op, lit := coreLit, param := coreParam }

section
variable {Wo : Pcb.Oracle} {X : Exts}

def cOpnd : Opnd (CoreD Wo X) → Opnd CheckD
  | .Param i => .Param i
  | .Res i => .Res i
  | .Lit v => .Lit v

def cEdge (e : Edge (CoreD Wo X)) : Edge CheckD := ⟨e.to, e.args.map cOpnd⟩

def cInst : Inst (CoreD Wo X) → Inst CheckD
  | .Op o as => .Op o (as.map cOpnd)
  | .Call c as => .Call c (as.map cOpnd)
  | .CallInd f as => .CallInd (cOpnd f) (as.map cOpnd)

def treeMap {K V W : Type} (f : V → W) : Tree K V → Tree K W
  | .leaf => .leaf
  | .node l k v r => .node (treeMap f l) k (f v) (treeMap f r)

def cTerm : Term (CoreD Wo X) → Term CheckD
  | .Jump e => .Jump (cEdge e)
  | .Branch c t f => .Branch (cOpnd c) (cEdge t) (cEdge f)
  | .Switch c cases d => .Switch (cOpnd c) (treeMap cEdge cases) (cEdge d)
  | .TailCall c as => .TailCall c (as.map cOpnd)
  | .Return vs => .Return (vs.map cOpnd)
  | .Trap tc => .Trap tc

def cFun (fd : Fun (CoreD Wo X)) : Fun CheckD :=
  { arity := fd.arity
    blocks := treeMap (fun b => ⟨b.params, b.body.map (fun p => (cInst p.1, p.2)), cTerm b.term⟩)
      fd.blocks
    entry := fd.entry, sites := fd.sites, spec := fd.spec }
end

def prog : Prog CheckD :=
  let fd := cFun (sum { answer := fun _ _ _ => [] } { eval := fun _ _ => none })
  { funs := .node .leaf ⟨0⟩ fd .leaf, externs := .leaf }

def accepts (code : List Nat) : Bool := checkFun checkView prog ⟨0⟩ { sumCtx with code := code }

/-- Instructions by offset, decoded front to back; `none` for a byte that starts no
    instruction the model knows. -/
partial def disasm (code : List Nat) (off : Nat := 0) : List (Nat × Option Instr) :=
  match code.drop off with
  | [] => []
  | bs =>
    match decode (bs.take 15) with
    | some (i, n) => (off, some i) :: disasm code (off + n)
    | none => (off, none) :: disasm code (off + 1)

def showAt : Nat × Option Instr → String
  | (off, some i) => s!"{off}: {reprStr i}"
  | (off, none) => s!"{off}: undecodable"

def firstDiff : List (Nat × Option Instr) → List (Nat × Option Instr) → String
  | x :: xs, y :: ys =>
    if x == y then firstDiff xs ys else s!"[{showAt x}] became [{showAt y}]"
  | _, _ => "same instructions"

def sp0 : Nat := 0x7ffffffde008
def codeAt : Nat := 0x401000
def dataAt : Nat := 0x402000
/-- Stack bytes below `sp0`: more than the frame, and small enough to copy at every step. -/
def stackBytes : Nat := 512

def le32 (w : Nat) : List Nat := [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

def image (code xs : List Nat) : Image :=
  { segs := [{ vaddr := codeAt, memsz := code.length, bytes := code, perm := .rx },
      { vaddr := dataAt, memsz := 4 * xs.length, bytes := xs.flatMap le32, perm := .r }],
    entry := codeAt, sp := sp0, stack := stackBytes, guard := 4096 }

def junk (k : Nat) : List Nat :=
  (List.range 16).map fun r => ((r + 1) * 0x9e3779b97f4a7c15 + k) % two64

/-- Only the stack is writable: keep its bytes in an array so that loads stay cheap. -/
def compact (img : Image) (m : Mem) : Mem :=
  let lo := sp0 - stackBytes
  let a : Array Nat := Array.ofFn (n := stackBytes + 8) fun i => m.val (lo + i.val)
  { m with val := fun x => if lo ≤ x && x < lo + (stackBytes + 8) then a.getD (x - lo) 0
                           else img.valAt x }

def oracle : X64.Oracle := { write := fun _ _ bytes => bytes.length, r11 := fun _ => 0 }

partial def loop (img : Image) (s : State) (steps : Nat) : State :=
  if s.status == .running && steps < 4000 then
    let s' := step oracle s
    loop img { s' with mem := compact img s'.mem } (steps + 1)
  else s

/-- What a caller can see: how the call ended, and `rax`, `rsp` and the callee-saved registers
    on return, or the trap's offset. -/
def observe (code xs : List Nat) (k : Nat) : String :=
  let img := image code xs
  let s := loop img (img.start (((junk k).set 7 dataAt).set 6 xs.length)) 0
  match s.status with
  | .returned => s!"returned {s.rip} {[0, 4, 3, 5, 12, 13, 14, 15].map s.reg}"
  | .trapped => s!"trapped at {s.rip - codeAt}"
  | .fault => "fault"
  | .exhausted => "exhausted"
  | .stuck => "stuck"
  | .exited c => s!"exited {c}"
  | .running => "running"

def inputs : List (List Nat) :=
  [[], [42], [10, 20, 30, 40], [4294967295, 4294967295], [2147483648, 1, 4294967294],
   (List.range 17).map (· + 1), (List.range 9).map fun i => (i * 2654435761 + 12345) % two32]

def outcomes (code : List Nat) : List String :=
  inputs.zipIdx.map fun (xs, k) => observe code xs k

/-- What the sum must do: return the sum in `rax`, pop the return address and leave the
    callee-saved registers alone. -/
def expected : List String :=
  inputs.zipIdx.map fun (xs, k) =>
    let regs := [xs.sum % two64, sp0 + 8] ++ [3, 5, 12, 13, 14, 15].map (fun r => (junk k).getD r 0)
    s!"returned 0 {regs}" -- the slot at `sp0` holds 0

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: x64sweep OUT"; return 2
  unless accepts sumCode do IO.eprintln "the sum itself is refused"; return 1
  let base := outcomes sumCode
  unless base == expected do
    IO.eprintln s!"the sum does not run as expected: {base} instead of {expected}"; return 1
  let listing := disasm sumCode
  let mut lines : Array String := #[]
  let mut different := 0
  for i in [0:sumCode.length] do
    for bit in [0:8] do
      let v := sumCode.getD i 0 ^^^ (1 <<< bit)
      let code := sumCode.set i v
      if accepts code then
        let same := outcomes code == base
        unless same do different := different + 1
        let verdict := if same then "same outcomes" else "DIFFERENT OUTCOMES"
        IO.println s!"byte {i} bit {bit}: {sumCode.getD i 0} -> {v}; \
          {firstDiff listing (disasm code)}; {verdict}"
        lines := lines.push s!"{i} {bit} {v}"
  IO.FS.writeFile (out ++ "/accepted.txt") (String.join (lines.toList.map (· ++ "\n")))
  IO.FS.writeBinFile (out ++ "/sum.bin") (ByteArray.mk (sumCode.map Nat.toUInt8).toArray)
  let bits := 8 * sumCode.length
  IO.println s!"bits={bits} refused={bits - lines.size} accepted={lines.size} different={different}"
  return if different == 0 then 0 else 1
