/- Runs a static x86_64 ELF on the model: loads its `PT_LOAD` segments, lets `write` return
   the full length, and prints the final status and the bytes written.  Usage: x64prog FILE -/
import machine.lean.X64.Load
open X64

/-- Stack top, size and guard used for every program. -/
def sp0 : Nat := 0x7ffffffde000
def stackBytes : Nat := 4096
def guardBytes : Nat := 4096

def le (b : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => (b.get! (off + i)).toNat + 256 * acc) 0

def parseElf (b : ByteArray) : Option Image :=
  if b.size < 64 || le b 0 4 != 0x464c457f || le b 4 1 != 2 || le b 5 1 != 1
      || le b 16 2 != 2 || le b 18 2 != 0x3e then none
  else
    let phoff := le b 32 8
    let segs := (List.range (le b 56 2)).filterMap fun i =>
      let p := phoff + i * le b 54 2
      if le b p 4 != 1 then none
      else
        let flags := le b (p + 4) 4
        let off := le b (p + 8) 8
        let perm : Perm :=
          if flags &&& 1 != 0 then .rx else if flags &&& 2 != 0 then .rw else .r
        some { vaddr := le b (p + 16) 8, memsz := le b (p + 40) 8,
               bytes := (b.extract off (off + le b (p + 32) 8)).toList.map (·.toNat), perm }
    some { segs, entry := le b 24 8, sp := sp0, stack := stackBytes, guard := guardBytes }

def oracle : Oracle := { write := fun _ _ bytes => bytes.length, r11 := fun _ => 0 }

partial def loop (s : State) (steps limit : Nat) : State × Nat :=
  if s.status == .running && steps < limit then loop (step oracle s) (steps + 1) limit
  else (s, steps)

def hex (n : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d.getD (n / 16 % 16) '?', d.getD (n % 16) '?']

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: x64prog FILE"; return 2
  let some img := parseElf (← IO.FS.readBinFile file) | IO.eprintln "not a static x86_64 ELF"; return 2
  let (s, steps) := loop (img.start (List.replicate 16 0)) 0 2000000
  let status := match s.status with
    | .exited c => s!"exited {c}"
    | .trapped => "trapped"
    | .fault => "fault"
    | .exhausted => "exhausted"
    | .stuck => s!"stuck rip={s.rip} bytes={(fetchBytes s.mem s.rip 8).map hex}"
    | .returned => "returned"
    | .running => "running"
  IO.println status
  IO.println s!"steps {steps}"
  IO.println (String.join (s.trace.map fun
    | .write _ bytes _ => String.join (bytes.map hex)))
  return 0
