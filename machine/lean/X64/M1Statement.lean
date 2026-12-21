/- M1, the trusted statement: `Statement image` says that in the x86_64 ELF file `image`
   the function `sum_u32_widened` returns `SumSpec.sumList` of its `&[u32]` argument, to
   the address its caller pushed, leaving the registers a caller relies on as they were,
   and that until then it stays in its own bytes and writes to no file descriptor.
   Beyond the machine (`X64.run`), trusting it means reading this file: the loader, the
   symbol lookup (whose sizes say which bytes are the function) and the states the function
   is entered in. -/
import machine.lean.X64.Load
import SumSpec

namespace X64.M1

/-! ## Loading -/

/-- The little-endian number in the `n` bytes at `off`; `none` if the file ends before. -/
def field (file : List Nat) (off n : Nat) : Option Nat := (leN n (file.drop off)).map (·.1)

/-- Linux keeps user mappings below 2^47. -/
def userTop : Nat := 140737488355328

/-- `p_flags`: `R`, `R+X` or `R+W`. -/
def permOf : Nat → Option Perm
  | 4 => some .r
  | 5 => some .rx
  | 6 => some .rw
  | _ => none

/-- What the program header at `h` maps: a `PT_LOAD` header one segment, `PT_GNU_STACK`
    nothing; any other is refused. Unwritable segments may not have bss. -/
def phdr (file : List Nat) (h : Nat) : Option (List Segment) := do
  let type ← field file h 4
  let flags ← field file (h + 4) 4
  let off ← field file (h + 8) 8
  let vaddr ← field file (h + 16) 8
  let filesz ← field file (h + 32) 8
  let memsz ← field file (h + 40) 8
  if type = 0x6474e551 then some [] else do
    let perm ← permOf flags
    guard (type = 1 ∧ off + filesz ≤ file.length ∧ filesz ≤ memsz ∧ (perm = .rw ∨ filesz = memsz)
      ∧ vaddr + memsz ≤ userTop)
    some [{ vaddr, memsz, bytes := (file.drop off).take filesz, perm }]

/-- The `n` program headers from `h`. -/
def phdrs (file : List Nat) (h : Nat) : Nat → Option (List Segment)
  | 0 => some []
  | n + 1 => do
    let g ← phdr file h
    let gs ← phdrs file (h + 56) n
    some (g ++ gs)

/-- `g` and `h` share no 4 KiB page, so mapping one leaves the other as it was. -/
def apart (g h : Segment) : Bool :=
  Nat.ble ((g.vaddr + g.memsz + 4095) / 4096) (h.vaddr / 4096) ||
  Nat.ble ((h.vaddr + h.memsz + 4095) / 4096) (g.vaddr / 4096)

def allApart : List Segment → Bool
  | [] => true
  | g :: gs => gs.all (apart g) && allApart gs

/-- The segments of a static x86_64 executable (ELF64, little-endian, `ET_EXEC`). -/
def loadSegs (file : List Nat) : Option (List Segment) := do
  guard (file.all (· < 256) ∧ file.take 6 = [127, 69, 76, 70, 2, 1])
  guard (field file 16 2 = some 2 ∧ field file 18 2 = some 62 ∧ field file 54 2 = some 56)
  let phoff ← field file 32 8
  let phnum ← field file 56 2
  let segs ← phdrs file phoff phnum
  guard (allApart segs)
  some segs

/-! ## Symbols -/

/- Tables are walked by dropping one record at a time: dropping to every field from the
   start of the file takes the kernels seconds. -/

/-- The values and sizes of the symbols called `name` among the first `n` records of `tab`,
    whose names are in the string table `strs`. -/
def symValues (name strs : List Nat) : Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, tab =>
    let rest := symValues name strs n (tab.drop 24)
    match field tab 0 4, field tab 8 8, field tab 16 8 with
    | some str, some v, some size =>
      if (strs.drop str).take (name.length + 1) = name ++ [0] then (v, size) :: rest else rest
    | _, _, _ => rest

/-- The same of the symbol tables (`SHT_SYMTAB`) among the first `n` section headers of
    `hdrs`. `sh_link` gives the names' section in `all`. -/
def sectionSyms (file name all : List Nat) : Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, hdr =>
    let rest := sectionSyms file name all n (hdr.drop 64)
    match field hdr 4 4, field hdr 24 8, field hdr 32 8, field hdr 40 4 with
    | some 2, some off, some size, some link =>
      match field all (64 * link + 24) 8 with
      | some str => symValues name (file.drop str) (size / 24) (file.drop off) ++ rest
      | none => rest
    | _, _, _, _ => rest

/-- The values and sizes of all symbols called `name`. -/
def symbols (file name : List Nat) : List (Nat × Nat) :=
  match field file 40 8, field file 58 2, field file 60 2 with
  | some shoff, some 64, some n => sectionSyms file name (file.drop shoff) n (file.drop shoff)
  | _, _, _ => []

/-! ## The states `sum_u32_widened` is entered in -/

/-- What the function may use below `rsp`: `push rbp` and a frame of at most 4096 bytes. -/
def stackRoom : Nat := 4104

/-- `s` is at a call of the function at `addr` with the slice `xs`, in a process that
    mapped `segs`. Whatever is not said here (other registers, flags, memory) is arbitrary. -/
structure AtEntry (segs : List Segment) (addr : Nat) (xs : List UInt32) (s : State) : Prop where
  running : s.status = .running
  rip : s.rip = addr
  quiet : s.trace = []
  regs : s.regs.length = 16
  bound : ∀ r, s.reg r < two64
  /-- each segment has its permission and, unless writable, its bytes (then zeros) -/
  loaded : ∀ g ∈ segs, ∀ i < g.memsz, s.mem.perm (g.vaddr + i) = g.perm ∧
    (g.perm ≠ .rw → s.mem.val (g.vaddr + i) % 256 = g.bytes.getD i 0)
  /-- a writable stack around `rsp`; the 8 bytes at `rsp` hold the return address, any value -/
  stack : stackRoom ≤ s.reg 4 ∧ s.reg 4 + 8 < two64 ∧
    ∀ a, s.reg 4 - stackRoom ≤ a → a < s.reg 4 + 8 → s.mem.perm a = .rw
  /-- the machine knows that address lies there: `ret` popping it ends the run as `returned` -/
  slot : s.retSlot = s.reg 4
  /-- `rsi` holds the length and `rdi` the address of the `u32`s -/
  len : s.reg 6 = xs.length
  fits : s.reg 7 + 4 * xs.length ≤ two64
  data : ∀ (i : Nat) (x : UInt32), xs[i]? = some x → loadLE s.mem (s.reg 7 + 4 * i) 4 = x.toNat
  /-- the slice is readable data outside the stack -/
  access : ∀ a, s.reg 7 ≤ a → a < s.reg 7 + 4 * xs.length →
    (s.mem.perm a = .r ∨ s.mem.perm a = .rw) ∧ (a < s.reg 4 - stackRoom ∨ s.reg 4 + 8 ≤ a)

/-! ## The statement -/

/-- `"sum_u32_widened"` -/
def fnName : List Nat := [115, 117, 109, 95, 117, 51, 50, 95, 119, 105, 100, 101, 110, 101, 100]

/-- The registers the System V ABI has a function preserve: `rbx`, `rbp`, `r12` to `r15`. -/
def savedRegs : List Nat := [3, 5, 12, 13, 14, 15]

/-- The file loads, and one symbol is named `sum_u32_widened`. A call of the function it names
    never faults, traps or gets stuck, and writes nothing to a file descriptor. Until it
    returns, `rip` stays in the function's bytes (as many as its symbol says), so control
    leaves it only by its return: to the address its caller pushed, with `rax` the sum, `rsp`
    as after popping that address and the callee-saved registers unchanged. Termination and
    the memory left behind are not claimed. -/
def Statement (image : List Nat) : Prop :=
  ∃ segs addr size, loadSegs image = some segs ∧ symbols image fnName = [(addr, size)] ∧
    ∀ (o : Oracle) (xs : List UInt32) (s : State), AtEntry segs addr xs s → ∀ k,
      (run o k s).trace = [] ∧
      ((run o k s).status = .running ∧ addr ≤ (run o k s).rip ∧ (run o k s).rip < addr + size ∨
        (run o k s).status = .returned ∧ (run o k s).rip = loadLE s.mem (s.reg 4) 8 ∧
          (run o k s).reg 0 = (SumSpec.sumList xs).toNat ∧
          (run o k s).reg 4 = s.reg 4 + 8 ∧
          (∀ r ∈ savedRegs, (run o k s).reg r = s.reg r))

end X64.M1
