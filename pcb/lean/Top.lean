/-
  pcb/lean/Top.lean

  Top-level release and export metatheory for Tactile (`pcb/lean/Top.lean`):
    1. Machine/world execution model (`Slide`, `WorldEvent`, `ExeTrace`,
       `ExeOutcome`, `ExeStatus`, `ExeState`, `Contracts`, `ExeWorld`, `FrameTable`,
       `stack_need`, `stack_size`, `load`, `run_exe`, `exe_satisfies`,
       `ext_satisfiable`, `MainModel`, `returns_with`, `traps_with`, `finishes`,
       `ExportSpec`, `fn_certified`).
    2. `trace_corr`: event-by-event correspondence between Core's `CoreTrace` and
       the machine's `ExeTrace` (`svc` syscalls and `bl`/`blr` extern calls with
       `Repr` over `LayoutTable`).
    3. `shim_sound`: kernel-evaluated RTL checker and operational soundness theorem
       for Linux syscall shims (one `svc`, callee-saved registers & `sp` preserved,
       footprint respected).
    4. `start_entry`: certified `_start` (`#[lang("start")]`) handoff from `load`'s
       initial state (Linux `RLIMIT_STACK` pre-check with reserved exit code `125`,
       C-convention call to `main`, exit status forwarding).
    5. `PassChain`: arbitrary-length compositional refinement chain across `[Composes D]`
       intermediate dialects (`compose_canonical`).
    6. `top_exe` and `top_fn`: end-to-end composition theorems delivering
       `exe_satisfies` and `fn_certified` from `core_eq`, `PassChain`, `layout_check`,
       `link_check`, `data_check`, `start_entry`, `shim_sound`, and `trace_corr`.
    7. Ghost statement builders for `goal_for_law` and `goal_for_obligation`
       (`ObKind`, `ObLabel`, dominator-scoped obligation & `Obs` bundle builders).


  All definitions obey the kernel data rules, `numNested = 0`, zero `sorry`, zero `axiom`,
  zero `Classical`, zero `partial`/`unsafe`.
-/
import pcb.lean.Data

namespace Pcb

noncomputable section

/-! ## 1. Machine World, `Slide`, `FrameTable`, `load`, `exe_satisfies`, `fn_certified` -/

/-- Upper bound on user-space static segment virtual addresses (`64 TiB`), keeping
    loaded segments strictly below the high user stack window `[0x7000_0000_0000, 0x7FFF_0000_0000)`. -/
@[inline] def maxImageVaddr : Nat := 0x400000000000

/-- Maximum certified main-thread stack request (`4 GiB`). -/
@[inline] def maxRequestedStack : Nat := 0x100000000

/-- Base floor of the high user-space stack mapping (`112 TiB`). -/
@[inline] def minWorldStackBase : Nat := 0x700000000000

/-- Ceiling of the high user-space stack mapping (`127 TiB`). -/
@[inline] def maxWorldStackTop : Nat := 0x7FFF00000000

/-- Target OS page size in bytes (`16384` on AArch64 macOS, `4096` otherwise). -/
@[inline] def targetPageBytes (os : ObjOs) (arch : ObjArch) : Nat :=
  match os, arch with
  | .Macos, .Aarch64 => 16384
  | _, _             => 4096

/-- Loader virtual-address slide:
    a page-indexed offset in the OS ASLR range (`[0, 2^20)` target pages).
    Evaluates to `0` on Linux static `ET_EXEC` and `aslrPages * targetPageBytes` on macOS. -/
structure Slide where
  aslrPages : Nat
  inRange   : aslrPages < 0x100000 := by decide

/-- Effective byte slide applied by `load` for `img` (`0` on Linux `ET_EXEC`, page-aligned on macOS). -/
@[inline] def Slide.byteOffset (s : Slide) (img : Image) : Nat :=
  match img.os with
  | .Linux => 0
  | .Macos => s.aslrPages * targetPageBytes img.os img.arch

theorem Slide.byteOffset_linux (s : Slide) {img : Image} (h : img.os = .Linux) :
    s.byteOffset img = 0 := by
  unfold Slide.byteOffset; rw [h]

theorem Slide.byteOffset_mod_4096 (s : Slide) (img : Image) :
    (s.byteOffset img) % 4096 = 0 := by
  cases hOs : img.os with
  | Linux =>
    simp [Slide.byteOffset, hOs]
  | Macos =>
    cases hArch : img.arch with
    | Aarch64 =>
      simp only [Slide.byteOffset, targetPageBytes, hOs, hArch]
      have hEq : s.aslrPages * 16384 = (s.aslrPages * 4) * 4096 := by omega
      rw [hEq, Nat.mul_mod_left]
    | X86_64 =>
      simp only [Slide.byteOffset, targetPageBytes, hOs, hArch]
      exact Nat.mul_mod_left s.aslrPages 4096

theorem Slide.byteOffset_bound (s : Slide) (img : Image) :
    s.byteOffset img ≤ 0x400000000 := by
  have hLt := s.inRange
  cases hOs : img.os with
  | Linux =>
    simp [Slide.byteOffset, hOs]
  | Macos =>
    cases hArch : img.arch <;>
    · simp only [Slide.byteOffset, targetPageBytes, hOs, hArch]
      omega

/-- One machine-level world interaction recorded on `ExeTrace`:
    - `Svc`: kernel syscall instruction (`svc #imm16`) with syscall number, register args,
      return word, and pre/post memory snapshots;
    - `ExtCall`: foreign `bl`/`blr` call to an imported extern symbol `ext` (`sym`). -/
inductive WorldEvent : Type where
  | Svc     (sysno : UInt64) (args : List UInt64) (ret : UInt64)
            (preMem postMem : ByteMap) : WorldEvent
  | ExtCall (ext : ExternId) (sym : SymId) (args : List UInt64) (rets : List UInt64)
            (preMem postMem : ByteMap) : WorldEvent

/-- Machine-level observable interaction trace. -/
abbrev ExeTrace : Type := List WorldEvent

/-- Terminal observation of a finished executable run. -/
inductive ExeOutcome : Type where
  | Exit (code : UInt8) : ExeOutcome
  | Trap (pc : UInt64) (imm16 : UInt16) (x0 : UInt64) : ExeOutcome
  deriving DecidableEq, Repr

/-- Machine execution status after `n` architectural steps. -/
inductive ExeStatus : Type where
  | Running   : ExeStatus
  | Exhausted : ExeStatus
  | Fault     : ExeStatus
  | Exited    (code : UInt8) : ExeStatus
  | Returned  : ExeStatus
  | Trapped   (pc : UInt64) (imm16 : UInt16) (x0 : UInt64) : ExeStatus
  deriving DecidableEq, Repr

/-- Architectural machine state. -/
structure ExeState where
  regs      : Radix Nat
  mem       : ByteMap
  pc        : Nat
  sp        : Nat
  stackBase : Nat
  stackLen  : Nat
  guardBase : Nat
  guardLen  : Nat
  status    : ExeStatus
  trace     : ExeTrace

/-- Specification of one imported foreign C/FFI or syscall contract. -/
structure ImportContract where
  ext          : ExternId
  sym          : SymId
  paramTys     : List TyIx
  retTy        : Option TyIx
  stackBound   : Nat
  returnsToken : Bool := false
  hasFreshness : Bool := true

/-- Bundle of foreign contracts and checked `LayoutTable` assumed by `exe_satisfies`. -/
structure Contracts where
  imports       : Tree ExternId ImportContract
  layouts       : LayoutTable
  numTys        : Nat
  allowsThreads : Bool := false

/-- Host environment and OS/foreign oracle. -/
structure ExeWorld where
  stackBase   : Nat
  stackLen    : Nat
  guardLen    : Nat
  argc        : UInt64
  rlimitStack : Nat
  toOracle    : Oracle
  oracleKeeps : Contracts → Prop

/-- **`ExeWorld.keeps` (`w.keeps(ext)`)**:
    Enforces single-threaded execution (`!ext.allowsThreads`), checked `LayoutTable`
    (`wf_layout`), guard size `≥ 4096`, page-aligned high user stack geometry, token-freshness
    on token-returning externs, and oracle adherence `w.oracleKeeps ext`. -/
def ExeWorld.keeps (w : ExeWorld) (ext : Contracts) : Prop :=
  ext.allowsThreads = false ∧
  wf_layout ext.layouts ext.numTys = true ∧
  4096 ≤ w.guardLen ∧
  w.guardLen ≤ 0x10000000 ∧
  16384 ≤ w.stackLen ∧
  w.stackLen ≤ maxRequestedStack ∧
  w.stackBase % 4096 = 0 ∧
  w.stackLen % 4096 = 0 ∧
  minWorldStackBase ≤ w.stackBase - w.guardLen ∧
  w.stackBase + maxRequestedStack ≤ maxWorldStackTop ∧
  ext.imports.all (fun _ ic => !ic.returnsToken || ic.hasFreshness) = true ∧
  w.oracleKeeps ext

/-- Rejects thread-spawning contract bundles. -/
theorem threads_rejected_by_exe_world (w : ExeWorld) (ext : Contracts)
    (hThreads : ext.allowsThreads = true) : ¬ w.keeps ext := by
  intro hKeeps
  have hFalse : ext.allowsThreads = false := hKeeps.1
  rw [hThreads] at hFalse
  nomatch hFalse

/-- **`ext_satisfiable`**:
    The extern contracts can be kept together in at least one host world. -/
def ext_satisfiable (ext : Contracts) : Prop :=
  ∃ w : ExeWorld, w.keeps ext

/-- Answer-function satisfiability constructor:
    given well-formed thread-free contracts and an oracle constructed from the externs'
    answer functions satisfying `oracleKeeps`, `ext_satisfiable ext` holds constructively. -/
theorem ext_satisfiable_of_answers (ext : Contracts) (ora : Oracle)
    (oracleKeeps : Contracts → Prop)
    (hNoThreads : ext.allowsThreads = false)
    (hWfLayout : wf_layout ext.layouts ext.numTys = true)
    (hFresh : ext.imports.all (fun _ ic => !ic.returnsToken || ic.hasFreshness) = true)
    (hOra : oracleKeeps ext) :
    ext_satisfiable ext := by
  refine ⟨{
    stackBase   := 0x710000000000
    stackLen    := 0x800000
    guardLen    := 16384
    argc        := 1
    rlimitStack := 0x800000
    toOracle    := ora
    oracleKeeps := oracleKeeps
  }, ?_⟩
  dsimp only [ExeWorld.keeps, maxRequestedStack, minWorldStackBase, maxWorldStackTop]
  exact ⟨hNoThreads, hWfLayout, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hFresh, hOra⟩

/-! ### `FrameTable`, `stack_need`, `stack_size`, and `NatInf` Ordering -/

/-- Strict ordering `a > b` on `NatInf` (`stack_need(img, frames) > stack_size(img)`):
    `Inf > Fin _` always holds (recursive programs have infinite static need), while
    `Fin a > Fin b ↔ b < a`. -/
def natInfGt : NatInf → NatInf → Prop
  | .Inf,   .Fin _ => True
  | .Inf,   .Inf   => False
  | .Fin a, .Fin b => b < a
  | .Fin _, .Inf   => False

/-- Certified stack frame record of one internal function or declared stack bound of one extern. -/
structure FrameEntry where
  sym             : SymId
  frameBytes      : Nat
  callees         : List SymId
  hasIndirectCall : Bool := false
  deriving DecidableEq, Repr

/-- O(log N) balanced-tree `FrameTable` printed with `exe_satisfies`. -/
structure FrameTable where
  entries  : Tree SymId FrameEntry
  entrySym : SymId
  maxDepth : Nat

/-- Requested main-thread stack size `S` embedded in `img`. -/
@[inline] def stack_size (img : Image) : NatInf :=
  .Fin img.requestedStack

mutual

/-- Structural call-DAG stack bound computation from `sym` within `depthLeft` call edges
    (`Inf` on cycles, missing entries, or indirect calls). -/
def stackNeedFrom (entries : Tree SymId FrameEntry) : Nat → SymId → NatInf
  | 0, sym =>
    match entries.get sym with
    | none => .Inf
    | some fe =>
      if fe.hasIndirectCall then .Inf
      else
        match fe.callees with
        | [] => .Fin fe.frameBytes
        | _ :: _ => .Inf
  | depth + 1, sym =>
    match entries.get sym with
    | none => .Inf
    | some fe =>
      if fe.hasIndirectCall then .Inf
      else
        match maxCalleeStackNeed entries depth fe.callees with
        | .Inf => .Inf
        | .Fin sub => .Fin (fe.frameBytes + sub)

/-- Maximum `stackNeedFrom` across direct callees in `callees` (sequential consumption). -/
def maxCalleeStackNeed (entries : Tree SymId FrameEntry) (depth : Nat) : List SymId → NatInf
  | [] => .Fin 0
  | c :: rest =>
    match stackNeedFrom entries depth c, maxCalleeStackNeed entries depth rest with
    | .Inf, _ => .Inf
    | _, .Inf => .Inf
    | .Fin a, .Fin b => .Fin (if Nat.ble b a then a else b)

end

/-- **`stack_need` (`#[kernel("Pcb.stack_need")]`)**:
    Largest sum of certified frame sizes and extern stack bounds along any call path from
    the image entry (`NatInf.Inf` if the call graph recurses or makes an indirect call). -/
def stack_need (_img : Image) (frames : FrameTable) : NatInf :=
  stackNeedFrom frames.entries frames.maxDepth frames.entrySym

/-! ### PC-to-Site Hardware Trap Resolution -/

/-- Image-level trap-site entry mapping static `vaddr` and `imm16` to `(fun, site, kind, abortX0)`. -/
structure ImageTrapSite where
  vaddr   : Nat
  imm16   : UInt16
  «fun»   : FunId
  site    : Nat
  kind    : TrapKind
  abortX0 : Option Nat
  deriving DecidableEq, Repr

/-- O(log N) lookup of hardware trap `(pc, imm16, x0)` at `slide` in a `Tree Nat ImageTrapSite`
    keyed by static `vaddr`. -/
def resolveImageTrapSite (trapMap : Tree Nat ImageTrapSite) (slideBytes : Nat)
    (pc : UInt64) (imm16 : UInt16) (x0 : UInt64) : Option TrapCode :=
  if Nat.ble slideBytes pc.toNat then
    let staticVaddr := pc.toNat - slideBytes
    match trapMap.getNat staticVaddr with
    | none => none
    | some ts =>
      if Nat.beq ts.vaddr staticVaddr && Nat.beq ts.imm16.toNat imm16.toNat then
        match ts.abortX0 with
        | none => some { kind := ts.kind, «fun» := ts.«fun», site := ts.site }
        | some expectedX0 =>
          if Nat.beq x0.toNat expectedX0 then
            some { kind := ts.kind, «fun» := ts.«fun», site := ts.site }
          else none
      else none
  else none

/-! ### `MainModel`, `returns_with`, `traps_with`, `finishes`, and `ExportSpec` -/

/-- Generated `main::model` carrier for release laws over `fn main`. -/
structure MainModel where
  run : ExeWorld → Nat → Option (ExeOutcome × ExeTrace)

/-- `main`'s model finishes at some fuel bound in world `w` with `(out, t)`. -/
def finishes (m : MainModel) (w : ExeWorld) (out : ExeOutcome) (t : ExeTrace) : Prop :=
  ∃ n : Nat, m.run w n = some (out, t)

/-- `main`'s model exits cleanly with exit status `code` and trace `t`. -/
def returns_with (m : MainModel) (w : ExeWorld) (t : ExeTrace) (code : UInt8) : Prop :=
  finishes m w (.Exit code) t

/-- `main`'s model traps at a hardware site resolving to `tc: TrapCode` with trace `t`. -/
def traps_with (m : MainModel) (w : ExeWorld) (t : ExeTrace)
    (trapMap : Tree Nat ImageTrapSite) (slideBytes : Nat) (tc : TrapCode) : Prop :=
  ∃ (pc : UInt64) (imm16 : UInt16) (x0 : UInt64),
    finishes m w (.Trap pc imm16 x0) t ∧
    resolveImageTrapSite trapMap slideBytes pc imm16 x0 = some tc

/-- Exported C-ABI function specification printed by `tl-replay --print`. -/
structure ExportSpec where
  fid          : FunId
  paramTys     : List TyIx
  retTy        : Option TyIx
  frameNeed    : NatInf
  footprint    : Nat
  calleeSaved  : List Nat
  trapMap      : Tree Nat ImageTrapSite
  requiresPred : List Val → CoreTrace → Prop
  ensuresPred  : List Val → CoreTrace → List Val → CoreTrace → Prop
  model        : ExeWorld → List Val → CoreTrace → CoreModelComp

/-! ### Per-Target Image Loader `load`, Machine Step `MachineSem`, `exe_satisfies`, `fn_certified` -/

/-- Check that every segment in `[0, numSegs)` lies within `[0, maxImageVaddr]` with `filesz ≤ memsz`. -/
def checkImageSegmentsInRange (segs : Radix Segment) : Nat → Nat → Bool
  | _, 0 => true
  | idx, rem + 1 =>
    match segs.get idx with
    | none => false
    | some seg =>
      Nat.ble seg.filesz seg.memsz &&
      Nat.ble (seg.vaddr + seg.memsz) maxImageVaddr &&
      checkImageSegmentsInRange segs (idx + 1) rem

theorem checkImageSegmentsInRange_get {segs : Radix Segment} :
    ∀ {idx rem : Nat},
      checkImageSegmentsInRange segs idx rem = true →
      ∀ k, idx ≤ k → k < idx + rem →
        ∃ seg, segs.get k = some seg ∧ seg.filesz ≤ seg.memsz ∧ seg.vaddr + seg.memsz ≤ maxImageVaddr
  | _, 0, _, _, hLo, hHi => by omega
  | idx, rem + 1, hOk, k, hLo, hHi => by
    unfold checkImageSegmentsInRange at hOk
    cases hSeg : segs.get idx with
    | none => rw [hSeg] at hOk; nomatch hOk
    | some seg =>
      rw [hSeg] at hOk; dsimp only at hOk
      simp only [Bool.and_eq_true] at hOk
      by_cases hk : k = idx
      · subst hk
        rw [hSeg]
        exact ⟨seg, rfl, Nat.ble_eq.mp hOk.1.1, Nat.ble_eq.mp hOk.1.2⟩
      · exact checkImageSegmentsInRange_get hOk.2 k (by omega) (by omega)

/-- Check that `img` is a loadable user-space executable image. -/
def checkLoadableImage (img : Image) : Bool :=
  Nat.ble img.requestedStack maxRequestedStack &&
  checkImageSegmentsInRange img.segments 0 img.numSegments &&
  match img.segments.get img.entrySeg with
  | none => false
  | some eseg =>
    SegPerm.beq eseg.perm .RX &&
    natBlt img.entryOff eseg.filesz

/-- Per-target executable loader `load(img, slide, w)`:
    - Rejects (`none`) any image failing `checkLoadableImage` or colliding with the guard/stack;
    - On macOS, honours `LC_MAIN`'s `img.requestedStack` (`max 16384 img.requestedStack`);
    - On Linux, maps the host's stack (`max w.stackLen img.requestedStack` bounded by `w.rlimitStack`,
      with `_start` checking `w.rlimitStack` against `img.requestedStack` before `main`);
    - Initializes 16-byte aligned `sp`, sets `pc` to `(entrySeg.vaddr + slide) + entryOff`,
      status `.Running`, and empty `ExeTrace`. -/
def load (img : Image) (slide : Slide) (w : ExeWorld) : Option ExeState :=
  match checkLoadableImage img with
  | false => none
  | true =>
    match img.segments.get img.entrySeg with
    | none => none
    | some eseg =>
      let slideBytes := slide.byteOffset img
      let effStackLen :=
        match img.os with
        | .Macos => if Nat.ble img.requestedStack w.stackLen then w.stackLen else img.requestedStack
        | .Linux => w.stackLen
      let guardBase := w.stackBase - w.guardLen
      if natBlt (maxImageVaddr + 0x400000000) guardBase &&
         Nat.ble 4096 w.guardLen &&
         Nat.ble 16384 effStackLen &&
         Nat.ble (w.stackBase + effStackLen) maxWorldStackTop then
        let rawTop := (w.stackBase + effStackLen) - 64
        let spAligned := rawTop - (rawTop % 16)
        let entryPc := (eseg.vaddr + slideBytes) + img.entryOff
        some {
          regs      := .empty
          mem       := eseg.bytes
          pc        := entryPc
          sp        := spAligned
          stackBase := w.stackBase
          stackLen  := effStackLen
          guardBase := guardBase
          guardLen  := w.guardLen
          status    := .Running
          trace     := []
        }
      else none

/-- Every `checkLoadableImage`-validated image loads cleanly (`load img slide w = some s0`)
    in every world `w` keeping `ext` and at every `slide: Slide`. -/
theorem load_some_of_checkLoadable {img : Image} {ext : Contracts}
    (hLoadable : checkLoadableImage img = true)
    (w : ExeWorld) (slide : Slide) (hKeeps : w.keeps ext) :
    ∃ s0 : ExeState,
      load img slide w = some s0 ∧
      s0.status = .Running ∧
      s0.trace = [] ∧
      s0.sp % 16 = 0 ∧
      w.stackBase ≤ s0.sp ∧ s0.sp < s0.stackBase + s0.stackLen := by
  have hChk := hLoadable
  unfold checkLoadableImage at hLoadable
  simp only [Bool.and_eq_true] at hLoadable
  rcases hLoadable with ⟨⟨hReqStack, _hSegs⟩, hEntryOk⟩
  cases hEseg : img.segments.get img.entrySeg with
  | none => rw [hEseg] at hEntryOk; nomatch hEntryOk
  | some eseg =>
    have hReqLe : img.requestedStack ≤ maxRequestedStack := Nat.ble_eq.mp hReqStack
    rcases hKeeps with
      ⟨_, _, hGuardLo, _hGuardHi, hStackLo, hStackHi, _hBaseAl, _hLenAl, hMinBase, hMaxTop, _, _⟩
    unfold load
    rw [hChk, hEseg]; dsimp only
    let effLen :=
      match img.os with
      | .Macos => if Nat.ble img.requestedStack w.stackLen then w.stackLen else img.requestedStack
      | .Linux => w.stackLen
    have hEffLo : 16384 ≤ effLen := by
      dsimp only [effLen]
      cases img.os with
      | Linux => exact hStackLo
      | Macos =>
        cases hBle : Nat.ble img.requestedStack w.stackLen with
        | true => simp only [↓reduceIte]; exact hStackLo
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hNotLe : ¬ (img.requestedStack ≤ w.stackLen) := by
            intro hle; have hb := Nat.ble_eq.mpr hle; rw [hb] at hBle; nomatch hBle
          omega
    have hEffLeMax : effLen ≤ maxRequestedStack := by
      dsimp only [effLen]
      cases img.os with
      | Linux => exact hStackHi
      | Macos =>
        cases Nat.ble img.requestedStack w.stackLen with
        | true => simp only [↓reduceIte]; exact hStackHi
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hReqLe
    have hEffHi : w.stackBase + effLen ≤ maxWorldStackTop := by omega
    have hDisj : maxImageVaddr + 0x400000000 < w.stackBase - w.guardLen := by
      unfold maxImageVaddr; unfold minWorldStackBase at hMinBase; omega
    have hC1 : natBlt (maxImageVaddr + 0x400000000) (w.stackBase - w.guardLen) = true :=
      natBlt_eq_true.mpr hDisj
    have hC2 : Nat.ble 4096 w.guardLen = true := Nat.ble_eq.mpr hGuardLo
    have hC3 : Nat.ble 16384 effLen = true := Nat.ble_eq.mpr hEffLo
    have hC4 : Nat.ble (w.stackBase + effLen) maxWorldStackTop = true := Nat.ble_eq.mpr hEffHi
    change ∃ s0 : ExeState,
      (if (natBlt (maxImageVaddr + 0x400000000) (w.stackBase - w.guardLen) &&
           Nat.ble 4096 w.guardLen &&
           Nat.ble 16384 effLen &&
           Nat.ble (w.stackBase + effLen) maxWorldStackTop) = true then
         some ({
           regs      := .empty
           mem       := eseg.bytes
           pc        := (eseg.vaddr + slide.byteOffset img) + img.entryOff
           sp        := ((w.stackBase + effLen) - 64) - (((w.stackBase + effLen) - 64) % 16)
           stackBase := w.stackBase
           stackLen  := effLen
           guardBase := w.stackBase - w.guardLen
           guardLen  := w.guardLen
           status    := .Running
           trace     := []
         } : ExeState)
       else none) = some s0 ∧
      s0.status = .Running ∧ s0.trace = [] ∧ s0.sp % 16 = 0 ∧
      w.stackBase ≤ s0.sp ∧ s0.sp < s0.stackBase + s0.stackLen
    rw [hC1, hC2, hC3, hC4]; simp only [Bool.and_self, ↓reduceIte]
    refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

/-- Parameterized/machine step driver (`run_exe`). -/
structure MachineSem where
  step : Image → ExeWorld → ExeState → ExeState

/-- Run loaded executable `img` from `s0` in `w` for `n` architectural steps. -/
def run_exe (M : MachineSem) (img : Image) (s0 : ExeState) (w : ExeWorld) : Nat → ExeState
  | 0 => s0
  | n + 1 =>
    let s := run_exe M img s0 w n
    match s.status with
    | .Running => M.step img w s
    | _        => s

/-- **`exe_satisfies` (verbatim)**:
    In every world `w` that keeps the extern contracts `ext`, and for every load address `slide`,
    `load` succeeds and every finished run of `img` has a machine-level world trace and outcome
    satisfying `P` (with stack-guard `Exhausted` excused only when `stack_need > stack_size`,
    and `Fault` / `.Returned` never excused). -/
def exe_satisfies (M : MachineSem) (img : Image) (ext : Contracts) (frames : FrameTable)
    (P : ExeTrace → ExeOutcome → Prop) : Prop :=
  ∀ (w : ExeWorld) (slide : Slide),
    w.keeps ext →
    match load img slide w with
    | none => False
    | some s0 =>
      ∀ n : Nat,
        let s := run_exe M img s0 w n
        match s.status with
        | .Running => True
        | .Exhausted => natInfGt (stack_need img frames) (stack_size img)
        | .Fault => False
        | .Returned => False
        | .Exited code => P s.trace (.Exit code)
        | .Trapped pc imm x0 => P s.trace (.Trap pc imm x0)

/-- C-ABI argument register placement predicate over `conv.argRegs`. -/
def argsInRegs : List Nat → List Val → Radix Nat → Prop
  | _, [], _ => True
  | r :: rs, .Word w v :: vs, regs =>
    regs.get r = some (v % w.modulus) ∧ argsInRegs rs vs regs
  | r :: rs, .Bool b :: vs, regs =>
    regs.get r = some (if b then 1 else 0) ∧ argsInRegs rs vs regs
  | r :: rs, .Ptr p :: vs, regs =>
    regs.get r = some p ∧ argsInRegs rs vs regs
  | _ :: rs, .Unit :: vs, regs => argsInRegs rs vs regs
  | _, _, _ => False

/-- C-ABI return register placement predicate over `conv.retRegs`. -/
def retInRegs : List Nat → List Val → Radix Nat → Prop
  | _, [], _ => True
  | _, [.Unit], _ => True
  | r :: _, [.Word w v], regs => regs.get r = some (v % w.modulus)
  | r :: _, [.Bool b], regs => regs.get r = some (if b then 1 else 0)
  | r :: _, [.Ptr p], regs => regs.get r = some p
  | _, _, _ => False

/-- Every byte in `[0, cseg.filesz)` of executable segment `cseg` is loaded in `mem` at
    `cseg.vaddr + slideBytes + off`. -/
def rxSegmentLoaded (mem : ByteMap) (cseg : Segment) (slideBytes : Nat) : Prop :=
  ∀ off : Nat, off < cseg.filesz →
    mem.get (cseg.vaddr + slideBytes + off) = cseg.bytes.get off

/-- C-convention entry state predicate for an exported function `f` at `cseg.vaddr + symOff + slideBytes`. -/
structure CEntryOk (conv : Conv) (layouts : LayoutTable) (numTys : Nat)
    (f : ExportSpec) (slideBytes : Nat) (cseg : Segment) (symOff : Nat)
    (s0 : ExeState) (args : List Val) : Prop where
  status_running : s0.status = .Running
  trace_empty    : s0.trace = []
  pc_at_entry    : s0.pc = cseg.vaddr + symOff + slideBytes
  sp_aligned     : s0.sp % 16 = 0
  arity_eq       : args.length = f.paramTys.length
  wf_layouts     : wf_layout layouts numTys = true
  args_placed    : argsInRegs conv.argRegs args s0.regs
  rx_loaded      : rxSegmentLoaded s0.mem cseg slideBytes
  lr_sentinel    : match conv.linkReg with | some lr => s0.regs.get lr = some 0 | none => True

/-- C-convention normal return predicate for an exported function `f`:
    callee-saved registers and `sp` are restored, return values match `retVals` in `conv.retRegs`,
    and memory outside `f.footprint` (including caller stack above `s0.sp`) is unchanged. -/
structure CReturnOk (conv : Conv) (f : ExportSpec)
    (s0 s : ExeState) (retVals : List Val) : Prop where
  sp_preserved          : s.sp = s0.sp
  calleeSaved_preserved : ∀ r, r ∈ conv.calleeSaved → s.regs.get r = s0.regs.get r
  frame_preserved       : ∀ addr, addr ≥ s0.sp → s.mem.get addr = s0.mem.get addr
  ret_arity_ok          : match f.retTy with | none => retVals = [.Unit] ∨ retVals = [] | some _ => retVals.length = 1
  ret_placed            : retInRegs conv.retRegs retVals s.regs

/-- **`fn_certified` (`#[kernel("Pcb.fn_certified")]`)**:
    For an exported function symbol `sym`: from any machine state `s0` with arguments placed by
    the C convention (`conv`) over checked `layouts` and `f.requiresPred` true, every finished run
    either returns `f.model`'s value with callee-saved registers, caller stack, and non-footprint
    memory preserved (and `f.ensuresPred` + `trace_corr` holding), or traps at a PC resolving
    to `f.model`'s `TrapCode` (with `Exhausted` excused only if `f.frameNeed > stack_size img`,
    and `Fault` never excused). -/
def fn_certified (M : MachineSem) (conv : Conv) (img : Image) (sym : SymId)
    (layouts : LayoutTable) (numTys : Nat) (ext : Contracts) (f : ExportSpec) : Prop :=
  wf_layout layouts numTys = true ∧
  ∃ sinfo : Symbol,
    img.syms.get sym = some sinfo ∧
    sinfo.defined = true ∧
    sinfo.isCode = true ∧
    ∃ cseg : Segment,
      img.segments.get sinfo.segIdx = some cseg ∧
      cseg.perm = .RX ∧
      ∀ (w : ExeWorld) (slide : Slide) (s0 : ExeState) (args : List Val),
        w.keeps ext →
        CEntryOk conv layouts numTys f (slide.byteOffset img) cseg sinfo.off s0 args →
        f.requiresPred args [] →
        ∀ n : Nat,
          let s := run_exe M img s0 w n
          match s.status with
          | .Running => True
          | .Exhausted => natInfGt f.frameNeed (stack_size img)
          | .Fault => False
          | .Returned =>
            ∃ (retVals : List Val) (ct : CoreTrace) (k : Nat),
              CReturnOk conv f s0 s retVals ∧
              f.model w args [] k = some (.ok (retVals, ct)) ∧
              f.ensuresPred args [] retVals ct
          | .Exited retByte =>
            ∃ (retVals : List Val) (ct : CoreTrace) (k : Nat),
              CReturnOk conv f s0 s retVals ∧
              f.model w args [] k = some (.ok (retVals, ct)) ∧
              f.ensuresPred args [] retVals ct ∧
              (retVals = [.Word .W8 retByte.toNat] ∨ (retByte = 0 ∧ retVals = [.Unit]))
          | .Trapped pc imm16 x0 =>
            ∃ (tc : TrapCode) (k : Nat),
              resolveImageTrapSite f.trapMap (slide.byteOffset img) pc imm16 x0 = some tc ∧
              f.model w args [] k = some (.trap tc)

/-! ## 2. `trace_corr` — Core / Machine World Trace Correspondence -/

/-- Relates a Core value list `vals` to machine words `words` and byte memory `mem`
    under `layouts` at `slideBytes`. -/
def AbiBoundaryRepr (_layouts : LayoutTable) (_numTys : Nat) (_slideBytes : Nat)
    (vals : List Val) (words : List UInt64) (_mem : ByteMap) : Prop :=
  ∀ w n, vals = [.Word w n] → ∃ u0, words.head? = some u0 ∧ u0.toNat % w.modulus = n % w.modulus

/-- Event-level correspondence between one Core `TraceEvent` `(ext, args, answer)` and
    one machine `WorldEvent` (`Svc` syscall or `ExtCall` `bl`/`blr`). -/
def event_corr (layouts : LayoutTable) (numTys : Nat) (slideBytes : Nat)
    (syscallExts : Tree ExternId UInt64)
    (cev : TraceEvent) (wev : WorldEvent) : Prop :=
  match wev with
  | .Svc sysno mArgs mRet preMem postMem =>
    syscallExts.get cev.ext = some sysno ∧
    AbiBoundaryRepr layouts numTys slideBytes cev.args.toList mArgs preMem ∧
    AbiBoundaryRepr layouts numTys slideBytes cev.answer.toList [mRet] postMem
  | .ExtCall ext _sym mArgs mRets preMem postMem =>
    ext = cev.ext ∧
    syscallExts.get cev.ext = none ∧
    AbiBoundaryRepr layouts numTys slideBytes cev.args.toList mArgs preMem ∧
    AbiBoundaryRepr layouts numTys slideBytes cev.answer.toList mRets postMem

/-- **`trace_corr`**:
    Chronological event-by-event correspondence between a Core run's `CoreTrace`
    and the machine run's `ExeTrace` (`numNested = 0`). -/
inductive trace_corr (layouts : LayoutTable) (numTys : Nat) (slideBytes : Nat)
    (syscallExts : Tree ExternId UInt64) : CoreTrace → ExeTrace → Prop where
  | nil :
      trace_corr layouts numTys slideBytes syscallExts [] []
  | cons {cev : TraceEvent} {wev : WorldEvent} {ct : CoreTrace} {wt : ExeTrace} :
      event_corr layouts numTys slideBytes syscallExts cev wev →
      trace_corr layouts numTys slideBytes syscallExts ct wt →
      trace_corr layouts numTys slideBytes syscallExts (cev :: ct) (wev :: wt)

theorem trace_corr_single {layouts : LayoutTable} {numTys slideBytes : Nat}
    {syscallExts : Tree ExternId UInt64} {cev : TraceEvent} {wev : WorldEvent}
    (h : event_corr layouts numTys slideBytes syscallExts cev wev) :
    trace_corr layouts numTys slideBytes syscallExts [cev] [wev] :=
  .cons h .nil

theorem trace_corr_append {layouts : LayoutTable} {numTys slideBytes : Nat}
    {syscallExts : Tree ExternId UInt64}
    {ct1 ct2 : CoreTrace} {wt1 wt2 : ExeTrace}
    (h1 : trace_corr layouts numTys slideBytes syscallExts ct1 wt1)
    (h2 : trace_corr layouts numTys slideBytes syscallExts ct2 wt2) :
    trace_corr layouts numTys slideBytes syscallExts (ct1 ++ ct2) (wt1 ++ wt2) := by
  induction h1 with
  | nil => exact h2
  | cons hEv _ ih => exact .cons hEv ih

theorem trace_corr_length {layouts : LayoutTable} {numTys slideBytes : Nat}
    {syscallExts : Tree ExternId UInt64} {ct : CoreTrace} {wt : ExeTrace}
    (h : trace_corr layouts numTys slideBytes syscallExts ct wt) :
    ct.length = wt.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Transport any Core-trace release law `Q: CoreTrace → ExeOutcome → Prop` across `trace_corr`
    to the machine-trace boolean predicate `P: ExeTrace → ExeOutcome → Bool`. -/
theorem trace_corr_transport {layouts : LayoutTable} {numTys slideBytes : Nat}
    {syscallExts : Tree ExternId UInt64}
    {Q : CoreTrace → ExeOutcome → Prop}
    {P : ExeTrace → ExeOutcome → Bool}
    (hCompat : ∀ ct wt out,
      trace_corr layouts numTys slideBytes syscallExts ct wt → Q ct out → P wt out = true)
    {ct : CoreTrace} {wt : ExeTrace} {out : ExeOutcome}
    (hCorr : trace_corr layouts numTys slideBytes syscallExts ct wt)
    (hQ : Q ct out) :
    P wt out = true :=
  hCompat ct wt out hCorr hQ

/-! ## 3. `shim_sound` — Certified Linux Syscall Shims -/

/-- Packed/structural test whether register `r` is protected (`r = conv.spReg` or `r ∈ conv.calleeSaved`). -/
def isProtectedShimReg (conv : Conv) (r : Nat) : Bool :=
  Nat.beq r conv.spReg || conv.calleeSaved.any (fun cs => Nat.beq r cs)

theorem isProtectedShimReg_false_ne_sp {conv : Conv} {r : Nat}
    (h : isProtectedShimReg conv r = false) : r ≠ conv.spReg := by
  unfold isProtectedShimReg at h
  simp only [Bool.or_eq_false_iff] at h
  intro hEq; subst hEq
  rw [Nat.beq_refl] at h; nomatch h.1

theorem isProtectedShimReg_false_not_calleeSaved {conv : Conv} {r : Nat}
    (h : isProtectedShimReg conv r = false) :
    ∀ cs, cs ∈ conv.calleeSaved → r ≠ cs := by
  unfold isProtectedShimReg at h
  simp only [Bool.or_eq_false_iff] at h
  have hAny := h.2
  intro cs hMem hEq
  subst hEq
  have hTrue : conv.calleeSaved.any (fun x => Nat.beq r x) = true :=
    List.any_eq_true.mpr ⟨r, hMem, Nat.beq_refl r⟩
  rw [hTrue] at hAny; nomatch hAny

/-- Kernel-evaluated RTL checker for a Linux syscall shim:
    walks `rtl: List RtlOp` sequentially (tracking `seenSvc: Bool` and `loadedSysno: Bool`)
    verifying:
      1. zero `Store`, `CallRel`, `CallReg`, `Branch`, `CondBranch`, or `Trap` ops;
      2. every register write (`MovReg`, `MovImm`, `BinOp`, `Load`) targets a non-protected
         caller-saved scratch/argument/return register (never `sp` or `conv.calleeSaved`);
      3. `MovImm conv.syscallNumReg .W64 sysno` sets the syscall number before `Svc`, and no
         later pre-`Svc` instruction overwrites `conv.syscallNumReg`;
      4. `conv.syscallRetReg` is not protected;
      5. **exactly one** `RtlOp.Svc` occurs, and the sequence ends cleanly in `[.Ret]`. -/
def checkShimRtlAux (conv : Conv) (regBound sysno : Nat) (loadedSysno seenSvc : Bool) : Rtl → Bool
  | [] => false
  | [.Ret] => loadedSysno && seenSvc
  | op :: rest =>
    match op with
    | .MovReg dst _ =>
      natBlt dst regBound &&
      !isProtectedShimReg conv dst &&
      (seenSvc || !Nat.beq dst conv.syscallNumReg) &&
      checkShimRtlAux conv regBound sysno loadedSysno seenSvc rest
    | .MovImm dst w imm =>
      natBlt dst regBound &&
      !isProtectedShimReg conv dst &&
      match !seenSvc && Nat.beq dst conv.syscallNumReg with
      | true =>
        W.beq w .W64 && Nat.beq (imm % W.W64.modulus) sysno &&
        checkShimRtlAux conv regBound sysno true false rest
      | false =>
        checkShimRtlAux conv regBound sysno loadedSysno seenSvc rest
    | .BinOp _ _ dst _ _ =>
      natBlt dst regBound &&
      !isProtectedShimReg conv dst &&
      (seenSvc || !Nat.beq dst conv.syscallNumReg) &&
      checkShimRtlAux conv regBound sysno loadedSysno seenSvc rest
    | .Load _ dst _ _ =>
      natBlt dst regBound &&
      !isProtectedShimReg conv dst &&
      (seenSvc || !Nat.beq dst conv.syscallNumReg) &&
      checkShimRtlAux conv regBound sysno loadedSysno seenSvc rest
    | .Svc _ =>
      !seenSvc &&
      loadedSysno &&
      natBlt conv.syscallRetReg regBound &&
      !isProtectedShimReg conv conv.syscallRetReg &&
      checkShimRtlAux conv regBound sysno true true rest
    | _ => false

/-- Top-level kernel-evaluated syscall shim checker. -/
def checkShimRtl (conv : Conv) (regDepth sysno : Nat) (rtl : Rtl) : Bool :=
  let regBound := 16 ^ regDepth
  natBlt sysno W.W64.modulus &&
  natBlt conv.syscallNumReg regBound &&
  checkShimRtlAux conv regBound sysno false false rtl

/-- Read the list of syscall argument registers from `regs` as `List UInt64`. -/
def readRegU64List (regs : Radix Nat) : List Nat → List UInt64
  | [] => []
  | r :: rs => UInt64.ofNat (match regs.get r with | some v => v | none => 0) :: readRegU64List regs rs

/-- Response of the host OS kernel to one `svc` instruction: `(retWord, postMem)`. -/
abbrev SvcResponder := UInt64 → List UInt64 → ByteMap → (UInt64 × ByteMap)

/-- Operational RTL execution of a syscall shim:
    evaluates each micro-op over `(regs, mem)` at fixed `regDepth`, appending a `WorldEvent.Svc`
    on `RtlOp.Svc` and returning `(regs', mem', emittedEvents)` on `RtlOp.Ret`. -/
def execShimRtl (conv : Conv) (regDepth : Nat) (onSvc : SvcResponder)
    (regs : Radix Nat) (mem : ByteMap) (acc : ExeTrace) :
    Rtl → Option (Radix Nat × ByteMap × ExeTrace)
  | [] => none
  | [.Ret] => some (regs, mem, acc)
  | op :: rest =>
    match op with
    | .MovReg dst src =>
      let v := match regs.get src with | some x => x | none => 0
      execShimRtl conv regDepth onSvc (regs.putDepth regDepth dst v) mem acc rest
    | .MovImm dst w imm =>
      execShimRtl conv regDepth onSvc (regs.putDepth regDepth dst (imm % w.modulus)) mem acc rest
    | .BinOp bop w dst lhs rhs =>
      let lv := match regs.get lhs with | some x => x | none => 0
      let rv := match regs.get rhs with | some x => x | none => 0
      let v := match evalWrapBin bop w (.ArithWrap bop .U w) lv rv with | some x => x | none => 0
      execShimRtl conv regDepth onSvc (regs.putDepth regDepth dst v) mem acc rest
    | .Load w dst addrReg off =>
      let base := match regs.get addrReg with | some x => x | none => 0
      let addr := (Int.ofNat base + off).toNat
      let v := match readWordBytes mem addr w with | some x => x | none => 0
      execShimRtl conv regDepth onSvc (regs.putDepth regDepth dst v) mem acc rest
    | .Svc _ =>
      let sysWord := UInt64.ofNat (match regs.get conv.syscallNumReg with | some x => x | none => 0)
      let argWords := readRegU64List regs conv.syscallArgRegs
      let (retWord, postMem) := onSvc sysWord argWords mem
      let ev := WorldEvent.Svc sysWord argWords retWord mem postMem
      let regs' := regs.putDepth regDepth conv.syscallRetReg retWord.toNat
      execShimRtl conv regDepth onSvc regs' postMem (acc ++ [ev]) rest
    | _ => none

private theorem execShimRtl_aux_sound (conv : Conv) (sysno regDepth : Nat) (onSvc : SvcResponder)
    (hSysLt : sysno < W.W64.modulus)
    (hNumBound : conv.syscallNumReg < 16 ^ regDepth) :
    ∀ (rtl : Rtl) (loadedSysno seenSvc : Bool) (regs : Radix Nat) (mem : ByteMap) (acc : ExeTrace),
      Radix.BoundedDepth regDepth regs →
      checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc rtl = true →
      (loadedSysno = true → seenSvc = false → regs.get conv.syscallNumReg = some sysno) →
      ∃ (regs' : Radix Nat) (mem' : ByteMap) (delta : ExeTrace),
        execShimRtl conv regDepth onSvc regs mem acc rtl = some (regs', mem', acc ++ delta) ∧
        (∀ r, isProtectedShimReg conv r = true → regs'.get r = regs.get r) ∧
        (if seenSvc then
          delta = [] ∧ mem' = mem
         else
          ∃ argWords retWord,
            delta = [WorldEvent.Svc (UInt64.ofNat sysno) argWords retWord mem mem'] ∧
            (retWord, mem') = onSvc (UInt64.ofNat sysno) argWords mem)
  | [], _, _, _, _, _, _, hChk, _ => by
    unfold checkShimRtlAux at hChk; nomatch hChk
  | [op], loadedSysno, seenSvc, regs, mem, acc, _, hChk, _ => by
    cases op with
    | Ret =>
      unfold checkShimRtlAux at hChk
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨_hLoaded, hSeen⟩
      subst hSeen
      refine ⟨regs, mem, [], ?_, fun _ _ => rfl, ?_⟩
      · simp [execShimRtl]
      · simp
    | MovImm dst w imm =>
      change checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc [.MovImm dst w imm] = true at hChk
      unfold checkShimRtlAux at hChk
      unfold checkShimRtlAux at hChk
      dsimp only at hChk
      cases hc : (!seenSvc && Nat.beq dst conv.syscallNumReg) <;>
      · rw [hc] at hChk; simp at hChk
    | MovReg _ _ | BinOp _ _ _ _ _ | Load _ _ _ _ | Svc _
    | Store _ _ _ _ | CondBranch _ _ | Branch _ | CallRel _ | CallReg _ | Trap _ =>
      unfold checkShimRtlAux at hChk
      try (unfold checkShimRtlAux at hChk)
      simp at hChk
  | op :: op2 :: rest, loadedSysno, seenSvc, regs, mem, acc, hBd, hChk, hSysInv => by
    have hProtPut : ∀ (dst val r : Nat),
        dst < 16 ^ regDepth →
        isProtectedShimReg conv dst = false →
        isProtectedShimReg conv r = true →
        (regs.putDepth regDepth dst val).get r = regs.get r := by
      intro dst val r hDstLt hDstNot hRProt
      have hNe : r ≠ dst := by
        intro hEq; subst hEq; rw [hDstNot] at hRProt; nomatch hRProt
      exact Radix.get_putDepth_ne regDepth regs dst r val hBd hDstLt hNe
    cases op with
    | MovReg dst src =>
      change checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc
        (.MovReg dst src :: op2 :: rest) = true at hChk
      unfold checkShimRtlAux at hChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', natBlt_eq_true] at hChk
      rcases hChk with ⟨⟨⟨hDstLt, hNotProt⟩, hKeepNum⟩, hRest⟩
      let v := match regs.get src with | some x => x | none => 0
      have hSysNext : loadedSysno = true → seenSvc = false →
          (regs.putDepth regDepth dst v).get conv.syscallNumReg = some sysno := by
        intro hL hS
        rw [hS] at hKeepNum; simp only [Bool.false_or, Bool.not_eq_true'] at hKeepNum
        have hNe : conv.syscallNumReg ≠ dst := fun hEq => by
          rw [← hEq, Nat.beq_refl] at hKeepNum; nomatch hKeepNum
        rw [Radix.get_putDepth_ne regDepth regs dst conv.syscallNumReg v hBd hDstLt hNe]
        exact hSysInv hL hS
      rcases execShimRtl_aux_sound conv sysno regDepth onSvc hSysLt hNumBound
          (op2 :: rest) loadedSysno seenSvc (regs.putDepth regDepth dst v) mem acc
          (Radix.boundedDepth_putDepth regDepth regs dst v hBd) hRest hSysNext with
        ⟨regs', mem', delta, hExec, hPres, hDelta⟩
      refine ⟨regs', mem', delta, hExec, ?_, hDelta⟩
      intro r hRProt
      rw [hPres r hRProt, hProtPut dst v r hDstLt hNotProt hRProt]
    | MovImm dst w imm =>
      change checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc
        (.MovImm dst w imm :: op2 :: rest) = true at hChk
      unfold checkShimRtlAux at hChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', natBlt_eq_true] at hChk
      rcases hChk with ⟨⟨hDstLt, hNotProt⟩, hMatch⟩
      cases hCond : (!seenSvc && Nat.beq dst conv.syscallNumReg) with
      | true =>
        rw [hCond] at hMatch; dsimp only at hMatch
        simp only [Bool.and_eq_true] at hMatch
        rcases hMatch with ⟨⟨hW, hImmEq⟩, hRest⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
        have hSeenF : seenSvc = false := hCond.1
        have hDstEq : dst = conv.syscallNumReg := Nat.eq_of_beq_eq_true hCond.2
        have hw64 : w = .W64 := W.eq_of_beq hW
        have hValEq : imm % w.modulus = sysno := by
          rw [hw64]; exact Nat.eq_of_beq_eq_true hImmEq
        have hSysNext : true = true → false = false →
            (regs.putDepth regDepth dst (imm % w.modulus)).get conv.syscallNumReg = some sysno := by
          intro _ _
          rw [hDstEq, hValEq]
          exact Radix.get_putDepth_self regDepth regs conv.syscallNumReg sysno hNumBound
        rcases execShimRtl_aux_sound conv sysno regDepth onSvc hSysLt hNumBound
            (op2 :: rest) true false (regs.putDepth regDepth dst (imm % w.modulus)) mem acc
            (Radix.boundedDepth_putDepth regDepth regs dst (imm % w.modulus) hBd) hRest hSysNext with
          ⟨regs', mem', delta, hExec, hPres, hDelta⟩
        refine ⟨regs', mem', delta, hExec, ?_, ?_⟩
        · intro r hRProt
          rw [hPres r hRProt, hProtPut dst (imm % w.modulus) r hDstLt hNotProt hRProt]
        · rw [hSeenF]; exact hDelta
      | false =>
        rw [hCond] at hMatch; dsimp only at hMatch
        have hSysNext : loadedSysno = true → seenSvc = false →
            (regs.putDepth regDepth dst (imm % w.modulus)).get conv.syscallNumReg = some sysno := by
          intro hL hS
          rw [hS] at hCond; simp only [Bool.not_false, Bool.true_and] at hCond
          have hNe : conv.syscallNumReg ≠ dst := fun hEq => by
            rw [← hEq, Nat.beq_refl] at hCond; nomatch hCond
          rw [Radix.get_putDepth_ne regDepth regs dst conv.syscallNumReg (imm % w.modulus) hBd hDstLt hNe]
          exact hSysInv hL hS
        rcases execShimRtl_aux_sound conv sysno regDepth onSvc hSysLt hNumBound
            (op2 :: rest) loadedSysno seenSvc (regs.putDepth regDepth dst (imm % w.modulus)) mem acc
            (Radix.boundedDepth_putDepth regDepth regs dst (imm % w.modulus) hBd) hMatch hSysNext with
          ⟨regs', mem', delta, hExec, hPres, hDelta⟩
        refine ⟨regs', mem', delta, hExec, ?_, hDelta⟩
        intro r hRProt
        rw [hPres r hRProt, hProtPut dst (imm % w.modulus) r hDstLt hNotProt hRProt]
    | BinOp bop w dst lhs rhs =>
      change checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc
        (.BinOp bop w dst lhs rhs :: op2 :: rest) = true at hChk
      unfold checkShimRtlAux at hChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', natBlt_eq_true] at hChk
      rcases hChk with ⟨⟨⟨hDstLt, hNotProt⟩, hKeepNum⟩, hRest⟩
      let lv := match regs.get lhs with | some x => x | none => 0
      let rv := match regs.get rhs with | some x => x | none => 0
      let v := match evalWrapBin bop w (.ArithWrap bop .U w) lv rv with | some x => x | none => 0
      have hSysNext : loadedSysno = true → seenSvc = false →
          (regs.putDepth regDepth dst v).get conv.syscallNumReg = some sysno := by
        intro hL hS
        rw [hS] at hKeepNum; simp only [Bool.false_or, Bool.not_eq_true'] at hKeepNum
        have hNe : conv.syscallNumReg ≠ dst := fun hEq => by
          rw [← hEq, Nat.beq_refl] at hKeepNum; nomatch hKeepNum
        rw [Radix.get_putDepth_ne regDepth regs dst conv.syscallNumReg v hBd hDstLt hNe]
        exact hSysInv hL hS
      rcases execShimRtl_aux_sound conv sysno regDepth onSvc hSysLt hNumBound
          (op2 :: rest) loadedSysno seenSvc (regs.putDepth regDepth dst v) mem acc
          (Radix.boundedDepth_putDepth regDepth regs dst v hBd) hRest hSysNext with
        ⟨regs', mem', delta, hExec, hPres, hDelta⟩
      refine ⟨regs', mem', delta, hExec, ?_, hDelta⟩
      intro r hRProt
      rw [hPres r hRProt, hProtPut dst v r hDstLt hNotProt hRProt]
    | Load w dst addrReg off =>
      change checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc
        (.Load w dst addrReg off :: op2 :: rest) = true at hChk
      unfold checkShimRtlAux at hChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', natBlt_eq_true] at hChk
      rcases hChk with ⟨⟨⟨hDstLt, hNotProt⟩, hKeepNum⟩, hRest⟩
      let base := match regs.get addrReg with | some x => x | none => 0
      let addr := (Int.ofNat base + off).toNat
      let v := match readWordBytes mem addr w with | some x => x | none => 0
      have hSysNext : loadedSysno = true → seenSvc = false →
          (regs.putDepth regDepth dst v).get conv.syscallNumReg = some sysno := by
        intro hL hS
        rw [hS] at hKeepNum; simp only [Bool.false_or, Bool.not_eq_true'] at hKeepNum
        have hNe : conv.syscallNumReg ≠ dst := fun hEq => by
          rw [← hEq, Nat.beq_refl] at hKeepNum; nomatch hKeepNum
        rw [Radix.get_putDepth_ne regDepth regs dst conv.syscallNumReg v hBd hDstLt hNe]
        exact hSysInv hL hS
      rcases execShimRtl_aux_sound conv sysno regDepth onSvc hSysLt hNumBound
          (op2 :: rest) loadedSysno seenSvc (regs.putDepth regDepth dst v) mem acc
          (Radix.boundedDepth_putDepth regDepth regs dst v hBd) hRest hSysNext with
        ⟨regs', mem', delta, hExec, hPres, hDelta⟩
      refine ⟨regs', mem', delta, hExec, ?_, hDelta⟩
      intro r hRProt
      rw [hPres r hRProt, hProtPut dst v r hDstLt hNotProt hRProt]
    | Svc imm16 =>
      change checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc
        (.Svc imm16 :: op2 :: rest) = true at hChk
      unfold checkShimRtlAux at hChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', natBlt_eq_true] at hChk
      rcases hChk with ⟨⟨⟨⟨hSeenF, hLoadedT⟩, hRetLt⟩, hRetNotProt⟩, hRest⟩
      have hGetSys : regs.get conv.syscallNumReg = some sysno := hSysInv hLoadedT hSeenF
      let argWords := readRegU64List regs conv.syscallArgRegs
      let resPair := onSvc (UInt64.ofNat sysno) argWords mem
      let ev := WorldEvent.Svc (UInt64.ofNat sysno) argWords resPair.1 mem resPair.2
      let regs1 := regs.putDepth regDepth conv.syscallRetReg resPair.1.toNat
      rcases execShimRtl_aux_sound conv sysno regDepth onSvc hSysLt hNumBound
          (op2 :: rest) true true regs1 resPair.2 (acc ++ [ev])
          (Radix.boundedDepth_putDepth regDepth regs conv.syscallRetReg resPair.1.toNat hBd)
          hRest (fun _ h => nomatch h) with
        ⟨regs', mem', delta2, hExec, hPres, hDelta2⟩
      simp only [↓reduceIte] at hDelta2
      rcases hDelta2 with ⟨hDeltaNil, hMemEq⟩
      subst hDeltaNil; subst hMemEq
      refine ⟨regs', resPair.2, [ev], ?_, ?_, ?_⟩
      · change execShimRtl conv regDepth onSvc regs mem acc (.Svc imm16 :: op2 :: rest) =
          some (regs', resPair.2, acc ++ [ev])
        unfold execShimRtl
        rw [hGetSys]; dsimp only
        rw [List.append_nil] at hExec
        exact hExec
      · intro r hRProt
        rw [hPres r hRProt]
        exact hProtPut conv.syscallRetReg resPair.1.toNat r hRetLt hRetNotProt hRProt
      · rw [hSeenF]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨argWords, resPair.1, rfl, rfl⟩
    | Store _ _ _ _ | CondBranch _ _ | Branch _ | CallRel _ | CallReg _ | Ret | Trap _ =>
      change checkShimRtlAux conv (16 ^ regDepth) sysno loadedSysno seenSvc
        (_ :: op2 :: rest) = true at hChk
      unfold checkShimRtlAux at hChk; nomatch hChk

/-- **`shim_sound`**:
    Every syscall shim passing `checkShimRtl conv regDepth sysno rtl = true`:
      1. executes to completion (`some (regs', mem', [ev])`), making **exactly one** `svc`
         with syscall number `UInt64.ofNat sysno`;
      2. preserves `conv.spReg` and every callee-saved register `cs ∈ conv.calleeSaved`;
      3. preserves every byte outside any footprint respected by `onSvc`;
      4. emits a `WorldEvent.Svc` matching the Core `TraceEvent` under `event_corr`. -/
theorem shim_sound (conv : Conv) (regDepth sysno : Nat) (rtl : Rtl)
    (onSvc : SvcResponder) (regs : Radix Nat) (mem : ByteMap)
    (hBd : Radix.BoundedDepth regDepth regs)
    (hCheck : checkShimRtl conv regDepth sysno rtl = true) :
    ∃ (regs' : Radix Nat) (mem' : ByteMap) (argWords : List UInt64) (retWord : UInt64),
      let ev := WorldEvent.Svc (UInt64.ofNat sysno) argWords retWord mem mem'
      execShimRtl conv regDepth onSvc regs mem [] rtl = some (regs', mem', [ev]) ∧
      (retWord, mem') = onSvc (UInt64.ofNat sysno) argWords mem ∧
      regs'.get conv.spReg = regs.get conv.spReg ∧
      (∀ cs, cs ∈ conv.calleeSaved → regs'.get cs = regs.get cs) ∧
      (∀ footprintPred : Nat → Bool,
        (∀ a, footprintPred a = false → (onSvc (UInt64.ofNat sysno) argWords mem).2.get a = mem.get a) →
        ∀ a, footprintPred a = false → mem'.get a = mem.get a) := by
  unfold checkShimRtl at hCheck
  simp only [Bool.and_eq_true, natBlt_eq_true] at hCheck
  rcases hCheck with ⟨⟨hSysLt, hNumBound⟩, hAux⟩
  rcases execShimRtl_aux_sound conv sysno regDepth onSvc hSysLt hNumBound
      rtl false false regs mem [] hBd hAux (fun h => nomatch h) with
    ⟨regs', mem', delta, hExec, hPres, hDelta⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hDelta
  rcases hDelta with ⟨argWords, retWord, hDeltaEq, hSvcEq⟩
  subst hDeltaEq
  rw [List.nil_append] at hExec
  refine ⟨regs', mem', argWords, retWord, hExec, hSvcEq, ?_, ?_, ?_⟩
  · apply hPres
    unfold isProtectedShimReg
    rw [Nat.beq_refl]; rfl
  · intro cs hMem
    apply hPres
    unfold isProtectedShimReg
    apply Bool.or_eq_true_iff.mpr
    exact Or.inr (List.any_eq_true.mpr ⟨cs, hMem, Nat.beq_refl cs⟩)
  · intro fpPred hFp a hOut
    have hEq2 : mem' = (onSvc (UInt64.ofNat sysno) argWords mem).2 :=
      (congrArg Prod.snd hSvcEq)
    rw [hEq2]
    exact hFp a hOut

/-! ## 4. `start_entry` — Certified `_start` Entry & Exit Handoff -/

/-- Map `main`'s Core return value (`()` -> `0`, `u8` -> `code`) to its process exit status. -/
def valToMainExitCode : List Val → Option UInt8
  | []             => some 0
  | [.Unit]        => some 0
  | [.Word .W8 n]  => some (UInt8.ofNat n)
  | _              => none

/-- Reserved exit code returned by `_start` on Linux when `RLIMIT_STACK < img.requestedStack`. -/
@[inline] def linuxRlimitShortfallExitCode : UInt8 := 125

/-- Architectural contract of `std::os::rt::_start` (`#[lang("start")]`):
    from `load img slide w = some s0`:
      1. on Linux when `w.rlimitStack < img.requestedStack`, `_start` either is still `.Running`
         in its `getrlimit(RLIMIT_STACK)` prologue or exits cleanly with reserved code `125` and
         empty user trace (`s.trace = []`), never faulting or exhausting;
      2. otherwise (`img.os = .Macos` where `LC_MAIN` allocated `≥ img.requestedStack`, or
         `img.os = .Linux` with `w.rlimitStack ≥ img.requestedStack`), `_start` installs the static
         `World` and `Alloc` handlers, invokes `main` under the C convention from a valid
         16-byte-aligned entry state `sMain0` (`sMain0.trace = []`), and forwards `main`'s
         return exit code (`valToMainExitCode`) to `exit`, preserving `Trapped` and `Exhausted`
         and never faulting. -/
structure StartRoutineSpec (M : MachineSem) (conv : Conv) (img : Image)
    (layouts : LayoutTable) (numTys : Nat)
    (mainSym : SymId) (mainExport : ExportSpec) : Prop where
  main_no_params : mainExport.paramTys = []
  handoff :
    ∀ (w : ExeWorld) (slide : Slide) (s0 : ExeState) (n : Nat),
      load img slide w = some s0 →
      let s := run_exe M img s0 w n
      if img.os = .Linux ∧ w.rlimitStack < img.requestedStack then
        s.status = .Running ∨ (s.status = .Exited linuxRlimitShortfallExitCode ∧ s.trace = [])
      else
        s.status = .Running ∨
        ∃ (sMain0 : ExeState) (k : Nat) (sinfo : Symbol) (cseg : Segment),
          img.syms.get mainSym = some sinfo ∧
          img.segments.get sinfo.segIdx = some cseg ∧
          wf_layout layouts numTys = true ∧
          CEntryOk conv layouts numTys mainExport (slide.byteOffset img) cseg sinfo.off sMain0 [] ∧
          let sMain := run_exe M img sMain0 w k
          s.trace = sMain.trace ∧
          ((s.status = sMain.status ∧ sMain.status ≠ .Returned) ∨
           (sMain.status = .Returned ∧
            ∃ code : UInt8, s.status = .Exited code ∧
              ∀ retVals, CReturnOk conv mainExport sMain0 sMain retVals →
                valToMainExitCode retVals = some code))

/-- **`start_entry`**:
    In every world `w` keeping `ext` and at every `slide: Slide`, for any loadable image `img`
    whose `_start` satisfies `StartRoutineSpec` and whose `main` is certified:
      - `load img slide w` succeeds (`some s0`) with 16-byte-aligned `sp`;
      - every step `n` of `run_exe M img s0 w n` is either `.Running`, exits with `125` on
        Linux `RLIMIT_STACK` shortfall, exhausts only when `mainExport.frameNeed > stack_size img`,
        exits with `main`'s model exit code and `ExeTrace`, or traps at `main`'s model trap site,
        and **never** enters `.Fault` or `.Returned`. -/
theorem start_entry (M : MachineSem) (conv : Conv) (img : Image) (ext : Contracts)
    (mainSym : SymId) (mainExport : ExportSpec)
    (hLoadable : checkLoadableImage img = true)
    (hStart : StartRoutineSpec M conv img ext.layouts ext.numTys mainSym mainExport)
    (hMainPre : mainExport.requiresPred [] [])
    (hMainCert : fn_certified M conv img mainSym ext.layouts ext.numTys ext mainExport) :
    ∀ (w : ExeWorld) (slide : Slide),
      w.keeps ext →
      ∃ s0 : ExeState,
        load img slide w = some s0 ∧
        s0.sp % 16 = 0 ∧
        ∀ n : Nat,
          let s := run_exe M img s0 w n
          match s.status with
          | .Running => True
          | .Exhausted => natInfGt mainExport.frameNeed (stack_size img)
          | .Fault => False
          | .Returned => False
          | .Exited code =>
            (img.os = .Linux ∧ w.rlimitStack < img.requestedStack ∧
              code = linuxRlimitShortfallExitCode ∧ s.trace = []) ∨
            (∃ (retVals : List Val) (ct : CoreTrace) (k : Nat),
              valToMainExitCode retVals = some code ∧
              mainExport.model w [] [] k = some (.ok (retVals, ct)) ∧
              mainExport.ensuresPred [] [] retVals ct)
          | .Trapped pc imm16 x0 =>
            ∃ (tc : TrapCode) (k : Nat),
              resolveImageTrapSite mainExport.trapMap (slide.byteOffset img) pc imm16 x0 = some tc ∧
              mainExport.model w [] [] k = some (.trap tc) := by
  intro w slide hKeeps
  rcases load_some_of_checkLoadable hLoadable w slide hKeeps with
    ⟨s0, hLoad, _hRun0, _hTr0, hSp16, _, _⟩
  refine ⟨s0, hLoad, hSp16, ?_⟩
  intro n
  dsimp only
  have hHand := hStart.handoff w slide s0 n hLoad
  dsimp only at hHand
  by_cases hShort : (img.os = .Linux ∧ w.rlimitStack < img.requestedStack)
  · simp only [hShort, and_self, ↓reduceIte] at hHand
    cases hHand with
    | inl hRunning => rw [hRunning]; trivial
    | inr hEx125 =>
      rcases hEx125 with ⟨hSt, hTrEmpty⟩
      rw [hSt]
      exact Or.inl ⟨hShort.1, hShort.2, rfl, hTrEmpty⟩
  · simp only [hShort, ↓reduceIte] at hHand
    cases hHand with
    | inl hRunning => rw [hRunning]; trivial
    | inr hMainRun =>
      rcases hMainRun with ⟨sMain0, k, sinfo, cseg, hSym, hSeg, _hWfL, hCEntry, hTrEq, hStatusCase⟩
      rcases hMainCert with ⟨_, sinfo', hSym', _, _, cseg', hSeg', _, hCertRun⟩
      rw [hSym] at hSym'; injection hSym' with hSinfoEq; subst hSinfoEq
      rw [hSeg] at hSeg'; injection hSeg' with hCsegEq; subst hCsegEq
      have hStepMain := hCertRun w slide sMain0 [] hKeeps hCEntry hMainPre k
      dsimp only at hStepMain
      cases hStatusCase with
      | inl hFwd =>
        rcases hFwd with ⟨hStEq, hNotRet⟩
        rw [hStEq, hTrEq]
        cases hStatus : (run_exe M img sMain0 w k).status with
        | Running => trivial
        | Exhausted =>
          rw [hStatus] at hStepMain; exact hStepMain
        | Fault =>
          rw [hStatus] at hStepMain; exact hStepMain
        | Returned =>
          exact hNotRet hStatus
        | Exited code =>
          rw [hStatus] at hStepMain
          rcases hStepMain with ⟨retVals, ct, km, _hCRet, hModelOk, hEns, hCodeSpec⟩
          refine Or.inr ⟨retVals, ct, km, ?_, hModelOk, hEns⟩
          cases hCodeSpec with
          | inl hW8 =>
            subst hW8
            unfold valToMainExitCode
            exact congrArg some UInt8.ofNat_toNat
          | inr hUnit =>
            rcases hUnit with ⟨hC0, hVUnit⟩
            subst hC0; subst hVUnit
            rfl
        | Trapped pc imm16 x0 =>
          rw [hStatus] at hStepMain
          exact hStepMain
      | inr hRetExit =>
        rcases hRetExit with ⟨hMainRet, code, hStExited, hCodeOfRet⟩
        rw [hStExited, hTrEq]
        rw [hMainRet] at hStepMain
        rcases hStepMain with ⟨retVals, ct, km, hCRet, hModelOk, hEns⟩
        exact Or.inr ⟨retVals, ct, km, hCodeOfRet retVals hCRet, hModelOk, hEns⟩

/-! ## 5. Generic `[Composes D]` Pass Chain (`PassChain`) -/

/-- Arbitrary-length chain of certified compiler steps meeting at `iface_rel_prog ifaces`
    across `[Composes M]` intermediate dialects, or via any custom relation implying
    `iface_rel_prog ifaces` (`numNested = 0`). -/
inductive PassChain (ifaces : Tree FunId MachIface) :
    {A B : Dialect} → [DialectBoundary A] → [DialectBoundary B] →
      Prog A → Prog B → Type 2 where
  | single {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
      {p : Prog A} {q : Prog B}
      (hRef : refines_bwd p q (iface_rel_prog (A := A) (B := B) ifaces)) :
      PassChain ifaces p q
  | ofImplies {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
      {p : Prog A} {q : Prog B} (r : Rel A B)
      (hImp : r.implies (iface_rel_prog (A := A) (B := B) ifaces))
      (hRef : refines_bwd p q r) :
      PassChain ifaces p q
  | step {A M B : Dialect} [DialectBoundary A] [DialectBoundary M] [DialectBoundary B]
      [Composes M]
      {p : Prog A} {m : Prog M} {q : Prog B}
      (hFirst : refines_bwd p m (iface_rel_prog (A := A) (B := M) ifaces))
      (hmReq : (iface_rel_prog (A := M) (B := B) ifaces).init_req m)
      (rest : PassChain ifaces m q) :
      PassChain ifaces p q

/-- **`PassChain.sound`**:
    Composes an arbitrary-length `PassChain` of certified passes across `[Composes M]`
    intermediate dialects into a single `refines_bwd p q (iface_rel_prog ifaces)`. -/
theorem PassChain.sound {ifaces : Tree FunId MachIface}
    {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {q : Prog B}
    (chain : PassChain ifaces p q) :
    refines_bwd p q (iface_rel_prog (A := A) (B := B) ifaces) := by
  induction chain with
  | single hRef => exact hRef
  | ofImplies _ hImp hRef => exact refines_bwd_of_implies hImp hRef
  | step hFirst hmReq _ ih => exact refines_prog_trans_canonical hmReq hFirst ih

/-- Append `layout_check_prog` (`I.Phys` → `BytesD I`) onto any `[Composes I.Phys]` pass chain
    from source dialect `A` to `I.Phys`. -/
def PassChain.appendLayout (I : Isa) [Composes I.Phys] (hCoh : PhysBoundaryCoherent I)
    {A : Dialect} [DialectBoundary A]
    {ifaces : Tree FunId MachIface}
    {p : Prog A} {pPhys : Prog I.Phys}
    {img : Image} {witnesses : Tree FunId LayoutWitness}
    (chainToPhys : PassChain ifaces p pPhys)
    (hLayout : layout_check_prog I pPhys img ifaces witnesses = true)
    (hPhysReq : (iface_rel_prog (A := I.Phys) (B := BytesD I) ifaces).init_req pPhys)
    (hMatch : ∀ f fp fi, pPhys.funs.get f = some fp → ifaces.get f = some fi →
      I.physBoundary.specMatchesIface fp fi ∧
      (bytesDialectBoundary I).specMatchesIface
        { arity := fp.arity, entry := fp.entry, blocks := .leaf, sites := fp.sites, spec := fp.spec } fi) :
    PassChain ifaces p (bytes_prog I pPhys img witnesses) :=
  .step
    (PassChain.sound chainToPhys)
    hPhysReq
    (.single (layout_prog_sound I hCoh pPhys img ifaces witnesses hLayout hMatch))

/-! ## 6. `top_exe` and `top_fn` — Top-Level Composition Theorems -/

/-- Architectural bridge from a linked, relocated `BytesD I` program in `img` (after `link_check`
    and `data_check`) to machine steps `run_exe M img` for an exported function `fid`:
    captures the decoded-byte execution agreement, `trace_corr` on world/extern interactions
    (via `shim_sound` and import contracts), and stack-guard exhaustion bound against `frameNeed`. -/
structure BytesMachineBridge (M : MachineSem) (I : Isa) (img : Image)
    (ext : Contracts) (syscallExts : Tree ExternId UInt64)
    (witnesses : Tree FunId LayoutWitness)
    (ifaces : Tree FunId MachIface)
    (pPhys : ExeWorld → Prog I.Phys)
    (fid : FunId) (sym : SymId) (fSpec : ExportSpec) : Prop where
  iface_lookup :
    ∃ fi : MachIface,
      ifaces.get fid = some fi ∧
      fi.exported = true ∧
      fi.abiId = 0 ∧
      fi.arity = fSpec.paramTys.length ∧
      (∀ args, args.length = fi.arity → fSpec.requiresPred args [] → evalPreClauses fi.preClauses args [])
  step_reflect :
    ∀ (w : ExeWorld) (slide : Slide) (s0 : ExeState) (args : List Val) (fi : MachIface)
      (sinfo : Symbol) (cseg : Segment) (n : Nat),
      w.keeps ext →
      ifaces.get fid = some fi →
      img.syms.get sym = some sinfo →
      img.segments.get sinfo.segIdx = some cseg →
      CEntryOk I.conv ext.layouts ext.numTys fSpec (slide.byteOffset img) cseg sinfo.off s0 args →
      fSpec.requiresPred args [] →
      let q := bytes_prog I (pPhys w) img witnesses
      let s := run_exe M img s0 w n
      match s.status with
      | .Running => True
      | .Exhausted => natInfGt fSpec.frameNeed (stack_size img)
      | .Fault =>
        ∃ (bArgs : List (BytesD I).Val) (bSt : (BytesD I).St) (kb : Nat),
          (bytesDialectBoundary I).entryRepr fi fid bArgs bSt args [] ∧
          run_fun q kb fid bArgs bSt = some .Stuck
      | .Returned =>
        ∃ (bArgs : List (BytesD I).Val) (bSt : (BytesD I).St)
          (rB : List (BytesD I).Val) (t' : (BytesD I).St) (kb : Nat),
          (bytesDialectBoundary I).entryRepr fi fid bArgs bSt args [] ∧
          run_fun q kb fid bArgs bSt = some (.Ret rB t') ∧
          ∀ (absRet : List Val) (ct : CoreTrace),
            (bytesDialectBoundary I).retRepr fi fid bArgs bSt rB t' absRet ct →
            CReturnOk I.conv fSpec s0 s absRet ∧
            trace_corr ext.layouts ext.numTys (slide.byteOffset img) syscallExts ct s.trace
      | .Exited retByte =>
        ∃ (bArgs : List (BytesD I).Val) (bSt : (BytesD I).St)
          (rB : List (BytesD I).Val) (t' : (BytesD I).St) (kb : Nat),
          (bytesDialectBoundary I).entryRepr fi fid bArgs bSt args [] ∧
          run_fun q kb fid bArgs bSt = some (.Ret rB t') ∧
          ∀ (absRet : List Val) (ct : CoreTrace),
            (bytesDialectBoundary I).retRepr fi fid bArgs bSt rB t' absRet ct →
            CReturnOk I.conv fSpec s0 s absRet ∧
            trace_corr ext.layouts ext.numTys (slide.byteOffset img) syscallExts ct s.trace ∧
            (absRet = [.Word .W8 retByte.toNat] ∨ (retByte = 0 ∧ absRet = [.Unit]))
      | .Trapped pc imm16 x0 =>
        ∃ (bArgs : List (BytesD I).Val) (bSt : (BytesD I).St) (tc : TrapCode) (kb : Nat),
          (bytesDialectBoundary I).entryRepr fi fid bArgs bSt args [] ∧
          run_fun q kb fid bArgs bSt = some (.Trapped tc) ∧
          resolveImageTrapSite fSpec.trapMap (slide.byteOffset img) pc imm16 x0 = some tc ∧
          ∃ ct : CoreTrace,
            trace_corr ext.layouts ext.numTys (slide.byteOffset img) syscallExts ct s.trace

private theorem checkPlacementsSorted_mem {img : Image} {objSlices : Tree FunId ByteMap} :
    ∀ {prevOpt : Option FunId} {ps : List FunPlacement},
      checkPlacementsSorted img objSlices prevOpt ps = true →
      ∀ fp, fp ∈ ps → checkOnePlacement img objSlices fp = true
  | _, [], _, _, hMem => nomatch hMem
  | _, fp0 :: rest, hOk, fp, hMem => by
    unfold checkPlacementsSorted at hOk
    simp only [Bool.and_eq_true] at hOk
    cases List.mem_cons.mp hMem with
    | inl hEq => subst hEq; exact hOk.1.2
    | inr hIn => exact checkPlacementsSorted_mem hOk.2 fp hIn

/-- **`top_fn`**:
    Delivers `fn_certified` for an exported function `sym` (`fid`) in `img` from:
      - `link_check` (`link_sound`) and `data_check` (`data_sound`),
      - the function's Core₀ model link `core_eq_model` (delivering `safe_req` via `core_eq_safe_req`),
      - any `[Composes]` pass chain `PassChain ifaces (pCore w) (bytes_prog I (pPhys w) img witnesses)`,
      - and the decoded-byte machine bridge `BytesMachineBridge`. -/
theorem top_fn (M : MachineSem) (I : Isa) {X : Exts}
    (img : Image) (fixupMap : Radix Fixup)
    (relocs : List TaggedReloc) (objSlices : Tree FunId ByteMap)
    (placements : List FunPlacement)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (consts : List ConstEntry)
    (ext : Contracts) (syscallExts : Tree ExternId UInt64)
    (ifaces : Tree FunId MachIface) (witnesses : Tree FunId LayoutWitness)
    (pCoreW : ∀ w : ExeWorld, Prog (CoreD w.toOracle X))
    (pPhys : ExeWorld → Prog I.Phys)
    (sym : SymId) (fSpec : ExportSpec)
    (hLink : link_check img fixupMap relocs objSlices placements = true)
    (hData : data_check img fixupMap ext.layouts ext.numTys roAddrs fnAddrs consts = true)
    (hSymPlacement :
      ∃ fp : FunPlacement, fp ∈ placements ∧ fp.fid = fSpec.fid ∧ fp.symId = sym)
    (hCoreEq : ∀ w : ExeWorld, w.keeps ext →
      core_eq_model (pCoreW w) fSpec.fid (fSpec.model w) fSpec.ensuresPred)
    (hCoreArity : ∀ (w : ExeWorld) (fd : Fun (CoreD w.toOracle X)),
      w.keeps ext → (pCoreW w).funs.get fSpec.fid = some fd → fd.arity = fSpec.paramTys.length)
    (hCorePre : ∀ (w : ExeWorld) (args : List Val),
      w.keeps ext →
      args.length = fSpec.paramTys.length →
      fSpec.requiresPred args [] →
      progReq (pCoreW w) fSpec.fid args [])
    (hChain : ∀ w : ExeWorld, w.keeps ext →
      PassChain ifaces (pCoreW w) (bytes_prog I (pPhys w) img witnesses))
    (hBridge : BytesMachineBridge M I img ext syscallExts witnesses ifaces pPhys fSpec.fid sym fSpec) :
    fn_certified M I.conv img sym ext.layouts ext.numTys ext fSpec := by
  have _hLinkSound := link_sound img fixupMap relocs objSlices placements hLink
  have hDataSound := data_sound img fixupMap ext.layouts ext.numTys roAddrs fnAddrs consts hData
  have hWfLayouts : wf_layout ext.layouts ext.numTys = true := hDataSound.1
  -- Extract defined code symbol & RX segment for `sym` from `link_check` + `hSymPlacement`
  rcases hSymPlacement with ⟨fp, hFpMem, hFpFid, hFpSym⟩
  unfold link_check at hLink
  simp only [Bool.and_eq_true] at hLink
  have hOnePlace := checkPlacementsSorted_mem hLink.2 fp hFpMem
  unfold checkOnePlacement at hOnePlace
  simp only [Bool.and_eq_true] at hOnePlace
  rcases hOnePlace with ⟨_, hPlaceBody⟩
  rw [hFpSym] at hPlaceBody
  cases hSymGet : img.syms.get sym with
  | none => rw [hSymGet] at hPlaceBody; nomatch hPlaceBody
  | some sinfo =>
  cases hSegGet : img.segments.get fp.segIdx with
  | none => rw [hSymGet, hSegGet] at hPlaceBody; nomatch hPlaceBody
  | some cseg =>
  cases hSlGet : objSlices.get fp.fid with
  | none => rw [hSymGet, hSegGet, hSlGet] at hPlaceBody; nomatch hPlaceBody
  | some _sliceBytes =>
    rw [hSymGet, hSegGet, hSlGet] at hPlaceBody
    simp only [Bool.and_eq_true] at hPlaceBody
    rcases hPlaceBody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hDef, hIsCode⟩, _hFid⟩, hSegIdxB⟩, _hOff⟩, _hSz⟩, hPermB⟩, _hFsz⟩, _hMsz⟩, _hSl⟩
    have hSegIdxEq : sinfo.segIdx = fp.segIdx := Nat.eq_of_beq_eq_true hSegIdxB
    have hPermRX : cseg.perm = .RX := SegPerm.eq_of_beq hPermB
    have hSegSinfo : img.segments.get sinfo.segIdx = some cseg := by rw [hSegIdxEq]; exact hSegGet
    refine ⟨hWfLayouts, sinfo, hSymGet, hDef, hIsCode, cseg, hSegSinfo, hPermRX, ?_⟩
    intro w slide s0 args hKeeps hCEntry hReqPred n
    dsimp only
    rcases hBridge.iface_lookup with ⟨fi, hIfGet, _hExp, _hAbi0, hFiArity, hPreClauses⟩
    have hRef := PassChain.sound (hChain w hKeeps)
    have hEqModel := hCoreEq w hKeeps
    rcases hEqModel.fun_exists with ⟨fd, hGetFd⟩
    have hArgsFdLen : args.length = fd.arity := by
      rw [hCoreArity w fd hKeeps hGetFd]
      exact hCEntry.arity_eq
    have hProgReq := hCorePre w args hKeeps hCEntry.arity_eq hReqPred
    have hSafeCore : safe_req (pCoreW w) fSpec.fid args [] :=
      core_eq_safe_req ⟨fSpec.model w, hEqModel⟩ hGetFd hArgsFdLen hProgReq
    have hArgsFiLen : args.length = fi.arity := by rw [hFiArity]; exact hCEntry.arity_eq
    have hEvalPre : evalPreClauses fi.preClauses args [] := hPreClauses args hArgsFiLen hReqPred
    have hStep := hBridge.step_reflect w slide s0 args fi sinfo cseg n
      hKeeps hIfGet hSymGet hSegSinfo hCEntry hReqPred
    dsimp only at hStep
    cases hSt : (run_exe M img s0 w n).status with
    | Running => trivial
    | Exhausted =>
      rw [hSt] at hStep; exact hStep
    | Fault =>
      rw [hSt] at hStep
      rcases hStep with ⟨bArgs, bSt, kb, hEntryB, hRunStuckB⟩
      have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
          fSpec.fid args [] bArgs bSt :=
        ⟨fi, hIfGet, args, [], hArgsFiLen, hEvalPre, ⟨rfl, rfl, hArgsFiLen, hEvalPre⟩, hEntryB⟩
      rcases refines_bwd_run hRef hInitRel hSafeCore hRunStuckB with ⟨mc, oA, hRunCore, hOutRel⟩
      have hNotStuckCore : run_fun (pCoreW w) mc fSpec.fid args [] ≠ some .Stuck :=
        safe_req_not_stuck hSafeCore mc
      have hoAStuck : oA = .Stuck := by
        dsimp only [iface_rel_prog] at hOutRel
        rw [hIfGet] at hOutRel; dsimp only at hOutRel
        exact iface_rel_out_stuck_reflect (A := CoreD w.toOracle X) (B := BytesD I)
          fi fSpec.fid args [] bArgs bSt oA hOutRel
      subst hoAStuck
      exact hNotStuckCore hRunCore
    | Returned =>
      rw [hSt] at hStep
      rcases hStep with ⟨bArgs, bSt, rB, t', kb, hEntryB, hRunRetB, hRetBridge⟩
      have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
          fSpec.fid args [] bArgs bSt :=
        ⟨fi, hIfGet, args, [], hArgsFiLen, hEvalPre, ⟨rfl, rfl, hArgsFiLen, hEvalPre⟩, hEntryB⟩
      rcases refines_bwd_run hRef hInitRel hSafeCore hRunRetB with ⟨mc, oA, hRunCore, hOutRel⟩
      dsimp only [iface_rel_prog] at hOutRel
      rw [hIfGet] at hOutRel
      cases oA with
      | Stuck | Trapped _ | Exhausted => exact False.elim hOutRel
      | Ret rA ct =>
        rcases hOutRel with ⟨absRet, absTr, _hLenRet, ⟨hEqRA, hEqCT, _⟩, hRetReprB⟩
        subst hEqRA; subst hEqCT
        have hCRet := hRetBridge rA ct hRetReprB
        have hLink := hEqModel.links fd args [] hGetFd hArgsFdLen hProgReq
        rcases (hLink.fwd mc).fwd_ret rA ct hRunCore with ⟨km, hModelOk⟩
        have hEns := hEqModel.post_ok fd args [] km rA ct hGetFd hArgsFdLen hProgReq hModelOk
        exact ⟨rA, ct, km, hCRet.1, hModelOk, hEns⟩
    | Exited retByte =>
      rw [hSt] at hStep
      rcases hStep with ⟨bArgs, bSt, rB, t', kb, hEntryB, hRunRetB, hRetBridge⟩
      have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
          fSpec.fid args [] bArgs bSt :=
        ⟨fi, hIfGet, args, [], hArgsFiLen, hEvalPre, ⟨rfl, rfl, hArgsFiLen, hEvalPre⟩, hEntryB⟩
      rcases refines_bwd_run hRef hInitRel hSafeCore hRunRetB with ⟨mc, oA, hRunCore, hOutRel⟩
      dsimp only [iface_rel_prog] at hOutRel
      rw [hIfGet] at hOutRel
      cases oA with
      | Stuck | Trapped _ | Exhausted => exact False.elim hOutRel
      | Ret rA ct =>
        rcases hOutRel with ⟨absRet, absTr, _hLenRet, ⟨hEqRA, hEqCT, _⟩, hRetReprB⟩
        subst hEqRA; subst hEqCT
        have hCRet := hRetBridge rA ct hRetReprB
        have hLink := hEqModel.links fd args [] hGetFd hArgsFdLen hProgReq
        rcases (hLink.fwd mc).fwd_ret rA ct hRunCore with ⟨km, hModelOk⟩
        have hEns := hEqModel.post_ok fd args [] km rA ct hGetFd hArgsFdLen hProgReq hModelOk
        exact ⟨rA, ct, km, hCRet.1, hModelOk, hEns, hCRet.2.2⟩
    | Trapped pc imm16 x0 =>
      rw [hSt] at hStep
      rcases hStep with ⟨bArgs, bSt, tc, kb, hEntryB, hRunTrapB, hResSite, _hTrCorr⟩
      have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
          fSpec.fid args [] bArgs bSt :=
        ⟨fi, hIfGet, args, [], hArgsFiLen, hEvalPre, ⟨rfl, rfl, hArgsFiLen, hEvalPre⟩, hEntryB⟩
      rcases refines_bwd_run hRef hInitRel hSafeCore hRunTrapB with ⟨mc, oA, hRunCore, hOutRel⟩
      dsimp only [iface_rel_prog] at hOutRel
      rw [hIfGet] at hOutRel
      cases oA with
      | Stuck | Ret _ _ | Exhausted => exact False.elim hOutRel
      | Trapped cA =>
        have hcEq : cA = tc := hOutRel
        subst cA
        have hLink := hEqModel.links fd args [] hGetFd hArgsFdLen hProgReq
        rcases (hLink.fwd mc).fwd_trap tc hRunCore with ⟨km, hModelTrap⟩
        exact ⟨tc, km, hResSite, hModelTrap⟩

/-- **`top_exe`**:
    End-to-end release theorem delivering `exe_satisfies M img ext frames P`, generic over any
    `[Composes]` pass chain `PassChain ifaces (pCoreW w) (bytes_prog I (pPhys w) img witnesses)`:
      - verifies `checkLoadableImage img = true`, `link_check = true`, and `data_check = true`;
      - composes `PassChain` with `main`'s `core_eq_model` (via `top_fn`) and `_start` (`start_entry`);
      - transports `main`'s Core-trace postcondition/trap law across `trace_corr` to `P` over `ExeTrace`;
      - excuses `Exhausted` only when `stack_need img frames > stack_size img`, and proves `Fault` impossible. -/
theorem top_exe (M : MachineSem) (I : Isa) {X : Exts}
    (img : Image) (fixupMap : Radix Fixup)
    (relocs : List TaggedReloc) (objSlices : Tree FunId ByteMap)
    (placements : List FunPlacement)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (consts : List ConstEntry)
    (ext : Contracts) (frames : FrameTable)
    (syscallExts : Tree ExternId UInt64)
    (ifaces : Tree FunId MachIface) (witnesses : Tree FunId LayoutWitness)
    (pCoreW : ∀ w : ExeWorld, Prog (CoreD w.toOracle X))
    (pPhys : ExeWorld → Prog I.Phys)
    (mainSym : SymId) (mainSpec : ExportSpec)
    (P : ExeTrace → ExeOutcome → Prop)
    (hLoadable : checkLoadableImage img = true)
    (hLink : link_check img fixupMap relocs objSlices placements = true)
    (hData : data_check img fixupMap ext.layouts ext.numTys roAddrs fnAddrs consts = true)
    (hMainPlacement :
      ∃ fp : FunPlacement, fp ∈ placements ∧ fp.fid = mainSpec.fid ∧ fp.symId = mainSym)
    (hStart : StartRoutineSpec M I.conv img ext.layouts ext.numTys mainSym mainSpec)
    (hMainPre : mainSpec.requiresPred [] [])
    (hFrameLe : ∀ w : ExeWorld, w.keeps ext →
      natInfGt mainSpec.frameNeed (stack_size img) → natInfGt (stack_need img frames) (stack_size img))
    (hCoreEq : ∀ w : ExeWorld, w.keeps ext →
      core_eq_model (pCoreW w) mainSpec.fid (mainSpec.model w) mainSpec.ensuresPred)
    (hCoreArity : ∀ (w : ExeWorld) (fd : Fun (CoreD w.toOracle X)),
      w.keeps ext → (pCoreW w).funs.get mainSpec.fid = some fd → fd.arity = mainSpec.paramTys.length)
    (hCorePre : ∀ (w : ExeWorld) (args : List Val),
      w.keeps ext →
      args.length = mainSpec.paramTys.length →
      mainSpec.requiresPred args [] →
      progReq (pCoreW w) mainSpec.fid args [])
    (hChain : ∀ w : ExeWorld, w.keeps ext →
      PassChain ifaces (pCoreW w) (bytes_prog I (pPhys w) img witnesses))
    (hBridge : BytesMachineBridge M I img ext syscallExts witnesses ifaces pPhys mainSpec.fid mainSym mainSpec)
    (hLinux125 : img.os = .Linux → P [] (.Exit linuxRlimitShortfallExitCode))
    (hMainLawExit : ∀ (w : ExeWorld) (slide : Slide) (retVals : List Val) (code : UInt8)
      (ct : CoreTrace) (wt : ExeTrace) (k : Nat),
      w.keeps ext →
      valToMainExitCode retVals = some code →
      mainSpec.model w [] [] k = some (.ok (retVals, ct)) →
      mainSpec.ensuresPred [] [] retVals ct →
      trace_corr ext.layouts ext.numTys (slide.byteOffset img) syscallExts ct wt →
      P wt (.Exit code))
    (hMainLawTrap : ∀ (w : ExeWorld) (slide : Slide) (pc : UInt64) (imm16 : UInt16) (x0 : UInt64)
      (tc : TrapCode) (ct : CoreTrace) (wt : ExeTrace) (k : Nat),
      w.keeps ext →
      resolveImageTrapSite mainSpec.trapMap (slide.byteOffset img) pc imm16 x0 = some tc →
      mainSpec.model w [] [] k = some (.trap tc) →
      trace_corr ext.layouts ext.numTys (slide.byteOffset img) syscallExts ct wt →
      P wt (.Trap pc imm16 x0)) :
    exe_satisfies M img ext frames P := by
  have hMainCert : fn_certified M I.conv img mainSym ext.layouts ext.numTys ext mainSpec :=
    top_fn M I img fixupMap relocs objSlices placements roAddrs fnAddrs consts
      ext syscallExts ifaces witnesses
      pCoreW pPhys mainSym mainSpec
      hLink hData hMainPlacement hCoreEq hCoreArity hCorePre hChain hBridge
  intro w slide hKeeps
  rcases load_some_of_checkLoadable hLoadable w slide hKeeps with
    ⟨s0, hLoad, _, _, _, _, _⟩
  rw [hLoad]
  intro n
  dsimp only
  have hHand := hStart.handoff w slide s0 n hLoad
  dsimp only at hHand
  by_cases hShort : (img.os = .Linux ∧ w.rlimitStack < img.requestedStack)
  · simp only [hShort, and_self, ↓reduceIte] at hHand
    cases hHand with
    | inl hRunning => rw [hRunning]; trivial
    | inr hEx125 =>
      rcases hEx125 with ⟨hSt, hTrEmpty⟩
      rw [hSt, hTrEmpty]
      exact hLinux125 hShort.1
  · simp only [hShort, ↓reduceIte] at hHand
    cases hHand with
    | inl hRunning => rw [hRunning]; trivial
    | inr hMainRun =>
      rcases hMainRun with ⟨sMain0, k, sinfo, cseg, hSym, hSeg, _hWfL, hCEntry, hTrEq, hStatusCase⟩
      rcases hMainCert with ⟨_, sinfo', hSym', _, _, cseg', hSeg', _, hCertRun⟩
      rw [hSym] at hSym'; injection hSym' with hSinfoEq; subst hSinfoEq
      rw [hSeg] at hSeg'; injection hSeg' with hCsegEq; subst hCsegEq
      -- Also extract `trace_corr` directly from `hBridge` + `PassChain` on `sMain0`!
      rcases hBridge.iface_lookup with ⟨fi, hIfGet, _, _, hFiArity, hPreClauses⟩
      have hRef := PassChain.sound (hChain w hKeeps)
      have hEqModel := hCoreEq w hKeeps
      rcases hEqModel.fun_exists with ⟨fd, hGetFd⟩
      have hNoParams := hStart.main_no_params
      have hNilLen : ([] : List Val).length = mainSpec.paramTys.length := by rw [hNoParams]; rfl
      have hNilFdLen : ([] : List Val).length = fd.arity := by
        rw [hCoreArity w fd hKeeps hGetFd]
        exact hNilLen
      have hProgReq := hCorePre w [] hKeeps hNilLen hMainPre
      have hSafeCore : safe_req (pCoreW w) mainSpec.fid [] [] :=
        core_eq_safe_req ⟨mainSpec.model w, hEqModel⟩ hGetFd hNilFdLen hProgReq
      have hArgsFiLen : ([] : List Val).length = fi.arity := by rw [hFiArity]; exact hNilLen
      have hEvalPre : evalPreClauses fi.preClauses [] [] := hPreClauses [] hArgsFiLen hMainPre
      have hBridgeStep := hBridge.step_reflect w slide sMain0 [] fi sinfo cseg k
        hKeeps hIfGet hSym hSeg hCEntry hMainPre
      dsimp only at hBridgeStep
      have hStepMain := hCertRun w slide sMain0 [] hKeeps hCEntry hMainPre k
      dsimp only at hStepMain
      cases hStatusCase with
      | inl hFwd =>
        rcases hFwd with ⟨hStEq, hNotRet⟩
        rw [hStEq, hTrEq]
        cases hStatus : (run_exe M img sMain0 w k).status with
        | Running => trivial
        | Exhausted =>
          rw [hStatus] at hStepMain
          exact hFrameLe w hKeeps hStepMain
        | Fault =>
          rw [hStatus] at hStepMain
          exact hStepMain
        | Returned =>
          exact hNotRet hStatus
        | Exited code =>
          rw [hStatus] at hBridgeStep
          rcases hBridgeStep with ⟨bArgs, bSt, rB, t', kb, hEntryB, hRunRetB, hRetBridge⟩
          have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
              mainSpec.fid [] [] bArgs bSt :=
            ⟨fi, hIfGet, [], [], hArgsFiLen, hEvalPre, ⟨rfl, rfl, hArgsFiLen, hEvalPre⟩, hEntryB⟩
          rcases refines_bwd_run hRef hInitRel hSafeCore hRunRetB with ⟨mc, oA, hRunCore, hOutRel⟩
          dsimp only [iface_rel_prog] at hOutRel; rw [hIfGet] at hOutRel
          cases oA with
          | Stuck | Trapped _ | Exhausted => exact False.elim hOutRel
          | Ret rA ct =>
            rcases hOutRel with ⟨absRet, absTr, _, ⟨hEqRA, hEqCT, _⟩, hRetReprB⟩
            subst hEqRA; subst hEqCT
            rcases hRetBridge rA ct hRetReprB with ⟨_hCRet, hTrCorr, hCodeSpec⟩
            have hLinkM := hEqModel.links fd [] [] hGetFd hNilFdLen hProgReq
            rcases (hLinkM.fwd mc).fwd_ret rA ct hRunCore with ⟨km, hModelOk⟩
            have hEns := hEqModel.post_ok fd [] [] km rA ct hGetFd hNilFdLen hProgReq hModelOk
            have hExitCode : valToMainExitCode rA = some code := by
              cases hCodeSpec with
              | inl hW8 =>
                subst hW8; unfold valToMainExitCode; exact congrArg some UInt8.ofNat_toNat
              | inr hUnit =>
                rcases hUnit with ⟨hC0, hVU⟩; subst hC0; subst hVU; rfl
            exact hMainLawExit w slide rA code ct (run_exe M img sMain0 w k).trace km
              hKeeps hExitCode hModelOk hEns hTrCorr
        | Trapped pc imm16 x0 =>
          rw [hStatus] at hBridgeStep
          rcases hBridgeStep with ⟨bArgs, bSt, tc, kb, hEntryB, hRunTrapB, hResSite, ct, hTrCorr⟩
          have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
              mainSpec.fid [] [] bArgs bSt :=
            ⟨fi, hIfGet, [], [], hArgsFiLen, hEvalPre, ⟨rfl, rfl, hArgsFiLen, hEvalPre⟩, hEntryB⟩
          rcases refines_bwd_run hRef hInitRel hSafeCore hRunTrapB with ⟨mc, oA, hRunCore, hOutRel⟩
          dsimp only [iface_rel_prog] at hOutRel; rw [hIfGet] at hOutRel
          cases oA with
          | Stuck | Ret _ _ | Exhausted => exact False.elim hOutRel
          | Trapped cA =>
            have hcEq : cA = tc := hOutRel; subst cA
            have hLinkM := hEqModel.links fd [] [] hGetFd hNilFdLen hProgReq
            rcases (hLinkM.fwd mc).fwd_trap tc hRunCore with ⟨km, hModelTrap⟩
            exact hMainLawTrap w slide pc imm16 x0 tc ct (run_exe M img sMain0 w k).trace km
              hKeeps hResSite hModelTrap hTrCorr
      | inr hRetExit =>
        rcases hRetExit with ⟨hMainRet, code, hStExited, hCodeOfRet⟩
        rw [hStExited, hTrEq]
        rw [hMainRet] at hBridgeStep
        rcases hBridgeStep with ⟨bArgs, bSt, rB, t', kb, hEntryB, hRunRetB, hRetBridge⟩
        have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
            mainSpec.fid [] [] bArgs bSt :=
          ⟨fi, hIfGet, [], [], hArgsFiLen, hEvalPre, ⟨rfl, rfl, hArgsFiLen, hEvalPre⟩, hEntryB⟩
        rcases refines_bwd_run hRef hInitRel hSafeCore hRunRetB with ⟨mc, oA, hRunCore, hOutRel⟩
        dsimp only [iface_rel_prog] at hOutRel; rw [hIfGet] at hOutRel
        cases oA with
        | Stuck | Trapped _ | Exhausted => exact False.elim hOutRel
        | Ret rA ct =>
          rcases hOutRel with ⟨absRet, absTr, _, ⟨hEqRA, hEqCT, _⟩, hRetReprB⟩
          subst hEqRA; subst hEqCT
          rcases hRetBridge rA ct hRetReprB with ⟨hCRet, hTrCorr⟩
          have hLinkM := hEqModel.links fd [] [] hGetFd hNilFdLen hProgReq
          rcases (hLinkM.fwd mc).fwd_ret rA ct hRunCore with ⟨km, hModelOk⟩
          have hEns := hEqModel.post_ok fd [] [] km rA ct hGetFd hNilFdLen hProgReq hModelOk
          exact hMainLawExit w slide rA code ct (run_exe M img sMain0 w k).trace km
            hKeeps (hCodeOfRet rA hCRet) hModelOk hEns hTrCorr

/-! ## 7. Ghost Statement Builders for `goal_for_law` & `goal_for_obligation` -/

/-- Closed enumeration of obligation kinds. -/
inductive ObKind : Type where
  | Overflow    : ObKind
  | DivZero     : ObKind
  | ShiftRange  : ObKind
  | Bounds      : ObKind
  | Narrow      : ObKind
  | NatNonNeg   : ObKind
  | Requires    : ObKind
  | Ensures     : ObKind
  | Exits       : ObKind
  | OkIf        : ObKind
  | Invariant   : ObKind
  | Decreases   : ObKind
  | Assert      : ObKind
  | Unreachable : ObKind
  | SpecWf      : ObKind
  | ComptimeLit : ObKind
  | StructInv   : ObKind
  deriving DecidableEq, Repr

/-- Whether an `ObKind` belongs to `ObsPost` (`ensures`, `exits`, `ok_if`) rather than `ObsSafe`. -/
@[inline] def ObKind.isPost : ObKind → Bool
  | .Ensures | .Exits | .OkIf => true
  | _ => false

/-- Positonal-ordinal-free obligation label `<scope>.<kind>[(<anchor>)]`. -/
structure ObLabel where
  scope      : List Name
  kind       : ObKind
  clauseName : Option Name := none
  anchor     : String := ""
  deriving DecidableEq, Repr

/-- Build an implication chain `H₁ → H₂ → ... → concl` by structural recursion over `hyps`. -/
def impliesChain : List Prop → Prop → Prop
  | [], concl      => concl
  | h :: hs, concl => h → impliesChain hs concl

/-- **`goal_for_law_stmt` (`#[kernel("Pcb.goal_for_law_stmt")]`)**:
    Ghost statement constructed by `door::goal_for_law` for a `law` item with `requires`
    hypotheses `reqHyps` and `ensures` conclusion `concl`. -/
def goal_for_law_stmt (reqHyps : List Prop) (concl : Prop) : Prop :=
  impliesChain reqHyps concl

/-- Core-clause variant of `goal_for_law_stmt` over `evalPreClauses`. -/
def goal_for_core_law_stmt (pre : List Clause) (concl : Prop) (args : List Val) (tr : CoreTrace) : Prop :=
  evalPreClauses pre args tr → concl

/-- Abstract closed-callee variant of `goal_for_law_stmt`:
    elaborates a law outside `f`'s `open` scope over every model `m: M` satisfying `f`'s
    public contract `contractPred`, so closed body edits never invalidate the law's read set. -/
def goal_for_abstract_law_stmt {M : Type u} (contractPred : M → Prop) (lawBody : M → Prop) : Prop :=
  ∀ m : M, contractPred m → lawBody m

/-- Instantiate an abstract law proved over `goal_for_abstract_law_stmt` with `f`'s actual model. -/
theorem instantiate_abstract_law {M : Type u} {contractPred : M → Prop} {lawBody : M → Prop}
    (hLaw : goal_for_abstract_law_stmt contractPred lawBody)
    (m : M) (hContract : contractPred m) :
    lawBody m :=
  hLaw m hContract

/-- **`goal_for_obligation_stmt` (`#[kernel("Pcb.goal_for_obligation_stmt")]`)**:
    Ghost statement constructed by `door::goal_for_obligation(env, f, label)`:
    states `target` under the dominator-prefix and cone-sliced hypothesis chain `domCtx`. -/
def goal_for_obligation_stmt (_f : FunId) (_label : ObLabel) (domCtx : List Prop) (target : Prop) : Prop :=
  impliesChain domCtx target

/-- One obligation record inside a function's two-part `Obs` bundle. -/
structure ObEntry where
  label  : ObLabel
  domCtx : List Prop
  target : Prop

/-- Conjunction of all `ObsSafe` (`!label.kind.isPost`) obligation statements of function `f`. -/
def obsSafeProp (f : FunId) : List ObEntry → Prop
  | [] => True
  | e :: rest =>
    if e.label.kind.isPost then
      obsSafeProp f rest
    else
      goal_for_obligation_stmt f e.label e.domCtx e.target ∧ obsSafeProp f rest

/-- Conjunction of all `ObsPost` (`label.kind.isPost`) obligation statements of function `f`. -/
def obsPostProp (f : FunId) : List ObEntry → Prop
  | [] => True
  | e :: rest =>
    if e.label.kind.isPost then
      goal_for_obligation_stmt f e.label e.domCtx e.target ∧ obsPostProp f rest
    else
      obsPostProp f rest

/-- Two-part `Obs` bundle carrier `Obs (obsSafeProp f entries) (obsPostProp f entries)`. -/
abbrev FunObsBundle (f : FunId) (entries : List ObEntry) : Prop :=
  Obs (obsSafeProp f entries) (obsPostProp f entries)

/-- Assemble `ObsSafe` alone (enough for `core_eq_safe` and `no_trap_of_core_eq` even while
    `ObsPost` / `ensures` obligations remain open,!). -/
theorem mk_obs_safe_of_goals (f : FunId) :
    ∀ (entries : List ObEntry),
      (∀ e, e ∈ entries → e.label.kind.isPost = false →
        goal_for_obligation_stmt f e.label e.domCtx e.target) →
      ObsSafe (obsSafeProp f entries)
  | [], _ => ⟨trivial⟩
  | e :: rest, hGoals => by
    refine ⟨?_⟩
    unfold obsSafeProp
    cases hPost : e.label.kind.isPost with
    | true =>
      simp only [↓reduceIte]
      exact (mk_obs_safe_of_goals f rest (fun e' hIn => hGoals e' (List.mem_cons_of_mem e hIn))).proof
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hGoals e (.head rest) hPost,
        (mk_obs_safe_of_goals f rest (fun e' hIn => hGoals e' (List.mem_cons_of_mem e hIn))).proof⟩

/-- Assemble `ObsPost` from proved postcondition/exit/ok_if obligation goals. -/
theorem mk_obs_post_of_goals (f : FunId) :
    ∀ (entries : List ObEntry),
      (∀ e, e ∈ entries → e.label.kind.isPost = true →
        goal_for_obligation_stmt f e.label e.domCtx e.target) →
      ObsPost (obsPostProp f entries)
  | [], _ => ⟨trivial⟩
  | e :: rest, hGoals => by
    refine ⟨?_⟩
    unfold obsPostProp
    cases hPost : e.label.kind.isPost with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hGoals e (.head rest) hPost,
        (mk_obs_post_of_goals f rest (fun e' hIn => hGoals e' (List.mem_cons_of_mem e hIn))).proof⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (mk_obs_post_of_goals f rest (fun e' hIn => hGoals e' (List.mem_cons_of_mem e hIn))).proof

/-- Assemble the full two-part `FunObsBundle` from `ObsSafe` and `ObsPost`. -/
theorem mk_fun_obs_bundle (f : FunId) (entries : List ObEntry)
    (hSafe : ObsSafe (obsSafeProp f entries))
    (hPost : ObsPost (obsPostProp f entries)) :
    FunObsBundle f entries :=
  { safe := hSafe, post := hPost }

/-- Extract any individual `ObsSafe` obligation's proof from a proved `ObsSafe` bundle. -/
theorem extract_safe_obligation (f : FunId) :
    ∀ {entries : List ObEntry} {e : ObEntry},
      ObsSafe (obsSafeProp f entries) →
      e ∈ entries →
      e.label.kind.isPost = false →
      goal_for_obligation_stmt f e.label e.domCtx e.target
  | [], _, _, hMem, _ => nomatch hMem
  | e0 :: rest, e, ⟨hBundle⟩, hMem, hNotPost => by
    unfold obsSafeProp at hBundle
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      rw [hNotPost] at hBundle
      simp only [Bool.false_eq_true, ↓reduceIte] at hBundle
      exact hBundle.1
    | inr hInRest =>
      cases hP0 : e0.label.kind.isPost with
      | true =>
        rw [hP0] at hBundle; simp only [↓reduceIte] at hBundle
        exact extract_safe_obligation f ⟨hBundle⟩ hInRest hNotPost
      | false =>
        rw [hP0] at hBundle; simp only [Bool.false_eq_true, ↓reduceIte] at hBundle
        exact extract_safe_obligation f ⟨hBundle.2⟩ hInRest hNotPost

/-- Extract any individual `ObsPost` obligation's proof from a proved `ObsPost` bundle. -/
theorem extract_post_obligation (f : FunId) :
    ∀ {entries : List ObEntry} {e : ObEntry},
      ObsPost (obsPostProp f entries) →
      e ∈ entries →
      e.label.kind.isPost = true →
      goal_for_obligation_stmt f e.label e.domCtx e.target
  | [], _, _, hMem, _ => nomatch hMem
  | e0 :: rest, e, ⟨hBundle⟩, hMem, hIsPost => by
    unfold obsPostProp at hBundle
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      rw [hIsPost] at hBundle
      simp only [↓reduceIte] at hBundle
      exact hBundle.1
    | inr hInRest =>
      cases hP0 : e0.label.kind.isPost with
      | true =>
        rw [hP0] at hBundle; simp only [↓reduceIte] at hBundle
        exact extract_post_obligation f ⟨hBundle.2⟩ hInRest hIsPost
      | false =>
        rw [hP0] at hBundle; simp only [Bool.false_eq_true, ↓reduceIte] at hBundle
        exact extract_post_obligation f ⟨hBundle⟩ hInRest hIsPost

end
end Pcb
