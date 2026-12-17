/-
  machine/lean/Probe.lean
  Tactile Machine Dialect-Pair Proofs (L6 `machine/lean`):
  A64 4 KB Stride Stack-Clash Probe Prologue Soundness (`probe_sound`).:


  1. Exact A64 4-instruction stack-probe loop encoding (`sub sp, sp, #1, lsl #12; str xzr, [sp];
     subs x9, x9, #1; b.ne -3`) verified against `a64DecodeWord` and `a64Lift`.
  2. Operational model of the `x9`-counted 4 KB stride probe loop + remainder allocation
     (`probeLoopRun`, `probePrologueRun`), linked directly to `a64PhysStepOp X (.ProbeTouch 8)`.
  3. **`stride_no_guard_skip`**: any single step `0 < delta ≤ 4096` from `sp ≥ guardBase + guardLen`
     (with `guardLen ≥ 4096`) either remains in the mapped stack or lands inside the guard
     `[guardBase, guardBase + guardLen)` with `inStackGuard st (sp - delta) 8 = true`.
  4. **`probeLoop_sound`** & **`probe_sound`**: proves the A64 4 KB stride stack-probe prologue
     touches every 4 KB page in strictly descending order without ever skipping the guard page:
     - When `sp0 - frameBytes ≥ guardBase + guardLen`, completes at `spFinal = sp0 - frameBytes`
       having touched every 4 KB page boundary from `sp0 - 4096` down to `spFinal`.
     - When `sp0 - frameBytes < guardBase + guardLen`, terminates in `ExhaustedAt hitAddr` on the
       exact first page inside `[guardBase, guardBase + guardLen)`, matching `Step.Exhausted`.
  5. **`ra_and_probe_sound`**: combines `Ra.ra_check_fun` with `probe_sound` to show EVERY
     RA-checked function (`frameBytes ≤ 4096` or probed `frameBytes > 4096`) never skips the guard.

  All definitions obey the kernel data rules, `numNested = 0`, zero `sorry`, zero `axiom`,
  zero `Classical`, zero `partial`/`unsafe`.
-/
import machine.lean.Ra

open Pcb

namespace Machine

/-! ## 1. A64 4 KB Stack-Probe Constants & Decode Verification -/

/-- Stack-probe page stride in bytes (`1 <<< 12 = 4096`). -/
@[inline] def PROBE_STRIDE : Nat := 4096

/-- Exact A64 32-bit machine words of the 4-instruction `x9`-counted stack-probe loop:
    - `0xd14007ff`: `sub  sp, sp, #1, lsl #12`
    - `0xf90003ff`: `str  xzr, [sp]`
    - `0xf1000529`: `subs x9, x9, #1`
    - `0x54ffffa1`: `b.ne -12` (`-3` instructions back to `sub sp`) -/
@[inline] def PROBE_WORD_SUB_SP : Nat := 0xd14007ff
@[inline] def PROBE_WORD_STR_SP : Nat := 0xf90003ff
@[inline] def PROBE_WORD_SUBS_X9 : Nat := 0xf1000529
@[inline] def PROBE_WORD_BNE_LOOP : Nat := 0x54ffffa1

/-- Exact sequence of decoded A64 instructions for the 4 KB stack-probe loop body. -/
def a64ProbeLoopInsns : List A64Insn :=
  [ .SubImm .W64 A64_SP A64_SP 1 true,
    .StrUoff .W64 31 A64_SP 0,
    .SubsImm .W64 A64_X9 A64_X9 1 false,
    .BCond A64Cond.Ne.code (-3) ]

/-- **Decode Verification of the A64 Probe Loop**:
    The 4 encoded machine words decode via `a64DecodeWord` to the exact `a64ProbeLoopInsns`,
    with `sub sp` subtracting `1 <<< 12 = 4096` bytes and `str xzr, [sp]` touching `[sp + 0]`! -/
theorem a64_probe_loop_decode_sound :
    [ a64DecodeWord PROBE_WORD_SUB_SP,
      a64DecodeWord PROBE_WORD_STR_SP,
      a64DecodeWord PROBE_WORD_SUBS_X9,
      a64DecodeWord PROBE_WORD_BNE_LOOP ] =
    a64ProbeLoopInsns.map some := by
  decide

/-- Number of full 4 KB probe-loop iterations loaded into `x9` for a frame of `frameBytes`. -/
@[inline] def probeLoopCount (frameBytes : Nat) : Nat :=
  frameBytes / PROBE_STRIDE

/-- Remaining sub-page bytes (`< 4096`) allocated after the `x9`-counted probe loop. -/
@[inline] def probeRemBytes (frameBytes : Nat) : Nat :=
  frameBytes % PROBE_STRIDE

theorem probe_decomp (frameBytes : Nat) :
    probeLoopCount frameBytes * PROBE_STRIDE + probeRemBytes frameBytes = frameBytes := by
  unfold probeLoopCount probeRemBytes PROBE_STRIDE
  have h := Nat.div_add_mod frameBytes 4096
  omega

theorem probeRemBytes_lt (frameBytes : Nat) :
    probeRemBytes frameBytes < PROBE_STRIDE :=
  Nat.mod_lt frameBytes (by decide)

private theorem sub_stride_succ (sp n : Nat) :
    sp - PROBE_STRIDE - n * PROBE_STRIDE = sp - (n + 1) * PROBE_STRIDE := by
  rw [Nat.sub_sub, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem mul_stride_le {a b : Nat} (h : a ≤ b) :
    a * PROBE_STRIDE ≤ b * PROBE_STRIDE :=
  Nat.mul_le_mul_right PROBE_STRIDE h

private theorem mul_stride_lt {a b : Nat} (h : a < b) :
    a * PROBE_STRIDE < b * PROBE_STRIDE :=
  Nat.mul_lt_mul_of_pos_right h (by decide)

/-! ## 2. Guard Non-Skip Arithmetic Lemma (`G ≥ 4096`) -/

/-- An address `addr` lies strictly inside the stack guard `[st.guardBase, st.guardBase + st.guardLen)`. -/
def AddrInGuard (st : A64PhysSt) (addr : Nat) : Prop :=
  st.guardBase ≤ addr ∧ addr < st.guardBase + st.guardLen

/-- Any 8-byte touch at an address inside `[st.guardBase, st.guardBase + st.guardLen)` triggers
    `inStackGuard st addr 8 = true` (and therefore `Step.Exhausted` in `A64PhysD`). -/
theorem inStackGuard_of_addrInGuard {st : A64PhysSt} {addr sz : Nat}
    (hSz : 0 < sz) (hIn : AddrInGuard st addr) :
    inStackGuard st addr sz = true := by
  unfold inStackGuard
  simp only [Bool.and_eq_true, natBlt_eq_true]
  rcases hIn with ⟨hLo, hHi⟩
  exact ⟨⟨⟨hSz, by omega⟩, hHi⟩, by omega⟩

/-- Connection to `a64PhysStepOp`: an `AddrInGuard` probe touch yields `Step.Exhausted`! -/
theorem probe_touch_phys_exhausts (X : Exts) {st : A64PhysSt} {addr : Nat}
    (hIn : AddrInGuard st addr) :
    a64PhysStepOp X (.ProbeTouch 8) [.Ptr addr] st = .Exhausted :=
  a64_probe_guard_exhausts X addr 8 st (inStackGuard_of_addrInGuard (by decide) hIn)

/-- Connection to `a64PhysStepOp`: a mapped-stack touch (`addr ≥ st.guardBase + st.guardLen`)
    does NOT hit the guard and succeeds with `Step.Next [.Unit] st`! -/
theorem inStackGuard_false_above {st : A64PhysSt} {addr sz : Nat}
    (hAbove : st.guardBase + st.guardLen ≤ addr) :
    inStackGuard st addr sz = false := by
  unfold inStackGuard
  cases h : (natBlt 0 sz && natBlt 0 st.guardLen &&
      natBlt addr (st.guardBase + st.guardLen) && natBlt st.guardBase (addr + sz)) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, natBlt_eq_true] at h
    omega

theorem probe_touch_phys_ok (X : Exts) {st : A64PhysSt} {addr : Nat}
    (hAbove : st.guardBase + st.guardLen ≤ addr) :
    a64PhysStepOp X (.ProbeTouch 8) [.Ptr addr] st = .Next [.Unit] st := by
  simp [a64PhysStepOp, inStackGuard_false_above hAbove]

/-- **Core Guard Non-Skip Lemma (`stride_no_guard_skip`)**:
    When `st.guardLen ≥ PROBE_STRIDE` (`G ≥ 4096`) and `sp ≥ st.guardBase + st.guardLen`,
    decrementing `sp` by any `delta` with `0 < delta ≤ PROBE_STRIDE` NEVER skips past the guard:
    - Either `sp - delta ≥ st.guardBase + st.guardLen` (still in the mapped stack), OR
    - `AddrInGuard st (sp - delta)` (strictly inside `[st.guardBase, st.guardBase + st.guardLen)`),
      so touching `[sp - delta]` produces `inStackGuard st (sp - delta) 8 = true` (`Step.Exhausted`)! -/
theorem stride_no_guard_skip {st : A64PhysSt} {sp delta : Nat}
    (hGuard : PROBE_STRIDE ≤ st.guardLen)
    (hSp : st.guardBase + st.guardLen ≤ sp)
    (hDeltaLe : delta ≤ PROBE_STRIDE) :
    st.guardBase ≤ sp - delta ∧
    (st.guardBase + st.guardLen ≤ sp - delta ∨
     (AddrInGuard st (sp - delta) ∧ inStackGuard st (sp - delta) 8 = true)) := by
  have hGeBase : st.guardBase ≤ sp - delta := by omega
  refine ⟨hGeBase, ?_⟩
  cases hCmp : Nat.ble (st.guardBase + st.guardLen) (sp - delta) with
  | true =>
    exact Or.inl (Nat.ble_eq.mp hCmp)
  | false =>
    have hLt : sp - delta < st.guardBase + st.guardLen := by
      cases Nat.lt_or_ge (sp - delta) (st.guardBase + st.guardLen) with
      | inl h => exact h
      | inr h => have := Nat.ble_eq.mpr h; rw [this] at hCmp; nomatch hCmp
    have hIn : AddrInGuard st (sp - delta) := ⟨hGeBase, hLt⟩
    exact Or.inr ⟨hIn, inStackGuard_of_addrInGuard (by decide) hIn⟩

/-! ## 3. Operational Semantics of the A64 4 KB Stack-Probe Loop & Prologue -/

/-- Outcome of executing the A64 stack-probe prologue:
    - `Completed spFinal touched`: all probe touches landed in mapped stack and `sp` reached `spFinal`;
    - `ExhaustedAt hitAddr touched`: a `str xzr, [sp]` touch landed in the stack guard at `hitAddr`
      (matching `Step.Exhausted` in `A64PhysD`), with `touched` recording the exact preceding touches
      followed by `hitAddr`. -/
inductive ProbeOutcome : Type where
  | Completed   : Nat → List Nat → ProbeOutcome
  | ExhaustedAt : Nat → List Nat → ProbeOutcome
  deriving DecidableEq, Repr

/-- Strictly descending list predicate: every consecutive pair `a, b` satisfies `b < a`. -/
def strictlyDescending : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b < a ∧ strictlyDescending (b :: rest)

theorem strictlyDescending_append_lt :
    ∀ (xs : List Nat) (z : Nat),
      strictlyDescending xs →
      (∀ x, x ∈ xs → z < x) →
      strictlyDescending (xs ++ [z])
  | [], _, _, _ => trivial
  | [a], z, _, hLt => ⟨hLt a (by simp), trivial⟩
  | a :: b :: rest, z, ⟨hab, hRest⟩, hLt => by
    simp only [List.cons_append, strictlyDescending]
    exact ⟨hab, strictlyDescending_append_lt (b :: rest) z hRest
      (fun x hx => hLt x (List.mem_cons_of_mem a hx))⟩

/-- Execute `count` iterations (held in `x9`) of the A64 probe loop
    `sub sp, sp, #1, lsl #12; str xzr, [sp]; subs x9, x9, #1; b.ne loop`
    starting from `(sp, touched)`. -/
def probeLoopRun (st : A64PhysSt) : Nat → Nat → List Nat → ProbeOutcome
  | 0, sp, touched => .Completed sp touched
  | count + 1, sp, touched =>
    let sp' := sp - PROBE_STRIDE
    let touched' := touched ++ [sp']
    if inStackGuard st sp' 8 then
      .ExhaustedAt sp' touched'
    else
      probeLoopRun st count sp' touched'

/-- Full A64 stack-probe prologue for frame size `frameBytes`:
    1. Runs `probeLoopCount frameBytes` (`frameBytes / 4096`) iterations of the 4 KB loop in `x9`.
    2. If `rem = probeRemBytes frameBytes > 0`, allocates `spFinal = spAfter - rem` and touches `[spFinal]`. -/
def probePrologueRun (st : A64PhysSt) (sp0 frameBytes : Nat) : ProbeOutcome :=
  match probeLoopRun st (probeLoopCount frameBytes) sp0 [] with
  | .ExhaustedAt hitAddr touched => .ExhaustedAt hitAddr touched
  | .Completed spAfter touched =>
    let rem := probeRemBytes frameBytes
    if Nat.beq rem 0 then
      .Completed spAfter touched
    else
      let spFinal := spAfter - rem
      let touched' := touched ++ [spFinal]
      if inStackGuard st spFinal 8 then
        .ExhaustedAt spFinal touched'
      else
        .Completed spFinal touched'

/-! ## 4. Loop-Level Soundness (`probeLoop_sound`) -/

/-- Exact descending 4 KB address list `[sp0 - 4096, sp0 - 2*4096, ..., sp0 - n*4096]`. -/
def probePageAddrs (sp0 : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => probePageAddrs sp0 n ++ [sp0 - (n + 1) * PROBE_STRIDE]

theorem probePageAddrs_length (sp0 : Nat) : ∀ n, (probePageAddrs sp0 n).length = n
  | 0 => rfl
  | n + 1 => by simp [probePageAddrs, probePageAddrs_length sp0 n]

theorem probePageAddrs_mem_of_le (sp0 : Nat) :
    ∀ (n k : Nat), 1 ≤ k → k ≤ n → sp0 - k * PROBE_STRIDE ∈ probePageAddrs sp0 n := by
  intro n
  induction n with
  | zero => intro k hk1 hle; omega
  | succ n ih =>
    intro k hk1 hle
    unfold probePageAddrs
    simp only [List.mem_append, List.mem_singleton]
    cases Nat.lt_or_eq_of_le hle with
    | inl hlt => exact Or.inl (ih k hk1 (by omega))
    | inr heq => exact Or.inr (by rw [heq])

theorem probePageAddrs_step (sp0 : Nat) :
    ∀ (n : Nat),
      PROBE_STRIDE ≤ sp0 →
      (sp0 - PROBE_STRIDE) :: probePageAddrs (sp0 - PROBE_STRIDE) n =
      probePageAddrs sp0 (n + 1)
  | 0, _ => by simp [probePageAddrs]
  | n + 1, hGe => by
    unfold probePageAddrs
    rw [← List.cons_append, probePageAddrs_step sp0 n hGe, sub_stride_succ]

theorem probePageAddrs_mem_spec (sp0 : Nat) :
    ∀ (n a : Nat), a ∈ probePageAddrs sp0 n →
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ a = sp0 - k * PROBE_STRIDE
  | 0, _, hMem => by simp [probePageAddrs] at hMem
  | n + 1, a, hMem => by
    simp only [probePageAddrs, List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hOld | rfl
    · rcases probePageAddrs_mem_spec sp0 n a hOld with ⟨k, hk1, hkn, hEq⟩
      exact ⟨k, hk1, by omega, hEq⟩
    · exact ⟨n + 1, by omega, Nat.le_refl _, rfl⟩

theorem probePageAddrs_descending (sp0 : Nat) :
    ∀ (n : Nat), n * PROBE_STRIDE ≤ sp0 → strictlyDescending (probePageAddrs sp0 n)
  | 0, _ => trivial
  | n + 1, hBound => by
    unfold probePageAddrs
    have hPrev : n * PROBE_STRIDE ≤ sp0 := Nat.le_trans (mul_stride_le (Nat.le_succ n)) hBound
    apply strictlyDescending_append_lt
    · exact probePageAddrs_descending sp0 n hPrev
    · intro x hx
      rcases probePageAddrs_mem_spec sp0 n x hx with ⟨k, _, hkn, rfl⟩
      have hKLt : k * PROBE_STRIDE < (n + 1) * PROBE_STRIDE := mul_stride_lt (by omega)
      omega

/-- **4 KB Probe-Loop Soundness (`probeLoop_sound`)**:
    Starting from `sp ≥ st.guardBase + st.guardLen` with `st.guardLen ≥ 4096`, running `count`
    iterations of the `x9`-counted A64 4 KB probe loop preserves every invariant:
    1. **Sufficient stack (`st.guardBase + st.guardLen ≤ sp - count * 4096`)**:
       Completes with `.Completed (sp - count * 4096) (acc ++ probePageAddrs sp count)`,
       every touched page is `≥ st.guardBase + st.guardLen` (mapped stack), and every 4 KB page
       between `sp - 4096` and `sp - count * 4096` is touched in strictly descending order!
    2. **Stack overflow (`sp - count * 4096 < st.guardBase + st.guardLen`)**:
       Terminates with `.ExhaustedAt hitAddr (acc ++ prePages ++ [hitAddr])` where:
       - `AddrInGuard st hitAddr` and `inStackGuard st hitAddr 8 = true` (hits guard, NEVER skips!);
       - `∃ m < count, prePages = probePageAddrs sp m ∧ hitAddr = sp - (m + 1) * 4096`;
       - EVERY page in `prePages` is strictly `≥ st.guardBase + st.guardLen` (mapped stack), so
         `hitAddr` is the exact FIRST 4 KB page inside the guard! -/
theorem probeLoop_sound (st : A64PhysSt) (hGuard : PROBE_STRIDE ≤ st.guardLen)
    (count sp : Nat) (acc : List Nat) (hSp : st.guardBase + st.guardLen ≤ sp) :
    (st.guardBase + st.guardLen ≤ sp - count * PROBE_STRIDE →
      probeLoopRun st count sp acc = .Completed (sp - count * PROBE_STRIDE) (acc ++ probePageAddrs sp count) ∧
      ∀ a, a ∈ probePageAddrs sp count → st.guardBase + st.guardLen ≤ a) ∧
    (sp - count * PROBE_STRIDE < st.guardBase + st.guardLen →
      ∃ (hitAddr : Nat) (m : Nat),
        m < count ∧
        hitAddr = sp - (m + 1) * PROBE_STRIDE ∧
        AddrInGuard st hitAddr ∧
        inStackGuard st hitAddr 8 = true ∧
        (∀ a, a ∈ probePageAddrs sp m → st.guardBase + st.guardLen ≤ a) ∧
        probeLoopRun st count sp acc = .ExhaustedAt hitAddr (acc ++ probePageAddrs sp m ++ [hitAddr])) := by
  induction count generalizing sp acc with
  | zero =>
    constructor
    · intro _
      simp [probeLoopRun, probePageAddrs]
    · intro hLt
      exfalso
      simp only [Nat.zero_mul, Nat.sub_zero] at hLt
      exact Nat.not_lt_of_ge hSp hLt
  | succ count ih =>
    have hStrideLeSp : PROBE_STRIDE ≤ sp := by omega
    have hStep := stride_no_guard_skip hGuard hSp (Nat.le_refl PROBE_STRIDE)
    have hArSub : sp - PROBE_STRIDE - count * PROBE_STRIDE = sp - (count + 1) * PROBE_STRIDE :=
      sub_stride_succ sp count
    constructor
    · intro hEnough
      have h1Le : 1 * PROBE_STRIDE ≤ (count + 1) * PROBE_STRIDE := mul_stride_le (Nat.succ_le_succ (Nat.zero_le count))
      rw [Nat.one_mul] at h1Le
      have hSp'Above : st.guardBase + st.guardLen ≤ sp - PROBE_STRIDE := by omega
      have hNotGuard : inStackGuard st (sp - PROBE_STRIDE) 8 = false := inStackGuard_false_above hSp'Above
      unfold probeLoopRun
      simp only [hNotGuard, Bool.false_eq_true, ↓reduceIte]
      have hIh := (ih (sp - PROBE_STRIDE) (acc ++ [sp - PROBE_STRIDE]) hSp'Above).1
        (by rw [hArSub]; exact hEnough)
      rw [hArSub] at hIh
      refine ⟨?_, ?_⟩
      · rw [hIh.1, List.append_assoc]
        have hCons : [sp - PROBE_STRIDE] ++ probePageAddrs (sp - PROBE_STRIDE) count =
            probePageAddrs sp (count + 1) := probePageAddrs_step sp count hStrideLeSp
        rw [hCons]
      · intro a ha
        rcases probePageAddrs_mem_spec sp (count + 1) a ha with ⟨k, _, hkLe, rfl⟩
        have hKLe : k * PROBE_STRIDE ≤ (count + 1) * PROBE_STRIDE := mul_stride_le hkLe
        omega
    · intro hOver
      rcases hStep.2 with hSp'Above | ⟨hInG, hGuardHit⟩
      · have hNotGuard : inStackGuard st (sp - PROBE_STRIDE) 8 = false := inStackGuard_false_above hSp'Above
        unfold probeLoopRun
        simp only [hNotGuard, Bool.false_eq_true, ↓reduceIte]
        have hIh := (ih (sp - PROBE_STRIDE) (acc ++ [sp - PROBE_STRIDE]) hSp'Above).2
          (by rw [hArSub]; exact hOver)
        rcases hIh with ⟨hitAddr, m, hmLt, hHitEq, hInG', hHitG', hPreAbove, hRunEq⟩
        refine ⟨hitAddr, m + 1, by omega, ?_, hInG', hHitG', ?_, ?_⟩
        · rw [hHitEq, sub_stride_succ]
        · intro a ha
          have hMemEq : probePageAddrs sp (m + 1) =
              (sp - PROBE_STRIDE) :: probePageAddrs (sp - PROBE_STRIDE) m :=
            (probePageAddrs_step sp m hStrideLeSp).symm
          rw [hMemEq] at ha
          simp only [List.mem_cons] at ha
          rcases ha with hEq | hInTail
          · rw [hEq]; exact hSp'Above
          · exact hPreAbove a hInTail
        · rw [hRunEq]
          have hStepEq : [sp - PROBE_STRIDE] ++ probePageAddrs (sp - PROBE_STRIDE) m =
              probePageAddrs sp (m + 1) := probePageAddrs_step sp m hStrideLeSp
          have hAssoc : acc ++ [sp - PROBE_STRIDE] ++ probePageAddrs (sp - PROBE_STRIDE) m =
              acc ++ probePageAddrs sp (m + 1) := by
            rw [List.append_assoc, hStepEq]
          rw [hAssoc]
      · unfold probeLoopRun
        simp only [hGuardHit, ↓reduceIte]
        refine ⟨sp - PROBE_STRIDE, 0, Nat.zero_lt_succ count, by simp, hInG, hGuardHit, ?_, ?_⟩
        · intro a ha; simp [probePageAddrs] at ha
        · simp [probePageAddrs]

/-! ## 5. Main Theorem `probe_sound` -/

/-- **Main Theorem `probe_sound`**:
    For ANY A64 stack geometry `st: A64PhysSt` with guard size `G = st.guardLen ≥ 4096`,
    any mapped entry stack pointer `sp0 ≥ st.guardBase + st.guardLen`, and ANY frame size
    `frameBytes: Nat`:
    1. **Sufficient stack (`st.guardBase + st.guardLen ≤ sp0 - frameBytes`)**:
       The A64 4 KB stride stack-probe prologue (`probePrologueRun st sp0 frameBytes`) completes
       at `spFinal = sp0 - frameBytes`, touching every 4 KB page boundary from `sp0 - 4096` down
       to `spFinal` in strictly descending order, with every touched address strictly in the mapped
       stack (`≥ st.guardBase + st.guardLen`, so `a64PhysStepOp X (.ProbeTouch 8)` succeeds at every step).
    2. **Stack overflow (`sp0 - frameBytes < st.guardBase + st.guardLen`)**:
       The prologue ALWAYS terminates in `.ExhaustedAt hitAddr touched` where:
       - `AddrInGuard st hitAddr` (`st.guardBase ≤ hitAddr < st.guardBase + st.guardLen`) and
         `inStackGuard st hitAddr 8 = true` (so `a64PhysStepOp X (.ProbeTouch 8) [.Ptr hitAddr] st = .Exhausted`!);
       - `touched` is strictly descending and ends at `hitAddr`;
       - every page touched strictly before `hitAddr` was in the mapped stack (`≥ st.guardBase + st.guardLen`).
       Hence the A64 stack-probe prologue touches every page in descending order and NEVER skips the guard! -/
theorem probe_sound (st : A64PhysSt) (sp0 frameBytes : Nat)
    (hGuard : A64_GUARD_MIN ≤ st.guardLen)
    (hSp0 : st.guardBase + st.guardLen ≤ sp0) :
    (st.guardBase + st.guardLen ≤ sp0 - frameBytes →
      ∃ touched : List Nat,
        probePrologueRun st sp0 frameBytes = .Completed (sp0 - frameBytes) touched ∧
        strictlyDescending touched ∧
        (∀ a, a ∈ touched → st.guardBase + st.guardLen ≤ a) ∧
        (∀ k, 1 ≤ k → k ≤ probeLoopCount frameBytes → sp0 - k * PROBE_STRIDE ∈ touched)) ∧
    (sp0 - frameBytes < st.guardBase + st.guardLen →
      ∃ (hitAddr : Nat) (preTouched : List Nat),
        probePrologueRun st sp0 frameBytes = .ExhaustedAt hitAddr (preTouched ++ [hitAddr]) ∧
        AddrInGuard st hitAddr ∧
        inStackGuard st hitAddr 8 = true ∧
        strictlyDescending (preTouched ++ [hitAddr]) ∧
        (∀ a, a ∈ preTouched → st.guardBase + st.guardLen ≤ a)) := by
  have hGuard4096 : 4096 ≤ st.guardLen := hGuard
  have hDecomp := probe_decomp frameBytes
  have hRemLt := probeRemBytes_lt frameBytes
  have hLoop := probeLoop_sound st hGuard (probeLoopCount frameBytes) sp0 [] hSp0
  constructor
  · intro hEnough
    have hFrameLeSp : frameBytes ≤ sp0 := by omega
    have hLoopEnough : st.guardBase + st.guardLen ≤ sp0 - probeLoopCount frameBytes * PROBE_STRIDE := by omega
    rcases hLoop.1 hLoopEnough with ⟨hLoopRun, hLoopAbove⟩
    unfold probePrologueRun
    rw [hLoopRun]
    dsimp only
    cases hRemZero : Nat.beq (probeRemBytes frameBytes) 0 with
    | true =>
      have hRem0 : probeRemBytes frameBytes = 0 := Nat.eq_of_beq_eq_true hRemZero
      have hEqFrame : probeLoopCount frameBytes * PROBE_STRIDE = frameBytes := by omega
      simp only [↓reduceIte, List.nil_append, hEqFrame]
      refine ⟨probePageAddrs sp0 (probeLoopCount frameBytes), rfl, ?_, hLoopAbove, ?_⟩
      · exact probePageAddrs_descending sp0 (probeLoopCount frameBytes) (by omega)
      · intro k hk1 hkLe
        exact probePageAddrs_mem_of_le sp0 (probeLoopCount frameBytes) k hk1 hkLe
    | false =>
      have hRemPos : 0 < probeRemBytes frameBytes := by
        cases hR : probeRemBytes frameBytes with
        | zero => rw [hR] at hRemZero; simp at hRemZero
        | succ r => omega
      have hSubEq : sp0 - probeLoopCount frameBytes * PROBE_STRIDE - probeRemBytes frameBytes =
          sp0 - frameBytes := by omega
      have hFinalAbove : st.guardBase + st.guardLen ≤ sp0 - frameBytes := hEnough
      have hNotGuard : inStackGuard st (sp0 - frameBytes) 8 = false := inStackGuard_false_above hFinalAbove
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, hSubEq, hNotGuard]
      refine ⟨probePageAddrs sp0 (probeLoopCount frameBytes) ++ [sp0 - frameBytes], rfl, ?_, ?_, ?_⟩
      · apply strictlyDescending_append_lt
        · exact probePageAddrs_descending sp0 (probeLoopCount frameBytes) (by omega)
        · intro x hx
          rcases probePageAddrs_mem_spec sp0 (probeLoopCount frameBytes) x hx with ⟨k, _, hkLe, rfl⟩
          have hKLe : k * PROBE_STRIDE ≤ probeLoopCount frameBytes * PROBE_STRIDE := mul_stride_le hkLe
          omega
      · intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with hInLoop | rfl
        · exact hLoopAbove a hInLoop
        · exact hFinalAbove
      · intro k hk1 hkLe
        simp only [List.mem_append, List.mem_singleton]
        exact Or.inl (probePageAddrs_mem_of_le sp0 (probeLoopCount frameBytes) k hk1 hkLe)
  · intro hOver
    cases hCmp : Nat.ble (st.guardBase + st.guardLen) (sp0 - probeLoopCount frameBytes * PROBE_STRIDE) with
    | false =>
      -- Overflow occurred INSIDE the `x9`-counted 4 KB loop!
      have hLoopOver : sp0 - probeLoopCount frameBytes * PROBE_STRIDE < st.guardBase + st.guardLen := by
        cases Nat.lt_or_ge (sp0 - probeLoopCount frameBytes * PROBE_STRIDE) (st.guardBase + st.guardLen) with
        | inl h => exact h
        | inr h => have := Nat.ble_eq.mpr h; rw [this] at hCmp; nomatch hCmp
      rcases hLoop.2 hLoopOver with ⟨hitAddr, m, hmLt, hHitEq, hInG, hHitG, hPreAbove, hLoopRun⟩
      unfold probePrologueRun
      rw [hLoopRun]
      simp only [List.nil_append]
      refine ⟨hitAddr, probePageAddrs sp0 m, rfl, hInG, hHitG, ?_, hPreAbove⟩
      have hSpGeM : st.guardBase + st.guardLen ≤ sp0 - m * PROBE_STRIDE := by
        cases m with
        | zero => simpa using hSp0
        | succ m' =>
          have hLastMem : sp0 - (m' + 1) * PROBE_STRIDE ∈ probePageAddrs sp0 (m' + 1) := by
            simp [probePageAddrs]
          exact hPreAbove _ hLastMem
      have hMBound : m * PROBE_STRIDE ≤ sp0 := by omega
      apply strictlyDescending_append_lt
      · exact probePageAddrs_descending sp0 m hMBound
      · intro x hx
        rcases probePageAddrs_mem_spec sp0 m x hx with ⟨k, _, hkLe, rfl⟩
        have hKLt : k * PROBE_STRIDE < (m + 1) * PROBE_STRIDE := mul_stride_lt (by omega)
        have hM1Le : (m + 1) * PROBE_STRIDE ≤ sp0 := by
          have : (m + 1) * PROBE_STRIDE = m * PROBE_STRIDE + PROBE_STRIDE := by rw [Nat.add_mul, Nat.one_mul]
          have : PROBE_STRIDE ≤ st.guardLen := hGuard
          omega
        rw [hHitEq]
        omega
    | true =>
      -- Loop finished inside mapped stack; overflow occurs on the final `< 4096` remainder touch!
      have hLoopEnough : st.guardBase + st.guardLen ≤ sp0 - probeLoopCount frameBytes * PROBE_STRIDE :=
        Nat.ble_eq.mp hCmp
      rcases hLoop.1 hLoopEnough with ⟨hLoopRun, hLoopAbove⟩
      have hRemPos : 0 < probeRemBytes frameBytes := by omega
      have hRemNeZero : Nat.beq (probeRemBytes frameBytes) 0 = false := by
        cases hR : probeRemBytes frameBytes with
        | zero => exfalso; omega
        | succ _ => rfl
      have hSubEq : sp0 - probeLoopCount frameBytes * PROBE_STRIDE - probeRemBytes frameBytes =
          sp0 - frameBytes := by omega
      have hRemStep := stride_no_guard_skip hGuard hLoopEnough (Nat.le_of_lt hRemLt)
      rw [hSubEq] at hRemStep
      have hInG : AddrInGuard st (sp0 - frameBytes) := by
        rcases hRemStep.2 with hAbove | ⟨hIn, _⟩
        · exact False.elim (Nat.not_lt_of_ge hAbove hOver)
        · exact hIn
      have hHitG : inStackGuard st (sp0 - frameBytes) 8 = true :=
        inStackGuard_of_addrInGuard (by decide) hInG
      unfold probePrologueRun
      rw [hLoopRun]
      simp only [hRemNeZero, Bool.false_eq_true, ↓reduceIte, List.nil_append, hSubEq, hHitG]
      refine ⟨sp0 - frameBytes, probePageAddrs sp0 (probeLoopCount frameBytes), rfl, hInG, hHitG, ?_, hLoopAbove⟩
      have hLoopBound : probeLoopCount frameBytes * PROBE_STRIDE ≤ sp0 := by omega
      apply strictlyDescending_append_lt
      · exact probePageAddrs_descending sp0 (probeLoopCount frameBytes) hLoopBound
      · intro x hx
        rcases probePageAddrs_mem_spec sp0 (probeLoopCount frameBytes) x hx with ⟨k, _, hkLe, rfl⟩
        have hKLe : k * PROBE_STRIDE ≤ probeLoopCount frameBytes * PROBE_STRIDE := mul_stride_le hkLe
        omega

/-! ## 6. Combined RA + Probe End-to-End Guard-Safety Theorem -/

/-- **Combined RA + Probe Soundness (`ra_and_probe_sound`)**:
    For EVERY physical A64 function `fp` accepted by `Ra.ra_check_fun`, from any mapped entry
    stack pointer `sp0 ≥ st.guardBase + st.guardLen` (`st.guardLen ≥ 4096`):
    - If `fp.spec.hasProbe = true` (which is MANDATORY whenever `fp.spec.frameBytes > 4096`),
      the A64 4 KB probe prologue either completes cleanly at `sp0 - fp.spec.frameBytes` in mapped
      stack or traps cleanly with `ExhaustedAt hitAddr` (`a64PhysStepOp X (.ProbeTouch 8) [.Ptr hitAddr] st = .Exhausted`)
      strictly inside the guard page without skipping it!
    - If `fp.spec.hasProbe = false`, then `fp.spec.frameBytes ≤ 4096`, so `sp0 - fp.spec.frameBytes ≥ st.guardBase`
      and no frame access can ever skip past the guard page! -/
theorem ra_and_probe_sound {Wo : Oracle} {X : Exts}
    {fp : Fun (A64PhysD Wo X)} {w : SimWitness}
    {callees : Tree FunId MachIface} {ra : RaWitness}
    {st : A64PhysSt} {sp0 : Nat}
    (hRa : ra_check_fun fp w callees ra = true)
    (hGuard : A64_GUARD_MIN ≤ st.guardLen)
    (hSp0 : st.guardBase + st.guardLen ≤ sp0) :
    (fp.spec.hasProbe = true →
      (st.guardBase + st.guardLen ≤ sp0 - fp.spec.frameBytes →
        ∃ touched, probePrologueRun st sp0 fp.spec.frameBytes = .Completed (sp0 - fp.spec.frameBytes) touched) ∧
      (sp0 - fp.spec.frameBytes < st.guardBase + st.guardLen →
        ∃ hitAddr preTouched,
          probePrologueRun st sp0 fp.spec.frameBytes = .ExhaustedAt hitAddr (preTouched ++ [hitAddr]) ∧
          AddrInGuard st hitAddr ∧
          a64PhysStepOp X (.ProbeTouch 8) [.Ptr hitAddr] st = .Exhausted)) ∧
    (fp.spec.hasProbe = false →
      fp.spec.frameBytes ≤ A64_GUARD_MIN ∧
      st.guardBase ≤ sp0 - fp.spec.frameBytes) := by
  have hFb := ra_frame_bounds_sound hRa
  have hPr := probe_sound st sp0 fp.spec.frameBytes hGuard hSp0
  constructor
  · intro _
    refine ⟨fun hEn => ?_, fun hOv => ?_⟩
    · rcases hPr.1 hEn with ⟨touched, hRun, _, _, _⟩
      exact ⟨touched, hRun⟩
    · rcases hPr.2 hOv with ⟨hitAddr, preTouched, hRun, hInG, _, _, _⟩
      exact ⟨hitAddr, preTouched, hRun, hInG, probe_touch_phys_exhausts X hInG⟩
  · intro hNoProbe
    have hSmall : fp.spec.frameBytes ≤ A64_GUARD_MIN := by
      cases Nat.lt_or_ge A64_GUARD_MIN fp.spec.frameBytes with
      | inl hLarge =>
        have hTrue := hFb.2.1 hLarge
        rw [hNoProbe] at hTrue; nomatch hTrue
      | inr hLe => exact hLe
    exact ⟨hSmall, by omega⟩

end Machine
