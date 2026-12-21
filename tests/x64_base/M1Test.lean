/- Tests of the trusted statement `X64.M1.Statement`, checked by all three kernels
   (tests/x64_base/run.sh).
   * It is not vacuous: every image the loader accepts has entry states for every slice of
     up to 2^40 elements and every return address (`entry_ok`), and on the test executable
     the run from the entry state for [10, 20, 30, 40] is as the statement asks at every
     step, returning 100. A function that reads its return address and puts it back is not
     ruled out (`popret_accepted`).
   * It is not weak: it is false of executables that skip an element, use more stack than
     the statement grants, leave the registers a caller relies on changed, make a system
     call, read or overwrite their return address, return anywhere but to it, leave the
     function by any other way, read past the slice, write into it, into the caller's frame
     or into code, or jump into data or into the middle of an instruction.
   * The loader refuses what Linux would map differently. -/
import machine.lean.X64.M1Statement
import machine.lean.X64.KernelRfl
import M1Images

set_option maxRecDepth 100000

namespace X64.M1.Test
open X64 X64.M1

/-! ## An entry state for any loaded image, slice and return address -/

/-- Where the slice and the stack go: above every segment. -/
def dataAt : Nat := 1152921504606846976
def spAt : Nat := 4611686018427387904

def permAt (segs : List Segment) (n a : Nat) : Perm :=
  match segAt segs a with
  | some g => g.perm
  | none =>
    bif Nat.ble (spAt - stackRoom) a && Nat.blt a (spAt + 8) then .rw
    else bif Nat.ble dataAt a && Nat.blt a (dataAt + 4 * n) then .r
    else .none

def valAt (segs : List Segment) (ra : Nat) (xs : List UInt32) (a : Nat) : Nat :=
  match segAt segs a with
  | some g => g.bytes.getD (a - g.vaddr) 0
  | none =>
    bif Nat.ble spAt a && Nat.blt a (spAt + 8) then ra / 256 ^ (a - spAt) % 256
    else bif Nat.ble dataAt a && Nat.blt a (dataAt + 4 * xs.length) then
      (xs.getD ((a - dataAt) / 4) 0).toNat / 256 ^ ((a - dataAt) % 4) % 256
    else 0

/-- A call that returns to `ra`. Callee-saved registers hold distinct values, so that
    changing one shows. -/
def entry (segs : List Segment) (addr ra : Nat) (xs : List UInt32) : State :=
  { regs := [0, 0, 0, 103, spAt, 105, xs.length, dataAt, 0, 0, 0, 0, 112, 113, 114, 115],
    flags := Flags.undef, rip := addr, mem := ⟨valAt segs ra xs, permAt segs xs.length⟩,
    status := .running, trace := [], retSlot := spAt }

/-- What the loader guarantees of every segment. -/
def Sane (file : List Nat) (g : Segment) : Prop :=
  g.vaddr + g.memsz ≤ userTop ∧ ∀ b ∈ g.bytes, b ∈ file

theorem phdr_sane {file : List Nat} {h : Nat} {l : List Segment} (hl : phdr file h = some l) :
    ∀ g ∈ l, Sane file g := by
  unfold phdr at hl
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨type, _, flags, _, off, _, vaddr, _, filesz, _, memsz, _, hl⟩ := hl
  split at hl
  · cases hl
    intro g hg
    cases hg
  · simp only [Option.bind_eq_some_iff] at hl
    obtain ⟨perm, _, u, hg, hl⟩ := hl
    simp only [guard] at hg
    split at hg
    case isFalse => cases hg
    case isTrue hc =>
      cases hl
      intro g hmem
      rw [List.mem_singleton] at hmem
      subst hmem
      exact ⟨hc.2.2.2.2, fun b hb => List.mem_of_mem_drop (List.mem_of_mem_take hb)⟩

theorem phdrs_sane {file : List Nat} :
    ∀ (n h : Nat) (l : List Segment), phdrs file h n = some l → ∀ g ∈ l, Sane file g := by
  intro n
  induction n with
  | zero =>
    intro h l hl g hg
    cases hl
    cases hg
  | succ n ih =>
    intro h l hl g hg
    unfold phdrs at hl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨a, ha, b, hb, hl⟩ := hl
    cases hl
    rcases List.mem_append.mp hg with hg | hg
    · exact phdr_sane ha g hg
    · exact ih _ _ hb g hg

theorem loadSegs_sane {file : List Nat} {segs : List Segment} (hl : loadSegs file = some segs) :
    (∀ g ∈ segs, Sane file g) ∧ allApart segs = true ∧ ∀ b ∈ file, b < 256 := by
  unfold loadSegs at hl
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨u1, h1, u2, _, phoff, _, phnum, _, l, hsegs, u3, h3, hl⟩ := hl
  simp only [guard] at h1 h3
  split at h1
  case isFalse => cases h1
  case isTrue c1 =>
    split at h3
    case isFalse => cases h3
    case isTrue c3 =>
      cases hl
      refine ⟨phdrs_sane _ _ _ hsegs, c3, fun b hb => ?_⟩
      exact of_decide_eq_true (List.all_eq_true.mp c1.1 b hb)

theorem segAt_of_mem {g : Segment} {a : Nat} (hx : g.has a = true) :
    ∀ {segs : List Segment}, allApart segs = true → g ∈ segs → segAt segs a = some g := by
  intro segs
  induction segs with
  | nil => intro _ hg; cases hg
  | cons h t ih =>
    intro ha hg
    simp only [allApart, Bool.and_eq_true] at ha
    rcases List.mem_cons.mp hg with rfl | hg'
    · simp only [segAt, hx, Bool.cond_true]
    · have : h.has a = false := by
        cases hh : h.has a with
        | false => rfl
        | true =>
          have := List.all_eq_true.mp ha.1 g hg'
          simp only [apart, Segment.has, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
            Nat.blt_eq] at this hh hx
          omega
      simp only [segAt, this, Bool.cond_false]
      exact ih ha.2 hg'

theorem segAt_high {a : Nat} (ha : userTop ≤ a) :
    ∀ {segs : List Segment}, (∀ g ∈ segs, g.vaddr + g.memsz ≤ userTop) → segAt segs a = none := by
  intro segs
  induction segs with
  | nil => intro _; rfl
  | cons g t ih =>
    intro h
    have : g.has a = false := by
      have := h g (List.mem_cons_self ..)
      cases hh : g.has a with
      | false => rfl
      | true =>
        simp only [Segment.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hh
        omega
    simp only [segAt, this, Bool.cond_false]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- The statement's entry states exist, for every image the loader accepts, every slice of
    up to 2^40 elements and every address to return to. -/
theorem entry_ok {file : List Nat} {segs : List Segment} (hl : loadSegs file = some segs)
    (addr ra : Nat) (xs : List UInt32) (hn : xs.length < 1099511627776) :
    AtEntry segs addr xs (entry segs addr ra xs) := by
  obtain ⟨hs, hap, hfile⟩ := loadSegs_sane hl
  have hb : ∀ g ∈ segs, g.vaddr + g.memsz ≤ userTop := fun g hg => (hs g hg).1
  have high : ∀ a, userTop ≤ a → segAt segs a = none := fun a ha => segAt_high ha hb
  have r4 : (entry segs addr ra xs).reg 4 = spAt := rfl
  have r6 : (entry segs addr ra xs).reg 6 = xs.length := rfl
  have r7 : (entry segs addr ra xs).reg 7 = dataAt := rfl
  have perm : ∀ a, (entry segs addr ra xs).mem.perm a = permAt segs xs.length a := fun _ => rfl
  have val : ∀ a, (entry segs addr ra xs).mem.val a = valAt segs ra xs a := fun _ => rfl
  refine
    { running := rfl, rip := rfl, quiet := rfl, regs := rfl, bound := ?_, loaded := ?_,
      stack := ?_, slot := rfl, len := rfl, fits := ?_, data := ?_, access := ?_ }
  · intro r
    show (entry segs addr ra xs).regs.getD r 0 < two64
    rw [List.getD_eq_getElem?_getD]
    cases h : (entry segs addr ra xs).regs[r]? with
    | none => decide
    | some v =>
      have h := List.mem_of_getElem? h
      simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [Option.getD_some, two64, spAt, dataAt] at h ⊢
      omega
  · intro g hg i hi
    have hx : g.has (g.vaddr + i) = true := by
      simp only [Segment.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨by omega, by omega⟩
    have hseg := segAt_of_mem hx hap hg
    refine ⟨?_, fun _ => ?_⟩
    · rw [perm]; simp only [permAt, hseg]
    · rw [val]
      simp only [valAt, hseg, Nat.add_sub_cancel_left]
      apply Nat.mod_eq_of_lt
      rw [List.getD_eq_getElem?_getD]
      cases h : g.bytes[i]? with
      | none => decide
      | some b => exact hfile b ((hs g hg).2 b (List.mem_of_getElem? h))
  · rw [r4]
    refine ⟨by decide, by decide, fun a h1 h2 => ?_⟩
    have hhi : userTop ≤ a := by
      simp only [spAt, stackRoom] at h1
      simp only [userTop]; omega
    have hc : (Nat.ble (spAt - stackRoom) a && Nat.blt a (spAt + 8)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨h1, h2⟩
    rw [perm]; simp only [permAt, high a hhi, hc, Bool.cond_true]
  · rw [r7]; simp only [dataAt, two64]; omega
  · intro i x hx
    have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    have hxd : xs.getD i 0 = x := by rw [List.getD_eq_getElem?_getD, hx]; rfl
    have byte : ∀ j, j < 4 →
        (entry segs addr ra xs).mem.val (dataAt + 4 * i + j) = x.toNat / 256 ^ j % 256 := by
      intro j hj
      have hc : (Nat.ble dataAt (dataAt + 4 * i + j)
          && Nat.blt (dataAt + 4 * i + j) (dataAt + 4 * xs.length)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨by omega, by omega⟩
      have hns : (Nat.ble spAt (dataAt + 4 * i + j)
          && Nat.blt (dataAt + 4 * i + j) (spAt + 8)) = false := by
        rw [Bool.and_eq_false_iff]; left
        rw [← Bool.not_eq_true, Nat.ble_eq]
        simp only [spAt, dataAt]; omega
      have hhi : userTop ≤ dataAt + 4 * i + j := by simp only [userTop, dataAt]; omega
      have hq : (dataAt + 4 * i + j - dataAt) / 4 = i := by omega
      have hm : (dataAt + 4 * i + j - dataAt) % 4 = j := by omega
      rw [val]; simp only [valAt, high _ hhi, hns, hc, Bool.cond_false, Bool.cond_true, hq, hm, hxd]
    rw [r7]
    have b0 := byte 0 (by omega)
    have b1 := byte 1 (by omega)
    have b2 := byte 2 (by omega)
    have b3 := byte 3 (by omega)
    have hlt : x.toNat < 4294967296 := x.toNat_lt
    simp only [Nat.add_zero] at b0
    simp only [loadLE, show dataAt + 4 * i + 1 + 1 = dataAt + 4 * i + 2 from rfl,
      show dataAt + 4 * i + 2 + 1 = dataAt + 4 * i + 3 from rfl, b0, b1, b2, b3,
      Nat.pow_zero, Nat.pow_one, show 256 ^ 2 = 65536 from rfl, show 256 ^ 3 = 16777216 from rfl]
    omega
  · rw [r7, r4]
    intro a h1 h2
    have hhi : userTop ≤ a := by
      simp only [dataAt] at h1
      simp only [userTop]; omega
    have hstack : (Nat.ble (spAt - stackRoom) a && Nat.blt a (spAt + 8)) = false := by
      rw [Bool.and_eq_false_iff]; left
      rw [← Bool.not_eq_true, Nat.ble_eq]
      simp only [dataAt] at h2
      simp only [spAt, stackRoom]; omega
    have hdata : (Nat.ble dataAt a && Nat.blt a (dataAt + 4 * xs.length)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨h1, h2⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [perm]; simp only [permAt, high a hhi, hstack, hdata, Bool.cond_false, Bool.cond_true]
    · simp only [dataAt] at h2
      simp only [spAt, stackRoom]; omega

/-! ## The test executable -/

def o0 : Oracle := ⟨fun _ _ _ => 0, fun _ => 0⟩
def sample : List UInt32 := [10, 20, 30, 40]

/-- What the statement asks of the state `t` reached from `s`, for the function in
    `[addr, addr + size)` and the slice `xs`. -/
def Good (addr size : Nat) (xs : List UInt32) (s t : State) : Prop :=
  t.trace = [] ∧
    (t.status = .running ∧ addr ≤ t.rip ∧ t.rip < addr + size ∨
      t.status = .returned ∧ t.rip = loadLE s.mem (s.reg 4) 8 ∧
        t.reg 0 = (SumSpec.sumList xs).toNat ∧ t.reg 4 = s.reg 4 + 8 ∧
        (∀ r ∈ savedRegs, t.reg r = s.reg r))

instance (addr size : Nat) (xs : List UInt32) (s t : State) : Decidable (Good addr size xs s t) := by
  unfold Good; infer_instance

/-- Whether the states of the first `n` steps from `s` all satisfy `p`, in one run. -/
def allSteps (o : Oracle) (p : State → Bool) : Nat → State → Bool
  | 0, s => p s
  | n + 1, s => p s && allSteps o p n (step o s)

theorem allSteps_run {o : Oracle} {p : State → Bool} :
    ∀ n s, allSteps o p n s = true → ∀ k, k ≤ n → p (run o k s) = true := by
  intro n
  induction n with
  | zero =>
    intro s h k hk
    obtain rfl : k = 0 := by omega
    exact h
  | succ n ih =>
    intro s h k hk
    simp only [allSteps, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k => exact ih (step o s) h.2 k (by omega)

theorem preserved {s t : State} (h : savedRegs.map t.reg = savedRegs.map s.reg) :
    ∀ r ∈ savedRegs, t.reg r = s.reg r :=
  List.map_inj_left.mp h

/-- The statement's loader and symbol lookup agree with `readelf`. -/
theorem sum_loads : loadSegs sumImage = some sumSegs := by kernel_rfl
theorem sum_symbol : symbols sumImage fnName = [(sumAddr, sumSize)] := by kernel_rfl

/-- The premises hold of a concrete state, called as `_start` calls it (the return address is
    the one after that `call`). The machine returns 100 there, and at every step up to then it
    is as the statement asks. -/
theorem sum_nonvacuous :
    ∃ segs addr size, loadSegs sumImage = some segs ∧ symbols sumImage fnName = [(addr, size)] ∧
      ∃ s, AtEntry segs addr sample s ∧ loadLE s.mem (s.reg 4) 8 = sumRet ∧
        (run o0 80 s).status = .returned ∧ (run o0 80 s).rip = sumRet ∧
        (run o0 80 s).reg 0 = 100 ∧ (SumSpec.sumList sample).toNat = 100 ∧
        ∀ k ≤ 80, Good addr size sample s (run o0 k s) :=
  have ha : loadLE (entry sumSegs sumAddr sumRet sample).mem spAt 8 = sumRet := by kernel_rfl
  have hr : (run o0 80 (entry sumSegs sumAddr sumRet sample)).status = .returned := by kernel_rfl
  have hp : (run o0 80 (entry sumSegs sumAddr sumRet sample)).rip = sumRet := by kernel_rfl
  have hv : (run o0 80 (entry sumSegs sumAddr sumRet sample)).reg 0 = 100 := by kernel_rfl
  have hs : (SumSpec.sumList sample).toNat = 100 := by kernel_rfl
  have hg : allSteps o0 (fun t => decide (Good sumAddr sumSize sample
      (entry sumSegs sumAddr sumRet sample) t)) 80 (entry sumSegs sumAddr sumRet sample) = true := by
    kernel_rfl
  ⟨sumSegs, sumAddr, sumSize, sum_loads, sum_symbol, entry sumSegs sumAddr sumRet sample,
    entry_ok sum_loads _ _ _ (by decide), ha, hr, hp, hv, hs,
    fun k hk => of_decide_eq_true (allSteps_run 80 _ hg k hk)⟩

#guard fnName = "sum_u32_widened".toList.map Char.toNat

/-- A function may hold its return address in a register and put it back: this one returns,
    wherever it was told to return to. -/
theorem popret_accepted :
    ∃ s, AtEntry popretSegs popretAddr sample s ∧ (run o0 80 s).status = .returned ∧
      Good popretAddr popretSize sample s (run o0 80 s) :=
  have hl : loadSegs popretImage = some popretSegs := by kernel_rfl
  have ha : loadLE (entry popretSegs popretAddr 18446744073709551608 sample).mem spAt 8
      = 18446744073709551608 := by kernel_rfl
  have ht : (run o0 80 (entry popretSegs popretAddr 18446744073709551608 sample)).trace = [] := by
    kernel_rfl
  have hr : (run o0 80 (entry popretSegs popretAddr 18446744073709551608 sample)).status
      = .returned := by kernel_rfl
  have hp : (run o0 80 (entry popretSegs popretAddr 18446744073709551608 sample)).rip
      = 18446744073709551608 := by kernel_rfl
  have hv : (run o0 80 (entry popretSegs popretAddr 18446744073709551608 sample)).reg 0
      = (SumSpec.sumList sample).toNat := by kernel_rfl
  ⟨entry popretSegs popretAddr 18446744073709551608 sample, entry_ok hl _ _ _ (by decide), hr,
    ht, Or.inr ⟨hr, hp.trans ha.symm, hv, by kernel_rfl, preserved (by kernel_rfl)⟩⟩

/-! ## Executables the statement is false of -/

/-- A state at a call that returns to `ra` from which the run is not `Good` refutes the
    statement. -/
theorem refute {file : List Nat} {segs : List Segment} {addr size : Nat} (ra : Nat)
    (xs : List UInt32) (hl : loadSegs file = some segs)
    (hs : symbols file fnName = [(addr, size)]) (hn : xs.length < 1099511627776)
    (bad : ¬ Good addr size xs (entry segs addr ra xs) (run o0 80 (entry segs addr ra xs))) :
    ¬ Statement file := by
  rintro ⟨segs', addr', size', hl', hs', h⟩
  rw [hl] at hl'
  rw [hs] at hs'
  cases hl'
  cases hs'
  exact bad (h o0 xs _ (entry_ok hl _ _ _ hn) 80)

/-- Starting the loop at element 1 returns 90. -/
theorem skip_refuted : ¬ Statement skipImage := by
  have hr : (run o0 80 (entry skipSegs skipAddr skipRet sample)).status = .returned := by kernel_rfl
  have hv : (run o0 80 (entry skipSegs skipAddr skipRet sample)).reg 0 = 90 := by kernel_rfl
  refine refute (segs := skipSegs) (addr := skipAddr) (size := skipSize) skipRet sample
    (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨_, _, h, _⟩⟩
  · rw [hr] at h; cases h
  · rw [hv] at h; exact absurd h (by decide)

/-- A frame of 4104 bytes reaches below the stack the statement grants, and faults. -/
theorem frame_refuted : ¬ Statement frameImage := by
  have hr : (run o0 80 (entry frameSegs frameAddr frameRet sample)).status = .fault := by kernel_rfl
  refine refute (segs := frameSegs) (addr := frameAddr) (size := frameSize) frameRet sample
    (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

/-- `push 0; ret` jumps to address 0, which is not mapped. -/
theorem push_refuted : ¬ Statement pushImage := by
  have hr : (run o0 80 (entry pushSegs pushAddr pushRet sample)).status = .fault := by kernel_rfl
  refine refute (segs := pushSegs) (addr := pushAddr) (size := pushSize) pushRet sample
    (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

/-- Changing `rbx`. -/
theorem rbx_refuted : ¬ Statement rbxImage := by
  have hr : (run o0 80 (entry rbxSegs rbxAddr rbxRet sample)).status = .returned := by kernel_rfl
  have hv : (run o0 80 (entry rbxSegs rbxAddr rbxRet sample)).reg 3 = 1 := by kernel_rfl
  have h3 : (entry rbxSegs rbxAddr rbxRet sample).reg 3 = 103 := rfl
  refine refute (segs := rbxSegs) (addr := rbxAddr) (size := rbxSize) rbxRet sample
    (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨_, _, _, _, h⟩⟩
  · rw [hr] at h; cases h
  · have h := h 3 (by decide)
    rw [hv, h3] at h; exact absurd h (by decide)

/-- A `write` system call, though of no bytes, before returning the sum. -/
theorem write_refuted : ¬ Statement writeImage := by
  have hv : (run o0 80 (entry writeSegs writeAddr writeRet sample)).trace = [.write 1 [] 0] := by
    kernel_rfl
  refine refute (segs := writeSegs) (addr := writeAddr) (size := writeSize) writeRet sample
    (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨h, _⟩
  rw [hv] at h; cases h

/-- Writing, then never returning (for the empty slice). -/
theorem write_spin_refuted : ¬ Statement write_spinImage := by
  have hv : (run o0 80 (entry write_spinSegs write_spinAddr write_spinRet [])).trace
      = [.write 1 [] 0] := by kernel_rfl
  refine refute (segs := write_spinSegs) (addr := write_spinAddr) (size := write_spinSize)
    write_spinRet [] (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨h, _⟩
  rw [hv] at h; cases h

/-! ### Returning wrongly

The first two programs satisfied the statement as it first stood, which ran the function
with a return address of 0 and ended only at a `ret` to 0. -/

/-- `ret_read.s` reads its return address: it spins if that is 0 and returns 7 otherwise. -/
theorem ret_read_refuted : ¬ Statement ret_readImage := by
  have hr : (run o0 80 (entry ret_readSegs ret_readAddr ret_readRet sample)).status
      = .returned := by kernel_rfl
  have hv : (run o0 80 (entry ret_readSegs ret_readAddr ret_readRet sample)).reg 0 = 7 := by
    kernel_rfl
  refine refute (segs := ret_readSegs) (addr := ret_readAddr) (size := ret_readSize)
    ret_readRet sample (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨_, _, h, _⟩⟩
  · rw [hr] at h; cases h
  · rw [hv] at h; exact absurd h (by decide)

/-- `ret_write.s` returns 0, the sum of the empty slice, after storing 0 over its return
    address. -/
theorem ret_write_refuted : ¬ Statement ret_writeImage := by
  have ha : loadLE (entry ret_writeSegs ret_writeAddr ret_writeRet []).mem spAt 8
      = ret_writeRet := by kernel_rfl
  have hr : (run o0 80 (entry ret_writeSegs ret_writeAddr ret_writeRet [])).status
      = .returned := by kernel_rfl
  have hp : (run o0 80 (entry ret_writeSegs ret_writeAddr ret_writeRet [])).rip = 0 := by
    kernel_rfl
  refine refute (segs := ret_writeSegs) (addr := ret_writeAddr) (size := ret_writeSize)
    ret_writeRet [] (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨_, h, _⟩⟩
  · rw [hr] at h; cases h
  · rw [hp] at h
    exact absurd (h.trans ha) (by decide)

/-- The sum, but only for the call in `_start`: from any other call it returns 7. No one
    return address chosen by the statement would expose it. -/
theorem caller_refuted : ¬ Statement callerImage := by
  have hr : (run o0 80 (entry callerSegs callerAddr (callerRet + 5) sample)).status
      = .returned := by kernel_rfl
  have hv : (run o0 80 (entry callerSegs callerAddr (callerRet + 5) sample)).reg 0 = 7 := by
    kernel_rfl
  refine refute (segs := callerSegs) (addr := callerAddr) (size := callerSize) (callerRet + 5)
    sample (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨_, _, h, _⟩⟩
  · rw [hr] at h; cases h
  · rw [hv] at h; exact absurd h (by decide)

/-- The sum, returned with `rsp` and the registers as they should be, to another address. -/
theorem away_refuted : ¬ Statement awayImage := by
  have ha : loadLE (entry awaySegs awayAddr awayRet sample).mem spAt 8 = awayRet := by kernel_rfl
  have hr : (run o0 80 (entry awaySegs awayAddr awayRet sample)).status = .returned := by
    kernel_rfl
  have hne : ¬ (run o0 80 (entry awaySegs awayAddr awayRet sample)).rip = awayRet := by
    have : ((run o0 80 (entry awaySegs awayAddr awayRet sample)).rip == awayRet) = false := by
      kernel_rfl
    exact fun h => by rw [beq_iff_eq.mpr h] at this; cases this
  refine refute (segs := awaySegs) (addr := awayAddr) (size := awaySize) awayRet sample
    (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨_, h, _⟩⟩
  · rw [hr] at h; cases h
  · exact hne (h.trans ha)

/-- Told to return to `spin`, a loop in `_start`, it goes there without popping the address:
    control has left the function, though not by returning. -/
theorem leave_refuted : ¬ Statement leaveImage := by
  have hp : (run o0 80 (entry leaveSegs leaveAddr leaveSpin sample)).rip = leaveSpin := by
    kernel_rfl
  have hr : (run o0 80 (entry leaveSegs leaveAddr leaveSpin sample)).status = .running := by
    kernel_rfl
  refine refute (segs := leaveSegs) (addr := leaveAddr) (size := leaveSize) leaveSpin sample
    (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨_, h, _⟩ | ⟨h, _⟩⟩
  · rw [hp] at h; exact absurd h (by decide)
  · rw [hr] at h; cases h

/-! ### Memory it may not touch, and code it may not reach -/

/-- A run that faults from the call with return address `ra` refutes the statement. -/
theorem refute_fault {file : List Nat} {segs : List Segment} {addr size : Nat} (ra : Nat)
    (xs : List UInt32) (hl : loadSegs file = some segs)
    (hs : symbols file fnName = [(addr, size)]) (hn : xs.length < 1099511627776)
    (hf : (run o0 80 (entry segs addr ra xs)).status = .fault) : ¬ Statement file := by
  refine refute ra xs hl hs hn ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
  · rw [hf] at h; cases h
  · rw [hf] at h; cases h

/-- Reading one element past the slice: the bytes there may be unmapped. -/
theorem over_refuted : ¬ Statement overImage :=
  refute_fault (segs := overSegs) (addr := overAddr) (size := overSize) overRet sample
    (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)

/-- Writing into the slice, which may be read-only. -/
theorem write_slice_refuted : ¬ Statement write_sliceImage :=
  refute_fault (segs := write_sliceSegs) (addr := write_sliceAddr) (size := write_sliceSize)
    write_sliceRet sample (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)

/-- Writing above the return address, into the caller's frame. -/
theorem write_caller_refuted : ¬ Statement write_callerImage :=
  refute_fault (segs := write_callerSegs) (addr := write_callerAddr) (size := write_callerSize)
    write_callerRet sample (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)

/-- Writing into its own code. -/
theorem write_code_refuted : ¬ Statement write_codeImage :=
  refute_fault (segs := write_codeSegs) (addr := write_codeAddr) (size := write_codeSize)
    write_codeRet sample (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)

/-- Jumping into read-only data. -/
theorem jump_data_refuted : ¬ Statement jump_dataImage :=
  refute_fault (segs := jump_dataSegs) (addr := jump_dataAddr) (size := jump_dataSize)
    jump_dataRet sample (by kernel_rfl) (by kernel_rfl) (by decide) (by kernel_rfl)

/-- Jumping into the middle of an instruction: the machine runs what is there. -/
theorem jump_mid_refuted : ¬ Statement jump_midImage := by
  have hr : (run o0 80 (entry jump_midSegs jump_midAddr jump_midRet sample)).status
      = .returned := by kernel_rfl
  have hv : (run o0 80 (entry jump_midSegs jump_midAddr jump_midRet sample)).reg 0 = 7 := by
    kernel_rfl
  refine refute (segs := jump_midSegs) (addr := jump_midAddr) (size := jump_midSize) jump_midRet
    sample (by kernel_rfl) (by kernel_rfl) (by decide) ?_
  rintro ⟨_, ⟨h, _⟩ | ⟨_, _, h, _⟩⟩
  · rw [hr] at h; cases h
  · rw [hv] at h; exact absurd h (by decide)

/-! ## Files the loader refuses -/

/-- 32-bit class. -/
theorem refuse_class : loadSegs (sumImage.set 4 1) = none := by kernel_rfl
/-- The second segment moved onto the first one's page. -/
theorem refuse_shared_page : loadSegs (sumImage.set 137 16) = none := by kernel_rfl
/-- Text with bss. -/
theorem refuse_bss : loadSegs (sumImage.set 104 255) = none := by kernel_rfl
/-- Cut off before the text. -/
theorem refuse_short : loadSegs (sumImage.take 4000) = none := by kernel_rfl

end X64.M1.Test
