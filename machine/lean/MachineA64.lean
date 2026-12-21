/-
  machine/lean/MachineA64.lean
  Tactile Architectural AArch64 Semantics, Static RX Fetch, General Register-CFG
  `BytesMachineBridge`, Deterministic `Core₀` Model Link Builder, and `AsmFn` Wrapper.

  1. Pure memory-fetching architectural AArch64 semantics `a64MachineSem : Pcb.MachineSem`
     (fetches 32-bit instruction words ONLY from `s.mem` via `readLe32 s.mem s.pc`, NEVER
     from `img.segments`, so future JIT-generated code in `s.mem` executes identically),
     with exact NZCV flag computation, all 16 ARM64 branch condition codes, and
     `run_exe_a64_world_indep`.
  2. Static `RX` fetch lemma `a64Fetch_rx_eq_img` connecting `readLe32 s.mem` to
     `readLe32 cseg.bytes` under `Pcb.rxSegmentLoaded`.
  3. General, decidable, verified A64 register-CFG `BytesMachineBridge`:
     `A64BridgeWitness`, `a64BridgeCheck`, and `a64_bytes_machine_bridge` (proved once by
     strong induction on architectural step count `n`, valid for arbitrary CFGs including loops).
  4. General `Core₀` deterministic `core_eq_model` & `core_eq_safe` builder:
     `runCore_det`, `funHasNoCalls`, `subcallsReqCore_of_no_calls`,
     `core_eq_model_of_det`, and `core_eq_safe_of_det`.
  5. Human-readable typed end-to-end wrapper `A64`, `NamedImage`, `AsmFn`, and
     `asmFn_of_fn_certified`.

  Zero hardcoded function names, zero `sorry`, zero `axiom`, zero `Classical`,
  zero `partial`/`unsafe`, strictly `⊆ {propext, Quot.sound}`.
-/
import pcb.lean.Top
import machine.lean.MirA64

open Pcb

namespace Machine

noncomputable section

/-! ## 1. `Radix` Distinct-Key Lemmas, A64 Register/Flag Helpers & Condition Codes -/

private theorem a64NibbleCases (r : Nat) (hr : r < 16) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
  omega

/-- Depth-free distinct-key preservation for `Radix.putDepth`:
    whenever BOTH `idx < 16 ^ d` and `j < 16 ^ d` with `j ≠ idx`, writing `idx` at depth `d`
    never disturbs `j`, for ANY `t : Radix V` (no `BoundedDepth` assumption needed!). -/
theorem radix_get_putDepth_ne_lt {V : Type u} (d : Nat) (t : Radix V) (idx j : Nat) (v : V)
    (hIdx : idx < 16 ^ d) (hJ : j < 16 ^ d) (hne : j ≠ idx) :
    (t.putDepth d idx v).get j = t.get j := by
  induction d generalizing t idx j with
  | zero =>
    simp [Nat.pow_zero] at hIdx hJ
    exact absurd (hJ.trans hIdx.symm) hne
  | succ d ih =>
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    have hj : j % 16 < 16 := Nat.mod_lt j (by decide)
    have hqIdx : idx / 16 < 16 ^ d := by rw [Nat.pow_succ] at hIdx; omega
    have hqJ : j / 16 < 16 ^ d := by rw [Nat.pow_succ] at hJ; omega
    have hQuotNe (hMod : j % 16 = idx % 16) : j / 16 ≠ idx / 16 := by
      intro hDiv; apply hne
      have h1 := Nat.div_add_mod j 16
      have h2 := Nat.div_add_mod idx 16
      omega
    cases t with
    | empty =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr]
      split
      · next hjm =>
        rw [ih .empty (idx / 16) (j / 16) hqIdx hqJ (hQuotNe hjm)]
        rfl
      · rcases a64NibbleCases (j % 16) hj with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        · rw [h]; rfl
    | leaf v0 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr]
      have hLeafExpand :
          (Radix.leaf v0).get j =
            (@dispatch16 (Radix V) (j % 16) (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
              .empty .empty .empty .empty .empty .empty .empty .empty).get (j / 16) := by
        cases j with
        | zero => rfl
        | succ k =>
          have hjk : (k + 1) % 16 < 16 := Nat.mod_lt (k + 1) (by decide)
          rcases a64NibbleCases ((k + 1) % 16) hjk with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · rw [h]; simp only [dispatch16, dispatch4]
            have hqPos : (k + 1) / 16 > 0 := by omega
            cases hqq : (k + 1) / 16 with
            | zero => exfalso; omega
            | succ m => rfl
          all_goals rw [h]; rfl
      rw [hLeafExpand]
      split
      · next hjm =>
        rw [ih _ (idx / 16) (j / 16) hqIdx hqJ (hQuotNe hjm), hjm]
        rcases a64NibbleCases (idx % 16) hr with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        · rw [h]; rfl
      · rfl
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.putNode16_eq _ (idx % 16) (idx / 16) sz hr]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr, Radix.get_node_eq]
      split
      · next hjm =>
        rw [ih _ (idx / 16) (j / 16) hqIdx hqJ (hQuotNe hjm), hjm]
      · rfl

private theorem radix_get_ofListDepthAux_lt {V : Type u} (d : Nat) :
    ∀ (xs : List V) (i : Nat) (acc : Radix V),
      i + xs.length ≤ 16 ^ d →
      ∀ (j : Nat), j < i →
        (Radix.ofListDepthAux d xs i acc).get j = acc.get j
  | [], _, _, _, _, _ => rfl
  | x :: rest, i, acc, hBound, j, hLt => by
    change (Radix.ofListDepthAux d rest (i + 1) (acc.putDepth d i x)).get j = acc.get j
    have hBound' : (i + 1) + rest.length ≤ 16 ^ d := by simp at hBound; omega
    rw [radix_get_ofListDepthAux_lt d rest (i + 1) (acc.putDepth d i x) hBound' j (by omega)]
    exact radix_get_putDepth_ne_lt d acc i j x (by simp at hBound; omega) (by simp at hBound; omega) (by omega)

private theorem radix_get_ofListDepthAux_mem {V : Type u} (d : Nat) :
    ∀ (xs : List V) (i : Nat) (acc : Radix V),
      i + xs.length ≤ 16 ^ d →
      ∀ (k : Nat) (hk : k < xs.length),
        (Radix.ofListDepthAux d xs i acc).get (i + k) = some (xs[k])
  | [], _, _, _, _, hk => nomatch hk
  | x :: rest, i, acc, hBound, 0, _ => by
    change (Radix.ofListDepthAux d rest (i + 1) (acc.putDepth d i x)).get (i + 0) = some x
    have hBound' : (i + 1) + rest.length ≤ 16 ^ d := by simp at hBound; omega
    simp only [Nat.add_zero]
    rw [radix_get_ofListDepthAux_lt d rest (i + 1) (acc.putDepth d i x) hBound' i (by omega)]
    exact Radix.get_putDepth_self d acc i x (by simp at hBound; omega)
  | x :: rest, i, acc, hBound, k + 1, hk => by
    change (Radix.ofListDepthAux d rest (i + 1) (acc.putDepth d i x)).get (i + (k + 1)) = some (rest[k]'(Nat.lt_of_succ_lt_succ hk))
    have hBound' : (i + 1) + rest.length ≤ 16 ^ d := by simp at hBound; omega
    have hAssoc : i + (k + 1) = (i + 1) + k := by omega
    rw [hAssoc]
    exact radix_get_ofListDepthAux_mem d rest (i + 1) (acc.putDepth d i x) hBound' k (Nat.lt_of_succ_lt_succ hk)

theorem radix_get_ofListDepth {V : Type u} (d : Nat) (xs : List V)
    (hBound : xs.length ≤ 16 ^ d) (k : Nat) (hk : k < xs.length) :
    (Radix.ofListDepth d xs).get k = some (xs[k]) := by
  have h := radix_get_ofListDepthAux_mem d xs 0 .empty (by omega) k hk
  simpa [Radix.ofListDepth] using h

/-- Read A64 GPR `r` from `regs : Radix Nat` (`r = 31` = `xzr` always reads `0`). -/
@[inline] def a64RegGet (regs : Radix Nat) (r : Nat) : Nat :=
  if Nat.beq r 31 then 0
  else match regs.get r with
       | some v => v
       | none   => 0

/-- Write A64 GPR `r` in `regs : Radix Nat` (`r = 31` = `xzr` discards writes; depth `2` covers `0..255`). -/
@[inline] def a64RegSet (regs : Radix Nat) (r : Nat) (v : Nat) : Radix Nat :=
  if Nat.beq r 31 then regs
  else regs.putDepth 2 r v

/-- Write NZCV condition flags into architectural slots `A64_N..A64_V` (`33..36`). -/
@[inline] def a64SetFlags (regs : Radix Nat) (n z c v : Nat) : Radix Nat :=
  (((regs.putDepth 2 A64_N n).putDepth 2 A64_Z z).putDepth 2 A64_C c).putDepth 2 A64_V v

@[simp] theorem a64RegGet_xzr (regs : Radix Nat) : a64RegGet regs 31 = 0 := rfl
@[simp] theorem a64RegSet_xzr (regs : Radix Nat) (v : Nat) : a64RegSet regs 31 v = regs := rfl

theorem a64RegSet_get_self (regs : Radix Nat) {r : Nat} (v : Nat)
    (hNe31 : r ≠ 31) (hLt : r < 256) :
    (a64RegSet regs r v).get r = some v := by
  unfold a64RegSet
  have hBeq : Nat.beq r 31 = false := by
    cases h : Nat.beq r 31 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hNe31
  rw [hBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact Radix.get_putDepth_self 2 regs r v hLt

theorem a64RegSet_get_ne (regs : Radix Nat) {r j : Nat} (v : Nat)
    (hRLt : r < 256) (hJLt : j < 256) (hNe : j ≠ r) :
    (a64RegSet regs r v).get j = regs.get j := by
  unfold a64RegSet
  cases Nat.beq r 31 with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact radix_get_putDepth_ne_lt 2 regs r j v hRLt hJLt hNe

theorem a64SetFlags_get_gpr (regs : Radix Nat) {j : Nat} (n z c v : Nat) (hJLt : j < 33) :
    (a64SetFlags regs n z c v).get j = regs.get j := by
  unfold a64SetFlags
  rw [radix_get_putDepth_ne_lt 2 _ A64_V j v (by decide) (by omega) (by unfold A64_V; omega)]
  rw [radix_get_putDepth_ne_lt 2 _ A64_C j c (by decide) (by omega) (by unfold A64_C; omega)]
  rw [radix_get_putDepth_ne_lt 2 _ A64_Z j z (by decide) (by omega) (by unfold A64_Z; omega)]
  rw [radix_get_putDepth_ne_lt 2 _ A64_N j n (by decide) (by omega) (by unfold A64_N; omega)]

theorem a64SetFlags_get_N (regs : Radix Nat) (n z c v : Nat) :
    a64RegGet (a64SetFlags regs n z c v) A64_N = n := by
  unfold a64RegGet a64SetFlags
  have h1 : ((((regs.putDepth 2 A64_N n).putDepth 2 A64_Z z).putDepth 2 A64_C c).putDepth 2 A64_V v).get A64_N = some n := by
    rw [radix_get_putDepth_ne_lt 2 _ A64_V A64_N v (by decide) (by decide) (by decide)]
    rw [radix_get_putDepth_ne_lt 2 _ A64_C A64_N c (by decide) (by decide) (by decide)]
    rw [radix_get_putDepth_ne_lt 2 _ A64_Z A64_N z (by decide) (by decide) (by decide)]
    exact Radix.get_putDepth_self 2 regs A64_N n (by decide)
  rw [h1]; rfl

theorem a64SetFlags_get_Z (regs : Radix Nat) (n z c v : Nat) :
    a64RegGet (a64SetFlags regs n z c v) A64_Z = z := by
  unfold a64RegGet a64SetFlags
  have h1 : ((((regs.putDepth 2 A64_N n).putDepth 2 A64_Z z).putDepth 2 A64_C c).putDepth 2 A64_V v).get A64_Z = some z := by
    rw [radix_get_putDepth_ne_lt 2 _ A64_V A64_Z v (by decide) (by decide) (by decide)]
    rw [radix_get_putDepth_ne_lt 2 _ A64_C A64_Z c (by decide) (by decide) (by decide)]
    exact Radix.get_putDepth_self 2 _ A64_Z z (by decide)
  rw [h1]; rfl

theorem a64SetFlags_get_C (regs : Radix Nat) (n z c v : Nat) :
    a64RegGet (a64SetFlags regs n z c v) A64_C = c := by
  unfold a64RegGet a64SetFlags
  have h1 : ((((regs.putDepth 2 A64_N n).putDepth 2 A64_Z z).putDepth 2 A64_C c).putDepth 2 A64_V v).get A64_C = some c := by
    rw [radix_get_putDepth_ne_lt 2 _ A64_V A64_C v (by decide) (by decide) (by decide)]
    exact Radix.get_putDepth_self 2 _ A64_C c (by decide)
  rw [h1]; rfl

theorem a64SetFlags_get_V (regs : Radix Nat) (n z c v : Nat) :
    a64RegGet (a64SetFlags regs n z c v) A64_V = v := by
  unfold a64RegGet a64SetFlags
  have h1 : ((((regs.putDepth 2 A64_N n).putDepth 2 A64_Z z).putDepth 2 A64_C c).putDepth 2 A64_V v).get A64_V = some v :=
    Radix.get_putDepth_self 2 _ A64_V v (by decide)
  rw [h1]; rfl

theorem a64RegSet_preserves_flags (regs : Radix Nat) {r : Nat} (val : Nat) (hRLt : r < 33) :
    a64RegGet (a64RegSet regs r val) A64_N = a64RegGet regs A64_N ∧
    a64RegGet (a64RegSet regs r val) A64_Z = a64RegGet regs A64_Z ∧
    a64RegGet (a64RegSet regs r val) A64_C = a64RegGet regs A64_C ∧
    a64RegGet (a64RegSet regs r val) A64_V = a64RegGet regs A64_V := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold a64RegGet
    rw [a64RegSet_get_ne regs val (by omega) (by decide) (by simp only [A64_N, A64_Z, A64_C, A64_V]; omega)]

/-- Exact AArch64 subtraction result and `(N, Z, C, V)` flags for `x - y` at width `w`.
    ARM64 `SUBS` sets `C = 1` iff `y % m ≤ x % m` (NOT borrow, unsigned `≥`). -/
def a64SubFlags (w : W) (x y : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let m := w.modulus
  let h := w.half
  let a := x % m
  let b := y % m
  let res := (a + m - b) % m
  let na := Nat.ble h a
  let nb := Nat.ble h b
  let nr := Nat.ble h res
  let n := if nr then 1 else 0
  let z := if Nat.beq res 0 then 1 else 0
  let c := if Nat.ble b a then 1 else 0
  let v := if (na != nb) && (nr != na) then 1 else 0
  (res, n, z, c, v)

/-- Exact AArch64 addition result and `(N, Z, C, V)` flags for `x + y` at width `w`. -/
def a64AddFlags (w : W) (x y : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let m := w.modulus
  let h := w.half
  let a := x % m
  let b := y % m
  let res := (a + b) % m
  let na := Nat.ble h a
  let nb := Nat.ble h b
  let nr := Nat.ble h res
  let n := if nr then 1 else 0
  let z := if Nat.beq res 0 then 1 else 0
  let c := if Nat.ble m (a + b) then 1 else 0
  let v := if (na == nb) && (nr != na) then 1 else 0
  (res, n, z, c, v)

/-- Exact AArch64 4-bit condition-code evaluator over `N, Z, C, V` (`0` or `1`). -/
def evalA64Cond (cond : Nat) (n z c v : Nat) : Bool :=
  match cond with
  | 0  => Nat.beq z 1
  | 1  => Nat.beq z 0
  | 2  => Nat.beq c 1
  | 3  => Nat.beq c 0
  | 4  => Nat.beq n 1
  | 5  => Nat.beq n 0
  | 6  => Nat.beq v 1
  | 7  => Nat.beq v 0
  | 8  => Nat.beq c 1 && Nat.beq z 0
  | 9  => Nat.beq c 0 || Nat.beq z 1
  | 10 => Nat.beq n v
  | 11 => !(Nat.beq n v)
  | 12 => Nat.beq z 0 && Nat.beq n v
  | 13 => Nat.beq z 1 || !(Nat.beq n v)
  | 14 => true
  | 15 => true
  | _  => false

/-- Direct A64 condition code for `cmp rn, rm` (`rn - rm`) matching `evalCmp rel sg w rn rm`. -/
@[inline] def a64CmpCondDirect (rel : CmpRel) (sg : Sg) : Nat :=
  match rel, sg with
  | .Eq, _  => 0
  | .Ne, _  => 1
  | .Lt, .U => 3
  | .Le, .U => 9
  | .Lt, .S => 11
  | .Le, .S => 13

/-- Swapped A64 condition code for `cmp rn, rm` (`rn - rm`) matching `evalCmp rel sg w rm rn`. -/
@[inline] def a64CmpCondSwapped (rel : CmpRel) (sg : Sg) : Nat :=
  match rel, sg with
  | .Eq, _  => 0
  | .Ne, _  => 1
  | .Lt, .U => 8
  | .Le, .U => 2
  | .Lt, .S => 12
  | .Le, .S => 10

private theorem w_modulus_eq_two_half (w : W) : w.modulus = 2 * w.half ∧ 0 < w.half := by
  cases w <;> decide

private theorem sub_mod_eq {m a b : Nat} (ha : a < m) (hb : b < m) :
    (a + m - b) % m = if b ≤ a then a - b else a + m - b := by
  by_cases h : b ≤ a
  · simp only [h, ↓reduceIte]
    have hEq : a + m - b = (a - b) + m := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

private theorem shift_mod_eq {h a : Nat} (ha : a < 2 * h) :
    (a + h) % (2 * h) = if h ≤ a then a - h else a + h := by
  by_cases hle : h ≤ a
  · simp only [hle, ↓reduceIte]
    have hEq : a + h = (a - h) + 2 * h := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hle, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

private theorem nat_ble_true_of {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h
private theorem nat_ble_false_of {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
private theorem nat_beq_true_of {a b : Nat} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl _
private theorem nat_beq_false_of {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem sub_signed_z_eq {h a b : Nat} (ha : a < 2 * h) (hb : b < 2 * h) :
    Nat.beq ((a + 2 * h - b) % (2 * h)) 0 = Nat.beq ((a + h) % (2 * h)) ((b + h) % (2 * h)) := by
  rw [sub_mod_eq ha hb, shift_mod_eq ha, shift_mod_eq hb]
  by_cases hEq : a = b
  · subst hEq; simp [Nat.beq_refl]
  · rw [nat_beq_false_of (by split <;> omega), nat_beq_false_of (by split <;> split <;> omega)]

private theorem sub_signed_nv_eq {h a b : Nat} (ha : a < 2 * h) (hb : b < 2 * h) :
    let res := (a + 2 * h - b) % (2 * h)
    let na := Nat.ble h a
    let nb := Nat.ble h b
    let nr := Nat.ble h res
    let n := if nr then 1 else 0
    let v := if (na != nb) && (nr != na) then 1 else 0
    Nat.beq n v = Nat.ble ((b + h) % (2 * h)) ((a + h) % (2 * h)) := by
  dsimp only
  rw [sub_mod_eq ha hb, shift_mod_eq ha, shift_mod_eq hb]
  by_cases hha : h ≤ a <;> by_cases hhb : h ≤ b
  · -- both negative: `a - h` vs `b - h`, `na = true`, `nb = true`, `v = 0`
    rw [nat_ble_true_of hha, nat_ble_true_of hhb]
    simp only [hha, hhb, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte]
      rw [nat_ble_false_of (by omega : a - b < h), nat_ble_true_of (by omega : b - h ≤ a - h)]; rfl
    · simp only [hba, ↓reduceIte]
      rw [nat_ble_true_of (by omega : h ≤ a + 2 * h - b), nat_ble_false_of (by omega : a - h < b - h)]; rfl
  · -- `a` negative, `b` non-negative: `a - h < b + h`, `na = true`, `nb = false`, `v = !nr` -> `n ≠ v`
    rw [nat_ble_true_of hha, nat_ble_false_of (by omega : b < h)]
    simp only [hha, hhb, ↓reduceIte]
    rw [nat_ble_false_of (by omega : a - h < b + h)]
    cases Nat.ble h (if b ≤ a then a - b else a + 2 * h - b) <;> rfl
  · -- `a` non-negative, `b` negative: `b - h < a + h`, `na = false`, `nb = true`, `v = nr` -> `n = v`
    rw [nat_ble_false_of (by omega : a < h), nat_ble_true_of hhb]
    simp only [hha, hhb, ↓reduceIte]
    rw [nat_ble_true_of (by omega : b - h ≤ a + h)]
    cases Nat.ble h (if b ≤ a then a - b else a + 2 * h - b) <;> rfl
  · -- both non-negative: `a + h` vs `b + h`, `na = false`, `nb = false`, `v = 0`
    rw [nat_ble_false_of (by omega : a < h), nat_ble_false_of (by omega : b < h)]
    simp only [hha, hhb, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte]
      rw [nat_ble_false_of (by omega : a - b < h), nat_ble_true_of (by omega : b + h ≤ a + h)]; rfl
    · simp only [hba, ↓reduceIte]
      rw [nat_ble_true_of (by omega : h ≤ a + 2 * h - b), nat_ble_false_of (by omega : a + h < b + h)]; rfl

private theorem evalA64Cond_subFlags_core (rel : CmpRel) (sg : Sg) (w : W) (a b : Nat)
    (ha : a < w.modulus) (hb : b < w.modulus) :
    (let f := a64SubFlags w a b
     evalA64Cond (a64CmpCondDirect rel sg) f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 =
       evalCmp rel sg w a b) ∧
    (let f := a64SubFlags w a b
     evalA64Cond (a64CmpCondSwapped rel sg) f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 =
       evalCmp rel sg w b a) := by
  have ⟨hM, hH⟩ := w_modulus_eq_two_half w
  have haM : a % w.modulus = a := Nat.mod_eq_of_lt ha
  have hbM : b % w.modulus = b := Nat.mod_eq_of_lt hb
  dsimp only [a64SubFlags, a64CmpCondDirect, a64CmpCondSwapped, evalCmp]
  rw [haM, hbM]
  cases sg with
  | U =>
    rw [sub_mod_eq ha hb]
    rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
    · have hNotBa : ¬ (b ≤ a) := by omega
      simp only [hNotBa, ↓reduceIte, nat_ble_false_of hlt, nat_ble_true_of (Nat.le_of_lt hlt),
        nat_beq_false_of (by omega : a + w.modulus - b ≠ 0),
        nat_beq_false_of (by omega : a ≠ b), nat_beq_false_of (by omega : b ≠ a),
        natBlt_eq_true.mpr hlt, natBlt_eq_false.mpr (by omega : ¬ (b < a))]
      cases rel <;> exact ⟨rfl, rfl⟩
    · have hBa : a ≤ a := Nat.le_refl a
      simp only [hBa, ↓reduceIte, Nat.sub_self, Nat.beq_refl, nat_ble_true_of hBa,
        natBlt_eq_false.mpr (Nat.lt_irrefl a)]
      cases rel <;> exact ⟨rfl, rfl⟩
    · have hBa : b ≤ a := Nat.le_of_lt hgt
      simp only [hBa, ↓reduceIte, nat_ble_true_of hBa, nat_ble_false_of hgt,
        nat_beq_false_of (by omega : a - b ≠ 0),
        nat_beq_false_of (by omega : a ≠ b), nat_beq_false_of (by omega : b ≠ a),
        natBlt_eq_true.mpr hgt, natBlt_eq_false.mpr (by omega : ¬ (a < b))]
      cases rel <;> exact ⟨rfl, rfl⟩
  | S =>
    have hZ := sub_signed_z_eq (h := w.half) (a := a) (b := b) (by omega) (by omega)
    have hNV := sub_signed_nv_eq (h := w.half) (a := a) (b := b) (by omega) (by omega)
    rw [← hM] at hZ hNV
    generalize hsa : (a + w.half) % w.modulus = sa at hZ hNV ⊢
    generalize hsb : (b + w.half) % w.modulus = sb at hZ hNV ⊢
    have hBeqSym : Nat.beq sb sa = Nat.beq sa sb := by
      by_cases h : sa = sb
      · rw [nat_beq_true_of h, nat_beq_true_of h.symm]
      · rw [nat_beq_false_of h, nat_beq_false_of (Ne.symm h)]
    cases rel with
    | Eq =>
      dsimp only [evalA64Cond]
      rw [hZ, hBeqSym]; cases Nat.beq sa sb <;> exact ⟨rfl, rfl⟩
    | Ne =>
      dsimp only [evalA64Cond]
      rw [hZ, hBeqSym]; cases Nat.beq sa sb <;> exact ⟨rfl, rfl⟩
    | Lt =>
      dsimp only [evalA64Cond]
      rw [hZ, hNV]
      rcases Nat.lt_trichotomy sa sb with hlt | heq | hgt
      · rw [nat_beq_false_of (by omega : sa ≠ sb), nat_ble_false_of hlt,
            natBlt_eq_true.mpr hlt, natBlt_eq_false.mpr (by omega : ¬ (sb < sa))]
        exact ⟨rfl, rfl⟩
      · rw [nat_beq_true_of heq, nat_ble_true_of (by omega : sb ≤ sa),
            natBlt_eq_false.mpr (by omega : ¬ (sa < sb)), natBlt_eq_false.mpr (by omega : ¬ (sb < sa))]
        exact ⟨rfl, rfl⟩
      · rw [nat_beq_false_of (by omega : sa ≠ sb), nat_ble_true_of (Nat.le_of_lt hgt),
            natBlt_eq_false.mpr (by omega : ¬ (sa < sb)), natBlt_eq_true.mpr hgt]
        exact ⟨rfl, rfl⟩
    | Le =>
      dsimp only [evalA64Cond]
      rw [hZ, hNV]
      rcases Nat.lt_trichotomy sa sb with hlt | heq | hgt
      · rw [nat_beq_false_of (by omega : sa ≠ sb), nat_ble_false_of hlt,
            nat_ble_true_of (Nat.le_of_lt hlt)]
        exact ⟨rfl, rfl⟩
      · rw [nat_beq_true_of heq, nat_ble_true_of (by omega : sb ≤ sa),
            nat_ble_true_of (by omega : sa ≤ sb)]
        exact ⟨rfl, rfl⟩
      · rw [nat_beq_false_of (by omega : sa ≠ sb), nat_ble_true_of (Nat.le_of_lt hgt),
            nat_ble_false_of hgt]
        exact ⟨rfl, rfl⟩

/-- Soundness of A64 `SUBS` flags against `Pcb.evalCmp` in direct operand order (`rn op rm`). -/
theorem evalA64Cond_subFlags_direct (rel : CmpRel) (sg : Sg) (w : W) (x y : Nat) :
    let f := a64SubFlags w x y
    evalA64Cond (a64CmpCondDirect rel sg) f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 =
      evalCmp rel sg w x y := by
  have ⟨hM, hH⟩ := w_modulus_eq_two_half w
  have ha : x % w.modulus < w.modulus := Nat.mod_lt x (by omega)
  have hb : y % w.modulus < w.modulus := Nat.mod_lt y (by omega)
  have hCore := (evalA64Cond_subFlags_core rel sg w (x % w.modulus) (y % w.modulus) ha hb).1
  simpa only [a64SubFlags, evalCmp, Nat.mod_mod] using hCore

/-- Soundness of A64 `SUBS` flags against `Pcb.evalCmp` in swapped operand order (`rm op rn`). -/
theorem evalA64Cond_subFlags_swapped (rel : CmpRel) (sg : Sg) (w : W) (x y : Nat) :
    let f := a64SubFlags w x y
    evalA64Cond (a64CmpCondSwapped rel sg) f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 =
      evalCmp rel sg w y x := by
  have ⟨hM, hH⟩ := w_modulus_eq_two_half w
  have ha : x % w.modulus < w.modulus := Nat.mod_lt x (by omega)
  have hb : y % w.modulus < w.modulus := Nat.mod_lt y (by omega)
  have hCore := (evalA64Cond_subFlags_core rel sg w (x % w.modulus) (y % w.modulus) ha hb).2
  simpa only [a64SubFlags, evalCmp, Nat.mod_mod] using hCore

/-- Predicate asserting that all four NZCV flag pseudo-registers hold canonical bits (`0` or `1`). -/
@[inline] def a64FlagsValid (regs : Radix Nat) : Prop :=
  a64RegGet regs A64_N ≤ 1 ∧ a64RegGet regs A64_Z ≤ 1 ∧
  a64RegGet regs A64_C ≤ 1 ∧ a64RegGet regs A64_V ≤ 1

private theorem a64SubFlags_valid (w : W) (x y : Nat) :
    let f := a64SubFlags w x y
    f.2.1 ≤ 1 ∧ f.2.2.1 ≤ 1 ∧ f.2.2.2.1 ≤ 1 ∧ f.2.2.2.2 ≤ 1 := by
  dsimp only [a64SubFlags]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (split <;> omega)

private theorem evalA64Cond_xor_one (cc n z c v : Nat)
    (hCc : cc < 14) (hn : n ≤ 1) (hz : z ≤ 1) (hc : c ≤ 1) (hv : v ≤ 1) :
    evalA64Cond (Nat.xor cc 1) n z c v = !(evalA64Cond cc n z c v) := by
  have hBit : ∀ k, k ≤ 1 → k = 0 ∨ k = 1 := fun k hk => by omega
  match cc, hCc with
  | 0, _ | 1, _ => rcases hBit z hz with rfl | rfl <;> rfl
  | 2, _ | 3, _ => rcases hBit c hc with rfl | rfl <;> rfl
  | 4, _ | 5, _ => rcases hBit n hn with rfl | rfl <;> rfl
  | 6, _ | 7, _ => rcases hBit v hv with rfl | rfl <;> rfl
  | 8, _ | 9, _ => rcases hBit c hc with rfl | rfl <;> rcases hBit z hz with rfl | rfl <;> rfl
  | 10, _ | 11, _ => rcases hBit n hn with rfl | rfl <;> rcases hBit v hv with rfl | rfl <;> rfl
  | 12, _ | 13, _ => rcases hBit z hz with rfl | rfl <;> rcases hBit n hn with rfl | rfl <;> rcases hBit v hv with rfl | rfl <;> rfl

private theorem nat_xor_one_lt_14 {cc : Nat} (h : cc < 14) : Nat.xor cc 1 < 14 := by
  match cc, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => decide

private theorem nat_xor_one_invol {cc : Nat} (h : cc < 14) : Nat.xor (Nat.xor cc 1) 1 = cc := by
  match cc, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl

/-! ## 2. Pure Memory-Fetching Architectural A64 Semantics (`a64MachineSem`) -/

/-- Compute A64 PC-relative branch target `pc + relWords * 4` (`none` if negative). -/
@[inline] def a64BranchTarget (pc : Nat) (relWords : Int) : Option Nat :=
  let tgt : Int := (pc : Int) + relWords * 4
  if 0 ≤ tgt then some tgt.toNat else none

/-- Guard-page overlap test on `ExeState`: `true` iff `[addr, addr + sz)` overlaps
    `[s.guardBase, s.guardBase + s.guardLen)`. -/
@[inline] def exeInGuard (s : ExeState) (addr sz : Nat) : Bool :=
  natBlt 0 sz && natBlt 0 s.guardLen &&
  natBlt addr (s.guardBase + s.guardLen) &&
  natBlt s.guardBase (addr + sz)

/-- Read GPR `r` or `s.sp` when `r = 31` (used by `AddImm`/`SubImm`/`Ldr*`/`Str*`). -/
@[inline] def a64RegOrSpGet (s : ExeState) (r : Nat) : Nat :=
  if Nat.beq r 31 then s.sp else a64RegGet s.regs r

/-- Write GPR `r` or `s.sp` when `r = 31` (used by non-flag-setting `AddImm`/`SubImm`). -/
@[inline] def a64SetRegOrSp (s : ExeState) (r : Nat) (v : Nat) : ExeState :=
  if Nat.beq r 31 then { s with sp := v }
  else { s with regs := s.regs.putDepth 2 r v }

/-- Linux and macOS enable EL0 SP alignment checking: a load or store based on `sp` faults
    unless `sp % 16 = 0`. -/
@[inline] def a64SpMisaligned (s : ExeState) (rn : Nat) : Bool :=
  Nat.beq rn 31 && !(Nat.beq (s.sp % 16) 0)

/-- A store to `[addr, addr + sz)` is modelled only inside the stack
    `[stackBase, stackBase + stackLen)`.  `load` maps the code segment alone, below the guard, and
    `ExeState` records no writable mapping elsewhere, so every other store faults. -/
@[inline] def exeStackWritable (s : ExeState) (addr sz : Nat) : Bool :=
  Nat.ble s.stackBase addr && Nat.ble (addr + sz) (s.stackBase + s.stackLen)

/-- Write one byte into a `ByteMap` (on `.bytes` uses fixed-depth `Radix.putDepth`). -/
def byteMapPutByte (m : ByteMap) (addr : Nat) (b : UInt8) : ByteMap :=
  match m with
  | .bytes r => .bytes (r.putDepth (Radix.depthFor (addr + 1)) addr b)
  | .words ws =>
    let wIdx := addr / 4
    let sh := (addr % 4) * 8
    let oldW := match ws.get wIdx with | some w => w | none => 0
    let mask := Nat.shiftLeft 255 sh
    let cleared := oldW - Nat.land oldW mask
    let newW := Nat.lor cleared (Nat.shiftLeft b.toNat sh)
    .words (ws.putDepth (Radix.depthFor (wIdx + 1)) wIdx newW)
  | .chunks16 cs =>
    let cIdx := addr / 64
    let sh := (addr % 64) * 8
    let oldC := match cs.get cIdx with | some c => c | none => 0
    let mask := Nat.shiftLeft 255 sh
    let cleared := oldC - Nat.land oldC mask
    let newC := Nat.lor cleared (Nat.shiftLeft b.toNat sh)
    .chunks16 (cs.putDepth (Radix.depthFor (cIdx + 1)) cIdx newC)

/-- Write a little-endian word of width `w` into `ByteMap` at `addr`. -/
def writeWordBytes (m : ByteMap) (addr : Nat) (w : W) (v : Nat) : ByteMap :=
  let b0 := UInt8.ofNat (Nat.land v 255)
  match w with
  | .W8 => byteMapPutByte m addr b0
  | .W16 =>
    let m1 := byteMapPutByte m addr b0
    byteMapPutByte m1 (addr + 1) (UInt8.ofNat (Nat.land (Nat.shiftRight v 8) 255))
  | .W32 =>
    let m1 := byteMapPutByte m addr b0
    let m2 := byteMapPutByte m1 (addr + 1) (UInt8.ofNat (Nat.land (Nat.shiftRight v 8) 255))
    let m3 := byteMapPutByte m2 (addr + 2) (UInt8.ofNat (Nat.land (Nat.shiftRight v 16) 255))
    byteMapPutByte m3 (addr + 3) (UInt8.ofNat (Nat.land (Nat.shiftRight v 24) 255))
  | .W64 =>
    let m1 := byteMapPutByte m addr b0
    let m2 := byteMapPutByte m1 (addr + 1) (UInt8.ofNat (Nat.land (Nat.shiftRight v 8) 255))
    let m3 := byteMapPutByte m2 (addr + 2) (UInt8.ofNat (Nat.land (Nat.shiftRight v 16) 255))
    let m4 := byteMapPutByte m3 (addr + 3) (UInt8.ofNat (Nat.land (Nat.shiftRight v 24) 255))
    let m5 := byteMapPutByte m4 (addr + 4) (UInt8.ofNat (Nat.land (Nat.shiftRight v 32) 255))
    let m6 := byteMapPutByte m5 (addr + 5) (UInt8.ofNat (Nat.land (Nat.shiftRight v 40) 255))
    let m7 := byteMapPutByte m6 (addr + 6) (UInt8.ofNat (Nat.land (Nat.shiftRight v 48) 255))
    byteMapPutByte m7 (addr + 7) (UInt8.ofNat (Nat.land (Nat.shiftRight v 56) 255))

/-- Architectural single-step semantics for one decoded `A64Insn` on `ExeState`. -/
def a64StepInsn (s : ExeState) (insn : A64Insn) : ExeState :=
  match insn with
  | .Nop =>
    { s with pc := s.pc + 4 }
  | .Ret =>
    let lr := a64RegGet s.regs A64_LR
    if Nat.beq lr 0 then { s with pc := 0, status := .Returned }
    else if Nat.beq (lr % 4) 0 then { s with pc := lr }
    else { s with status := .Fault }
  | .Svc _ =>
    { s with status := .Fault }
  | .Brk imm16 =>
    { s with status := .Trapped (UInt64.ofNat s.pc) (UInt16.ofNat imm16) (UInt64.ofNat (a64RegGet s.regs 0)) }
  | .B relWords =>
    match a64BranchTarget s.pc relWords with
    | some tgt => { s with pc := tgt }
    | none     => { s with status := .Fault }
  | .Bl relWords =>
    match a64BranchTarget s.pc relWords with
    | some tgt => { s with regs := a64RegSet s.regs A64_LR (s.pc + 4), pc := tgt }
    | none     => { s with status := .Fault }
  | .Blr rn =>
    let tgt := a64RegGet s.regs rn
    if Nat.beq (tgt % 4) 0 then { s with regs := a64RegSet s.regs A64_LR (s.pc + 4), pc := tgt }
    else { s with status := .Fault }
  | .BCond cond relWords =>
    let n := a64RegGet s.regs A64_N
    let z := a64RegGet s.regs A64_Z
    let c := a64RegGet s.regs A64_C
    let v := a64RegGet s.regs A64_V
    if evalA64Cond cond n z c v then
      match a64BranchTarget s.pc relWords with
      | some tgt => { s with pc := tgt }
      | none     => { s with status := .Fault }
    else
      { s with pc := s.pc + 4 }
  | .Cbz w rt relWords =>
    if Nat.beq (a64RegGet s.regs rt % w.modulus) 0 then
      match a64BranchTarget s.pc relWords with
      | some tgt => { s with pc := tgt }
      | none     => { s with status := .Fault }
    else
      { s with pc := s.pc + 4 }
  | .Cbnz w rt relWords =>
    if !(Nat.beq (a64RegGet s.regs rt % w.modulus) 0) then
      match a64BranchTarget s.pc relWords with
      | some tgt => { s with pc := tgt }
      | none     => { s with status := .Fault }
    else
      { s with pc := s.pc + 4 }
  | .AddImm w rd rn imm12 sh12 =>
    let eff := if sh12 then Nat.shiftLeft imm12 12 else imm12
    let res := ((a64RegOrSpGet s rn % w.modulus) + (eff % w.modulus)) % w.modulus
    let s1 := a64SetRegOrSp s rd res
    { s1 with pc := s.pc + 4 }
  | .AddsImm w rd rn imm12 sh12 =>
    let eff := if sh12 then Nat.shiftLeft imm12 12 else imm12
    let (res, n, z, c, v) := a64AddFlags w (a64RegOrSpGet s rn) eff
    { s with regs := a64SetFlags (a64RegSet s.regs rd res) n z c v, pc := s.pc + 4 }
  | .SubImm w rd rn imm12 sh12 =>
    let eff := if sh12 then Nat.shiftLeft imm12 12 else imm12
    let a := a64RegOrSpGet s rn % w.modulus
    let b := eff % w.modulus
    let res := (a + w.modulus - b) % w.modulus
    let s1 := a64SetRegOrSp s rd res
    { s1 with pc := s.pc + 4 }
  | .SubsImm w rd rn imm12 sh12 =>
    let eff := if sh12 then Nat.shiftLeft imm12 12 else imm12
    let (res, n, z, c, v) := a64SubFlags w (a64RegOrSpGet s rn) eff
    { s with regs := a64SetFlags (a64RegSet s.regs rd res) n z c v, pc := s.pc + 4 }
  | .LdrUoff w rt rn byteOff =>
    let addr := a64RegOrSpGet s rn + byteOff
    if a64SpMisaligned s rn then { s with status := .Fault }
    else if exeInGuard s addr w.byteSize then { s with status := .Exhausted }
    else
      match readWordBytes s.mem addr w with
      | none   => { s with status := .Fault }
      | some v => { s with regs := a64RegSet s.regs rt (v % w.modulus), pc := s.pc + 4 }
  | .StrUoff w rt rn byteOff =>
    let addr := a64RegOrSpGet s rn + byteOff
    if a64SpMisaligned s rn then { s with status := .Fault }
    else if exeInGuard s addr w.byteSize then { s with status := .Exhausted }
    else if exeStackWritable s addr w.byteSize then
      { s with mem := writeWordBytes s.mem addr w (a64RegGet s.regs rt), pc := s.pc + 4 }
    else { s with status := .Fault }
  | .LdrReg w rt rn rm scaled =>
    let sh := if scaled then (match w with | .W64 => 3 | .W32 => 2 | .W16 => 1 | .W8 => 0) else 0
    let addr := a64RegOrSpGet s rn + Nat.shiftLeft (a64RegGet s.regs rm) sh
    if a64SpMisaligned s rn then { s with status := .Fault }
    else if exeInGuard s addr w.byteSize then { s with status := .Exhausted }
    else
      match readWordBytes s.mem addr w with
      | none   => { s with status := .Fault }
      | some v => { s with regs := a64RegSet s.regs rt (v % w.modulus), pc := s.pc + 4 }
  | .StrReg w rt rn rm scaled =>
    let sh := if scaled then (match w with | .W64 => 3 | .W32 => 2 | .W16 => 1 | .W8 => 0) else 0
    let addr := a64RegOrSpGet s rn + Nat.shiftLeft (a64RegGet s.regs rm) sh
    if a64SpMisaligned s rn then { s with status := .Fault }
    else if exeInGuard s addr w.byteSize then { s with status := .Exhausted }
    else if exeStackWritable s addr w.byteSize then
      { s with mem := writeWordBytes s.mem addr w (a64RegGet s.regs rt), pc := s.pc + 4 }
    else { s with status := .Fault }
  | .Stp w rt1 rt2 rn imm7 mode =>
    let step : Int := (w.byteSize : Int)
    let offBytes : Int := imm7 * step
    let base : Nat := a64RegOrSpGet s rn
    let addrInt : Int := match mode with | 2 => (base : Int) | _ => (base : Int) + offBytes
    let wbInt : Int := (base : Int) + offBytes
    if addrInt < 0 || (!Nat.beq mode 0 && wbInt < 0) then { s with status := .Fault }
    else
      let addr := addrInt.toNat
      if a64SpMisaligned s rn then { s with status := .Fault }
      else if exeInGuard s addr (w.byteSize * 2) then { s with status := .Exhausted }
      else if exeStackWritable s addr (w.byteSize * 2) then
        let m1 := writeWordBytes s.mem addr w (a64RegGet s.regs rt1)
        let m2 := writeWordBytes m1 (addr + w.byteSize) w (a64RegGet s.regs rt2)
        let s1 := { s with mem := m2 }
        let s2 := if Nat.beq mode 0 then s1 else a64SetRegOrSp s1 rn (wbInt.toNat % W.W64.modulus)
        { s2 with pc := s.pc + 4 }
      else { s with status := .Fault }
  | .Ldp w rt1 rt2 rn imm7 mode =>
    let step : Int := (w.byteSize : Int)
    let offBytes : Int := imm7 * step
    let base : Nat := a64RegOrSpGet s rn
    let addrInt : Int := match mode with | 2 => (base : Int) | _ => (base : Int) + offBytes
    let wbInt : Int := (base : Int) + offBytes
    if addrInt < 0 || (!Nat.beq mode 0 && wbInt < 0) then { s with status := .Fault }
    else
      let addr := addrInt.toNat
      if a64SpMisaligned s rn then { s with status := .Fault }
      else if exeInGuard s addr (w.byteSize * 2) then { s with status := .Exhausted }
      else
        match readWordBytes s.mem addr w, readWordBytes s.mem (addr + w.byteSize) w with
        | some v1, some v2 =>
          let r1 := a64RegSet s.regs rt1 (v1 % w.modulus)
          let r2 := a64RegSet r1 rt2 (v2 % w.modulus)
          let s1 := { s with regs := r2 }
          let s2 := if Nat.beq mode 0 then s1 else a64SetRegOrSp s1 rn (wbInt.toNat % W.W64.modulus)
          { s2 with pc := s.pc + 4 }
        | _, _ => { s with status := .Fault }
  | .AluReg w op rd rn rm =>
    let a := a64RegGet s.regs rn % w.modulus
    let b := a64RegGet s.regs rm % w.modulus
    let res := match evalWrapBin op w (.ArithWrap op .U w) a b with
      | some v => v % w.modulus
      | none   => 0
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .AluRegShifted w op setFlags rd rn rm shift imm6 =>
    let a := a64RegGet s.regs rn % w.modulus
    let bRaw := a64RegGet s.regs rm % w.modulus
    let b := match shift with
      | 0 => (Nat.shiftLeft bRaw imm6) % w.modulus
      | 1 => Nat.shiftRight bRaw imm6
      | _ => evalShr true w bRaw imm6
    match op with
    | .Add =>
      if setFlags then
        let (res, n, z, c, v) := a64AddFlags w a b
        { s with regs := a64SetFlags (a64RegSet s.regs rd res) n z c v, pc := s.pc + 4 }
      else
        { s with regs := a64RegSet s.regs rd ((a + b) % w.modulus), pc := s.pc + 4 }
    | .Sub =>
      if setFlags then
        let (res, n, z, c, v) := a64SubFlags w a b
        { s with regs := a64SetFlags (a64RegSet s.regs rd res) n z c v, pc := s.pc + 4 }
      else
        { s with regs := a64RegSet s.regs rd ((a + w.modulus - b) % w.modulus), pc := s.pc + 4 }
    | _ =>
      let res := match evalWrapBin op w (.ArithWrap op .U w) a b with
        | some v => v % w.modulus
        | none   => 0
      { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .AddsReg w rd rn rm =>
    let (res, n, z, c, v) := a64AddFlags w (a64RegGet s.regs rn) (a64RegGet s.regs rm)
    { s with regs := a64SetFlags (a64RegSet s.regs rd res) n z c v, pc := s.pc + 4 }
  | .SubsReg w rd rn rm =>
    let (res, n, z, c, v) := a64SubFlags w (a64RegGet s.regs rn) (a64RegGet s.regs rm)
    { s with regs := a64SetFlags (a64RegSet s.regs rd res) n z c v, pc := s.pc + 4 }
  | .Csel w cond rd rn rm =>
    let n := a64RegGet s.regs A64_N
    let z := a64RegGet s.regs A64_Z
    let c := a64RegGet s.regs A64_C
    let v := a64RegGet s.regs A64_V
    let chosen := if evalA64Cond cond n z c v then a64RegGet s.regs rn else a64RegGet s.regs rm
    { s with regs := a64RegSet s.regs rd (chosen % w.modulus), pc := s.pc + 4 }
  | .Csinc w cond rd rn rm =>
    let n := a64RegGet s.regs A64_N
    let z := a64RegGet s.regs A64_Z
    let c := a64RegGet s.regs A64_C
    let v := a64RegGet s.regs A64_V
    let res :=
      if evalA64Cond cond n z c v then a64RegGet s.regs rn % w.modulus
      else (a64RegGet s.regs rm + 1) % w.modulus
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .Movz w rd imm16 shift =>
    let res := (Nat.shiftLeft imm16 shift) % w.modulus
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .Movk w rd imm16 shift =>
    let old := a64RegGet s.regs rd % w.modulus
    let mask := Nat.shiftLeft 0xffff shift
    let cleared := Nat.xor old (Nat.land old mask)
    let res := Nat.lor cleared (Nat.shiftLeft (Nat.land imm16 0xffff) shift) % w.modulus
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .Madd w rd rn rm ra =>
    let a := a64RegGet s.regs ra % w.modulus
    let b := a64RegGet s.regs rn % w.modulus
    let c := a64RegGet s.regs rm % w.modulus
    let res := (a + (b * c) % w.modulus) % w.modulus
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .Msub w rd rn rm ra =>
    let a := a64RegGet s.regs ra % w.modulus
    let b := a64RegGet s.regs rn % w.modulus
    let c := a64RegGet s.regs rm % w.modulus
    let res := (a + w.modulus - (b * c) % w.modulus) % w.modulus
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .Udiv w rd rn rm =>
    let a := a64RegGet s.regs rn % w.modulus
    let b := a64RegGet s.regs rm % w.modulus
    let res := if Nat.beq b 0 then 0 else a / b
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .Ubfm w rd rn immr imms =>
    let src := a64RegGet s.regs rn % w.modulus
    let res :=
      if Nat.ble immr imms then
        Nat.land (Nat.shiftRight src immr) (bitsMask (imms - immr + 1)) % w.modulus
      else
        Nat.shiftLeft (Nat.land src (bitsMask (imms + 1))) (w.bits - immr) % w.modulus
    { s with regs := a64RegSet s.regs rd res, pc := s.pc + 4 }
  | .Lslv w rd rn rm =>
    let a := a64RegGet s.regs rn % w.modulus
    let sh := a64RegGet s.regs rm % w.bits
    { s with regs := a64RegSet s.regs rd ((Nat.shiftLeft a sh) % w.modulus), pc := s.pc + 4 }
  | .Lsrv w rd rn rm =>
    let a := a64RegGet s.regs rn % w.modulus
    let sh := a64RegGet s.regs rm % w.bits
    { s with regs := a64RegSet s.regs rd (Nat.shiftRight a sh), pc := s.pc + 4 }
  | .ExtWord w code rd rn rm =>
    if Nat.beq code 4 then
      { s with regs := a64RegSet s.regs rd (k_clz_nat w (a64RegGet s.regs rn) % w.modulus), pc := s.pc + 4 }
    else if Nat.beq code 0 then
      { s with regs := a64RegSet s.regs rd (k_rbit_nat w (a64RegGet s.regs rn) % w.modulus), pc := s.pc + 4 }
    else if Nat.beq code 3 then
      let res := Nat.land (a64RegGet s.regs rn % w.modulus) (a64RegGet s.regs rm % w.modulus)
      let n := if Nat.ble w.half res then 1 else 0
      let z := if Nat.beq res 0 then 1 else 0
      { s with regs := a64SetFlags (a64RegSet s.regs rd res) n z 0 0, pc := s.pc + 4 }
    else
      { s with status := .Fault }

/-- Fetch a 32-bit little-endian A64 instruction word exclusively from machine memory `mem`. -/
@[inline] def a64FetchWord (mem : ByteMap) (pc : Nat) : Option Nat :=
  readLe32 mem pc

/-- **Memory-Fetching Architectural AArch64 Machine Semantics (`a64MachineSem`)**:
    Fetches instructions ONLY from `s.mem` at `s.pc` (NEVER from `img.segments`),
    supporting both static RX code and future dynamically emitted JIT code under one semantics. -/
def a64MachineSem : Pcb.MachineSem where
  step := fun _img _w s =>
    match a64FetchWord s.mem s.pc with
    | none => { s with status := .Fault }
    | some w =>
      match a64DecodeWord w with
      | none => { s with status := .Fault }
      | some insn => a64StepInsn s insn

/-- `a64MachineSem` is completely independent of `img` and `w` (pure memory-fetching). -/
theorem run_exe_a64_world_indep (img1 img2 : Image) (s0 : ExeState) (w1 w2 : ExeWorld) (n : Nat) :
    run_exe a64MachineSem img1 s0 w1 n = run_exe a64MachineSem img2 s0 w2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold run_exe
    rw [ih]
    rfl

theorem run_exe_add (M : MachineSem) (img : Image) (s0 : ExeState) (w : ExeWorld) (m n : Nat) :
    run_exe M img s0 w (m + n) = run_exe M img (run_exe M img s0 w m) w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change run_exe M img s0 w ((m + k) + 1) = _
    unfold run_exe
    rw [ih]

theorem run_exe_one (M : MachineSem) (img : Image) (s : ExeState) (w : ExeWorld)
    (hRun : s.status = .Running) :
    run_exe M img s w 1 = M.step img w s := by
  simp only [run_exe, hRun]

theorem run_exe_stopped (M : MachineSem) (img : Image) (s : ExeState) (w : ExeWorld)
    (hNotRun : s.status ≠ .Running) (n : Nat) :
    run_exe M img s w n = s := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold run_exe
    rw [ih]
    dsimp only
    cases hSt : s.status with
    | Running => exact absurd hSt hNotRun
    | Exhausted | Fault | Exited _ | Returned | Trapped _ _ _ => rfl

/-! ## 3. Static `RX` Fetch Lemma (`a64Fetch_rx_eq_img`) -/

/-- When `RX` segment `cseg` is loaded into `mem` at slide `slideBytes`, fetching the 32-bit
    instruction word at `cseg.vaddr + slideBytes + off` from `mem` equals reading `cseg.bytes` at `off`. -/
theorem a64Fetch_rx_eq_img {mem : ByteMap} {cseg : Segment} {slideBytes off : Nat}
    (hRx : Pcb.rxSegmentLoaded mem cseg slideBytes)
    (hBounds : off + 4 ≤ cseg.filesz) :
    a64FetchWord mem (cseg.vaddr + slideBytes + off) = Pcb.readLe32 cseg.bytes off := by
  unfold a64FetchWord
  rw [readLe32_eq_bytes, readLe32_eq_bytes]
  have h0 : mem.get (cseg.vaddr + slideBytes + off) = cseg.bytes.get off :=
    hRx off (by omega)
  have h1 : mem.get (cseg.vaddr + slideBytes + off + 1) = cseg.bytes.get (off + 1) := by
    have hEq : cseg.vaddr + slideBytes + off + 1 = cseg.vaddr + slideBytes + (off + 1) := by omega
    rw [hEq]; exact hRx (off + 1) (by omega)
  have h2 : mem.get (cseg.vaddr + slideBytes + off + 2) = cseg.bytes.get (off + 2) := by
    have hEq : cseg.vaddr + slideBytes + off + 2 = cseg.vaddr + slideBytes + (off + 2) := by omega
    rw [hEq]; exact hRx (off + 2) (by omega)
  have h3 : mem.get (cseg.vaddr + slideBytes + off + 3) = cseg.bytes.get (off + 3) := by
    have hEq : cseg.vaddr + slideBytes + off + 3 = cseg.vaddr + slideBytes + (off + 3) := by omega
    rw [hEq]; exact hRx (off + 3) (by omega)
  rw [h0, h1, h2, h3]

/-! ## 3.5. `&[u32]` Slice Memory Representation (`sliceU32Loaded`, `sliceU32ToValRadix`) -/

/-- Memory predicate asserting that a contiguous `xs.length`-element little-endian `UInt32` slice
    is mapped in `mem` at `[ptr, ptr + 4 * xs.length)` without 64-bit address wraparound. -/
def sliceU32Loaded (mem : Pcb.ByteMap) (ptr : Nat) (xs : List UInt32) : Prop :=
  ptr + 4 * xs.length < Pcb.W.W64.modulus ∧
  ∀ (i : Nat) (hi : i < xs.length),
    Pcb.readLe32 mem (ptr + 4 * i) = some (xs.get ⟨i, hi⟩).toNat

/-- Canonical `Core₀` `ValRadix` encoding of `xs : List UInt32` (`Val.Word .W32 u.toNat` per element). -/
def sliceU32ToValRadix (xs : List UInt32) : Pcb.ValRadix :=
  ValRadix.ofRadix (Radix.ofList (xs.map (fun u => Val.Word .W32 u.toNat)))

/-- Canonical `Core₀` `Val` encoding of a `&[u32]` slice. -/
def sliceU32ToVal (xs : List UInt32) : Pcb.Val :=
  .Arr (sliceU32ToValRadix xs)

private def radixSizeValid {V : Type u} : Radix V → Prop
  | .empty => True
  | .leaf _ => True
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    sz = (((c0.size + c1.size) + (c2.size + c3.size)) +
          ((c4.size + c5.size) + (c6.size + c7.size)) +
          (((c8.size + c9.size) + (c10.size + c11.size)) +
           ((c12.size + c13.size) + (c14.size + c15.size)))) ∧
    radixSizeValid c0 ∧ radixSizeValid c1 ∧ radixSizeValid c2 ∧ radixSizeValid c3 ∧
    radixSizeValid c4 ∧ radixSizeValid c5 ∧ radixSizeValid c6 ∧ radixSizeValid c7 ∧
    radixSizeValid c8 ∧ radixSizeValid c9 ∧ radixSizeValid c10 ∧ radixSizeValid c11 ∧
    radixSizeValid c12 ∧ radixSizeValid c13 ∧ radixSizeValid c14 ∧ radixSizeValid c15

private theorem radix_size_replaceChild16Sz {V : Type u} (r sz : Nat) (hr : r < 16)
    (newC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) :
    (replaceChild16Sz r sz newC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size = sz := by
  rcases a64NibbleCases r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

private theorem radixSizeValid_replaceChild16Sz {V : Type u} (r : Nat) (hr : r < 16)
    (newC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V)
    (hNew : radixSizeValid newC)
    (hOld : radixSizeValid (.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) :
    let oldC := dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    radixSizeValid (replaceChild16Sz r (Nat.add (Nat.sub sz oldC.size) newC.size) newC
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
  rcases hOld with ⟨hSz, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  rcases a64NibbleCases r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [dispatch16, dispatch4, replaceChild16Sz, replaceSet4, radixSizeValid]
    refine ⟨?_, ?_⟩
    · change (sz - _) + newC.size = _; omega
    · exact ⟨by assumption, by assumption, by assumption, by assumption,
             by assumption, by assumption, by assumption, by assumption,
             by assumption, by assumption, by assumption, by assumption,
             by assumption, by assumption, by assumption, by assumption⟩

private theorem radix_size_putDepth_fresh {V : Type u} (d : Nat) (t : Radix V) (idx : Nat) (v : V)
    (hBd : Radix.BoundedDepth d t) (hSv : radixSizeValid t)
    (hIdx : idx < 16 ^ d) (hFresh : t.get idx = none) :
    radixSizeValid (t.putDepth d idx v) ∧ (t.putDepth d idx v).size = t.size + 1 := by
  induction d generalizing t idx with
  | zero =>
    have h0 : idx = 0 := by simp [Nat.pow_zero] at hIdx; omega
    subst h0
    cases t with
    | empty => exact ⟨trivial, rfl⟩
    | leaf _ => nomatch hFresh
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hBd
  | succ d ih =>
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    have hq : idx / 16 < 16 ^ d := by rw [Nat.pow_succ] at hIdx; omega
    cases t with
    | empty =>
      rw [Radix.putDepth_succ]; dsimp only
      have ⟨hSv', hSz'⟩ := ih .empty (idx / 16) (Radix.boundedDepth_empty d) trivial hq rfl
      have hEmp : radixSizeValid (.empty : Radix V) := trivial
      have hNode0 : radixSizeValid (.node 0 (.empty : Radix V) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty) :=
        ⟨rfl, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp⟩
      have hOld0 : (dispatch16 (idx % 16) (.empty : Radix V) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty).size = 0 := by
        rcases a64NibbleCases (idx % 16) hr with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
      have hSvRes := radixSizeValid_replaceChild16Sz (idx % 16) hr
        ((.empty : Radix V).putDepth d (idx / 16) v)
        .empty .empty .empty .empty .empty .empty .empty .empty
        .empty .empty .empty .empty .empty .empty .empty .empty hSv' hNode0
      dsimp only at hSvRes
      rw [hOld0] at hSvRes
      have hZeroSub : Nat.add (Nat.sub 0 0) ((.empty : Radix V).putDepth d (idx / 16) v).size =
          ((.empty : Radix V).putDepth d (idx / 16) v).size := by change (0 - 0) + _ = _; omega
      rw [hZeroSub] at hSvRes
      exact ⟨hSvRes, by rw [radix_size_replaceChild16Sz _ _ hr, hSz']⟩
    | leaf v0 =>
      rw [Radix.putDepth_succ]; dsimp only
      have hEmp : radixSizeValid (.empty : Radix V) := trivial
      have hLeaf : radixSizeValid (.leaf v0) := trivial
      have hNode1 : radixSizeValid (.node 1 (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty) :=
        ⟨rfl, hLeaf, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp⟩
      cases hR0 : Nat.beq (idx % 16) 0 with
      | true =>
        have hMod0 : idx % 16 = 0 := Nat.eq_of_beq_eq_true hR0
        have hDivPos : 0 < idx / 16 := by
          cases idx with
          | zero => nomatch hFresh
          | succ k => omega
        have hFreshQ : (Radix.leaf v0).get (idx / 16) = none := by
          cases hqq : idx / 16 with
          | zero => omega
          | succ m => rfl
        have hLeafBd : Radix.BoundedDepth d (.leaf v0) := by cases d <;> trivial
        have ⟨hSv', hSz'⟩ := ih (.leaf v0) (idx / 16) hLeafBd hLeaf hq hFreshQ
        have hSvRes := radixSizeValid_replaceChild16Sz (idx % 16) hr
          ((Radix.leaf v0).putDepth d (idx / 16) v)
          (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty hSv' hNode1
        dsimp only at hSvRes
        rw [hMod0] at hSvRes ⊢
        simp only [dispatch16, dispatch4] at hSvRes
        have hSub0 : Nat.add (Nat.sub 1 (Radix.leaf v0).size) ((Radix.leaf v0).putDepth d (idx / 16) v).size =
            ((Radix.leaf v0).putDepth d (idx / 16) v).size := by
          change (1 - 1) + _ = _; omega
        change radixSizeValid (replaceChild16Sz 0 ((Radix.leaf v0).putDepth d (idx / 16) v).size
            ((Radix.leaf v0).putDepth d (idx / 16) v)
            (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
            .empty .empty .empty .empty .empty .empty .empty .empty) ∧
          (replaceChild16Sz 0 ((Radix.leaf v0).putDepth d (idx / 16) v).size
            ((Radix.leaf v0).putDepth d (idx / 16) v)
            (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
            .empty .empty .empty .empty .empty .empty .empty .empty).size = 1 + 1
        rw [hSub0] at hSvRes
        refine ⟨hSvRes, ?_⟩
        rw [radix_size_replaceChild16Sz 0 _ (by decide), hSz']; rfl
      | false =>
        have hModNe : idx % 16 ≠ 0 := fun h => by rw [h, Nat.beq_refl] at hR0; nomatch hR0
        have ⟨hSv', hSz'⟩ := ih .empty (idx / 16) (Radix.boundedDepth_empty d) trivial hq rfl
        have hOld0 : (dispatch16 (idx % 16) (Radix.leaf v0) (Radix.empty : Radix V) Radix.empty Radix.empty Radix.empty Radix.empty Radix.empty Radix.empty
            Radix.empty Radix.empty Radix.empty Radix.empty Radix.empty Radix.empty Radix.empty Radix.empty).size = 0 := by
          rcases a64NibbleCases (idx % 16) hr with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · exact absurd h hModNe
          all_goals rw [h]; rfl
        have hSvRes := radixSizeValid_replaceChild16Sz (idx % 16) hr
          ((.empty : Radix V).putDepth d (idx / 16) v)
          (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty hSv' hNode1
        dsimp only at hSvRes
        rw [hOld0] at hSvRes
        have h1Add : Nat.add (Nat.sub 1 0) ((.empty : Radix V).putDepth d (idx / 16) v).size =
            Nat.add 1 ((.empty : Radix V).putDepth d (idx / 16) v).size := rfl
        rw [h1Add] at hSvRes
        refine ⟨hSvRes, ?_⟩
        rw [radix_size_replaceChild16Sz _ _ hr, hSz']; rfl
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.putNode16_eq _ (idx % 16) (idx / 16) sz hr]; dsimp only
      rw [Radix.get_node_eq] at hFresh
      have hChildBd := Radix.boundedDepth_dispatch16 d (idx % 16) hr hBd
      have hChildSv : radixSizeValid (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
        rcases hSv with ⟨_, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
        rcases a64NibbleCases (idx % 16) hr with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; assumption)
      have hOldLe : (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size ≤ sz := by
        rcases hSv with ⟨hSzEq, _⟩
        rcases a64NibbleCases (idx % 16) hr with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        · rw [h]; dsimp only [dispatch16, dispatch4]; omega
      have ⟨hSv', hSz'⟩ := ih _ (idx / 16) hChildBd hChildSv hq hFresh
      refine ⟨radixSizeValid_replaceChild16Sz (idx % 16) hr _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 hSv' hSv, ?_⟩
      rw [radix_size_replaceChild16Sz _ _ hr, hSz']
      change (sz - _) + (_ + 1) = sz + 1; omega

private theorem radix_size_ofListDepthAux {V : Type u} (d : Nat) :
    ∀ (xs : List V) (i : Nat) (acc : Radix V),
      i + xs.length ≤ 16 ^ d →
      Radix.BoundedDepth d acc →
      radixSizeValid acc →
      (∀ j, i ≤ j → acc.get j = none) →
      (Radix.ofListDepthAux d xs i acc).size = acc.size + xs.length
  | [], _, _, _, _, _, _ => by simp [Radix.ofListDepthAux]
  | x :: rest, i, acc, hBound, hBd, hSv, hNone => by
    change (Radix.ofListDepthAux d rest (i + 1) (acc.putDepth d i x)).size = acc.size + (rest.length + 1)
    have hILt : i < 16 ^ d := by simp at hBound; omega
    have hBd' := Radix.boundedDepth_putDepth d acc i x hBd
    have ⟨hSv', hSz'⟩ := radix_size_putDepth_fresh d acc i x hBd hSv hILt (hNone i (Nat.le_refl i))
    have hNone' : ∀ j, i + 1 ≤ j → (acc.putDepth d i x).get j = none := by
      intro j hj
      rw [Radix.get_putDepth_ne d acc i j x hBd hILt (by omega)]
      exact hNone j (by omega)
    have hRest := radix_size_ofListDepthAux d rest (i + 1) (acc.putDepth d i x)
      (by simp at hBound; omega) hBd' hSv' hNone'
    rw [hRest, hSz']; omega

theorem valRadix_size_ofRadix (t : Radix Val) : (ValRadix.ofRadix t).size = t.size := by
  cases t <;> rfl

theorem sliceU32ToValRadix_size (xs : List UInt32) :
    (sliceU32ToValRadix xs).size = xs.length := by
  unfold sliceU32ToValRadix Radix.ofList Radix.ofListDepth
  rw [valRadix_size_ofRadix]
  have h := radix_size_ofListDepthAux (Radix.depthFor (xs.map (fun u => Val.Word .W32 u.toNat)).length)
    (xs.map (fun u => Val.Word .W32 u.toNat)) 0 .empty
    (by rw [Nat.zero_add]; exact Radix.le_pow_depthFor _)
    (Radix.boundedDepth_empty _) trivial (fun _ _ => rfl)
  simpa [Radix.size] using h

theorem sliceU32ToValRadix_get (xs : List UInt32) (i : Nat) (hi : i < xs.length) :
    (sliceU32ToValRadix xs).get i = some (.Word .W32 (xs.get ⟨i, hi⟩).toNat) := by
  unfold sliceU32ToValRadix
  rw [ValRadix.get_eq_toRadix, ValRadix.toRadix_ofRadix]
  unfold Radix.ofList
  have hBound : (xs.map (fun u => Val.Word .W32 u.toNat)).length ≤
      16 ^ Radix.depthFor (xs.map (fun u => Val.Word .W32 u.toNat)).length :=
    Radix.le_pow_depthFor _
  have h := radix_get_ofListDepth _ (xs.map (fun u => Val.Word .W32 u.toNat)) hBound i (by simpa using hi)
  simpa [Radix.size] using h

private theorem radix_get_ofListDepthAux_ge {V : Type u} (d : Nat) :
    ∀ (xs : List V) (i : Nat) (acc : Radix V),
      i + xs.length ≤ 16 ^ d →
      Radix.BoundedDepth d acc →
      (∀ j, i ≤ j → acc.get j = none) →
      ∀ j, i + xs.length ≤ j → (Radix.ofListDepthAux d xs i acc).get j = none
  | [], _, _, _, _, hNone, j, hj => hNone j (by simpa using hj)
  | x :: rest, i, acc, hBound, hBd, hNone, j, hj => by
    have hILt : i < 16 ^ d := by simp at hBound; omega
    have hBd' := Radix.boundedDepth_putDepth d acc i x hBd
    have hNone' : ∀ k, i + 1 ≤ k → (acc.putDepth d i x).get k = none := by
      intro k hk
      rw [Radix.get_putDepth_ne d acc i k x hBd hILt (by omega)]
      exact hNone k (by omega)
    exact radix_get_ofListDepthAux_ge d rest (i + 1) (acc.putDepth d i x)
      (by simp at hBound; omega) hBd' hNone' j (by simp at hj; omega)

/-- Standard-library `List.getElem` lookup equation for `sliceU32ToValRadix`. -/
theorem sliceU32ToVal_get_eq (xs : List UInt32) (i : Nat) (hi : i < xs.length) :
    (sliceU32ToValRadix xs).get i = some (.Word .W32 (xs[i]'hi).toNat) :=
  sliceU32ToValRadix_get xs i hi

/-- Standard-library `List.getElem?` lookup equation for `sliceU32ToValRadix` (both in-bounds and out-of-bounds). -/
theorem sliceU32ToVal_getElem?_eq (xs : List UInt32) (i : Nat) :
    (sliceU32ToValRadix xs).get i =
      match xs[i]? with | some v => some (.Word .W32 v.toNat) | none => none := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact sliceU32ToVal_get_eq xs i hi
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    unfold sliceU32ToValRadix
    rw [ValRadix.get_eq_toRadix, ValRadix.toRadix_ofRadix]
    unfold Radix.ofList Radix.ofListDepth
    have hBound : 0 + (xs.map (fun u => Val.Word .W32 u.toNat)).length ≤
        16 ^ Radix.depthFor (xs.map (fun u => Val.Word .W32 u.toNat)).length := by
      rw [Nat.zero_add]; exact Radix.le_pow_depthFor _
    exact radix_get_ofListDepthAux_ge _ (xs.map (fun u => Val.Word .W32 u.toNat)) 0 .empty
      hBound (Radix.boundedDepth_empty _) (fun _ _ => rfl) i (by simp; omega)

theorem exeInGuard_false_of_disj {s : ExeState} {ptr len : Nat}
    (h : len = 0 ∨ s.guardLen = 0 ∨ ptr + 4 * len ≤ s.guardBase ∨ s.guardBase + s.guardLen ≤ ptr) :
    exeInGuard s ptr (4 * len) = false := by
  unfold exeInGuard
  rcases h with hZ | hG0 | hLe | hGe
  · rw [hZ]; rfl
  · rw [hG0]; simp [natBlt]
  · have hF : natBlt s.guardBase (ptr + 4 * len) = false := natBlt_eq_false.mpr (by omega)
    rw [hF, Bool.and_false]
  · have hF : natBlt ptr (s.guardBase + s.guardLen) = false := natBlt_eq_false.mpr (by omega)
    rw [hF, Bool.and_false, Bool.false_and]

/-- Guard-disjointness of the whole slice `[ptr, ptr + 4 * xs.length)` implies guard-disjointness
    of every 4-byte element `[ptr + 4 * i, ptr + 4 * i + 4)` for `i < xs.length`. -/
theorem exeInGuard_slice_elem {s : ExeState} {ptr len i : Nat}
    (hNoGuard : exeInGuard s ptr (4 * len) = false) (hi : i < len) :
    exeInGuard s (ptr + 4 * i) 4 = false := by
  unfold exeInGuard at hNoGuard ⊢
  cases hG : natBlt 0 s.guardLen with
  | false => simp
  | true =>
    have hGL : 0 < s.guardLen := natBlt_eq_true.mp hG
    have h4Len : natBlt 0 (4 * len) = true := natBlt_eq_true.mpr (by omega)
    rw [h4Len, hG] at hNoGuard
    simp only [Bool.true_and, Bool.and_eq_false_iff, natBlt_eq_false] at hNoGuard
    have h4 : natBlt 0 4 = true := by decide
    rw [h4]; simp only [Bool.true_and, Bool.and_eq_false_iff, natBlt_eq_false]
    rcases hNoGuard with hLe | hGe
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-! ## 4. General, Decidable, Verified A64 Register-CFG `BytesMachineBridge` -/

/-- Symbolic location of a block SSA slot in the A64 architectural register file. -/
inductive A64Loc : Type where
  | reg   (r : Nat)  : A64Loc   -- caller-saved GPR `0..18`
  | flags (cc : Nat) : A64Loc   -- NZCV flags interpreted under condition code `cc`
  | dead             : A64Loc   -- overwritten / no longer live
  deriving DecidableEq, Repr

/-- Per-function register-allocation witness mapping each block id `b` to the physical
    caller-saved registers (`< 19`) carrying `b`'s block parameters on entry. -/
structure A64BridgeWitness where
  blockParamRegs : Tree Nat (List Nat)
  deriving DecidableEq, Repr

/-- Runtime type agreement between a `MirRegTy` and a canonical `Val`. -/
def valHasMirRegTy : MirRegTy → Val → Prop
  | .Word w,  .Word w' _ => w = w'
  | .BoolTy,  .Bool _    => True
  | .Ptr,     .Ptr _     => True
  | .UnitTy,  .Unit      => True
  | .Slice,   .Arr _     => True
  | _,        _          => False

/-- Elementwise `MirRegTy` agreement on a list of values. -/
def valsMatchRegTys : List MirRegTy → List Val → Prop
  | [], [] => True
  | t :: ts, v :: vs => valHasMirRegTy t v ∧ valsMatchRegTys ts vs
  | _, _ => False

private theorem valsMatchRegTys_length :
    ∀ {tys : List MirRegTy} {vs : List Val}, valsMatchRegTys tys vs → vs.length = tys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [valsMatchRegTys_length h.2]
  | [], _ :: _, h | _ :: _, [], h => False.elim h

/-- Predicate asserting that physical GPR `r` holds `Val` `v` in `regs : Radix Nat`. -/
def valInReg (regs : Radix Nat) (r : Nat) : Val → Prop
  | .Word w v => regs.get r = some (v % w.modulus)
  | .Bool b   => regs.get r = some (if b then 1 else 0)
  | .Ptr p    => regs.get r = some p
  | .Unit     => True
  | _         => False

/-- Memory- and guard-aware register value predicate: agrees with `valInReg` on scalars, and when
    `allowSlice = true` additionally tracks `v < w.modulus` on words and `&[u32]` backing memory
    on `.Arr` slice values! -/
def valInRegMem (allowSlice : Bool) (mem : ByteMap) (gb gl : Nat) (regs : Radix Nat) (r : Nat) : Val → Prop
  | .Word w v => regs.get r = some (v % w.modulus) ∧ (allowSlice = true → v < w.modulus)
  | .Bool b   => regs.get r = some (if b then 1 else 0)
  | .Ptr p    => regs.get r = some p
  | .Unit     => True
  | .Arr vr   =>
    allowSlice = true ∧
    ∃ (ptr : Nat) (xs : List UInt32),
      regs.get r = some ptr ∧
      vr = sliceU32ToValRadix xs ∧
      sliceU32Loaded mem ptr xs ∧
      (xs.length = 0 ∨ gl = 0 ∨ ptr + 4 * xs.length ≤ gb ∨ gb + gl ≤ ptr)
  | _         => False

/-- Predicate asserting that symbolic location `loc` holds `Val` `v` in `regs`. -/
def locHoldsVal (regs : Radix Nat) : A64Loc → Val → Prop
  | .reg r, v => valInReg regs r v
  | .flags cc, .Bool b =>
    evalA64Cond cc
      (a64RegGet regs A64_N) (a64RegGet regs A64_Z)
      (a64RegGet regs A64_C) (a64RegGet regs A64_V) = b
  | .flags _, _ => False
  | .dead, _ => True

/-- Memory-aware counterpart of `locHoldsVal`. -/
def locHoldsValMem (allowSlice : Bool) (mem : ByteMap) (gb gl : Nat) (regs : Radix Nat) : A64Loc → Val → Prop
  | .reg r, v => valInRegMem allowSlice mem gb gl regs r v
  | .flags cc, .Bool b =>
    a64FlagsValid regs ∧
    evalA64Cond cc
      (a64RegGet regs A64_N) (a64RegGet regs A64_Z)
      (a64RegGet regs A64_C) (a64RegGet regs A64_V) = b
  | .flags _, _ => False
  | .dead, _ => True

/-- Elementwise register placement for block parameters. -/
def paramsInRegs : List Nat → List Val → Radix Nat → Prop
  | [], [], _ => True
  | r :: rs, v :: vs, regs => valInReg regs r v ∧ paramsInRegs rs vs regs
  | _, _, _ => False

/-- Memory-aware elementwise register placement for block parameters. -/
def paramsInRegsMem (allowSlice : Bool) (mem : ByteMap) (gb gl : Nat) :
    List Nat → List Val → Radix Nat → Prop
  | [], [], _ => True
  | r :: rs, v :: vs, regs =>
    valInRegMem allowSlice mem gb gl regs r v ∧ paramsInRegsMem allowSlice mem gb gl rs vs regs
  | _, _, _ => False

/-- Look up the `k`-th element of a list (returns `none` if out of bounds). -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetOpt xs k

private theorem listGetOpt_eq_get {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      listGetOpt xs k = some (xs[k])
  | [], _, hk => nomatch hk
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => listGetOpt_eq_get xs k (Nat.lt_of_succ_lt_succ hk)

private theorem listGetOpt_append_left {α : Type} :
    ∀ (xs ys : List α) (k : Nat), k < xs.length →
      listGetOpt (xs ++ ys) k = listGetOpt xs k
  | [], _, _, hk => nomatch hk
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, k + 1, hk => listGetOpt_append_left xs ys k (Nat.lt_of_succ_lt_succ hk)

private theorem listGetOpt_append_right {α : Type} :
    ∀ (xs ys : List α) (k : Nat),
      listGetOpt (xs ++ ys) (xs.length + k) = listGetOpt ys k
  | [], _, _ => by simp
  | _ :: xs, ys, k => by
    change listGetOpt ((_ :: xs) ++ ys) ((xs.length + 1) + k) = listGetOpt ys k
    have hAssoc : (xs.length + 1) + k = (xs.length + k) + 1 := by omega
    rw [hAssoc]
    exact listGetOpt_append_right xs ys k

/-- Mark any slot holding `.reg rd` as `.dead` (and if `killFlags`, mark `.flags _` as `.dead`). -/
def clobberLocs (rd : Nat) (killFlags : Bool) : List A64Loc → List A64Loc
  | [] => []
  | loc :: rest =>
    let loc' :=
      match loc with
      | .reg r => if Nat.beq r rd then .dead else .reg r
      | .flags cc => if killFlags then .dead else .flags cc
      | .dead => .dead
    loc' :: clobberLocs rd killFlags rest

private theorem clobberLocs_length (rd : Nat) (killFlags : Bool) :
    ∀ (ls : List A64Loc), (clobberLocs rd killFlags ls).length = ls.length
  | [] => rfl
  | _ :: rest => by simp [clobberLocs, clobberLocs_length rd killFlags rest]

private theorem listGetOpt_clobberLocs (rd : Nat) (killFlags : Bool) :
    ∀ (ls : List A64Loc) (k : Nat),
      listGetOpt (clobberLocs rd killFlags ls) k =
        (listGetOpt ls k).map (fun loc =>
          match loc with
          | .reg r => if Nat.beq r rd then .dead else .reg r
          | .flags cc => if killFlags then .dead else .flags cc
          | .dead => .dead)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => listGetOpt_clobberLocs rd killFlags rest k

/-- Return the caller-saved GPR `< 19` holding a live word operand of width `w`, if any. -/
def opndWordReg? {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (o : Opnd (A64PhysD Wo X)) (w : W) : Option Nat :=
  match o with
  | .Param k =>
    if natBlt k np then
      match listGetOpt slotTys k, listGetOpt slotLocs k with
      | some (.Word w'), some (.reg r) => if W.beq w' w && natBlt r 19 then some r else none
      | _, _ => none
    else none
  | .Res k =>
    match listGetOpt slotTys (np + k), listGetOpt slotLocs (np + k) with
    | some (.Word w'), some (.reg r) => if W.beq w' w && natBlt r 19 then some r else none
    | _, _ => none
  | .Lit _ => none

/-- Check that operand `o` is a live word of width `w` readable from architectural register `reg`
    (either a caller-saved GPR `< 19`, or `reg = 31` (`xzr`) for literal `0`). -/
def opndMatchesWordReg {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (o : Opnd (A64PhysD Wo X)) (w : W) (reg : Nat) : Bool :=
  match o with
  | .Param k =>
    natBlt k np &&
    match listGetOpt slotTys k, listGetOpt slotLocs k with
    | some (.Word w'), some (.reg r) => W.beq w' w && natBlt r 19 && Nat.beq r reg
    | _, _ => false
  | .Res k =>
    match listGetOpt slotTys (np + k), listGetOpt slotLocs (np + k) with
    | some (.Word w'), some (.reg r) => W.beq w' w && natBlt r 19 && Nat.beq r reg
    | _, _ => false
  | .Lit (.Word w' v) =>
    W.beq w' w && Nat.beq v 0 && Nat.beq reg 31
  | .Lit _ => false

/-- Check that operand `o` is a literal word of width `w` with value `imm % w.modulus`. -/
def opndIsWordLit {Wo : Oracle} {X : Exts} (o : Opnd (A64PhysD Wo X)) (w : W) (imm : Nat) : Bool :=
  match o with
  | .Lit (.Word w' v) => W.beq w' w && Nat.beq (v % w.modulus) (imm % w.modulus)
  | _ => false

/-- Check that operand `o` is a live `.BoolTy` held in NZCV flags at condition code `cc`. -/
def opndIsFlagCond {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (o : Opnd (A64PhysD Wo X)) (cc : Nat) : Bool :=
  match o with
  | .Param k =>
    natBlt k np &&
    match listGetOpt slotTys k, listGetOpt slotLocs k with
    | some .BoolTy, some (.flags c') => Nat.beq c' cc
    | _, _ => false
  | .Res k =>
    match listGetOpt slotTys (np + k), listGetOpt slotLocs (np + k) with
    | some .BoolTy, some (.flags c') => Nat.beq c' cc
    | _, _ => false
  | .Lit _ => false

/-- Check that operand `o` is a live SSA value of type `ty` residing in caller-saved GPR `reg` (`< 19`). -/
def opndInExactReg {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (o : Opnd (A64PhysD Wo X)) (ty : MirRegTy) (reg : Nat) : Bool :=
  natBlt reg 19 &&
  match o with
  | .Param k =>
    natBlt k np &&
    match listGetOpt slotTys k, listGetOpt slotLocs k with
    | some ty', some (.reg r) => MirRegTy.beq ty' ty && Nat.beq r reg
    | _, _ => false
  | .Res k =>
    match listGetOpt slotTys (np + k), listGetOpt slotLocs (np + k) with
    | some ty', some (.reg r) => MirRegTy.beq ty' ty && Nat.beq r reg
    | _, _ => false
  | .Lit _ => false

/-- Check that operand `o` is a live word of width `w'` readable from caller-saved GPR `reg` (`< 19`),
    compatible with a `Cbz`/`Cbnz` test of width `wTest` (`wTest = w'` or `wTest = .W64`). -/
def opndMatchesAnyWordReg {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (o : Opnd (A64PhysD Wo X)) (wTest : W) (reg : Nat) : Bool :=
  natBlt reg 19 &&
  match o with
  | .Param k =>
    natBlt k np &&
    match listGetOpt slotTys k, listGetOpt slotLocs k with
    | some (.Word w'), some (.reg r) => (W.beq wTest w' || W.beq wTest .W64) && Nat.beq r reg
    | _, _ => false
  | .Res k =>
    match listGetOpt slotTys (np + k), listGetOpt slotLocs (np + k) with
    | some (.Word w'), some (.reg r) => (W.beq wTest w' || W.beq wTest .W64) && Nat.beq r reg
    | _, _ => false
  | .Lit _ => false

/-- Check that operand `o` is a live return value in `x0` (`reg = 0`) suitable for `retInRegs`. -/
def opndInRetReg0 {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (o : Opnd (A64PhysD Wo X)) : Bool :=
  match o with
  | .Param k =>
    natBlt k np &&
    match listGetOpt slotTys k, listGetOpt slotLocs k with
    | some (.Word _), some (.reg 0) => true
    | some .BoolTy,   some (.reg 0) => true
    | some .Ptr,      some (.reg 0) => true
    | _, _ => false
  | .Res k =>
    match listGetOpt slotTys (np + k), listGetOpt slotLocs (np + k) with
    | some (.Word _), some (.reg 0) => true
    | some .BoolTy,   some (.reg 0) => true
    | some .Ptr,      some (.reg 0) => true
    | _, _ => false
  | .Lit _ => false

/-- Check that edge arguments `args` match target block parameter types `dstTys` and
    parameter registers `dstRegs` (all `< 19`). -/
def checkEdgeArgsMatch {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc) :
    List (Opnd (A64PhysD Wo X)) → List MirRegTy → List Nat → Bool
  | [], [], [] => true
  | o :: os, ty :: tys, r :: rs =>
    opndInExactReg np slotTys slotLocs o ty r &&
    checkEdgeArgsMatch np slotTys slotLocs os tys rs
  | _, _, _ => false

/-- Whether a wrapping binary op is supported in `AluReg` with exact unsigned semantics. -/
@[inline] def a64BridgeBinOk (b : Bin) (pk : PrimKey) : Bool :=
  match b with
  | .Add | .Sub | .Mul | .And | .Or | .Xor | .Shl => true
  | .Shr => !pk.isSigned
  | .Div | .Rem => false

/-- Whether a binary op is commutative (`Add`, `Mul`, `And`, `Or`, `Xor`). -/
@[inline] def binIsComm : Bin → Bool
  | .Add | .Mul | .And | .Or | .Xor => true
  | _ => false

/-- Check one instruction `(instP, resTys)` against decoded `insn`, returning the updated
    `(slotTys', slotLocs')` on success or `none` on mismatch. -/
def a64BridgeStepInst {Wo : Oracle} {X : Exts}
    (np : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (instP : Inst (A64PhysD Wo X)) (resTys : List MirRegTy) (insn : A64Insn) :
    Option (List MirRegTy × List A64Loc) :=
  match instP, resTys with
  | .Op (.Sel (.Mir (.Cmp rel sg w))) [oA, oB], [.BoolTy] =>
    match insn with
    | .SubsReg w' rd rn rm =>
      if W.beq w' w && (Nat.beq rd 31 || natBlt rd 19) then
        if opndMatchesWordReg np slotTys slotLocs oA w rn &&
           opndMatchesWordReg np slotTys slotLocs oB w rm then
          let cc := a64CmpCondDirect rel sg
          some (slotTys ++ [.BoolTy], clobberLocs rd true slotLocs ++ [.flags cc])
        else if opndMatchesWordReg np slotTys slotLocs oA w rm &&
                opndMatchesWordReg np slotTys slotLocs oB w rn then
          let cc := a64CmpCondSwapped rel sg
          some (slotTys ++ [.BoolTy], clobberLocs rd true slotLocs ++ [.flags cc])
        else none
      else none
    | .SubsImm w' rd rn imm12 sh12 =>
      let eff := if sh12 then Nat.shiftLeft imm12 12 else imm12
      if W.beq w' w && (Nat.beq rd 31 || natBlt rd 19) && natBlt rn 19 &&
         opndMatchesWordReg np slotTys slotLocs oA w rn &&
         opndIsWordLit oB w eff then
        let cc := a64CmpCondDirect rel sg
        some (slotTys ++ [.BoolTy], clobberLocs rd true slotLocs ++ [.flags cc])
      else none
    | _ => none
  | .Op (.Sel (.Mir (.Wrap b w pk))) [oA, oB], [.Word wRes] =>
    if W.beq wRes w && a64BridgeBinOk b pk then
      match insn with
      | .AluReg w' b' rd rn rm =>
        if W.beq w' w && Bin.beq b' b && natBlt rd 19 then
          let direct := opndMatchesWordReg np slotTys slotLocs oA w rn &&
                        opndMatchesWordReg np slotTys slotLocs oB w rm
          let comm := binIsComm b &&
                      opndMatchesWordReg np slotTys slotLocs oA w rm &&
                      opndMatchesWordReg np slotTys slotLocs oB w rn
          if direct || comm then
            some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
          else none
        else none
      | .AddImm w' rd rn imm12 sh12 =>
        let eff := if sh12 then Nat.shiftLeft imm12 12 else imm12
        if Bin.beq b .Add && W.beq w' w && natBlt rd 19 && natBlt rn 19 then
          let direct := opndMatchesWordReg np slotTys slotLocs oA w rn && opndIsWordLit oB w eff
          let comm := opndMatchesWordReg np slotTys slotLocs oB w rn && opndIsWordLit oA w eff
          if direct || comm then
            some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
          else none
        else none
      | .SubImm w' rd rn imm12 sh12 =>
        let eff := if sh12 then Nat.shiftLeft imm12 12 else imm12
        if Bin.beq b .Sub && W.beq w' w && natBlt rd 19 && natBlt rn 19 &&
           opndMatchesWordReg np slotTys slotLocs oA w rn && opndIsWordLit oB w eff then
          some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
        else none
      | .Movz w' rd imm16 shift =>
        let eff := Nat.shiftLeft imm16 shift
        if (W.beq w' w || (W.beq w' .W32 && W.beq w .W64 && natBlt imm16 65536 && natBlt shift 17)) &&
           natBlt rd 19 &&
           (Bin.beq b .Or || Bin.beq b .Add) &&
           ((opndIsWordLit oA w 0 && opndIsWordLit oB w eff) ||
            (opndIsWordLit oB w 0 && opndIsWordLit oA w eff)) then
          some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
        else none
      | .Madd w' rd rn rm ra =>
        if Nat.beq ra 31 && Bin.beq b .Mul && W.beq w' w && natBlt rd 19 then
          let direct := opndMatchesWordReg np slotTys slotLocs oA w rn &&
                        opndMatchesWordReg np slotTys slotLocs oB w rm
          let comm := opndMatchesWordReg np slotTys slotLocs oA w rm &&
                      opndMatchesWordReg np slotTys slotLocs oB w rn
          if direct || comm then
            some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
          else none
        else none
      | _ => none
    else none
  | .Op (.Sel (.Mir .Select)) [oCond, oT, oF], [.Word w] =>
    match insn with
    | .Csel w' cc rd rn rm =>
      if W.beq w' w && natBlt rd 19 &&
         opndIsFlagCond np slotTys slotLocs oCond cc &&
         opndMatchesWordReg np slotTys slotLocs oT w rn &&
         opndMatchesWordReg np slotTys slotLocs oF w rm then
        some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
      else none
    | _ => none
  | .Op (.Sel (.Mir .Select)) [.Lit (.Bool true), oT, oF], [.Slice] =>
    match insn with
    | .AluReg .W64 .Or rd rn rm =>
      if natBlt rd 19 && Nat.beq rn 31 &&
         opndInExactReg np slotTys slotLocs oT .Slice rm &&
         opndInExactReg np slotTys slotLocs oF .Slice rm then
        some (slotTys ++ [.Slice], clobberLocs rd false slotLocs ++ [.reg rd])
      else if natBlt rd 19 && Nat.beq rm 31 &&
         opndInExactReg np slotTys slotLocs oT .Slice rn &&
         opndInExactReg np slotTys slotLocs oF .Slice rn then
        some (slotTys ++ [.Slice], clobberLocs rd false slotLocs ++ [.reg rd])
      else none
    | _ => none
  | .Op (.Sel (.Mir .IndexU)) [oArr, oIdx], [.Word .W32] =>
    match insn with
    | .LdrReg .W32 rt rn rm true =>
      if natBlt rt 19 && natBlt rn 19 && natBlt rm 19 &&
         opndInExactReg np slotTys slotLocs oArr .Slice rn &&
         opndMatchesWordReg np slotTys slotLocs oIdx .W64 rm then
        some (slotTys ++ [.Word .W32], clobberLocs rt false slotLocs ++ [.reg rt])
      else none
    | .LdrUoff .W32 rt rn byteOff =>
      if natBlt rt 19 && natBlt rn 19 && natBlt byteOff 65536 &&
         opndInExactReg np slotTys slotLocs oArr .Slice rn &&
         Nat.beq (byteOff % 4) 0 &&
         opndIsWordLit oIdx .W64 (byteOff / 4) then
        some (slotTys ++ [.Word .W32], clobberLocs rt false slotLocs ++ [.reg rt])
      else none
    | _ => none
  | .Op (.Sel (.Mir (.Widen .U wFrom wTo))) [oA], [.Word wRes] =>
    if W.beq wRes wTo && Nat.ble wFrom.bits wTo.bits then
      match insn with
      | .AluReg w' .Or rd rn rm =>
        if natBlt rd 19 && (W.beq w' wFrom || W.beq w' wTo) &&
           ((Nat.beq rn 31 && opndMatchesWordReg np slotTys slotLocs oA wFrom rm) ||
            (Nat.beq rm 31 && opndMatchesWordReg np slotTys slotLocs oA wFrom rn)) then
          some (slotTys ++ [.Word wTo], clobberLocs rd false slotLocs ++ [.reg rd])
        else none
      | .AddImm w' rd rn 0 false =>
        if natBlt rd 19 && natBlt rn 19 && (W.beq w' wFrom || W.beq w' wTo) &&
           opndMatchesWordReg np slotTys slotLocs oA wFrom rn then
          some (slotTys ++ [.Word wTo], clobberLocs rd false slotLocs ++ [.reg rd])
        else none
      | .Ubfm .W64 rd rn 0 31 =>
        if W.beq wFrom .W32 && W.beq wTo .W64 && natBlt rd 19 && natBlt rn 19 &&
           opndMatchesWordReg np slotTys slotLocs oA .W32 rn then
          some (slotTys ++ [.Word .W64], clobberLocs rd false slotLocs ++ [.reg rd])
        else none
      | .Nop =>
        match opndWordReg? np slotTys slotLocs oA wFrom with
        | some r => some (slotTys ++ [.Word wTo], slotLocs ++ [.reg r])
        | none => none
      | _ => none
    else none
  | .Op (.Sel (.Mir (.Trunc wFrom wTo))) [oA], [.Word wRes] =>
    if W.beq wRes wTo && Nat.ble wTo.bits wFrom.bits then
      match insn with
      | .AluReg w' .Or rd rn rm =>
        if natBlt rd 19 && W.beq w' wTo &&
           ((Nat.beq rn 31 && opndMatchesWordReg np slotTys slotLocs oA wFrom rm) ||
            (Nat.beq rm 31 && opndMatchesWordReg np slotTys slotLocs oA wFrom rn)) then
          some (slotTys ++ [.Word wTo], clobberLocs rd false slotLocs ++ [.reg rd])
        else none
      | .AddImm w' rd rn 0 false =>
        if natBlt rd 19 && natBlt rn 19 && W.beq w' wTo &&
           opndMatchesWordReg np slotTys slotLocs oA wFrom rn then
          some (slotTys ++ [.Word wTo], clobberLocs rd false slotLocs ++ [.reg rd])
        else none
      | _ => none
    else none
  | .Op (.Sel (.Clz w)) [oA], [.Word wRes] =>
    match insn with
    | .ExtWord w' 4 rd rn 0 =>
      if W.beq wRes w && W.beq w' w && natBlt rd 19 &&
         opndMatchesWordReg np slotTys slotLocs oA w rn then
        some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
      else none
    | _ => none
  | .Op (.Sel (.Rbit w)) [oA], [.Word wRes] =>
    match insn with
    | .ExtWord w' 0 rd rn 0 =>
      if W.beq wRes w && W.beq w' w && natBlt rd 19 &&
         opndMatchesWordReg np slotTys slotLocs oA w rn then
        some (slotTys ++ [.Word w], clobberLocs rd false slotLocs ++ [.reg rd])
      else none
    | _ => none
  | _, _ => none

/-- Check that a terminator at `pcOff` matches decoded A64 branch/return/cbz/cbnz bytes and
    target block parameter register assignments (`allowSlice` enables `.Switch` `Cbz`/`Cbnz`). -/
def a64BridgeCheckTermWith {Wo : Oracle} {X : Exts} (allowSlice : Bool)
    (fdPhys : Fun (A64PhysD Wo X)) (cseg : Segment) (layW : LayoutWitness) (bw : A64BridgeWitness)
    (np bodyLen pcOff : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (term : Term (A64PhysD Wo X)) : Bool :=
  match term with
  | .Return [oRet] =>
    Nat.ble (layW.codeOff + pcOff + 4) cseg.filesz &&
    opndInRetReg0 np slotTys slotLocs oRet &&
    match a64Decode cseg.bytes (layW.codeOff + pcOff) with
    | some (.Ret, 4) => true
    | _ => false
  | .Jump e =>
    match fdPhys.blocks.getNat e.to, bw.blockParamRegs.getNat e.to, layW.blkOffsets.get e.to with
    | some dstBlk, some dstRegs, some dstOff =>
      checkEdgeArgsMatch np slotTys slotLocs e.args dstBlk.params dstRegs &&
      ((natBlt 0 bodyLen && Nat.beq pcOff dstOff) ||
       (Nat.ble (layW.codeOff + pcOff + 4) cseg.filesz &&
        match a64Decode cseg.bytes (layW.codeOff + pcOff) with
        | some (.B relWords, 4) =>
          decide ((pcOff : Int) + relWords * 4 = (dstOff : Int))
        | _ => false))
    | _, _, _ => false
  | .Branch cond eT eF =>
    Nat.ble (layW.codeOff + pcOff + 4) cseg.filesz &&
    match fdPhys.blocks.getNat eT.to, bw.blockParamRegs.getNat eT.to, layW.blkOffsets.get eT.to,
          fdPhys.blocks.getNat eF.to, bw.blockParamRegs.getNat eF.to, layW.blkOffsets.get eF.to,
          a64Decode cseg.bytes (layW.codeOff + pcOff) with
    | some tBlk, some tRegs, some tOff,
      some fBlk, some fRegs, some fOff,
      some (.BCond cc relWords, 4) =>
      checkEdgeArgsMatch np slotTys slotLocs eT.args tBlk.params tRegs &&
      checkEdgeArgsMatch np slotTys slotLocs eF.args fBlk.params fRegs &&
      ((opndIsFlagCond np slotTys slotLocs cond cc &&
        decide ((pcOff : Int) + relWords * 4 = (tOff : Int)) &&
        (Nat.beq (pcOff + 4) fOff ||
         (Nat.ble (layW.codeOff + pcOff + 8) cseg.filesz &&
          match a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
          | some (.B rel2, 4) =>
            decide (((pcOff + 4 : Nat) : Int) + rel2 * 4 = (fOff : Int))
          | _ => false))) ||
       (natBlt cc 14 &&
        opndIsFlagCond np slotTys slotLocs cond (Nat.xor cc 1) &&
        decide ((pcOff : Int) + relWords * 4 = (fOff : Int)) &&
        (Nat.beq (pcOff + 4) tOff ||
         (Nat.ble (layW.codeOff + pcOff + 8) cseg.filesz &&
          match a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
          | some (.B rel2, 4) =>
            decide (((pcOff + 4 : Nat) : Int) + rel2 * 4 = (tOff : Int))
          | _ => false))))
    | _, _, _, _, _, _, _ => false
  | .Switch scrut (.node .leaf 0 eZero .leaf) eNonZero =>
    allowSlice &&
    Nat.ble (layW.codeOff + pcOff + 4) cseg.filesz &&
    match fdPhys.blocks.getNat eZero.to, bw.blockParamRegs.getNat eZero.to, layW.blkOffsets.get eZero.to,
          fdPhys.blocks.getNat eNonZero.to, bw.blockParamRegs.getNat eNonZero.to, layW.blkOffsets.get eNonZero.to,
          a64Decode cseg.bytes (layW.codeOff + pcOff) with
    | some zBlk, some zRegs, some zOff,
      some nzBlk, some nzRegs, some nzOff,
      some (.Cbz wTest rt relWords, 4) =>
      opndMatchesAnyWordReg np slotTys slotLocs scrut wTest rt &&
      decide ((pcOff : Int) + relWords * 4 = (zOff : Int)) &&
      checkEdgeArgsMatch np slotTys slotLocs eZero.args zBlk.params zRegs &&
      checkEdgeArgsMatch np slotTys slotLocs eNonZero.args nzBlk.params nzRegs &&
      (Nat.beq (pcOff + 4) nzOff ||
       (Nat.ble (layW.codeOff + pcOff + 8) cseg.filesz &&
        match a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
        | some (.B rel2, 4) =>
          decide (((pcOff + 4 : Nat) : Int) + rel2 * 4 = (nzOff : Int))
        | _ => false))
    | some zBlk, some zRegs, some zOff,
      some nzBlk, some nzRegs, some nzOff,
      some (.Cbnz wTest rt relWords, 4) =>
      opndMatchesAnyWordReg np slotTys slotLocs scrut wTest rt &&
      decide ((pcOff : Int) + relWords * 4 = (nzOff : Int)) &&
      checkEdgeArgsMatch np slotTys slotLocs eZero.args zBlk.params zRegs &&
      checkEdgeArgsMatch np slotTys slotLocs eNonZero.args nzBlk.params nzRegs &&
      (Nat.beq (pcOff + 4) zOff ||
       (Nat.ble (layW.codeOff + pcOff + 8) cseg.filesz &&
        match a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
        | some (.B rel2, 4) =>
          decide (((pcOff + 4 : Nat) : Int) + rel2 * 4 = (zOff : Int))
        | _ => false))
    | _, _, _, _, _, _, _ => false
  | _ => false

/-- Backward-compatible alias for `a64BridgeCheckTermWith false`. -/
abbrev a64BridgeCheckTerm {Wo : Oracle} {X : Exts} := @a64BridgeCheckTermWith Wo X false

/-- Check a block's instruction sequence and terminator starting at `(pcOff, slotTys, slotLocs)`. -/
def a64BridgeCheckInstsWith {Wo : Oracle} {X : Exts} (allowSlice : Bool)
    (fdPhys : Fun (A64PhysD Wo X)) (cseg : Segment) (layW : LayoutWitness) (bw : A64BridgeWitness)
    (np bodyLen pcOff : Nat) (slotTys : List MirRegTy) (slotLocs : List A64Loc)
    (term : Term (A64PhysD Wo X)) :
    List (Inst (A64PhysD Wo X) × List MirRegTy) → Bool
  | [] => a64BridgeCheckTermWith allowSlice fdPhys cseg layW bw np bodyLen pcOff slotTys slotLocs term
  | (instP, resTys) :: rest =>
    Nat.ble (layW.codeOff + pcOff + 4) cseg.filesz &&
    match a64Decode cseg.bytes (layW.codeOff + pcOff) with
    | some (insn, 4) =>
      match a64BridgeStepInst np slotTys slotLocs instP resTys insn with
      | some (slotTys', slotLocs') =>
        a64BridgeCheckInstsWith allowSlice fdPhys cseg layW bw np bodyLen (pcOff + 4) slotTys' slotLocs' term rest
      | none => false
    | _ => false

abbrev a64BridgeCheckInsts {Wo : Oracle} {X : Exts} := @a64BridgeCheckInstsWith Wo X false

/-- Check one physical block `(bId, blk)` of `fdPhys`. -/
def a64BridgeCheckBlockWith {Wo : Oracle} {X : Exts} (allowSlice : Bool)
    (fdPhys : Fun (A64PhysD Wo X)) (cseg : Segment) (layW : LayoutWitness) (bw : A64BridgeWitness)
    (bId : Nat) (blk : Block (A64PhysD Wo X)) : Bool :=
  match layW.blkOffsets.get bId, bw.blockParamRegs.getNat bId with
  | some blkOff, some pRegs =>
    Nat.beq pRegs.length blk.params.length &&
    pRegs.all (fun r => natBlt r 19) &&
    a64BridgeCheckInstsWith allowSlice fdPhys cseg layW bw blk.params.length blk.body.length blkOff
      blk.params (pRegs.map A64Loc.reg) blk.term blk.body
  | _, _ => false

abbrev a64BridgeCheckBlock {Wo : Oracle} {X : Exts} := @a64BridgeCheckBlockWith Wo X false

/-- Parameterized decidable register-CFG bridge checker (`allowSlice = false` for scalar ABI,
    `allowSlice = true` for `&[u32]` slice-reading + `Cbz`/`Cbnz` looped functions). -/
def a64BridgeCheckWith {Wo : Oracle} {X : Exts} (allowSlice : Bool)
    (fdPhys : Fun (A64PhysD Wo X)) (img : Image) (layW : LayoutWitness)
    (bw : A64BridgeWitness) : Bool :=
  match img.segments.get layW.segIdx with
  | none => false
  | some cseg =>
    SegPerm.beq cseg.perm .RX &&
    Nat.ble fdPhys.arity a64Conv.argRegs.length &&
    (match layW.blkOffsets.get fdPhys.entry,
           fdPhys.blocks.getNat fdPhys.entry,
           bw.blockParamRegs.getNat fdPhys.entry with
     | some entryOff, some entryBlk, some entryRegs =>
       Nat.beq entryOff 0 &&
       Nat.beq fdPhys.arity entryBlk.params.length &&
       decide (entryRegs = a64Conv.argRegs.take fdPhys.arity)
     | _, _, _ => false) &&
    fdPhys.blocks.all (fun bId blk => a64BridgeCheckBlockWith allowSlice fdPhys cseg layW bw bId blk)

/-- **Decidable Register-CFG `BytesMachineBridge` Checker (`a64BridgeCheck`)**:
    Verifies every block, instruction word, operand/destination register, flag condition code,
    branch target / fallthrough, callee-saved safety (`< 19`), and entry ABI register placement. -/
def a64BridgeCheck {Wo : Oracle} {X : Exts}
    (fdPhys : Fun (A64PhysD Wo X)) (img : Image) (layW : LayoutWitness)
    (bw : A64BridgeWitness) : Bool :=
  a64BridgeCheckWith false fdPhys img layW bw

/-- **Decidable Looped `&[u32]`-Slice Register-CFG Bridge Checker (`a64BridgeCheckSliceU32`)**:
    Extends `a64BridgeCheck` with `&[u32]` slice loads (`IndexU` -> `LdrReg .W32` / `LdrUoff .W32`),
    slice register copies, and `Cbz`/`Cbnz` zero-branch loops (`.Switch`). -/
def a64BridgeCheckSliceU32 {Wo : Oracle} {X : Exts}
    (fdPhys : Fun (A64PhysD Wo X)) (img : Image) (layW : LayoutWitness)
    (bw : A64BridgeWitness) : Bool :=
  a64BridgeCheckWith true fdPhys img layW bw

/-! ### 4.1. Soundness Proof of `a64BridgeCheck` (`a64_bytes_machine_bridge`) -/

private theorem calleeSaved_ge_19 {r : Nat} (h : r ∈ a64Conv.calleeSaved) :
    19 ≤ r ∧ r < 31 := by
  simp only [a64Conv, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Block SSA environment agrees with `slotTys`, `slotLocs`, architectural `regs`, and (when
    `allowSlice = true`) backing memory `mem` + guard geometry `(gb, gl)`. -/
private def envLocsOk (allowSlice : Bool) (mem : ByteMap) (gb gl : Nat)
    (np nr : Nat) (env : Radix Val)
    (slotTys : List MirRegTy) (slotLocs : List A64Loc) (regs : Radix Nat) : Prop :=
  slotTys.length = np + nr ∧
  slotLocs.length = np + nr ∧
  ∀ k : Nat, k < np + nr →
    ∃ v ty loc,
      env.get k = some v ∧
      listGetOpt slotTys k = some ty ∧
      listGetOpt slotLocs k = some loc ∧
      valHasMirRegTy ty v ∧
      locHoldsValMem allowSlice mem gb gl regs loc v

private theorem envLocsOk_clobber_append {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr d rd : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs regs' : Radix Nat}
    {killFlags : Bool} {newV : Val} {newTy : MirRegTy} {newLoc : A64Loc}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs)
    (hSlotLt : np + nr < 16 ^ d)
    (hGprPres : ∀ r, r < 19 → r ≠ rd → regs'.get r = regs.get r)
    (hFlagsPres : killFlags = false →
      a64RegGet regs' A64_N = a64RegGet regs A64_N ∧
      a64RegGet regs' A64_Z = a64RegGet regs A64_Z ∧
      a64RegGet regs' A64_C = a64RegGet regs A64_C ∧
      a64RegGet regs' A64_V = a64RegGet regs A64_V)
    (hNewTy : valHasMirRegTy newTy newV)
    (hNewLoc : locHoldsValMem allowSlice mem gb gl regs' newLoc newV)
    (hRegLt : ∀ k r, listGetOpt slotLocs k = some (.reg r) → r < 19) :
    envLocsOk allowSlice mem gb gl np (nr + 1) (env.putDepth d (np + nr) newV)
      (slotTys ++ [newTy]) (clobberLocs rd killFlags slotLocs ++ [newLoc]) regs' := by
  rcases hOk with ⟨hLenT, hLenL, hSlots⟩
  refine ⟨by simp [hLenT]; omega, by simp [clobberLocs_length, hLenL]; omega, ?_⟩
  intro k hk
  by_cases hLast : k = np + nr
  · subst hLast
    refine ⟨newV, newTy, newLoc, Radix.get_putDepth_self d env (np + nr) newV hSlotLt, ?_, ?_, hNewTy, hNewLoc⟩
    · have h1 := listGetOpt_append_right slotTys [newTy] 0
      rw [hLenT, Nat.add_zero] at h1; exact h1
    · have h1 := listGetOpt_append_right (clobberLocs rd killFlags slotLocs) [newLoc] 0
      rw [clobberLocs_length, hLenL, Nat.add_zero] at h1; exact h1
  · have hkLt : k < np + nr := by omega
    rcases hSlots k hkLt with ⟨v, ty, loc, hEnv, hTy, hLoc, hValTy, hLocVal⟩
    have hEnv' : (env.putDepth d (np + nr) newV).get k = some v := by
      rw [radix_get_putDepth_ne_lt d env (np + nr) k newV hSlotLt (by omega) (by omega)]
      exact hEnv
    have hTy' : listGetOpt (slotTys ++ [newTy]) k = some ty := by
      rw [listGetOpt_append_left slotTys [newTy] k (by omega)]; exact hTy
    cases loc with
    | dead =>
      have hLoc' : listGetOpt (clobberLocs rd killFlags slotLocs ++ [newLoc]) k = some .dead := by
        rw [listGetOpt_append_left (clobberLocs rd killFlags slotLocs) [newLoc] k (by rw [clobberLocs_length]; omega)]
        simp only [listGetOpt_clobberLocs, hLoc, Option.map_some]
      exact ⟨v, ty, .dead, hEnv', hTy', hLoc', hValTy, trivial⟩
    | reg r =>
      have hLoc' : listGetOpt (clobberLocs rd killFlags slotLocs ++ [newLoc]) k =
          some (if Nat.beq r rd then .dead else .reg r) := by
        rw [listGetOpt_append_left (clobberLocs rd killFlags slotLocs) [newLoc] k (by rw [clobberLocs_length]; omega)]
        simp only [listGetOpt_clobberLocs, hLoc, Option.map_some]
      cases hEq : Nat.beq r rd with
      | true =>
        rw [hEq] at hLoc'; simp only [↓reduceIte] at hLoc'
        exact ⟨v, ty, .dead, hEnv', hTy', hLoc', hValTy, trivial⟩
      | false =>
        rw [hEq] at hLoc'; simp only [Bool.false_eq_true, ↓reduceIte] at hLoc'
        have hNe : r ≠ rd := fun h => by rw [h, Nat.beq_refl] at hEq; nomatch hEq
        have hRLt19 : r < 19 := hRegLt k r hLoc
        have hGetEq := hGprPres r hRLt19 hNe
        refine ⟨v, ty, .reg r, hEnv', hTy', hLoc', hValTy, ?_⟩
        cases v with
        | Arr vr =>
          simp only [locHoldsValMem, valInRegMem] at hLocVal ⊢
          rcases hLocVal with ⟨hAs, ptr, xs, hPtrReg, hVr, hLd, hNoG⟩
          exact ⟨hAs, ptr, xs, by rw [hGetEq]; exact hPtrReg, hVr, hLd, hNoG⟩
        | _ =>
          first
          | (simp only [locHoldsValMem, valInRegMem] at hLocVal ⊢; rw [hGetEq]; exact hLocVal)
          | exact hLocVal
    | flags cc =>
      have hLoc' : listGetOpt (clobberLocs rd killFlags slotLocs ++ [newLoc]) k =
          some (if killFlags then .dead else .flags cc) := by
        rw [listGetOpt_append_left (clobberLocs rd killFlags slotLocs) [newLoc] k (by rw [clobberLocs_length]; omega)]
        simp only [listGetOpt_clobberLocs, hLoc, Option.map_some]
      cases hKf : killFlags with
      | true =>
        rw [hKf] at hLoc'; simp only [↓reduceIte] at hLoc'
        exact ⟨v, ty, .dead, hEnv', hTy', hLoc', hValTy, trivial⟩
      | false =>
        rw [hKf] at hLoc'; simp only [Bool.false_eq_true, ↓reduceIte] at hLoc'
        rcases hFlagsPres hKf with ⟨hN, hZ, hC, hV⟩
        refine ⟨v, ty, .flags cc, hEnv', hTy', hLoc', hValTy, ?_⟩
        cases v with
        | Bool b =>
          simp only [locHoldsValMem, a64FlagsValid] at hLocVal ⊢
          rw [hN, hZ, hC, hV]; exact hLocVal
        | _ => exact hLocVal

private theorem clobberLocs_reg_lt {rd : Nat} {kf : Bool} {ls : List A64Loc}
    (hOld : ∀ k r, listGetOpt ls k = some (.reg r) → r < 19) :
    ∀ k r, listGetOpt (clobberLocs rd kf ls) k = some (.reg r) → r < 19 := by
  intro k r h
  rw [listGetOpt_clobberLocs] at h
  cases hG : listGetOpt ls k with
  | none => rw [hG] at h; nomatch h
  | some loc =>
    rw [hG] at h
    simp only [Option.map_some] at h
    cases loc with
    | dead => nomatch h
    | flags _ =>
      cases kf <;> nomatch h
    | reg r0 =>
      dsimp only at h
      cases hEq : Nat.beq r0 rd with
      | true => rw [hEq] at h; simp only [↓reduceIte] at h; nomatch h
      | false =>
        rw [hEq] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, A64Loc.reg.injEq] at h
        subst h; exact hOld k r0 hG

private theorem append_reg_lt {ls : List A64Loc} {newLoc : A64Loc}
    (hOld : ∀ k r, listGetOpt ls k = some (.reg r) → r < 19)
    (hNew : ∀ r, newLoc = .reg r → r < 19) :
    ∀ k r, listGetOpt (ls ++ [newLoc]) k = some (.reg r) → r < 19 := by
  intro k r h
  by_cases hLt : k < ls.length
  · rw [listGetOpt_append_left ls [newLoc] k hLt] at h
    exact hOld k r h
  · have hGe : ls.length ≤ k := by omega
    have hDiff : k = ls.length + (k - ls.length) := by omega
    rw [hDiff, listGetOpt_append_right] at h
    cases hk : k - ls.length with
    | zero =>
      rw [hk] at h; simp only [listGetOpt, Option.some.injEq] at h
      exact hNew r h
    | succ m =>
      rw [hk] at h; nomatch h

private theorem opndMatchesWordReg_sound {Wo : Oracle} {X : Exts}
    {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    {o : Opnd (A64PhysD Wo X)} {w : W} {reg : Nat}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs)
    (hMatch : opndMatchesWordReg np slotTys slotLocs o w reg = true) :
    ∃ x : Nat,
      evalOpnd (D := A64PhysD Wo X) np nr env o = some (.Word w x) ∧
      a64RegGet regs reg % w.modulus = x % w.modulus ∧
      (allowSlice = true → x < w.modulus) := by
  rcases hOk with ⟨hLenT, hLenL, hSlots⟩
  cases o with
  | Param k =>
    unfold opndMatchesWordReg at hMatch
    simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
    rcases hMatch with ⟨hkNp, hMatch⟩
    cases hTy : listGetOpt slotTys k with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      rw [hTy] at hMatch
      cases ty with
      | Word w' =>
        cases hLoc : listGetOpt slotLocs k with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | reg r =>
            simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
            rcases hMatch with ⟨⟨hw, hr19⟩, hRegEq⟩
            have hwEq : w' = w := W.eq_of_beq hw; subst hwEq
            have hrEq : r = reg := Nat.eq_of_beq_eq_true hRegEq; subst hrEq
            rcases hSlots k (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with hTyEq; subst hTyEq
            rw [hLoc] at hLoc0; injection hLoc0 with hLocEq; subst hLocEq
            cases v with
            | Word w2 x =>
              have hw2 : w' = w2 := hValTy; subst hw2
              simp only [locHoldsValMem, valInRegMem] at hLocVal
              refine ⟨x, ?_, ?_, hLocVal.2⟩
              · simp [evalOpnd, natBlt_eq_true.mpr hkNp, hEnv]
              · unfold a64RegGet
                have hNe31 : Nat.beq r 31 = false := by
                  cases hb : Nat.beq r 31 with
                  | false => rfl
                  | true => have := Nat.eq_of_beq_eq_true hb; omega
                rw [hNe31, hLocVal.1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
            | _ => exact False.elim hValTy
          | flags _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Res k =>
    unfold opndMatchesWordReg at hMatch; dsimp only at hMatch
    cases hTy : listGetOpt slotTys (np + k) with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      have hkLt : np + k < slotTys.length := by
        by_cases h : np + k < slotTys.length
        · exact h
        · exfalso
          have hNone : ∀ (xs : List MirRegTy) (i : Nat), xs.length ≤ i → listGetOpt xs i = none := by
            intro xs; induction xs with
            | nil => intro _ _; rfl
            | cons _ rest ih =>
              intro i hi; cases i with
              | zero => simp at hi
              | succ j => exact ih j (by simp at hi; omega)
          rw [hNone slotTys (np + k) (by omega)] at hTy; nomatch hTy
      have hkNr : k < nr := by omega
      rw [hTy] at hMatch
      cases ty with
      | Word w' =>
        cases hLoc : listGetOpt slotLocs (np + k) with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | reg r =>
            simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
            rcases hMatch with ⟨⟨hw, hr19⟩, hRegEq⟩
            have hwEq : w' = w := W.eq_of_beq hw; subst hwEq
            have hrEq : r = reg := Nat.eq_of_beq_eq_true hRegEq; subst hrEq
            rcases hSlots (np + k) (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with hTyEq; subst hTyEq
            rw [hLoc] at hLoc0; injection hLoc0 with hLocEq; subst hLocEq
            cases v with
            | Word w2 x =>
              have hw2 : w' = w2 := hValTy; subst hw2
              simp only [locHoldsValMem, valInRegMem] at hLocVal
              refine ⟨x, ?_, ?_, hLocVal.2⟩
              · simp [evalOpnd, natBlt_eq_true.mpr hkNr, hEnv]
              · unfold a64RegGet
                have hNe31 : Nat.beq r 31 = false := by
                  cases hb : Nat.beq r 31 with
                  | false => rfl
                  | true => have := Nat.eq_of_beq_eq_true hb; omega
                rw [hNe31, hLocVal.1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
            | _ => exact False.elim hValTy
          | flags _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Lit v =>
    unfold opndMatchesWordReg at hMatch
    cases v with
    | Word w' x =>
      simp only [Bool.and_eq_true] at hMatch
      rcases hMatch with ⟨⟨hw, hx0⟩, hReg31⟩
      have hwEq : w' = w := W.eq_of_beq hw; subst hwEq
      have hxEq : x = 0 := Nat.eq_of_beq_eq_true hx0; subst hxEq
      have hRegEq : reg = 31 := Nat.eq_of_beq_eq_true hReg31; subst hRegEq
      refine ⟨0, rfl, ?_, fun _ => by cases w' <;> decide⟩
      rw [a64RegGet_xzr, Nat.zero_mod]
    | _ => nomatch hMatch

private theorem opndIsWordLit_sound {Wo : Oracle} {X : Exts}
    {np nr : Nat} {env : Radix Val}
    {o : Opnd (A64PhysD Wo X)} {w : W} {imm : Nat}
    (hMatch : opndIsWordLit o w imm = true) :
    ∃ x : Nat,
      evalOpnd (D := A64PhysD Wo X) np nr env o = some (.Word w x) ∧
      x % w.modulus = imm % w.modulus := by
  cases o with
  | Lit v =>
    cases v with
    | Word w' x =>
      unfold opndIsWordLit at hMatch
      simp only [Bool.and_eq_true] at hMatch
      have hwEq : w' = w := W.eq_of_beq hMatch.1; subst hwEq
      exact ⟨x, rfl, Nat.eq_of_beq_eq_true hMatch.2⟩
    | _ => nomatch hMatch
  | Param _ | Res _ => nomatch hMatch

private theorem listGetOpt_some_lt {α : Type} :
    ∀ {xs : List α} {k : Nat} {v : α}, listGetOpt xs k = some v → k < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (listGetOpt_some_lt h)

private theorem opndMatchesWordReg_exact {Wo : Oracle} {X : Exts}
    {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    {o : Opnd (A64PhysD Wo X)} {w : W} {reg : Nat}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs)
    (hMatch : opndMatchesWordReg np slotTys slotLocs o w reg = true) :
    ∃ x : Nat,
      evalOpnd (D := A64PhysD Wo X) np nr env o = some (.Word w x) ∧
      a64RegGet regs reg = x % w.modulus := by
  rcases hOk with ⟨hLenT, _, hSlots⟩
  cases o with
  | Param k =>
    unfold opndMatchesWordReg at hMatch
    simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
    rcases hMatch with ⟨hkNp, hMatch⟩
    cases hTy : listGetOpt slotTys k with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      rw [hTy] at hMatch
      cases ty with
      | Word w' =>
        cases hLoc : listGetOpt slotLocs k with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | reg r =>
            simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
            rcases hMatch with ⟨⟨hw, hr19⟩, hRegEq⟩
            have hwEq : w' = w := W.eq_of_beq hw; subst hwEq
            have hrEq : r = reg := Nat.eq_of_beq_eq_true hRegEq; subst hrEq
            rcases hSlots k (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with hTyEq; subst hTyEq
            rw [hLoc] at hLoc0; injection hLoc0 with hLocEq; subst hLocEq
            cases v with
            | Word w2 x =>
              have hw2 : w' = w2 := hValTy; subst hw2
              simp only [locHoldsValMem, valInRegMem] at hLocVal
              refine ⟨x, by simp [evalOpnd, natBlt_eq_true.mpr hkNp, hEnv], ?_⟩
              unfold a64RegGet
              have hNe31 : Nat.beq r 31 = false := by
                cases hb : Nat.beq r 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
              rw [hNe31, hLocVal.1]; rfl
            | _ => exact False.elim hValTy
          | flags _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Res k =>
    unfold opndMatchesWordReg at hMatch; dsimp only at hMatch
    cases hTy : listGetOpt slotTys (np + k) with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      have hkLt := listGetOpt_some_lt hTy
      have hkNr : k < nr := by omega
      rw [hTy] at hMatch
      cases ty with
      | Word w' =>
        cases hLoc : listGetOpt slotLocs (np + k) with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | reg r =>
            simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
            rcases hMatch with ⟨⟨hw, hr19⟩, hRegEq⟩
            have hwEq : w' = w := W.eq_of_beq hw; subst hwEq
            have hrEq : r = reg := Nat.eq_of_beq_eq_true hRegEq; subst hrEq
            rcases hSlots (np + k) (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with hTyEq; subst hTyEq
            rw [hLoc] at hLoc0; injection hLoc0 with hLocEq; subst hLocEq
            cases v with
            | Word w2 x =>
              have hw2 : w' = w2 := hValTy; subst hw2
              simp only [locHoldsValMem, valInRegMem] at hLocVal
              refine ⟨x, by simp [evalOpnd, natBlt_eq_true.mpr hkNr, hEnv], ?_⟩
              unfold a64RegGet
              have hNe31 : Nat.beq r 31 = false := by
                cases hb : Nat.beq r 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
              rw [hNe31, hLocVal.1]; rfl
            | _ => exact False.elim hValTy
          | flags _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Lit v =>
    unfold opndMatchesWordReg at hMatch
    cases v with
    | Word w' x =>
      simp only [Bool.and_eq_true] at hMatch
      rcases hMatch with ⟨⟨hw, hx0⟩, hReg31⟩
      have hwEq : w' = w := W.eq_of_beq hw; subst hwEq
      have hxEq : x = 0 := Nat.eq_of_beq_eq_true hx0; subst hxEq
      have hRegEq : reg = 31 := Nat.eq_of_beq_eq_true hReg31; subst hRegEq
      exact ⟨0, rfl, by simp [a64RegGet]⟩
    | _ => nomatch hMatch

private theorem opndWordReg?_sound {Wo : Oracle} {X : Exts}
    {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    {o : Opnd (A64PhysD Wo X)} {w : W} {r : Nat}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs)
    (hReg : opndWordReg? np slotTys slotLocs o w = some r) :
    r < 19 ∧
    ∃ x : Nat,
      evalOpnd (D := A64PhysD Wo X) np nr env o = some (.Word w x) ∧
      regs.get r = some (x % w.modulus) := by
  rcases hOk with ⟨hLenT, _, hSlots⟩
  cases o with
  | Lit _ => nomatch hReg
  | Param k =>
    unfold opndWordReg? at hReg; dsimp only at hReg
    cases hkB : natBlt k np with
    | false => rw [hkB] at hReg; simp at hReg
    | true =>
      rw [hkB] at hReg; simp only [↓reduceIte] at hReg
      have hkNp : k < np := natBlt_eq_true.mp hkB
      cases hTy : listGetOpt slotTys k with
      | none => rw [hTy] at hReg; nomatch hReg
      | some ty =>
        rw [hTy] at hReg
        cases ty with
        | Word w' =>
          cases hLoc : listGetOpt slotLocs k with
          | none => rw [hLoc] at hReg; nomatch hReg
          | some loc =>
            rw [hLoc] at hReg
            cases loc with
            | reg r0 =>
              dsimp only at hReg
              cases hCond : (W.beq w' w && natBlt r0 19) with
              | false => rw [hCond] at hReg; simp at hReg
              | true =>
                rw [hCond] at hReg; simp only [↓reduceIte, Option.some.injEq] at hReg
                subst hReg
                simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
                have hwEq := W.eq_of_beq hCond.1; subst hwEq
                rcases hSlots k (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
                rw [hTy] at hTy0; injection hTy0 with h1; subst h1
                rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
                cases v with
                | Word w'' x =>
                  have hw2 : w' = w'' := hValTy; subst hw2
                  exact ⟨hCond.2, x, by simp [evalOpnd, hkB, hEnv], hLocVal.1⟩
                | _ => exact False.elim hValTy
            | flags _ | dead => nomatch hReg
        | _ => nomatch hReg
  | Res k =>
    unfold opndWordReg? at hReg; dsimp only at hReg
    cases hTy : listGetOpt slotTys (np + k) with
    | none => rw [hTy] at hReg; nomatch hReg
    | some ty =>
      have hkLt := listGetOpt_some_lt hTy
      have hkNr : k < nr := by omega
      rw [hTy] at hReg
      cases ty with
      | Word w' =>
        cases hLoc : listGetOpt slotLocs (np + k) with
        | none => rw [hLoc] at hReg; nomatch hReg
        | some loc =>
          rw [hLoc] at hReg
          cases loc with
          | reg r0 =>
            dsimp only at hReg
            cases hCond : (W.beq w' w && natBlt r0 19) with
            | false => rw [hCond] at hReg; simp at hReg
            | true =>
              rw [hCond] at hReg; simp only [↓reduceIte, Option.some.injEq] at hReg
              subst hReg
              simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
              have hwEq := W.eq_of_beq hCond.1; subst hwEq
              rcases hSlots (np + k) (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
              rw [hTy] at hTy0; injection hTy0 with h1; subst h1
              rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
              cases v with
              | Word w'' x =>
                have hw2 : w' = w'' := hValTy; subst hw2
                exact ⟨hCond.2, x, by simp [evalOpnd, natBlt_eq_true.mpr hkNr, hEnv], hLocVal.1⟩
              | _ => exact False.elim hValTy
          | flags _ | dead => nomatch hReg
      | _ => nomatch hReg

private theorem opndIsFlagCond_sound {Wo : Oracle} {X : Exts}
    {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    {o : Opnd (A64PhysD Wo X)} {cc : Nat}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs)
    (hMatch : opndIsFlagCond np slotTys slotLocs o cc = true) :
    ∃ b : Bool,
      evalOpnd (D := A64PhysD Wo X) np nr env o = some (.Bool b) ∧
      a64FlagsValid regs ∧
      evalA64Cond cc
        (a64RegGet regs A64_N) (a64RegGet regs A64_Z)
        (a64RegGet regs A64_C) (a64RegGet regs A64_V) = b := by
  rcases hOk with ⟨hLenT, _, hSlots⟩
  cases o with
  | Param k =>
    unfold opndIsFlagCond at hMatch
    simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
    rcases hMatch with ⟨hkNp, hMatch⟩
    cases hTy : listGetOpt slotTys k with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      rw [hTy] at hMatch
      cases ty with
      | BoolTy =>
        cases hLoc : listGetOpt slotLocs k with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | flags c' =>
            have hcEq : c' = cc := Nat.eq_of_beq_eq_true hMatch; subst hcEq
            rcases hSlots k (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with h1; subst h1
            rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
            cases v with
            | Bool b =>
              exact ⟨b, by simp [evalOpnd, natBlt_eq_true.mpr hkNp, hEnv], hLocVal.1, hLocVal.2⟩
            | _ => exact False.elim hValTy
          | reg _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Res k =>
    unfold opndIsFlagCond at hMatch; dsimp only at hMatch
    cases hTy : listGetOpt slotTys (np + k) with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      have hkLt := listGetOpt_some_lt hTy
      have hkNr : k < nr := by omega
      rw [hTy] at hMatch
      cases ty with
      | BoolTy =>
        cases hLoc : listGetOpt slotLocs (np + k) with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | flags c' =>
            have hcEq : c' = cc := Nat.eq_of_beq_eq_true hMatch; subst hcEq
            rcases hSlots (np + k) (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with h1; subst h1
            rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
            cases v with
            | Bool b =>
              exact ⟨b, by simp [evalOpnd, natBlt_eq_true.mpr hkNr, hEnv], hLocVal.1, hLocVal.2⟩
            | _ => exact False.elim hValTy
          | reg _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Lit _ => nomatch hMatch

private theorem opndInExactReg_sound {Wo : Oracle} {X : Exts}
    {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    {o : Opnd (A64PhysD Wo X)} {ty : MirRegTy} {reg : Nat}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs)
    (hMatch : opndInExactReg np slotTys slotLocs o ty reg = true) :
    ∃ v : Val,
      evalOpnd (D := A64PhysD Wo X) np nr env o = some v ∧
      valHasMirRegTy ty v ∧
      valInRegMem allowSlice mem gb gl regs reg v := by
  rcases hOk with ⟨hLenT, _, hSlots⟩
  unfold opndInExactReg at hMatch
  simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
  rcases hMatch with ⟨_, hMatch⟩
  cases o with
  | Param k =>
    simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
    rcases hMatch with ⟨hkNp, hMatch⟩
    cases hTy : listGetOpt slotTys k with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty' =>
      cases hLoc : listGetOpt slotLocs k with
      | none => simp [hTy, hLoc] at hMatch
      | some loc =>
        rw [hTy, hLoc] at hMatch
        cases loc with
        | reg r =>
          simp only [Bool.and_eq_true] at hMatch
          have hTyEq := MirRegTy.eq_of_beq hMatch.1; subst hTyEq
          have hrEq := Nat.eq_of_beq_eq_true hMatch.2; subst hrEq
          rcases hSlots k (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
          rw [hTy] at hTy0; injection hTy0 with h1; subst h1
          rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
          exact ⟨v, by simp [evalOpnd, natBlt_eq_true.mpr hkNp, hEnv], hValTy, hLocVal⟩
        | flags _ | dead => nomatch hMatch
  | Res k =>
    dsimp only at hMatch
    cases hTy : listGetOpt slotTys (np + k) with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty' =>
      have hkLt := listGetOpt_some_lt hTy
      have hkNr : k < nr := by omega
      cases hLoc : listGetOpt slotLocs (np + k) with
      | none => simp [hTy, hLoc] at hMatch
      | some loc =>
        rw [hTy, hLoc] at hMatch
        cases loc with
        | reg r =>
          simp only [Bool.and_eq_true] at hMatch
          have hTyEq := MirRegTy.eq_of_beq hMatch.1; subst hTyEq
          have hrEq := Nat.eq_of_beq_eq_true hMatch.2; subst hrEq
          rcases hSlots (np + k) (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
          rw [hTy] at hTy0; injection hTy0 with h1; subst h1
          rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
          exact ⟨v, by simp [evalOpnd, natBlt_eq_true.mpr hkNr, hEnv], hValTy, hLocVal⟩
        | flags _ | dead => nomatch hMatch
  | Lit _ => nomatch hMatch

private theorem checkEdgeArgsMatch_sound {Wo : Oracle} {X : Exts}
    {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs) :
    ∀ {args : List (Opnd (A64PhysD Wo X))} {dstTys : List MirRegTy} {dstRegs : List Nat},
      checkEdgeArgsMatch np slotTys slotLocs args dstTys dstRegs = true →
      ∃ vs : List Val,
        evalOpnds (D := A64PhysD Wo X) np nr env args = some vs ∧
        valsMatchRegTys dstTys vs ∧
        paramsInRegsMem allowSlice mem gb gl dstRegs vs regs
  | [], [], [], _ => ⟨[], rfl, trivial, trivial⟩
  | o :: os, ty :: tys, r :: rs, hChk => by
    unfold checkEdgeArgsMatch at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases opndInExactReg_sound hOk hChk.1 with ⟨v, hEv1, hTy1, hReg1⟩
    rcases checkEdgeArgsMatch_sound hOk hChk.2 with ⟨vs, hEvRest, hTyRest, hRegRest⟩
    refine ⟨v :: vs, ?_, ⟨hTy1, hTyRest⟩, ⟨hReg1, hRegRest⟩⟩
    unfold evalOpnds; rw [hEv1, hEvRest]
  | [], _ :: _, _, h => nomatch h
  | [], [], _ :: _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], h => nomatch h

private theorem opndMatchesAnyWordReg_sound {Wo : Oracle} {X : Exts}
    {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    {o : Opnd (A64PhysD Wo X)} {wTest : W} {reg : Nat}
    (hOk : envLocsOk true mem gb gl np nr env slotTys slotLocs regs)
    (hMatch : opndMatchesAnyWordReg np slotTys slotLocs o wTest reg = true) :
    ∃ (w' : W) (x : Nat),
      evalOpnd (D := A64PhysD Wo X) np nr env o = some (.Word w' x) ∧
      x < w'.modulus ∧
      a64RegGet regs reg % wTest.modulus = x := by
  rcases hOk with ⟨hLenT, _, hSlots⟩
  have hModEq : ∀ (w' : W) (x : Nat), x < w'.modulus →
      (W.beq wTest w' || W.beq wTest .W64) = true → x % wTest.modulus = x := by
    intro w' x hx hW
    simp only [Bool.or_eq_true] at hW
    rcases hW with hEq | h64
    · have hw := W.eq_of_beq hEq; subst hw; exact Nat.mod_eq_of_lt hx
    · have hw := W.eq_of_beq h64; subst hw
      have hLe : w'.modulus ≤ W.W64.modulus := by cases w' <;> decide
      exact Nat.mod_eq_of_lt (by omega)
  unfold opndMatchesAnyWordReg at hMatch
  simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
  rcases hMatch with ⟨hReg19, hMatch⟩
  cases o with
  | Param k =>
    simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
    rcases hMatch with ⟨hkNp, hMatch⟩
    cases hTy : listGetOpt slotTys k with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      rw [hTy] at hMatch
      cases ty with
      | Word w' =>
        cases hLoc : listGetOpt slotLocs k with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | reg r =>
            simp only [Bool.and_eq_true] at hMatch
            rcases hMatch with ⟨hW, hREq⟩
            have hrEq : r = reg := Nat.eq_of_beq_eq_true hREq; subst hrEq
            rcases hSlots k (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with h1; subst h1
            rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
            cases v with
            | Word w2 x =>
              have hw2 : w' = w2 := hValTy; subst hw2
              simp only [locHoldsValMem, valInRegMem] at hLocVal
              have hxLt : x < w'.modulus := hLocVal.2 trivial
              refine ⟨w', x, by simp [evalOpnd, natBlt_eq_true.mpr hkNp, hEnv], hxLt, ?_⟩
              unfold a64RegGet
              have hNe31 : Nat.beq r 31 = false := by
                cases hb : Nat.beq r 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
              rw [hNe31, hLocVal.1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hxLt]
              exact hModEq w' x hxLt hW
            | _ => exact False.elim hValTy
          | flags _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Res k =>
    dsimp only at hMatch
    cases hTy : listGetOpt slotTys (np + k) with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      have hkLt := listGetOpt_some_lt hTy
      have hkNr : k < nr := by omega
      rw [hTy] at hMatch
      cases ty with
      | Word w' =>
        cases hLoc : listGetOpt slotLocs (np + k) with
        | none => rw [hLoc] at hMatch; nomatch hMatch
        | some loc =>
          rw [hLoc] at hMatch
          cases loc with
          | reg r =>
            simp only [Bool.and_eq_true] at hMatch
            rcases hMatch with ⟨hW, hREq⟩
            have hrEq : r = reg := Nat.eq_of_beq_eq_true hREq; subst hrEq
            rcases hSlots (np + k) (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with h1; subst h1
            rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
            cases v with
            | Word w2 x =>
              have hw2 : w' = w2 := hValTy; subst hw2
              simp only [locHoldsValMem, valInRegMem] at hLocVal
              have hxLt : x < w'.modulus := hLocVal.2 trivial
              refine ⟨w', x, by simp [evalOpnd, natBlt_eq_true.mpr hkNr, hEnv], hxLt, ?_⟩
              unfold a64RegGet
              have hNe31 : Nat.beq r 31 = false := by
                cases hb : Nat.beq r 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
              rw [hNe31, hLocVal.1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hxLt]
              exact hModEq w' x hxLt hW
            | _ => exact False.elim hValTy
          | flags _ | dead => nomatch hMatch
      | _ => nomatch hMatch
  | Lit _ => nomatch hMatch

private theorem opndInRetReg0_sound {Wo : Oracle} {X : Exts}
    {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {np nr : Nat} {env : Radix Val}
    {slotTys : List MirRegTy} {slotLocs : List A64Loc} {regs : Radix Nat}
    {o : Opnd (A64PhysD Wo X)}
    (hOk : envLocsOk allowSlice mem gb gl np nr env slotTys slotLocs regs)
    (hMatch : opndInRetReg0 np slotTys slotLocs o = true) :
    ∃ v : Val,
      evalOpnd (D := A64PhysD Wo X) np nr env o = some v ∧
      retInRegs a64Conv.retRegs [v] regs := by
  rcases hOk with ⟨hLenT, _, hSlots⟩
  have retOfVal : ∀ ty v, valHasMirRegTy ty v → valInRegMem allowSlice mem gb gl regs 0 v →
      (match ty with | .Word _ | .BoolTy | .Ptr => True | _ => False) →
      retInRegs a64Conv.retRegs [v] regs := by
    intro ty v hVT hVR hGood
    cases ty <;> try exact False.elim hGood
    · cases v <;> try exact False.elim hVT
      exact hVR
    · cases v <;> try exact False.elim hVT
      exact hVR.1
    · cases v <;> try exact False.elim hVT
      exact hVR
  cases o with
  | Param k =>
    unfold opndInRetReg0 at hMatch; dsimp only at hMatch
    simp only [Bool.and_eq_true, natBlt_eq_true] at hMatch
    rcases hMatch with ⟨hkNp, hMatch⟩
    cases hTy : listGetOpt slotTys k with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      cases hLoc : listGetOpt slotLocs k with
      | none => simp [hTy, hLoc] at hMatch
      | some loc =>
        rw [hTy, hLoc] at hMatch
        cases loc with
        | reg r =>
          cases r with
          | succ _ => cases ty <;> simp at hMatch
          | zero =>
            rcases hSlots k (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with h1; subst h1
            rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
            refine ⟨v, by simp [evalOpnd, natBlt_eq_true.mpr hkNp, hEnv], ?_⟩
            apply retOfVal ty v hValTy hLocVal
            cases ty <;> first | trivial | simp at hMatch
        | flags _ | dead => cases ty <;> simp at hMatch
  | Res k =>
    unfold opndInRetReg0 at hMatch; dsimp only at hMatch
    cases hTy : listGetOpt slotTys (np + k) with
    | none => rw [hTy] at hMatch; nomatch hMatch
    | some ty =>
      have hkLt := listGetOpt_some_lt hTy
      have hkNr : k < nr := by omega
      cases hLoc : listGetOpt slotLocs (np + k) with
      | none => simp [hTy, hLoc] at hMatch
      | some loc =>
        rw [hTy, hLoc] at hMatch
        cases loc with
        | reg r =>
          cases r with
          | succ _ => cases ty <;> simp at hMatch
          | zero =>
            rcases hSlots (np + k) (by omega) with ⟨v, ty0, loc0, hEnv, hTy0, hLoc0, hValTy, hLocVal⟩
            rw [hTy] at hTy0; injection hTy0 with h1; subst h1
            rw [hLoc] at hLoc0; injection hLoc0 with h2; subst h2
            refine ⟨v, by simp [evalOpnd, natBlt_eq_true.mpr hkNr, hEnv], ?_⟩
            apply retOfVal ty v hValTy hLocVal
            cases ty <;> first | trivial | simp at hMatch
        | flags _ | dead => cases ty <;> simp at hMatch
  | Lit _ => nomatch hMatch

private theorem w_beq_refl (w : W) : W.beq w w = true := by cases w <;> rfl
private theorem bin_beq_refl (b : Bin) : Bin.beq b b = true := by cases b <;> rfl

private theorem evalWrapBin_bridge_eq {b : Bin} {w : W} {pk : PrimKey} (x y : Nat)
    (hOk : a64BridgeBinOk b pk = true) :
    ∃ r : Nat,
      evalWrapBin b w pk x y = some r ∧
      evalWrapBin b w (.ArithWrap b .U w) (x % w.modulus) (y % w.modulus) = some r := by
  cases b with
  | Add | Sub | Mul | And | Or | Xor =>
    refine ⟨_, rfl, ?_⟩
    simp only [evalWrapBin, Nat.mod_mod]
  | Shl =>
    refine ⟨_, rfl, ?_⟩
    have hModBits : (y % w.modulus) % w.bits = y % w.bits := by
      cases w with
      | W8  => change (y % 256) % 8 = y % 8; omega
      | W16 => change (y % 65536) % 16 = y % 16; omega
      | W32 => change (y % 4294967296) % 32 = y % 32; omega
      | W64 => change (y % 18446744073709551616) % 64 = y % 64; omega
    simp only [evalWrapBin, Nat.mod_mod, hModBits]
  | Shr =>
    have hUns : pk.isSigned = false := by
      unfold a64BridgeBinOk at hOk
      cases h : pk.isSigned with
      | false => rfl
      | true => rw [h] at hOk; nomatch hOk
    refine ⟨_, rfl, ?_⟩
    have hModBits : (y % w.modulus) % w.bits = y % w.bits := by
      cases w with
      | W8  => change (y % 256) % 8 = y % 8; omega
      | W16 => change (y % 65536) % 16 = y % 16; omega
      | W32 => change (y % 4294967296) % 32 = y % 32; omega
      | W64 => change (y % 18446744073709551616) % 64 = y % 64; omega
    dsimp only [evalWrapBin]
    rw [hUns, Nat.mod_mod, hModBits]; rfl
  | Div | Rem => nomatch hOk

private theorem evalWrapBin_comm {b : Bin} {w : W} {pk : PrimKey} (x y : Nat)
    (hComm : binIsComm b = true) :
    evalWrapBin b w pk x y = evalWrapBin b w pk y x := by
  cases b with
  | Add => simp only [evalWrapBin, Nat.add_comm]
  | Mul => simp only [evalWrapBin, Nat.mul_comm]
  | And =>
    dsimp only [evalWrapBin]
    exact congrArg some (Nat.and_comm (x % w.modulus) (y % w.modulus))
  | Or  =>
    dsimp only [evalWrapBin]
    exact congrArg some (Nat.or_comm (x % w.modulus) (y % w.modulus))
  | Xor =>
    dsimp only [evalWrapBin]
    exact congrArg some (Nat.xor_comm (x % w.modulus) (y % w.modulus))
  | Sub | Shl | Shr | Div | Rem => nomatch hComm

private theorem a64PhysStepOp_cmp (X : Exts) (rel : CmpRel) (sg : Sg) (w : W) (x y : Nat) (st : A64PhysSt) :
    a64PhysStepOp X (.Sel (.Mir (.Cmp rel sg w))) [.Word w x, .Word w y] st =
      .Next [.Bool (evalCmp rel sg w x y)] st := by
  have hw := w_beq_refl w
  simp [a64PhysStepOp, a64SelStepOp, mirStepOp, coreStepOp, mirOpToCoreOp,
        embedCoreVal, projectMirVal, hw]

private theorem a64PhysStepOp_wrap (X : Exts) (b : Bin) (w : W) (pk : PrimKey) (x y r : Nat) (st : A64PhysSt)
    (hEv : evalWrapBin b w pk x y = some r) :
    a64PhysStepOp X (.Sel (.Mir (.Wrap b w pk))) [.Word w x, .Word w y] st =
      .Next [.Word w r] st := by
  have hw := w_beq_refl w
  dsimp only [a64PhysStepOp, a64SelStepOp, mirStepOp, List.map, embedCoreVal, projectMirVal, mirOpToCoreOp]
  unfold coreStepOp
  dsimp only
  cases b <;> simp only [hw, Bool.and_self, ↓reduceIte, hEv] <;> rfl

private theorem a64PhysStepOp_select (X : Exts) (c : Bool) (w : W) (x1 x2 : Nat) (st : A64PhysSt) :
    a64PhysStepOp X (.Sel (.Mir .Select)) [.Bool c, .Word w x1, .Word w x2] st =
      .Next [if c then .Word w x1 else .Word w x2] st := by
  cases c <;> rfl

private theorem a64PhysStepOp_clz (X : Exts) (w : W) (x : Nat) (st : A64PhysSt) :
    a64PhysStepOp X (.Sel (.Clz w)) [.Word w x] st =
      .Next [.Word w (k_clz_nat w x)] st := by
  have hw : W.beq w w = true := by cases w <;> rfl
  simp [a64PhysStepOp, a64SelStepOp, embedCoreVal, projectMirVal, hw]

private theorem a64PhysStepOp_rbit (X : Exts) (w : W) (x : Nat) (st : A64PhysSt) :
    a64PhysStepOp X (.Sel (.Rbit w)) [.Word w x] st =
      .Next [.Word w (k_rbit_nat w x)] st := by
  have hw : W.beq w w = true := by cases w <;> rfl
  simp [a64PhysStepOp, a64SelStepOp, embedCoreVal, projectMirVal, hw]

/-- Helper: `k_clz_nat` depends only on `x % w.modulus` (actually `x` is already `< w.modulus` when from `a64RegGet`). -/
private theorem k_clz_nat_mod (w : W) (x : Nat) :
    k_clz_nat w (x % w.modulus) = k_clz_nat w x := by
  unfold k_clz_nat
  rw [Nat.mod_mod]

private theorem k_rbit_nat_mod (w : W) (x : Nat) :
    k_rbit_nat w (x % w.modulus) = k_rbit_nat w x := by
  unfold k_rbit_nat
  rw [Nat.mod_mod]

private theorem w_modulus_eq_pow_bits (w : W) : w.modulus = 2 ^ w.bits := by
  cases w <;> decide

private theorem w_modulus_pos (w : W) : 0 < w.modulus := by
  cases w <;> decide

private theorem evalWrapBin_lt_modulus {b : Bin} {w : W} {pk : PrimKey} {x y r : Nat}
    (hOk : a64BridgeBinOk b pk = true) (hEv : evalWrapBin b w pk x y = some r) :
    r < w.modulus := by
  have hPos := w_modulus_pos w
  have ha : x % w.modulus < w.modulus := Nat.mod_lt x hPos
  have hb : y % w.modulus < w.modulus := Nat.mod_lt y hPos
  cases b with
  | Add | Sub | Mul | Shl =>
    simp only [evalWrapBin, Option.some.injEq] at hEv; subst hEv
    exact Nat.mod_lt _ hPos
  | And =>
    simp only [evalWrapBin, Option.some.injEq] at hEv; subst hEv
    have hLe : Nat.land (x % w.modulus) (y % w.modulus) ≤ x % w.modulus := Nat.and_le_left
    omega
  | Or =>
    simp only [evalWrapBin, Option.some.injEq] at hEv; subst hEv
    rw [w_modulus_eq_pow_bits w] at ha hb ⊢
    exact Nat.or_lt_two_pow ha hb
  | Xor =>
    simp only [evalWrapBin, Option.some.injEq] at hEv; subst hEv
    rw [w_modulus_eq_pow_bits w] at ha hb ⊢
    exact Nat.xor_lt_two_pow ha hb
  | Shr =>
    have hUns : pk.isSigned = false := by
      unfold a64BridgeBinOk at hOk
      cases h : pk.isSigned with
      | false => rfl
      | true => rw [h] at hOk; nomatch hOk
    simp only [evalWrapBin, hUns, evalShr, Option.some.injEq] at hEv
    subst hEv
    change (x % w.modulus) >>> (y % w.bits) < w.modulus
    rw [Nat.shiftRight_eq_div_pow]
    have hLe : (x % w.modulus) / 2 ^ (y % w.bits) ≤ x % w.modulus := Nat.div_le_self _ _
    omega
  | Div | Rem => nomatch hOk

private theorem k_clz_nat_lt_modulus (w : W) (x : Nat) : k_clz_nat w x < w.modulus := by
  have hLe := k_clz_le_bits w x
  have hLt : w.bits < w.modulus := by cases w <;> decide
  omega

private theorem a64PhysStepOp_select_slice (X : Exts) (vr : ValRadix) (st : A64PhysSt) :
    a64PhysStepOp X (.Sel (.Mir .Select)) [.Bool true, .Arr vr, .Arr vr] st =
      .Next [.Arr vr] st := by
  simp [a64PhysStepOp, a64SelStepOp, mirStepOp, coreStepOp, mirOpToCoreOp,
        embedCoreVal, projectMirVal]

private theorem a64PhysStepOp_indexU_ok (X : Exts) (xs : List UInt32) (idx : Nat)
    (hi : idx < xs.length) (st : A64PhysSt) :
    a64PhysStepOp X (.Sel (.Mir .IndexU)) [sliceU32ToVal xs, .Word .W64 idx] st =
      .Next [.Word .W32 (xs.get ⟨idx, hi⟩).toNat] st := by
  have hSize : (sliceU32ToValRadix xs).size = xs.length := sliceU32ToValRadix_size xs
  have hBlt : natBlt idx (sliceU32ToValRadix xs).size = true := natBlt_eq_true.mpr (by omega)
  have hGet : (sliceU32ToValRadix xs).get idx = some (.Word .W32 (xs.get ⟨idx, hi⟩).toNat) :=
    sliceU32ToValRadix_get xs idx hi
  dsimp only [a64PhysStepOp, a64SelStepOp, mirStepOp, List.map, embedCoreVal, projectMirVal, mirOpToCoreOp,
    coreStepOp, sliceU32ToVal]
  rw [hBlt, hGet]; rfl

private theorem a64PhysStepOp_indexU_stuck (X : Exts) (xs : List UInt32) (idx : Nat)
    (hGe : ¬ (idx < xs.length)) (st : A64PhysSt) :
    a64PhysStepOp X (.Sel (.Mir .IndexU)) [sliceU32ToVal xs, .Word .W64 idx] st = .Stuck := by
  have hSize : (sliceU32ToValRadix xs).size = xs.length := sliceU32ToValRadix_size xs
  have hBlt : natBlt idx (sliceU32ToValRadix xs).size = false := natBlt_eq_false.mpr (by omega)
  dsimp only [a64PhysStepOp, a64SelStepOp, mirStepOp, List.map, embedCoreVal, projectMirVal, mirOpToCoreOp,
    coreStepOp, sliceU32ToVal]
  rw [hBlt]; rfl

private theorem w_modulus_le_of_bits_le {w1 w2 : W} (h : w1.bits ≤ w2.bits) :
    w1.modulus ≤ w2.modulus := by
  cases w1 <;> cases w2 <;> first | decide | (simp [W.bits] at h)

private theorem a64PhysStepOp_widen_u (X : Exts) (wFrom wTo : W) (x : Nat) (st : A64PhysSt)
    (hLe : Nat.ble wFrom.bits wTo.bits = true) :
    a64PhysStepOp X (.Sel (.Mir (.Widen .U wFrom wTo))) [.Word wFrom x] st =
      .Next [.Word wTo (x % wFrom.modulus)] st := by
  dsimp only [a64PhysStepOp, a64SelStepOp, mirStepOp, List.map, embedCoreVal, projectMirVal, mirOpToCoreOp,
    coreStepOp, evalWiden]
  rw [w_beq_refl, hLe]; rfl

private theorem a64PhysStepOp_trunc (X : Exts) (wFrom wTo : W) (x : Nat) (st : A64PhysSt)
    (hLe : Nat.ble wTo.bits wFrom.bits = true) :
    a64PhysStepOp X (.Sel (.Mir (.Trunc wFrom wTo))) [.Word wFrom x] st =
      .Next [.Word wTo ((x % wFrom.modulus) % wTo.modulus)] st := by
  dsimp only [a64PhysStepOp, a64SelStepOp, mirStepOp, List.map, embedCoreVal, projectMirVal, mirOpToCoreOp,
    coreStepOp]
  rw [w_beq_refl, hLe]; rfl

/-- One-instruction lockstep simulation lemma for `a64BridgeStepInst`. -/
private theorem nat_zero_lor (x : Nat) : Nat.lor 0 x = x := Nat.zero_or x
private theorem nat_lor_zero (x : Nat) : Nat.lor x 0 = x := Nat.or_zero x
private theorem testBit_two_pow_sub_one_lt : ∀ (n i : Nat), i < n → (2 ^ n - 1).testBit i = true
  | 0, _, hi => nomatch hi
  | n + 1, 0, _ => by
    simp only [Nat.testBit_zero]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hMod : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
    rw [hMod]; rfl
  | n + 1, i + 1, hi => by
    rw [Nat.testBit_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hDiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
    rw [hDiv]
    exact testBit_two_pow_sub_one_lt n i (Nat.lt_of_succ_lt_succ hi)
private theorem nat_land_two_pow_sub_one_of_lt (n x : Nat) (hx : x < 2 ^ n) :
    Nat.land x (2 ^ n - 1) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (x &&& (2 ^ n - 1)).testBit i = x.testBit i
  rw [Nat.testBit_and]
  cases Nat.lt_or_ge i n with
  | inl hi =>
    rw [testBit_two_pow_sub_one_lt n i hi, Bool.and_true]
  | inr hGe =>
    have hPow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hGe
    have hX : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hPow)
    rw [hX, Bool.false_and]
private theorem nat_shiftRight_zero (x : Nat) : Nat.shiftRight x 0 = x := Nat.shiftRight_zero

private theorem a64StepInsn_addImm_zero_ne31 (s : ExeState) (w : W) (rd rn : Nat)
    (hrd : Nat.beq rd 31 = false) (hrn : Nat.beq rn 31 = false) :
    a64StepInsn s (.AddImm w rd rn 0 false) =
      { s with regs := a64RegSet s.regs rd (a64RegGet s.regs rn % w.modulus), pc := s.pc + 4 } := by
  dsimp only [a64StepInsn]
  have h1 : a64RegOrSpGet s rn = a64RegGet s.regs rn := by simp [a64RegOrSpGet, hrn]
  have h2 : ∀ v, a64SetRegOrSp s rd v = { s with regs := a64RegSet s.regs rd v } := by
    intro v; simp [a64SetRegOrSp, a64RegSet, hrd]
  rw [h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

private theorem a64BridgeStepInst_sound {Wo : Oracle} {X : Exts}
    {allowSlice : Bool}
    {np nr d : Nat} {env : Radix Val}
    {slotTys slotTys' : List MirRegTy} {slotLocs slotLocs' : List A64Loc}
    {instP : Inst (A64PhysD Wo X)} {resTys : List MirRegTy} {insn : A64Insn}
    {s : ExeState}
    (hOk : envLocsOk allowSlice s.mem s.guardBase s.guardLen np nr env slotTys slotLocs s.regs)
    (hRegLt : ∀ k r, listGetOpt slotLocs k = some (.reg r) → r < 19)
    (hSlotLt : np + nr < 16 ^ d)
    (hStep : a64BridgeStepInst np slotTys slotLocs instP resTys insn = some (slotTys', slotLocs')) :
    let s' := a64StepInsn s insn
    (s'.status = s.status ∧
     s'.pc = s.pc + 4 ∧
     s'.sp = s.sp ∧
     s'.mem = s.mem ∧
     s'.trace = s.trace ∧
     s'.guardBase = s.guardBase ∧
     s'.guardLen = s.guardLen ∧
     (∀ r, r ∈ a64Conv.calleeSaved → s'.regs.get r = s.regs.get r) ∧
     (∀ k r, listGetOpt slotLocs' k = some (.reg r) → r < 19) ∧
     ∃ (opP : A64PhysOp) (opArgs : List (Opnd (A64PhysD Wo X)))
       (argVals : List Val) (resTy : MirRegTy) (resV : Val),
       instP = .Op opP opArgs ∧
       resTys = [resTy] ∧
       a64IsTrapIf opP = none ∧
       a64IsInsn opP insn = true ∧
       evalOpnds (D := A64PhysD Wo X) np nr env opArgs = some argVals ∧
       a64PhysStepOp X opP argVals (A64PhysSt.ofTrace []) = .Next [resV] (A64PhysSt.ofTrace []) ∧
       envLocsOk allowSlice s'.mem s'.guardBase s'.guardLen np (nr + 1)
         (env.putDepth d (np + nr) resV) slotTys' slotLocs' s'.regs) ∨
    (allowSlice = true ∧
     ∃ (opP : A64PhysOp) (opArgs : List (Opnd (A64PhysD Wo X))) (argVals : List Val),
       instP = .Op opP opArgs ∧
       a64IsTrapIf opP = none ∧
       a64IsInsn opP insn = true ∧
       evalOpnds (D := A64PhysD Wo X) np nr env opArgs = some argVals ∧
       a64PhysStepOp X opP argVals (A64PhysSt.ofTrace []) = .Stuck) := by
  cases instP with
  | Call _ _ | CallInd _ _ => nomatch hStep
  | Op opP opArgs =>
    cases opP with
    | LdrPhys _ _ _ | StrPhys _ _ _ | TrapIf _ _ | ProbeTouch _
    | FrameSave _ _ | FrameRestore _ _ | FrameAdj _ => nomatch hStep
    | Sel sop =>
      cases sop with
      | AddsTrap _ _ | SubsTrap _ _ | Madd _ | Msub _ | Bic _ | Orn _ | Eon _
      | AddrOff | AddrScale | Crc32 _ | Crc32c _ => nomatch hStep
      | Clz w =>
        cases opArgs with
        | nil => nomatch hStep
        | cons oA restArgs =>
          cases restArgs with
          | cons _ _ => nomatch hStep
          | nil =>
            cases resTys with
            | nil => nomatch hStep
            | cons rTy restTys =>
              cases restTys with
              | cons _ _ => simp [a64BridgeStepInst] at hStep
              | nil =>
                cases rTy with
                | Word wRes =>
                  cases insn with
                  | ExtWord w' code rd rn rm =>
                    unfold a64BridgeStepInst at hStep
                    cases code with
                    | zero => nomatch hStep
                    | succ c1 => cases c1 with
                    | zero => nomatch hStep
                    | succ c2 => cases c2 with
                    | zero => nomatch hStep
                    | succ c3 => cases c3 with
                    | zero => nomatch hStep
                    | succ c4 => cases c4 with
                    | succ _ => nomatch hStep
                    | zero =>
                      cases rm with
                      | succ _ => nomatch hStep
                      | zero =>
                        simp only [] at hStep
                        split at hStep
                        · next hCond =>
                          injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                          simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
                          rcases hCond with ⟨⟨⟨hwRes, hw'⟩, hrd19⟩, hoA⟩
                          have h1 := W.eq_of_beq hwRes; subst h1
                          have h2 := W.eq_of_beq hw'; subst h2
                          rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                          have hClzEq : k_clz_nat w' (a64RegGet s.regs rn) = k_clz_nat w' x := by
                            rw [← k_clz_nat_mod, hRegA, k_clz_nat_mod]
                          refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
                            .Sel (.Clz w'), [oA], [.Word w' x], .Word w', .Word w' (k_clz_nat w' x),
                            rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA], a64PhysStepOp_clz X w' x _, ?_⟩
                          · intro r hCs
                            have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                            exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                          · exact append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r h => by injection h with h; subst h; exact hrd19)
                          · apply envLocsOk_clobber_append hOk hSlotLt
                            · intro r hr19 hne
                              exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                            · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                            · exact rfl
                            · refine ⟨?_, fun _ => k_clz_nat_lt_modulus w' x⟩
                              dsimp only [a64StepInsn]
                              simp only [Nat.beq_refl, ↓reduceIte]
                              rw [hClzEq]
                              exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                            · exact hRegLt
                        · nomatch hStep
                  | _ => nomatch hStep
                | _ => nomatch hStep
      | Rbit w =>
        cases opArgs with
        | nil => nomatch hStep
        | cons oA restArgs =>
          cases restArgs with
          | cons _ _ => nomatch hStep
          | nil =>
            cases resTys with
            | nil => nomatch hStep
            | cons rTy restTys =>
              cases restTys with
              | cons _ _ => simp [a64BridgeStepInst] at hStep
              | nil =>
                cases rTy with
                | Word wRes =>
                  cases insn with
                  | ExtWord w' code rd rn rm =>
                    unfold a64BridgeStepInst at hStep
                    cases code with
                    | succ _ => nomatch hStep
                    | zero =>
                      cases rm with
                      | succ _ => nomatch hStep
                      | zero =>
                        simp only [] at hStep
                        split at hStep
                        · next hCond =>
                          injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                          simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
                          rcases hCond with ⟨⟨⟨hwRes, hw'⟩, hrd19⟩, hoA⟩
                          have h1 := W.eq_of_beq hwRes; subst h1
                          have h2 := W.eq_of_beq hw'; subst h2
                          rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                          have hRbEq : k_rbit_nat w' (a64RegGet s.regs rn) = k_rbit_nat w' x := by
                            rw [← k_rbit_nat_mod, hRegA, k_rbit_nat_mod]
                          refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
                            .Sel (.Rbit w'), [oA], [.Word w' x], .Word w', .Word w' (k_rbit_nat w' x),
                            rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA], a64PhysStepOp_rbit X w' x _, ?_⟩
                          · intro r hCs
                            have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                            exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                          · exact append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r h => by injection h with h; subst h; exact hrd19)
                          · apply envLocsOk_clobber_append hOk hSlotLt
                            · intro r hr19 hne
                              exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                            · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                            · exact rfl
                            · refine ⟨?_, fun _ => k_rbit_lt_modulus w' x⟩
                              dsimp only [a64StepInsn]
                              change (a64RegSet s.regs rd (k_rbit_nat w' (a64RegGet s.regs rn) % w'.modulus)).get rd =
                                some (k_rbit_nat w' x % w'.modulus)
                              rw [hRbEq]
                              exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                            · exact hRegLt
                        · nomatch hStep
                  | _ => nomatch hStep
                | _ => nomatch hStep
      | Mir mop =>
        cases mop with
        | Cmp rel sg w =>
          cases opArgs with
          | nil => nomatch hStep
          | cons oA rest1 =>
            cases rest1 with
            | nil => nomatch hStep
            | cons oB rest2 =>
              cases rest2 with
              | cons _ _ => nomatch hStep
              | nil =>
                cases resTys with
                | nil => nomatch hStep
                | cons rTy restTys =>
                  cases restTys with
                  | cons _ _ => simp [a64BridgeStepInst] at hStep
                  | nil =>
                    cases rTy with
                    | BoolTy =>
                      cases insn with
                      | SubsReg w' rd rn rm =>
                        unfold a64BridgeStepInst at hStep; dsimp only at hStep
                        split at hStep
                        · next hHdr =>
                          simp only [Bool.and_eq_true, Bool.or_eq_true, natBlt_eq_true] at hHdr
                          rcases hHdr with ⟨hw', hRdOk⟩
                          have hwEq := W.eq_of_beq hw'; subst hwEq
                          have hRdLt256 : rd < 256 := by
                            rcases hRdOk with h31 | h19
                            · have := Nat.eq_of_beq_eq_true h31; omega
                            · omega
                          have hRdNotCs : ∀ r, r ∈ a64Conv.calleeSaved → r ≠ rd := by
                            intro r hCs
                            have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                            rcases hRdOk with h31 | h19
                            · have := Nat.eq_of_beq_eq_true h31; omega
                            · omega
                          have hStepMeta :
                              (a64StepInsn s (.SubsReg w' rd rn rm)).status = s.status ∧
                              (a64StepInsn s (.SubsReg w' rd rn rm)).pc = s.pc + 4 ∧
                              (a64StepInsn s (.SubsReg w' rd rn rm)).sp = s.sp ∧
                              (a64StepInsn s (.SubsReg w' rd rn rm)).mem = s.mem ∧
                              (a64StepInsn s (.SubsReg w' rd rn rm)).trace = s.trace :=
                            ⟨rfl, rfl, rfl, rfl, rfl⟩
                          have hCsPres : ∀ r, r ∈ a64Conv.calleeSaved →
                              (a64StepInsn s (.SubsReg w' rd rn rm)).regs.get r = s.regs.get r := by
                            intro r hCs
                            have ⟨_, hLt⟩ := calleeSaved_ge_19 hCs
                            dsimp only [a64StepInsn]
                            rw [a64SetFlags_get_gpr _ _ _ _ _ (by omega)]
                            exact a64RegSet_get_ne s.regs _ hRdLt256 (by omega) (hRdNotCs r hCs)
                          have hIsInsn : a64IsInsn (.Sel (.Mir (.Cmp rel sg w'))) (.SubsReg w' rd rn rm) = true := by
                            simp [a64IsInsn, w_beq_refl]
                          split at hStep
                          · next hDir =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                            rcases hStep with ⟨rfl, rfl⟩
                            simp only [Bool.and_eq_true] at hDir
                            rcases opndMatchesWordReg_sound hOk hDir.1 with ⟨x, hEvA, hRegA, _⟩
                            rcases opndMatchesWordReg_sound hOk hDir.2 with ⟨y, hEvB, hRegB, _⟩
                            refine Or.inl ⟨hStepMeta.1, hStepMeta.2.1, hStepMeta.2.2.1, hStepMeta.2.2.2.1,
                              hStepMeta.2.2.2.2, rfl, rfl, hCsPres,
                              append_reg_lt (clobberLocs_reg_lt hRegLt) (fun _ h => nomatch h),
                              .Sel (.Mir (.Cmp rel sg w')), [oA, oB], [.Word w' x, .Word w' y], .BoolTy,
                              .Bool (evalCmp rel sg w' x y),
                              rfl, rfl, rfl, hIsInsn, by simp [evalOpnds, hEvA, hEvB],
                              a64PhysStepOp_cmp X rel sg w' x y _, ?_⟩
                            apply envLocsOk_clobber_append hOk hSlotLt
                            · intro r hr19 hne
                              dsimp only [a64StepInsn]
                              rw [a64SetFlags_get_gpr _ _ _ _ _ (by omega)]
                              exact a64RegSet_get_ne s.regs _ hRdLt256 (by omega) hne
                            · intro h; nomatch h
                            · trivial
                            · dsimp only [locHoldsValMem, a64FlagsValid, a64StepInsn]
                              rw [a64SetFlags_get_N, a64SetFlags_get_Z, a64SetFlags_get_C, a64SetFlags_get_V]
                              have hFlagsEq : a64SubFlags w' (a64RegGet s.regs rn) (a64RegGet s.regs rm) =
                                  a64SubFlags w' x y := by
                                unfold a64SubFlags; dsimp only; rw [hRegA, hRegB]
                              rw [hFlagsEq]
                              exact ⟨a64SubFlags_valid w' x y, evalA64Cond_subFlags_direct rel sg w' x y⟩
                            · exact hRegLt
                          · split at hStep
                            · next _ hSwap =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl⟩
                              simp only [Bool.and_eq_true] at hSwap
                              rcases opndMatchesWordReg_sound hOk hSwap.1 with ⟨x, hEvA, hRegA, _⟩
                              rcases opndMatchesWordReg_sound hOk hSwap.2 with ⟨y, hEvB, hRegB, _⟩
                              refine Or.inl ⟨hStepMeta.1, hStepMeta.2.1, hStepMeta.2.2.1, hStepMeta.2.2.2.1,
                                hStepMeta.2.2.2.2, rfl, rfl, hCsPres,
                                append_reg_lt (clobberLocs_reg_lt hRegLt) (fun _ h => nomatch h),
                                .Sel (.Mir (.Cmp rel sg w')), [oA, oB], [.Word w' x, .Word w' y], .BoolTy,
                                .Bool (evalCmp rel sg w' x y),
                                rfl, rfl, rfl, hIsInsn, by simp [evalOpnds, hEvA, hEvB],
                                a64PhysStepOp_cmp X rel sg w' x y _, ?_⟩
                              apply envLocsOk_clobber_append hOk hSlotLt
                              · intro r hr19 hne
                                dsimp only [a64StepInsn]
                                rw [a64SetFlags_get_gpr _ _ _ _ _ (by omega)]
                                exact a64RegSet_get_ne s.regs _ hRdLt256 (by omega) hne
                              · intro h; nomatch h
                              · trivial
                              · dsimp only [locHoldsValMem, a64FlagsValid, a64StepInsn]
                                rw [a64SetFlags_get_N, a64SetFlags_get_Z, a64SetFlags_get_C, a64SetFlags_get_V]
                                have hFlagsEq : a64SubFlags w' (a64RegGet s.regs rn) (a64RegGet s.regs rm) =
                                    a64SubFlags w' y x := by
                                  unfold a64SubFlags; dsimp only; rw [hRegB, hRegA]
                                rw [hFlagsEq]
                                exact ⟨a64SubFlags_valid w' y x, evalA64Cond_subFlags_swapped rel sg w' y x⟩
                              · exact hRegLt
                            · nomatch hStep
                        · nomatch hStep
                      | SubsImm w' rd rn imm12 sh12 =>
                        unfold a64BridgeStepInst at hStep; dsimp only at hStep
                        cases hCond : (W.beq w' w && (Nat.beq rd 31 || natBlt rd 19) && natBlt rn 19 &&
                            opndMatchesWordReg np slotTys slotLocs oA w rn &&
                            opndIsWordLit oB w (if sh12 then Nat.shiftLeft imm12 12 else imm12)) with
                        | false => rw [hCond] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; nomatch hStep
                        | true =>
                          rw [hCond] at hStep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl⟩
                          simp only [Bool.and_eq_true, Bool.or_eq_true, natBlt_eq_true] at hCond
                          rcases hCond with ⟨⟨⟨⟨hw', hRdOk⟩, hrn19⟩, hoA⟩, hoB⟩
                          have hwEq := W.eq_of_beq hw'; subst hwEq
                          have hRdLt256 : rd < 256 := by
                            rcases hRdOk with h31 | h19
                            · have := Nat.eq_of_beq_eq_true h31; omega
                            · omega
                          have hRdNotCs : ∀ r, r ∈ a64Conv.calleeSaved → r ≠ rd := by
                            intro r hCs
                            have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                            rcases hRdOk with h31 | h19
                            · have := Nat.eq_of_beq_eq_true h31; omega
                            · omega
                          rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                          rcases opndIsWordLit_sound (np := np) (nr := nr) (env := env) hoB with ⟨y, hEvB, hImmB⟩
                          have hRnNotSp : a64RegOrSpGet s rn = a64RegGet s.regs rn := by
                            unfold a64RegOrSpGet
                            have hNe : Nat.beq rn 31 = false := by
                              cases hb : Nat.beq rn 31 with
                              | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                            rw [hNe]; rfl
                          have hIsInsn : a64IsInsn (.Sel (.Mir (.Cmp rel sg w'))) (.SubsImm w' rd rn imm12 sh12) = true := by
                            simp [a64IsInsn, w_beq_refl]
                          refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
                            append_reg_lt (clobberLocs_reg_lt hRegLt) (fun _ h => nomatch h),
                            .Sel (.Mir (.Cmp rel sg w')), [oA, oB], [.Word w' x, .Word w' y], .BoolTy,
                            .Bool (evalCmp rel sg w' x y),
                            rfl, rfl, rfl, hIsInsn, by simp [evalOpnds, hEvA, hEvB],
                            a64PhysStepOp_cmp X rel sg w' x y _, ?_⟩
                          · intro r hCs
                            have ⟨_, hLt⟩ := calleeSaved_ge_19 hCs
                            dsimp only [a64StepInsn]
                            rw [a64SetFlags_get_gpr _ _ _ _ _ (by omega)]
                            exact a64RegSet_get_ne s.regs _ hRdLt256 (by omega) (hRdNotCs r hCs)
                          · apply envLocsOk_clobber_append hOk hSlotLt
                            · intro r hr19 hne
                              dsimp only [a64StepInsn]
                              rw [a64SetFlags_get_gpr _ _ _ _ _ (by omega)]
                              exact a64RegSet_get_ne s.regs _ hRdLt256 (by omega) hne
                            · intro h; nomatch h
                            · trivial
                            · dsimp only [locHoldsValMem, a64FlagsValid, a64StepInsn]
                              rw [a64SetFlags_get_N, a64SetFlags_get_Z, a64SetFlags_get_C, a64SetFlags_get_V, hRnNotSp]
                              have hFlagsEq : a64SubFlags w' (a64RegGet s.regs rn) (if sh12 then Nat.shiftLeft imm12 12 else imm12) =
                                  a64SubFlags w' x y := by
                                unfold a64SubFlags; dsimp only; rw [hRegA, ← hImmB]
                              rw [hFlagsEq]
                              exact ⟨a64SubFlags_valid w' x y, evalA64Cond_subFlags_direct rel sg w' x y⟩
                            · exact hRegLt
                      | _ => nomatch hStep
                    | _ => nomatch hStep
        | Wrap b w pk =>
          cases opArgs with
          | nil => nomatch hStep
          | cons oA rest1 =>
            cases rest1 with
            | nil => nomatch hStep
            | cons oB rest2 =>
              cases rest2 with
              | cons _ _ => nomatch hStep
              | nil =>
                cases resTys with
                | nil => nomatch hStep
                | cons rTy restTys =>
                  cases restTys with
                  | cons _ _ => simp [a64BridgeStepInst] at hStep
                  | nil =>
                    cases rTy with
                    | Word wRes =>
                      unfold a64BridgeStepInst at hStep; dsimp only at hStep
                      split at hStep
                      · next hHdr =>
                        simp only [Bool.and_eq_true] at hHdr
                        rcases hHdr with ⟨hwRes, hBinOk⟩
                        have hwEq := W.eq_of_beq hwRes; subst hwEq
                        cases insn with
                        | AluReg w' b' rd rn rm =>
                          dsimp only at hStep
                          split at hStep
                          · next hAlu =>
                            simp only [Bool.and_eq_true, natBlt_eq_true] at hAlu
                            rcases hAlu with ⟨⟨hw', hb'⟩, hrd19⟩
                            have hw2 := W.eq_of_beq hw'; subst hw2
                            have hb2 := Bin.eq_of_beq hb'; subst hb2
                            split at hStep
                            · next hDirComm =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl⟩
                              have hIsInsn : a64IsInsn (.Sel (.Mir (.Wrap b' w' pk))) (.AluReg w' b' rd rn rm) = true := by
                                simp [a64IsInsn, w_beq_refl, bin_beq_refl]
                              have hOpnds :
                                  ∃ x y r,
                                    evalOpnd (D := A64PhysD Wo X) np nr env oA = some (.Word w' x) ∧
                                    evalOpnd (D := A64PhysD Wo X) np nr env oB = some (.Word w' y) ∧
                                    evalWrapBin b' w' pk x y = some r ∧
                                    evalWrapBin b' w' (.ArithWrap b' .U w') (a64RegGet s.regs rn % w'.modulus) (a64RegGet s.regs rm % w'.modulus) = some r := by
                                simp only [Bool.or_eq_true, Bool.and_eq_true] at hDirComm
                                rcases hDirComm with ⟨hoA, hoB⟩ | ⟨⟨hComm, hoA⟩, hoB⟩
                                · rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                                  rcases opndMatchesWordReg_sound hOk hoB with ⟨y, hEvB, hRegB, _⟩
                                  rcases evalWrapBin_bridge_eq x y hBinOk with ⟨r, h1, h2⟩
                                  exact ⟨x, y, r, hEvA, hEvB, h1, by rw [hRegA, hRegB]; exact h2⟩
                                · rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                                  rcases opndMatchesWordReg_sound hOk hoB with ⟨y, hEvB, hRegB, _⟩
                                  rcases evalWrapBin_bridge_eq x y hBinOk with ⟨r, h1, h2⟩
                                  refine ⟨x, y, r, hEvA, hEvB, h1, ?_⟩
                                  rw [hRegB, hRegA, evalWrapBin_comm _ _ hComm]
                                  exact h2
                              rcases hOpnds with ⟨x, y, r, hEvA, hEvB, hWrap1, hWrap2⟩
                              refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
                                append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                .Sel (.Mir (.Wrap b' w' pk)), [oA, oB], [.Word w' x, .Word w' y], .Word w', .Word w' r,
                                rfl, rfl, rfl, hIsInsn, by simp [evalOpnds, hEvA, hEvB],
                                a64PhysStepOp_wrap X b' w' pk x y r _ hWrap1, ?_⟩
                              · intro rCs hCs
                                have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                              · apply envLocsOk_clobber_append hOk hSlotLt
                                · intro r0 hr19 hne
                                  exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                · exact rfl
                                · refine ⟨?_, fun _ => evalWrapBin_lt_modulus hBinOk hWrap1⟩
                                  dsimp only [a64StepInsn]
                                  rw [hWrap2]; dsimp only
                                  exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                                · exact hRegLt
                            · nomatch hStep
                          · nomatch hStep
                        | AddImm w' rd rn imm12 sh12 =>
                          dsimp only at hStep
                          cases hAdd : (Bin.beq b .Add && W.beq w' wRes && natBlt rd 19 && natBlt rn 19) with
                          | false => rw [hAdd] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; nomatch hStep
                          | true =>
                            rw [hAdd] at hStep; simp only [↓reduceIte] at hStep
                            simp only [Bool.and_eq_true, natBlt_eq_true] at hAdd
                            rcases hAdd with ⟨⟨⟨hbAdd, hw'⟩, hrd19⟩, hrn19⟩
                            have hbEq := Bin.eq_of_beq hbAdd; subst hbEq
                            have hw2 := W.eq_of_beq hw'; subst hw2
                            cases hDirComm : (opndMatchesWordReg np slotTys slotLocs oA w' rn && opndIsWordLit oB w' (if sh12 then Nat.shiftLeft imm12 12 else imm12) ||
                                opndMatchesWordReg np slotTys slotLocs oB w' rn && opndIsWordLit oA w' (if sh12 then Nat.shiftLeft imm12 12 else imm12)) with
                            | false => rw [hDirComm] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; nomatch hStep
                            | true =>
                              rw [hDirComm] at hStep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl⟩
                              have hRdNotSp : a64SetRegOrSp s rd ((a64RegOrSpGet s rn % w'.modulus + (if sh12 then Nat.shiftLeft imm12 12 else imm12) % w'.modulus) % w'.modulus) =
                                  { s with regs := a64RegSet s.regs rd ((a64RegGet s.regs rn % w'.modulus + (if sh12 then Nat.shiftLeft imm12 12 else imm12) % w'.modulus) % w'.modulus) } := by
                                have h1 : Nat.beq rd 31 = false := by
                                  cases h : Nat.beq rd 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true h; omega
                                have h2 : Nat.beq rn 31 = false := by
                                  cases h : Nat.beq rn 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true h; omega
                                simp [a64SetRegOrSp, a64RegOrSpGet, a64RegSet, h1, h2]
                              have hIsInsn : a64IsInsn (.Sel (.Mir (.Wrap .Add w' pk))) (.AddImm w' rd rn imm12 sh12) = true := by
                                simp [a64IsInsn, w_beq_refl]
                              have hOpnds :
                                  ∃ x y,
                                    evalOpnd (D := A64PhysD Wo X) np nr env oA = some (.Word w' x) ∧
                                    evalOpnd (D := A64PhysD Wo X) np nr env oB = some (.Word w' y) ∧
                                    ((a64RegGet s.regs rn % w'.modulus) + ((if sh12 then Nat.shiftLeft imm12 12 else imm12) % w'.modulus)) % w'.modulus =
                                      ((x % w'.modulus) + (y % w'.modulus)) % w'.modulus := by
                                simp only [Bool.or_eq_true, Bool.and_eq_true] at hDirComm
                                rcases hDirComm with ⟨hoA, hoB⟩ | ⟨hoB, hoA⟩
                                · rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                                  rcases opndIsWordLit_sound hoB with ⟨y, hEvB, hImmB⟩
                                  exact ⟨x, y, hEvA, hEvB, by rw [hRegA, hImmB]⟩
                                · rcases opndMatchesWordReg_sound hOk hoB with ⟨y, hEvB, hRegB, _⟩
                                  rcases opndIsWordLit_sound hoA with ⟨x, hEvA, hImmA⟩
                                  exact ⟨x, y, hEvA, hEvB, by rw [hRegB, hImmA, Nat.add_comm]⟩
                              rcases hOpnds with ⟨x, y, hEvA, hEvB, hSumEq⟩
                              let resVal := ((x % w'.modulus) + (y % w'.modulus)) % w'.modulus
                              have hStepEq : a64StepInsn s (.AddImm w' rd rn imm12 sh12) =
                                  { s with regs := a64RegSet s.regs rd resVal, pc := s.pc + 4 } := by
                                dsimp only [a64StepInsn]; rw [hRdNotSp, hSumEq]
                              refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                                by rw [hStepEq], by rw [hStepEq], ?_,
                                append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                .Sel (.Mir (.Wrap .Add w' pk)), [oA, oB], [.Word w' x, .Word w' y], .Word w', .Word w' resVal,
                                rfl, rfl, rfl, hIsInsn, by simp [evalOpnds, hEvA, hEvB],
                                a64PhysStepOp_wrap X .Add w' pk x y resVal _ rfl, ?_⟩
                              · intro rCs hCs
                                rw [hStepEq]
                                have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                              · rw [hStepEq]
                                apply envLocsOk_clobber_append hOk hSlotLt
                                · intro r0 hr19 hne
                                  exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                · exact rfl
                                · refine ⟨?_, fun _ => Nat.mod_lt _ (w_modulus_pos w')⟩
                                  simp only [resVal, Nat.mod_mod]
                                  exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                                · exact hRegLt
                        | SubImm w' rd rn imm12 sh12 =>
                          dsimp only at hStep
                          cases hSub : (Bin.beq b .Sub && W.beq w' wRes && natBlt rd 19 && natBlt rn 19 &&
                              opndMatchesWordReg np slotTys slotLocs oA wRes rn &&
                              opndIsWordLit oB wRes (if sh12 then Nat.shiftLeft imm12 12 else imm12)) with
                          | false => rw [hSub] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; nomatch hStep
                          | true =>
                            rw [hSub] at hStep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                            rcases hStep with ⟨rfl, rfl⟩
                            simp only [Bool.and_eq_true, natBlt_eq_true] at hSub
                            rcases hSub with ⟨⟨⟨⟨⟨hbSub, hw'⟩, hrd19⟩, hrn19⟩, hoA⟩, hoB⟩
                            have hbEq := Bin.eq_of_beq hbSub; subst hbEq
                            have hw2 := W.eq_of_beq hw'; subst hw2
                            rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                            rcases opndIsWordLit_sound (np := np) (nr := nr) (env := env) hoB with ⟨y, hEvB, hImmB⟩
                            let resVal := ((x % w'.modulus) + w'.modulus - (y % w'.modulus)) % w'.modulus
                            have hStepEq : a64StepInsn s (.SubImm w' rd rn imm12 sh12) =
                                { s with regs := a64RegSet s.regs rd resVal, pc := s.pc + 4 } := by
                              have h1 : Nat.beq rd 31 = false := by
                                cases h : Nat.beq rd 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true h; omega
                              have h2 : Nat.beq rn 31 = false := by
                                cases h : Nat.beq rn 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true h; omega
                              dsimp only [a64StepInsn, a64SetRegOrSp, a64RegOrSpGet, a64RegSet]
                              rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, hRegA, ← hImmB, resVal]
                            have hIsInsn : a64IsInsn (.Sel (.Mir (.Wrap .Sub w' pk))) (.SubImm w' rd rn imm12 sh12) = true := by
                              simp [a64IsInsn, w_beq_refl]
                            refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                              by rw [hStepEq], by rw [hStepEq], ?_,
                              append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                              .Sel (.Mir (.Wrap .Sub w' pk)), [oA, oB], [.Word w' x, .Word w' y], .Word w', .Word w' resVal,
                              rfl, rfl, rfl, hIsInsn, by simp [evalOpnds, hEvA, hEvB],
                              a64PhysStepOp_wrap X .Sub w' pk x y resVal _ rfl, ?_⟩
                            · intro rCs hCs
                              rw [hStepEq]
                              have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                              exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                            · rw [hStepEq]
                              apply envLocsOk_clobber_append hOk hSlotLt
                              · intro r0 hr19 hne
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                              · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                              · exact rfl
                              · refine ⟨?_, fun _ => Nat.mod_lt _ (w_modulus_pos w')⟩
                                simp only [resVal, Nat.mod_mod]
                                exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                              · exact hRegLt
                        | Movz w' rd imm16 shift =>
                          dsimp only at hStep
                          split at hStep
                          · next hMov =>
                            injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                            simp only [Bool.and_eq_true, Bool.or_eq_true, natBlt_eq_true] at hMov
                            rcases hMov with ⟨⟨⟨hwCase, hrd19⟩, hbOrAdd⟩, hLits⟩
                            have hModEq : (Nat.shiftLeft imm16 shift) % w'.modulus = (Nat.shiftLeft imm16 shift) % wRes.modulus := by
                              rcases hwCase with hw' | ⟨⟨⟨hw'32, hw64⟩, hImmLt⟩, hShLt⟩
                              · have hw2 := W.eq_of_beq hw'; subst hw2; rfl
                              · have h1 := W.eq_of_beq hw'32; subst h1
                                have h2 := W.eq_of_beq hw64; subst h2
                                have hPow : 2 ^ shift ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
                                have hLt32 : Nat.shiftLeft imm16 shift < W.W32.modulus := by
                                  have hShEq : Nat.shiftLeft imm16 shift = imm16 * 2 ^ shift := Nat.shiftLeft_eq imm16 shift
                                  rw [hShEq]
                                  have hB1 : 65536 * 2 ^ 16 = W.W32.modulus := by decide
                                  have hMul : imm16 * 2 ^ shift < 65536 * 2 ^ 16 := by
                                    calc imm16 * 2 ^ shift < 65536 * 2 ^ shift := Nat.mul_lt_mul_of_pos_right hImmLt (Nat.pow_pos (by decide))
                                      _ ≤ 65536 * 2 ^ 16 := Nat.mul_le_mul_left 65536 hPow
                                  omega
                                have hLt64 : Nat.shiftLeft imm16 shift < W.W64.modulus := by
                                  have : W.W32.modulus < W.W64.modulus := by decide
                                  omega
                                rw [Nat.mod_eq_of_lt hLt32, Nat.mod_eq_of_lt hLt64]
                            let resVal := (Nat.shiftLeft imm16 shift) % wRes.modulus
                            have hEvalRes :
                                ∃ x y,
                                  evalOpnd (D := A64PhysD Wo X) np nr env oA = some (.Word wRes x) ∧
                                  evalOpnd (D := A64PhysD Wo X) np nr env oB = some (.Word wRes y) ∧
                                  evalWrapBin b wRes pk x y = some resVal := by
                              have hZeroMod : 0 % wRes.modulus = 0 := Nat.zero_mod _
                              rcases hbOrAdd with hbOr | hbAdd
                              · have hbEq := Bin.eq_of_beq hbOr; subst hbEq
                                rcases hLits with ⟨hA0, hBe⟩ | ⟨hB0, hAe⟩
                                · rcases opndIsWordLit_sound hA0 with ⟨x, hEvA, hx0⟩
                                  rcases opndIsWordLit_sound hBe with ⟨y, hEvB, hye⟩
                                  rw [hZeroMod] at hx0
                                  exact ⟨x, y, hEvA, hEvB, by dsimp only [evalWrapBin]; rw [hx0, hye]; simp [resVal]⟩
                                · rcases opndIsWordLit_sound hAe with ⟨x, hEvA, hxe⟩
                                  rcases opndIsWordLit_sound hB0 with ⟨y, hEvB, hy0⟩
                                  rw [hZeroMod] at hy0
                                  exact ⟨x, y, hEvA, hEvB, by dsimp only [evalWrapBin]; rw [hxe, hy0]; simp [resVal]⟩
                              · have hbEq := Bin.eq_of_beq hbAdd; subst hbEq
                                rcases hLits with ⟨hA0, hBe⟩ | ⟨hB0, hAe⟩
                                · rcases opndIsWordLit_sound hA0 with ⟨x, hEvA, hx0⟩
                                  rcases opndIsWordLit_sound hBe with ⟨y, hEvB, hye⟩
                                  rw [hZeroMod] at hx0
                                  exact ⟨x, y, hEvA, hEvB, by dsimp only [evalWrapBin]; rw [hx0, hye]; simp [resVal]⟩
                                · rcases opndIsWordLit_sound hAe with ⟨x, hEvA, hxe⟩
                                  rcases opndIsWordLit_sound hB0 with ⟨y, hEvB, hy0⟩
                                  rw [hZeroMod] at hy0
                                  exact ⟨x, y, hEvA, hEvB, by dsimp only [evalWrapBin]; rw [hxe, hy0]; simp [resVal]⟩
                            rcases hEvalRes with ⟨x, y, hEvA, hEvB, hWrap⟩
                            refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
                              append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                              .Sel (.Mir (.Wrap b wRes pk)), [oA, oB], [.Word wRes x, .Word wRes y], .Word wRes, .Word wRes resVal,
                              rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA, hEvB],
                              a64PhysStepOp_wrap X b wRes pk x y resVal _ hWrap, ?_⟩
                            · intro rCs hCs
                              have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                              exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                            · apply envLocsOk_clobber_append hOk hSlotLt
                              · intro r0 hr19 hne
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                              · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                              · exact rfl
                              · refine ⟨?_, fun _ => Nat.mod_lt _ (w_modulus_pos wRes)⟩
                                dsimp only [a64StepInsn]
                                rw [hModEq, Nat.mod_mod]
                                exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                              · exact hRegLt
                          · nomatch hStep
                        | Madd w' rd rn rm ra =>
                          dsimp only at hStep
                          split at hStep
                          · next hMadd =>
                            simp only [Bool.and_eq_true, natBlt_eq_true] at hMadd
                            rcases hMadd with ⟨⟨⟨hRa31B, hbMul⟩, hw'⟩, hrd19⟩
                            have hRa31 : ra = 31 := Nat.eq_of_beq_eq_true hRa31B; subst hRa31
                            have hbEq := Bin.eq_of_beq hbMul; subst hbEq
                            have hw2 := W.eq_of_beq hw'; subst hw2
                            split at hStep
                            · next hDirComm =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl⟩
                              have hIsInsn : a64IsInsn (.Sel (.Mir (.Wrap .Mul w' pk))) (.Madd w' rd rn rm 31) = true := by
                                simp [a64IsInsn, w_beq_refl]
                              have hOpnds :
                                  ∃ x y,
                                    evalOpnd (D := A64PhysD Wo X) np nr env oA = some (.Word w' x) ∧
                                    evalOpnd (D := A64PhysD Wo X) np nr env oB = some (.Word w' y) ∧
                                    ((0 % w'.modulus) + ((a64RegGet s.regs rn % w'.modulus) * (a64RegGet s.regs rm % w'.modulus)) % w'.modulus) % w'.modulus =
                                      ((x % w'.modulus) * (y % w'.modulus)) % w'.modulus := by
                                simp only [Bool.or_eq_true, Bool.and_eq_true] at hDirComm
                                rcases hDirComm with ⟨hoA, hoB⟩ | ⟨hoA, hoB⟩
                                · rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                                  rcases opndMatchesWordReg_sound hOk hoB with ⟨y, hEvB, hRegB, _⟩
                                  exact ⟨x, y, hEvA, hEvB, by rw [Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hRegA, hRegB]⟩
                                · rcases opndMatchesWordReg_sound hOk hoA with ⟨x, hEvA, hRegA, _⟩
                                  rcases opndMatchesWordReg_sound hOk hoB with ⟨y, hEvB, hRegB, _⟩
                                  exact ⟨x, y, hEvA, hEvB, by rw [Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hRegA, hRegB, Nat.mul_comm]⟩
                              rcases hOpnds with ⟨x, y, hEvA, hEvB, hMulEq⟩
                              let resVal := ((x % w'.modulus) * (y % w'.modulus)) % w'.modulus
                              refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
                                append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                .Sel (.Mir (.Wrap .Mul w' pk)), [oA, oB], [.Word w' x, .Word w' y], .Word w', .Word w' resVal,
                                rfl, rfl, rfl, hIsInsn, by simp [evalOpnds, hEvA, hEvB],
                                a64PhysStepOp_wrap X .Mul w' pk x y resVal _ rfl, ?_⟩
                              · intro rCs hCs
                                have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                              · apply envLocsOk_clobber_append hOk hSlotLt
                                · intro r0 hr19 hne
                                  exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                · exact rfl
                                · refine ⟨?_, fun _ => Nat.mod_lt _ (w_modulus_pos w')⟩
                                  dsimp only [a64StepInsn]
                                  rw [a64RegGet_xzr, hMulEq]
                                  simp only [resVal, Nat.mod_mod]
                                  exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                                · exact hRegLt
                            · nomatch hStep
                          · nomatch hStep
                        | _ => nomatch hStep
                      · nomatch hStep
                    | _ => nomatch hStep
        | Select =>
          cases opArgs with
          | nil => nomatch hStep
          | cons oCond r1 =>
            cases r1 with
            | nil => nomatch hStep
            | cons oT r2 =>
              cases r2 with
              | nil => nomatch hStep
              | cons oF r3 =>
                cases r3 with
                | cons _ _ => nomatch hStep
                | nil =>
                  cases resTys with
                  | nil => nomatch hStep
                  | cons rTy restTys =>
                    cases restTys with
                    | cons _ _ => simp [a64BridgeStepInst] at hStep
                    | nil =>
                      cases rTy with
                      | Word w =>
                        cases insn with
                        | Csel w' cc rd rn rm =>
                          unfold a64BridgeStepInst at hStep; dsimp only at hStep
                          split at hStep
                          · next hCsel =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                            rcases hStep with ⟨rfl, rfl⟩
                            simp only [Bool.and_eq_true, natBlt_eq_true] at hCsel
                            rcases hCsel with ⟨⟨⟨⟨hw', hrd19⟩, hoCond⟩, hoT⟩, hoF⟩
                            have hw2 := W.eq_of_beq hw'; subst hw2
                            rcases opndIsFlagCond_sound hOk hoCond with ⟨cVal, hEvC, _, hFlagC⟩
                            rcases opndMatchesWordReg_sound hOk hoT with ⟨xT, hEvT, hRegT, hLtT⟩
                            rcases opndMatchesWordReg_sound hOk hoF with ⟨xF, hEvF, hRegF, hLtF⟩
                            let resV : Val := if cVal then .Word w' xT else .Word w' xF
                            refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
                              append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                              .Sel (.Mir .Select), [oCond, oT, oF], [.Bool cVal, .Word w' xT, .Word w' xF], .Word w', resV,
                              rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvC, hEvT, hEvF],
                              a64PhysStepOp_select X cVal w' xT xF _, ?_⟩
                            · intro rCs hCs
                              have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                              exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                            · apply envLocsOk_clobber_append hOk hSlotLt
                              · intro r0 hr19 hne
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                              · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                              · cases cVal <;> exact rfl
                              · dsimp only [a64StepInsn]
                                rw [hFlagC]
                                cases cVal with
                                | true =>
                                  simp only [↓reduceIte, resV, locHoldsValMem, valInRegMem]
                                  rw [hRegT]
                                  exact ⟨a64RegSet_get_self s.regs _ (by omega) (by omega), hLtT⟩
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte, resV, locHoldsValMem, valInRegMem]
                                  rw [hRegF]
                                  exact ⟨a64RegSet_get_self s.regs _ (by omega) (by omega), hLtF⟩
                              · exact hRegLt
                          · nomatch hStep
                        | _ => nomatch hStep
                      | Slice =>
                        cases oCond with
                        | Param _ | Res _ => simp [a64BridgeStepInst] at hStep
                        | Lit cv =>
                          cases cv with
                          | Bool b =>
                            cases b with
                            | false => simp [a64BridgeStepInst] at hStep
                            | true =>
                              cases insn with
                              | AluReg w' b' rd rn rm =>
                                cases w' with
                                | W8 | W16 | W32 => simp [a64BridgeStepInst] at hStep
                                | W64 =>
                                  cases b' with
                                  | Add | Sub | Mul | Div | Rem | And | Xor | Shl | Shr => simp [a64BridgeStepInst] at hStep
                                  | Or =>
                                    unfold a64BridgeStepInst at hStep; dsimp only at hStep
                                    have hStepMov :
                                        ∀ (srcReg : Nat),
                                          (rn = 31 ∧ rm = srcReg ∨ rn = srcReg ∧ rm = 31) →
                                          rd < 19 →
                                          opndInExactReg np slotTys slotLocs oT .Slice srcReg = true →
                                          opndInExactReg np slotTys slotLocs oF .Slice srcReg = true →
                                          slotTys' = slotTys ++ [.Slice] →
                                          slotLocs' = clobberLocs rd false slotLocs ++ [.reg rd] →
                                          let s' := a64StepInsn s (.AluReg .W64 .Or rd rn rm)
                                          (s'.status = s.status ∧ s'.pc = s.pc + 4 ∧ s'.sp = s.sp ∧
                                           s'.mem = s.mem ∧ s'.trace = s.trace ∧
                                           s'.guardBase = s.guardBase ∧ s'.guardLen = s.guardLen ∧
                                           (∀ r, r ∈ a64Conv.calleeSaved → s'.regs.get r = s.regs.get r) ∧
                                           (∀ k r, listGetOpt slotLocs' k = some (.reg r) → r < 19) ∧
                                           ∃ (opP : A64PhysOp) (opArgs : List (Opnd (A64PhysD Wo X)))
                                             (argVals : List Val) (resTy : MirRegTy) (resV : Val),
                                             Inst.Op (D := A64PhysD Wo X) (.Sel (.Mir .Select)) [.Lit (.Bool true), oT, oF] = .Op opP opArgs ∧
                                             [MirRegTy.Slice] = [resTy] ∧
                                             a64IsTrapIf opP = none ∧
                                             a64IsInsn opP (.AluReg .W64 .Or rd rn rm) = true ∧
                                             evalOpnds (D := A64PhysD Wo X) np nr env opArgs = some argVals ∧
                                             a64PhysStepOp X opP argVals (A64PhysSt.ofTrace []) = .Next [resV] (A64PhysSt.ofTrace []) ∧
                                             envLocsOk allowSlice s'.mem s'.guardBase s'.guardLen np (nr + 1)
                                               (env.putDepth d (np + nr) resV) slotTys' slotLocs' s'.regs) ∨
                                          (allowSlice = true ∧
                                           ∃ (opP : A64PhysOp) (opArgs : List (Opnd (A64PhysD Wo X))) (argVals : List Val),
                                             Inst.Op (D := A64PhysD Wo X) (.Sel (.Mir .Select)) [.Lit (.Bool true), oT, oF] = .Op opP opArgs ∧
                                             a64IsTrapIf opP = none ∧
                                             a64IsInsn opP (.AluReg .W64 .Or rd rn rm) = true ∧
                                             evalOpnds (D := A64PhysD Wo X) np nr env opArgs = some argVals ∧
                                             a64PhysStepOp X opP argVals (A64PhysSt.ofTrace []) = .Stuck) := by
                                      intro srcReg hSrc hrd19 hoT hoF hTysEq hLocsEq
                                      subst hTysEq; subst hLocsEq
                                      have hSrc19 : srcReg < 19 := by
                                        unfold opndInExactReg at hoT
                                        simp only [Bool.and_eq_true, natBlt_eq_true] at hoT
                                        exact hoT.1
                                      rcases opndInExactReg_sound hOk hoT with ⟨vT, hEvT, hTyT, hRegT⟩
                                      rcases opndInExactReg_sound hOk hoF with ⟨vF, hEvF, hTyF, hRegF⟩
                                      cases vT with
                                      | Arr vrT =>
                                        cases vF with
                                        | Arr vrF =>
                                          simp only [valInRegMem] at hRegT hRegF
                                          rcases hRegT with ⟨hAs, ptr, xs, hPtrReg, hVrT, hLd, hNoG⟩
                                          rcases hRegF with ⟨_, ptrF, xsF, hPtrRegF, hVrF, hLdF, _⟩
                                          have hSrcNe31 : Nat.beq srcReg 31 = false := by
                                            cases hb : Nat.beq srcReg 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                                          have hPtrLt64 : ptr < W.W64.modulus := by have := hLd.1; omega
                                          have hGetSrc : a64RegGet s.regs srcReg = ptr := by
                                            unfold a64RegGet; rw [hSrcNe31, hPtrReg]; rfl
                                          have hResEq :
                                              (match evalWrapBin .Or .W64 (.ArithWrap .Or .U .W64)
                                                 (a64RegGet s.regs rn % W.W64.modulus) (a64RegGet s.regs rm % W.W64.modulus) with
                                               | some v => v % W.W64.modulus
                                               | none => 0) = ptr := by
                                            rcases hSrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                            · rw [a64RegGet_xzr, hGetSrc, Nat.zero_mod, Nat.mod_eq_of_lt hPtrLt64]
                                              simp only [evalWrapBin, Nat.zero_mod, Nat.mod_eq_of_lt hPtrLt64]
                                              change (0 ||| ptr) % W.W64.modulus = ptr
                                              rw [Nat.zero_or, Nat.mod_eq_of_lt hPtrLt64]
                                            · rw [a64RegGet_xzr, hGetSrc, Nat.zero_mod, Nat.mod_eq_of_lt hPtrLt64]
                                              simp only [evalWrapBin, Nat.zero_mod, Nat.mod_eq_of_lt hPtrLt64]
                                              change (ptr ||| 0) % W.W64.modulus = ptr
                                              rw [Nat.or_zero, Nat.mod_eq_of_lt hPtrLt64]
                                          have hPhysSel : a64PhysStepOp X (.Sel (.Mir .Select)) [.Bool true, .Arr vrT, .Arr vrF] (A64PhysSt.ofTrace []) =
                                              .Next [.Arr vrT] (A64PhysSt.ofTrace []) := by
                                            simp [a64PhysStepOp, a64SelStepOp, mirStepOp, coreStepOp, mirOpToCoreOp,
                                                  embedCoreVal, projectMirVal]
                                          refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
                                            append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                            .Sel (.Mir .Select), [.Lit (.Bool true), oT, oF], [.Bool true, .Arr vrT, .Arr vrF], .Slice, .Arr vrT,
                                            rfl, rfl, rfl, rfl, by simp only [evalOpnds, hEvT, hEvF]; rfl, hPhysSel, ?_⟩
                                          · intro rCs hCs
                                            have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                            exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                                          · apply envLocsOk_clobber_append hOk hSlotLt
                                            · intro r0 hr19 hne
                                              exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                            · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                            · trivial
                                            · refine ⟨hAs, ptr, xs, ?_, hVrT, hLd, hNoG⟩
                                              dsimp only [a64StepInsn]; rw [hResEq]
                                              exact a64RegSet_get_self s.regs ptr (by omega) (by omega)
                                            · exact hRegLt
                                        | _ => exact False.elim hTyF
                                      | _ => exact False.elim hTyT
                                    split at hStep
                                    · next hC1 =>
                                      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                                      simp only [Bool.and_eq_true, natBlt_eq_true] at hC1
                                      rcases hC1 with ⟨⟨⟨hrd19, hrn31⟩, hoT⟩, hoF⟩
                                      exact hStepMov rm (Or.inl ⟨Nat.eq_of_beq_eq_true hrn31, rfl⟩) hrd19 hoT hoF hStep.1.symm hStep.2.symm
                                    · split at hStep
                                      · next _ hC2 =>
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                                        simp only [Bool.and_eq_true, natBlt_eq_true] at hC2
                                        rcases hC2 with ⟨⟨⟨hrd19, hrm31⟩, hoT⟩, hoF⟩
                                        exact hStepMov rn (Or.inr ⟨rfl, Nat.eq_of_beq_eq_true hrm31⟩) hrd19 hoT hoF hStep.1.symm hStep.2.symm
                                      · nomatch hStep
                              | _ => nomatch hStep
                          | _ => simp [a64BridgeStepInst] at hStep
                      | _ => nomatch hStep
        | IndexU =>
          cases opArgs with
          | nil => nomatch hStep
          | cons oArr r1 =>
            cases r1 with
            | nil => nomatch hStep
            | cons oIdx r2 =>
              cases r2 with
              | cons _ _ => nomatch hStep
              | nil =>
                cases resTys with
                | nil => nomatch hStep
                | cons rTy restTys =>
                  cases restTys with
                  | cons _ _ => simp [a64BridgeStepInst] at hStep
                  | nil =>
                    cases rTy with
                    | Word wRes =>
                      cases wRes with
                      | W8 | W16 | W64 => simp [a64BridgeStepInst] at hStep
                      | W32 =>
                        cases insn with
                        | LdrReg w' rt rn rm scaled =>
                          cases w' with
                          | W8 | W16 | W64 => simp [a64BridgeStepInst] at hStep
                          | W32 =>
                            cases scaled with
                            | false => simp [a64BridgeStepInst] at hStep
                            | true =>
                              unfold a64BridgeStepInst at hStep; dsimp only at hStep
                              split at hStep
                              · next hCond =>
                                simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                                rcases hStep with ⟨rfl, rfl⟩
                                simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
                                rcases hCond with ⟨⟨⟨⟨hrt19, hrn19⟩, hrm19⟩, hoArr⟩, hoIdx⟩
                                rcases opndInExactReg_sound hOk hoArr with ⟨vArr, hEvArr, hTyArr, hRegArr⟩
                                rcases opndMatchesWordReg_sound hOk hoIdx with ⟨idx, hEvIdx, hRegIdx, hIdxLt64⟩
                                cases vArr with
                                | Arr vr =>
                                  simp only [valInRegMem] at hRegArr
                                  rcases hRegArr with ⟨hAs, ptr, xs, hPtrReg, rfl, hLd, hNoG⟩
                                  by_cases hInB : idx < xs.length
                                  · have hIdxMod : idx % W.W64.modulus = idx := Nat.mod_eq_of_lt (hIdxLt64 hAs)
                                    have hRnNe31 : Nat.beq rn 31 = false := by
                                      cases hb : Nat.beq rn 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                                    have hRmNe31 : Nat.beq rm 31 = false := by
                                      cases hb : Nat.beq rm 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                                    have hBase : a64RegOrSpGet s rn = ptr := by
                                      unfold a64RegOrSpGet a64RegGet; rw [hRnNe31, hPtrReg]; rfl
                                    have hIdxReg : a64RegGet s.regs rm = idx := by
                                      rw [hIdxMod] at hRegIdx
                                      -- `a64RegGet s.regs rm` is stored via `valInRegMem` as `idx % W.W64.modulus = idx`
                                      --Wait: `hRegIdx` gives `a64RegGet s.regs rm % W.W64.modulus = idx`, let's read `s.regs.get rm` directly!
                                      have hGetRm : ∃ v0, s.regs.get rm = some v0 ∧ v0 = idx := by
                                        cases oIdx with
                                        | Lit lv =>
                                          unfold opndMatchesWordReg at hoIdx
                                          cases lv with
                                          | Word _ _ =>
                                            simp only [Bool.and_eq_true] at hoIdx
                                            have hRm31 := Nat.eq_of_beq_eq_true hoIdx.2; omega
                                          | _ => nomatch hoIdx
                                        | Param k =>
                                          unfold opndMatchesWordReg at hoIdx
                                          simp only [Bool.and_eq_true, natBlt_eq_true] at hoIdx
                                          rcases hoIdx with ⟨hkNp, hM⟩
                                          cases hT : listGetOpt slotTys k with
                                          | none => rw [hT] at hM; nomatch hM
                                          | some ty0 =>
                                            rw [hT] at hM; cases ty0 with
                                            | Word w0 =>
                                              cases hL : listGetOpt slotLocs k with
                                              | none => rw [hL] at hM; nomatch hM
                                              | some loc0 =>
                                                rw [hL] at hM; cases loc0 with
                                                | reg r0 =>
                                                  simp only [Bool.and_eq_true] at hM
                                                  have hw0 := W.eq_of_beq hM.1.1; subst hw0
                                                  have hr0 := Nat.eq_of_beq_eq_true hM.2; subst hr0
                                                  rcases hOk.2.2 k (by omega) with ⟨v', ty', loc', hE', hT', hL', hVT', hLV'⟩
                                                  rw [hT] at hT'; injection hT' with h1; subst h1
                                                  rw [hL] at hL'; injection hL' with h2; subst h2
                                                  simp [evalOpnd, natBlt_eq_true.mpr hkNp, hE'] at hEvIdx; subst hEvIdx
                                                  simp only [locHoldsValMem, valInRegMem, hIdxMod] at hLV'
                                                  exact ⟨idx, hLV'.1, rfl⟩
                                                | _ => nomatch hM
                                            | _ => nomatch hM
                                        | Res k =>
                                          unfold opndMatchesWordReg at hoIdx; dsimp only at hoIdx
                                          cases hT : listGetOpt slotTys (np + k) with
                                          | none => rw [hT] at hoIdx; nomatch hoIdx
                                          | some ty0 =>
                                            have hkLt := listGetOpt_some_lt hT
                                            rw [hT] at hoIdx; cases ty0 with
                                            | Word w0 =>
                                              cases hL : listGetOpt slotLocs (np + k) with
                                              | none => rw [hL] at hoIdx; nomatch hoIdx
                                              | some loc0 =>
                                                rw [hL] at hoIdx; cases loc0 with
                                                | reg r0 =>
                                                  simp only [Bool.and_eq_true] at hoIdx
                                                  have hw0 := W.eq_of_beq hoIdx.1.1; subst hw0
                                                  have hr0 := Nat.eq_of_beq_eq_true hoIdx.2; subst hr0
                                                  have hLenT := hOk.1
                                                  rcases hOk.2.2 (np + k) (by omega) with ⟨v', ty', loc', hE', hT', hL', hVT', hLV'⟩
                                                  rw [hT] at hT'; injection hT' with h1; subst h1
                                                  rw [hL] at hL'; injection hL' with h2; subst h2
                                                  have hkNr : k < nr := by omega
                                                  simp [evalOpnd, natBlt_eq_true.mpr hkNr, hE'] at hEvIdx; subst hEvIdx
                                                  simp only [locHoldsValMem, valInRegMem, hIdxMod] at hLV'
                                                  exact ⟨idx, hLV'.1, rfl⟩
                                                | _ => nomatch hoIdx
                                            | _ => nomatch hoIdx
                                      rcases hGetRm with ⟨v0, hGRm, rfl⟩
                                      unfold a64RegGet; rw [hRmNe31, hGRm]; rfl
                                    have hAddrEq : a64RegOrSpGet s rn + Nat.shiftLeft (a64RegGet s.regs rm) 2 = ptr + 4 * idx := by
                                      rw [hBase, hIdxReg]
                                      change ptr + (idx <<< 2) = ptr + 4 * idx
                                      rw [Nat.shiftLeft_eq]; omega
                                    have hNoGuardElem : exeInGuard s (ptr + 4 * idx) 4 = false :=
                                      exeInGuard_slice_elem (exeInGuard_false_of_disj hNoG) hInB
                                    have hReadElem : readWordBytes s.mem (ptr + 4 * idx) .W32 = some (xs.get ⟨idx, hInB⟩).toNat :=
                                      hLd.2 idx hInB
                                    have hSpOk : a64SpMisaligned s rn = false := by
                                      unfold a64SpMisaligned; rw [hRnNe31]; rfl
                                    have hStepEq : a64StepInsn s (.LdrReg .W32 rt rn rm true) =
                                        { s with regs := a64RegSet s.regs rt ((xs.get ⟨idx, hInB⟩).toNat % W.W32.modulus), pc := s.pc + 4 } := by
                                      unfold a64StepInsn
                                      change (if a64SpMisaligned s rn = true then { s with status := .Fault }
                                              else if exeInGuard s (a64RegOrSpGet s rn + Nat.shiftLeft (a64RegGet s.regs rm) 2) 4 = true then
                                                { s with status := .Exhausted }
                                              else
                                                match readWordBytes s.mem (a64RegOrSpGet s rn + Nat.shiftLeft (a64RegGet s.regs rm) 2) .W32 with
                                                | none => { s with status := .Fault }
                                                | some v => { s with regs := a64RegSet s.regs rt (v % W.W32.modulus), pc := s.pc + 4 }) = _
                                      rw [hSpOk, hAddrEq, hNoGuardElem, hReadElem]; rfl
                                    refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                                      by rw [hStepEq], by rw [hStepEq], ?_,
                                      append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrt19),
                                      .Sel (.Mir .IndexU), [oArr, oIdx], [sliceU32ToVal xs, .Word .W64 idx], .Word .W32,
                                      .Word .W32 (xs.get ⟨idx, hInB⟩).toNat,
                                      rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvArr, hEvIdx, sliceU32ToVal],
                                      a64PhysStepOp_indexU_ok X xs idx hInB _, ?_⟩
                                    · intro rCs hCs
                                      rw [hStepEq]
                                      have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                      exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                                    · rw [hStepEq]
                                      apply envLocsOk_clobber_append hOk hSlotLt
                                      · intro r0 hr19 hne
                                        exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                      · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                      · exact rfl
                                      · refine ⟨a64RegSet_get_self s.regs _ (by omega) (by omega),
                                          fun _ => UInt32.toNat_lt (xs.get ⟨idx, hInB⟩)⟩
                                      · exact hRegLt
                                  · exact Or.inr ⟨hAs, .Sel (.Mir .IndexU), [oArr, oIdx],
                                      [sliceU32ToVal xs, .Word .W64 idx], rfl, rfl, rfl,
                                      by simp [evalOpnds, hEvArr, hEvIdx, sliceU32ToVal],
                                      a64PhysStepOp_indexU_stuck X xs idx hInB _⟩
                                | _ => exact False.elim hTyArr
                              · nomatch hStep
                        | LdrUoff w' rt rn byteOff =>
                          cases w' with
                          | W8 | W16 | W64 => simp [a64BridgeStepInst] at hStep
                          | W32 =>
                            unfold a64BridgeStepInst at hStep; dsimp only at hStep
                            split at hStep
                            · next hCond =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl⟩
                              simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
                              rcases hCond with ⟨⟨⟨⟨⟨hrt19, hrn19⟩, hOffSmall⟩, hoArr⟩, hMod4B⟩, hoIdx⟩
                              have hMod4 : byteOff % 4 = 0 := Nat.eq_of_beq_eq_true hMod4B
                              rcases opndInExactReg_sound hOk hoArr with ⟨vArr, hEvArr, hTyArr, hRegArr⟩
                              rcases opndIsWordLit_sound (np := np) (nr := nr) (env := env) hoIdx with ⟨idx, hEvIdx, hIdxMod⟩
                              cases vArr with
                              | Arr vr =>
                                simp only [valInRegMem] at hRegArr
                                rcases hRegArr with ⟨hAs, ptr, xs, hPtrReg, rfl, hLd, hNoG⟩
                                by_cases hInB : idx < xs.length
                                · have hIdxLt64 : idx < W.W64.modulus := by have := hLd.1; omega
                                  have hOffLt64 : byteOff / 4 < W.W64.modulus := by
                                    have hM : 65536 < W.W64.modulus := by decide
                                    omega
                                  have hIdxEq : idx = byteOff / 4 := by
                                    rw [Nat.mod_eq_of_lt hIdxLt64, Nat.mod_eq_of_lt hOffLt64] at hIdxMod
                                    exact hIdxMod
                                  have hByteOffEq : byteOff = 4 * idx := by omega
                                  have hRnNe31 : Nat.beq rn 31 = false := by
                                    cases hb : Nat.beq rn 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                                  have hBase : a64RegOrSpGet s rn = ptr := by
                                    unfold a64RegOrSpGet a64RegGet; rw [hRnNe31, hPtrReg]; rfl
                                  have hAddrEq : a64RegOrSpGet s rn + byteOff = ptr + 4 * idx := by
                                    rw [hBase, hByteOffEq]
                                  have hNoGuardElem : exeInGuard s (ptr + 4 * idx) 4 = false :=
                                    exeInGuard_slice_elem (exeInGuard_false_of_disj hNoG) hInB
                                  have hReadElem : readWordBytes s.mem (ptr + 4 * idx) .W32 = some (xs.get ⟨idx, hInB⟩).toNat :=
                                    hLd.2 idx hInB
                                  have hSpOk : a64SpMisaligned s rn = false := by
                                    unfold a64SpMisaligned; rw [hRnNe31]; rfl
                                  have hStepEq : a64StepInsn s (.LdrUoff .W32 rt rn byteOff) =
                                      { s with regs := a64RegSet s.regs rt ((xs.get ⟨idx, hInB⟩).toNat % W.W32.modulus), pc := s.pc + 4 } := by
                                    unfold a64StepInsn
                                    change (if a64SpMisaligned s rn = true then { s with status := .Fault }
                                            else if exeInGuard s (a64RegOrSpGet s rn + byteOff) 4 = true then
                                              { s with status := .Exhausted }
                                            else
                                              match readWordBytes s.mem (a64RegOrSpGet s rn + byteOff) .W32 with
                                              | none => { s with status := .Fault }
                                              | some v => { s with regs := a64RegSet s.regs rt (v % W.W32.modulus), pc := s.pc + 4 }) = _
                                    rw [hSpOk, hAddrEq, hNoGuardElem, hReadElem]; rfl
                                  refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                                    by rw [hStepEq], by rw [hStepEq], ?_,
                                    append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrt19),
                                    .Sel (.Mir .IndexU), [oArr, oIdx], [sliceU32ToVal xs, .Word .W64 idx], .Word .W32,
                                    .Word .W32 (xs.get ⟨idx, hInB⟩).toNat,
                                    rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvArr, hEvIdx, sliceU32ToVal],
                                    a64PhysStepOp_indexU_ok X xs idx hInB _, ?_⟩
                                  · intro rCs hCs
                                    rw [hStepEq]
                                    have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                    exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                                  · rw [hStepEq]
                                    apply envLocsOk_clobber_append hOk hSlotLt
                                    · intro r0 hr19 hne
                                      exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                    · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                    · exact rfl
                                    · refine ⟨a64RegSet_get_self s.regs _ (by omega) (by omega),
                                        fun _ => UInt32.toNat_lt (xs.get ⟨idx, hInB⟩)⟩
                                    · exact hRegLt
                                · exact Or.inr ⟨hAs, .Sel (.Mir .IndexU), [oArr, oIdx],
                                    [sliceU32ToVal xs, .Word .W64 idx], rfl, rfl, rfl,
                                    by simp [evalOpnds, hEvArr, hEvIdx, sliceU32ToVal],
                                    a64PhysStepOp_indexU_stuck X xs idx hInB _⟩
                              | _ => exact False.elim hTyArr
                            · nomatch hStep
                        | _ => nomatch hStep
                    | _ => nomatch hStep
        | Widen sg wFrom wTo =>
          cases sg with
          | S => simp [a64BridgeStepInst] at hStep
          | U =>
            cases opArgs with
            | nil => simp [a64BridgeStepInst] at hStep
            | cons oA rest1 =>
              cases rest1 with
              | cons _ _ => simp [a64BridgeStepInst] at hStep
              | nil =>
                cases resTys with
                | nil => simp [a64BridgeStepInst] at hStep
                | cons rTy restTys =>
                  cases restTys with
                  | cons _ _ => simp [a64BridgeStepInst] at hStep
                  | nil =>
                    cases rTy with
                    | Word wRes =>
                      unfold a64BridgeStepInst at hStep; dsimp only at hStep
                      cases hHdr : (W.beq wRes wTo && Nat.ble wFrom.bits wTo.bits) with
                      | false => rw [hHdr] at hStep; simp at hStep
                      | true =>
                        rw [hHdr] at hStep; simp only [↓reduceIte] at hStep
                        simp only [Bool.and_eq_true] at hHdr
                        have hwResEq : wTo = wRes := (W.eq_of_beq hHdr.1).symm; subst wTo
                        have hBitsLe : wFrom.bits ≤ wRes.bits := Nat.ble_eq.mp hHdr.2
                        have hModLe : wFrom.modulus ≤ wRes.modulus := w_modulus_le_of_bits_le hBitsLe
                        cases insn with
                        | AluReg w' b' rd rn rm =>
                          cases b' with
                          | Or =>
                            dsimp only at hStep
                            split at hStep
                            · next hCond =>
                              injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                              simp only [Bool.and_eq_true, Bool.or_eq_true, natBlt_eq_true] at hCond
                              rcases hCond with ⟨⟨hrd19, hwCase⟩, hSrc⟩
                              have hModLe' : wFrom.modulus ≤ w'.modulus := by
                                rcases hwCase with hw1 | hw2
                                · have hEq := W.eq_of_beq hw1; subst hEq; exact Nat.le_refl _
                                · have hEq := W.eq_of_beq hw2; subst hEq; exact hModLe
                              have hRes :
                                  ∃ x, evalOpnd (D := A64PhysD Wo X) np nr env oA = some (.Word wFrom x) ∧
                                    a64StepInsn s (.AluReg w' .Or rd rn rm) =
                                      { s with regs := a64RegSet s.regs rd (x % wFrom.modulus), pc := s.pc + 4 } := by
                                rcases hSrc with ⟨hrn31, hoA⟩ | ⟨hrm31, hoA⟩
                                · have hRn : rn = 31 := Nat.eq_of_beq_eq_true hrn31; subst hRn
                                  rcases opndMatchesWordReg_exact hOk hoA with ⟨x, hEvA, hRegA⟩
                                  have hLt' : x % wFrom.modulus < w'.modulus := Nat.lt_of_lt_of_le (Nat.mod_lt x (w_modulus_pos wFrom)) hModLe'
                                  have hGet31 : a64RegGet s.regs 31 = 0 := rfl
                                  have hStepEq : a64StepInsn s (.AluReg w' .Or rd 31 rm) =
                                      { s with regs := a64RegSet s.regs rd (x % wFrom.modulus), pc := s.pc + 4 } := by
                                    unfold a64StepInsn; dsimp only [evalWrapBin]
                                    simp only [hGet31, hRegA, Nat.zero_mod, Nat.mod_eq_of_lt hLt', nat_zero_lor]
                                  exact ⟨x, hEvA, hStepEq⟩
                                · have hRm : rm = 31 := Nat.eq_of_beq_eq_true hrm31; subst hRm
                                  rcases opndMatchesWordReg_exact hOk hoA with ⟨x, hEvA, hRegA⟩
                                  have hLt' : x % wFrom.modulus < w'.modulus := Nat.lt_of_lt_of_le (Nat.mod_lt x (w_modulus_pos wFrom)) hModLe'
                                  have hGet31 : a64RegGet s.regs 31 = 0 := rfl
                                  have hStepEq : a64StepInsn s (.AluReg w' .Or rd rn 31) =
                                      { s with regs := a64RegSet s.regs rd (x % wFrom.modulus), pc := s.pc + 4 } := by
                                    unfold a64StepInsn; dsimp only [evalWrapBin]
                                    simp only [hGet31, hRegA, Nat.zero_mod, Nat.mod_eq_of_lt hLt', nat_lor_zero]
                                  exact ⟨x, hEvA, hStepEq⟩
                              rcases hRes with ⟨x, hEvA, hStepEq⟩
                              have hLtTo : x % wFrom.modulus < wRes.modulus := Nat.lt_of_lt_of_le (Nat.mod_lt x (w_modulus_pos wFrom)) hModLe
                              refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                                by rw [hStepEq], by rw [hStepEq], ?_,
                                append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                .Sel (.Mir (.Widen .U wFrom wRes)), [oA], [.Word wFrom x], .Word wRes, .Word wRes (x % wFrom.modulus),
                                rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA],
                                a64PhysStepOp_widen_u X wFrom wRes x _ hHdr.2, ?_⟩
                              · intro rCs hCs; rw [hStepEq]
                                have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                              · rw [hStepEq]
                                apply envLocsOk_clobber_append hOk hSlotLt
                                · intro r0 hr19 hne; exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                · exact rfl
                                · refine ⟨?_, fun _ => hLtTo⟩
                                  rw [Nat.mod_eq_of_lt hLtTo]
                                  exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                                · exact hRegLt
                            · nomatch hStep
                          | _ => nomatch hStep
                        | AddImm w' rd rn imm12 sh12 =>
                          cases imm12 with
                          | succ _ => nomatch hStep
                          | zero =>
                            cases sh12 with
                            | true => nomatch hStep
                            | false =>
                              simp only at hStep
                              split at hStep
                              · next hCond =>
                                injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                                simp only [Bool.and_eq_true, Bool.or_eq_true, natBlt_eq_true] at hCond
                                rcases hCond with ⟨⟨⟨hrd19, hrn19⟩, hwCase⟩, hoA⟩
                                have hModLe' : wFrom.modulus ≤ w'.modulus := by
                                  rcases hwCase with hw1 | hw2
                                  · have hEq := W.eq_of_beq hw1; subst hEq; exact Nat.le_refl _
                                  · have hEq := W.eq_of_beq hw2; subst hEq; exact hModLe
                                rcases opndMatchesWordReg_exact hOk hoA with ⟨x, hEvA, hRegA⟩
                                have hLt' : x % wFrom.modulus < w'.modulus := Nat.lt_of_lt_of_le (Nat.mod_lt x (w_modulus_pos wFrom)) hModLe'
                                have hLtTo : x % wFrom.modulus < wRes.modulus := Nat.lt_of_lt_of_le (Nat.mod_lt x (w_modulus_pos wFrom)) hModLe
                                have hRnNe31 : Nat.beq rn 31 = false := by
                                  cases hb : Nat.beq rn 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                                have hRdNe31 : Nat.beq rd 31 = false := by
                                  cases hb : Nat.beq rd 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                                have hStepEq : a64StepInsn s (.AddImm w' rd rn 0 false) =
                                    { s with regs := a64RegSet s.regs rd (x % wFrom.modulus), pc := s.pc + 4 } := by
                                  rw [a64StepInsn_addImm_zero_ne31 s w' rd rn hRdNe31 hRnNe31, hRegA, Nat.mod_eq_of_lt hLt']
                                refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                                  by rw [hStepEq], by rw [hStepEq], ?_,
                                  append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                  .Sel (.Mir (.Widen .U wFrom wRes)), [oA], [.Word wFrom x], .Word wRes, .Word wRes (x % wFrom.modulus),
                                  rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA],
                                  a64PhysStepOp_widen_u X wFrom wRes x _ hHdr.2, ?_⟩
                                · intro rCs hCs; rw [hStepEq]
                                  have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                  exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                                · rw [hStepEq]
                                  apply envLocsOk_clobber_append hOk hSlotLt
                                  · intro r0 hr19 hne; exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                  · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                  · exact rfl
                                  · refine ⟨?_, fun _ => hLtTo⟩
                                    rw [Nat.mod_eq_of_lt hLtTo]
                                    exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                                  · exact hRegLt
                              · nomatch hStep
                        | Ubfm w' rd rn immr imms =>
                          cases w' with
                          | W8 | W16 | W32 => nomatch hStep
                          | W64 =>
                            cases immr with
                            | succ _ => nomatch hStep
                            | zero =>
                              cases hImms : Nat.beq imms 31 with
                              | false =>
                                have hNe31 : imms ≠ 31 := fun h => by subst h; simp at hImms
                                simp [hNe31] at hStep
                              | true =>
                                have hEq31 : imms = 31 := Nat.eq_of_beq_eq_true hImms
                                subst hEq31
                                simp only at hStep
                                split at hStep
                                · next hCond =>
                                  injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                                  simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
                                  rcases hCond with ⟨⟨⟨⟨hwF32, hwT64⟩, hrd19⟩, hrn19⟩, hoA⟩
                                  have hF := W.eq_of_beq hwF32; subst hF
                                  have hT := W.eq_of_beq hwT64; subst hT
                                  rcases opndMatchesWordReg_exact hOk hoA with ⟨x, hEvA, hRegA⟩
                                  have hLt32 : x % W.W32.modulus < W.W32.modulus := Nat.mod_lt x (w_modulus_pos .W32)
                                  have hLt64 : x % W.W32.modulus < W.W64.modulus := Nat.lt_of_lt_of_le hLt32 (by decide)
                                  have hLandMask : Nat.land (x % W.W32.modulus) (bitsMask 32) = x % W.W32.modulus := by
                                    have hM : bitsMask 32 = 2 ^ 32 - 1 := rfl
                                    rw [hM]
                                    exact nat_land_two_pow_sub_one_of_lt 32 _ (by simpa [W.modulus] using hLt32)
                                  have hStepEq : a64StepInsn s (.Ubfm .W64 rd rn 0 31) =
                                      { s with regs := a64RegSet s.regs rd (x % W.W32.modulus), pc := s.pc + 4 } := by
                                    unfold a64StepInsn
                                    dsimp only
                                    have hBle : Nat.ble 0 31 = true := rfl
                                    simp only [hRegA, Nat.mod_eq_of_lt hLt64, nat_shiftRight_zero, hLandMask, hBle, ↓reduceIte]
                                  refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                                    by rw [hStepEq], by rw [hStepEq], ?_,
                                    append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                    .Sel (.Mir (.Widen .U .W32 .W64)), [oA], [.Word .W32 x], .Word .W64, .Word .W64 (x % W.W32.modulus),
                                    rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA],
                                    a64PhysStepOp_widen_u X .W32 .W64 x _ hHdr.2, ?_⟩
                                  · intro rCs hCs; rw [hStepEq]
                                    have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                    exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                                  · rw [hStepEq]
                                    apply envLocsOk_clobber_append hOk hSlotLt
                                    · intro r0 hr19 hne; exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                    · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                    · exact rfl
                                    · refine ⟨?_, fun _ => hLt64⟩
                                      rw [Nat.mod_eq_of_lt hLt64]
                                      exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                                    · exact hRegLt
                                · nomatch hStep
                        | Nop =>
                          dsimp only at hStep
                          cases hOpt : opndWordReg? np slotTys slotLocs oA wFrom with
                          | none => rw [hOpt] at hStep; nomatch hStep
                          | some r =>
                            rw [hOpt] at hStep
                            injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                            rcases opndWordReg?_sound hOk hOpt with ⟨hr19, x, hEvA, hRegA⟩
                            have hLtTo : x % wFrom.modulus < wRes.modulus := Nat.lt_of_lt_of_le (Nat.mod_lt x (w_modulus_pos wFrom)) hModLe
                            refine Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
                              append_reg_lt hRegLt (fun r0 h => by injection h with h; subst h; exact hr19),
                              .Sel (.Mir (.Widen .U wFrom wRes)), [oA], [.Word wFrom x], .Word wRes, .Word wRes (x % wFrom.modulus),
                              rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA],
                              a64PhysStepOp_widen_u X wFrom wRes x _ hHdr.2, ?_⟩
                            have hNoClob : clobberLocs 31 false slotLocs = slotLocs := by
                              have hAllLt : ∀ ls : List A64Loc, (∀ k r0, listGetOpt ls k = some (.reg r0) → r0 < 19) →
                                  clobberLocs 31 false ls = ls := by
                                intro ls; induction ls with
                                | nil => intro _; rfl
                                | cons hd tl ih =>
                                  intro hL
                                  have hTl := ih (fun k r0 hk => hL (k + 1) r0 hk)
                                  cases hd with
                                  | dead => dsimp only [clobberLocs]; rw [hTl]
                                  | flags _ => simp only [clobberLocs, Bool.false_eq_true, ↓reduceIte, hTl]
                                  | reg r0 =>
                                    have hr0 : r0 < 19 := hL 0 r0 rfl
                                    have hNe : Nat.beq r0 31 = false := by
                                      cases hb : Nat.beq r0 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                                    dsimp only [clobberLocs]; rw [hNe, hTl]; rfl
                              exact hAllLt slotLocs hRegLt
                            rw [← hNoClob]
                            apply envLocsOk_clobber_append hOk hSlotLt
                            · intro _ _ _; rfl
                            · intro _; exact ⟨rfl, rfl, rfl, rfl⟩
                            · exact rfl
                            · refine ⟨?_, fun _ => hLtTo⟩
                              rw [Nat.mod_eq_of_lt hLtTo]
                              exact hRegA
                            · exact hRegLt
                        | _ => nomatch hStep
                    | _ => simp [a64BridgeStepInst] at hStep
        | Trunc wFrom wTo =>
          cases opArgs with
          | nil => simp [a64BridgeStepInst] at hStep
          | cons oA rest1 =>
            cases rest1 with
            | cons _ _ => simp [a64BridgeStepInst] at hStep
            | nil =>
              cases resTys with
              | nil => simp [a64BridgeStepInst] at hStep
              | cons rTy restTys =>
                cases restTys with
                | cons _ _ => simp [a64BridgeStepInst] at hStep
                | nil =>
                  cases rTy with
                  | Word wRes =>
                    unfold a64BridgeStepInst at hStep; dsimp only at hStep
                    cases hHdr : (W.beq wRes wTo && Nat.ble wTo.bits wFrom.bits) with
                    | false => rw [hHdr] at hStep; simp at hStep
                    | true =>
                      rw [hHdr] at hStep; simp only [↓reduceIte] at hStep
                      simp only [Bool.and_eq_true] at hHdr
                      have hwResEq : wTo = wRes := (W.eq_of_beq hHdr.1).symm; subst hwResEq
                      cases insn with
                      | AluReg w' b' rd rn rm =>
                        cases b' with
                        | Or =>
                          dsimp only at hStep
                          split at hStep
                          · next hCond =>
                            injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                            simp only [Bool.and_eq_true, Bool.or_eq_true, natBlt_eq_true] at hCond
                            rcases hCond with ⟨⟨hrd19, hw'⟩, hSrc⟩
                            have hwEq := W.eq_of_beq hw'; subst hwEq
                            have hRes :
                                ∃ x, evalOpnd (D := A64PhysD Wo X) np nr env oA = some (.Word wFrom x) ∧
                                  a64StepInsn s (.AluReg w' .Or rd rn rm) =
                                    { s with regs := a64RegSet s.regs rd ((x % wFrom.modulus) % w'.modulus), pc := s.pc + 4 } := by
                              rcases hSrc with ⟨hrn31, hoA⟩ | ⟨hrm31, hoA⟩
                              · have hRn : rn = 31 := Nat.eq_of_beq_eq_true hrn31; subst hRn
                                rcases opndMatchesWordReg_exact hOk hoA with ⟨x, hEvA, hRegA⟩
                                have hGet31 : a64RegGet s.regs 31 = 0 := rfl
                                have hStepEq : a64StepInsn s (.AluReg w' .Or rd 31 rm) =
                                    { s with regs := a64RegSet s.regs rd ((x % wFrom.modulus) % w'.modulus), pc := s.pc + 4 } := by
                                  unfold a64StepInsn; dsimp only [evalWrapBin]
                                  simp only [hGet31, hRegA, Nat.zero_mod, nat_zero_lor, Nat.mod_mod]
                                exact ⟨x, hEvA, hStepEq⟩
                              · have hRm : rm = 31 := Nat.eq_of_beq_eq_true hrm31; subst hRm
                                rcases opndMatchesWordReg_exact hOk hoA with ⟨x, hEvA, hRegA⟩
                                have hGet31 : a64RegGet s.regs 31 = 0 := rfl
                                have hStepEq : a64StepInsn s (.AluReg w' .Or rd rn 31) =
                                    { s with regs := a64RegSet s.regs rd ((x % wFrom.modulus) % w'.modulus), pc := s.pc + 4 } := by
                                  unfold a64StepInsn; dsimp only [evalWrapBin]
                                  simp only [hGet31, hRegA, Nat.zero_mod, nat_lor_zero, Nat.mod_mod]
                                exact ⟨x, hEvA, hStepEq⟩
                            rcases hRes with ⟨x, hEvA, hStepEq⟩
                            refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                              by rw [hStepEq], by rw [hStepEq], ?_,
                              append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                              .Sel (.Mir (.Trunc wFrom w')), [oA], [.Word wFrom x], .Word w', .Word w' ((x % wFrom.modulus) % w'.modulus),
                              rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA],
                              a64PhysStepOp_trunc X wFrom w' x _ hHdr.2, ?_⟩
                            · intro rCs hCs; rw [hStepEq]
                              have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                              exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                            · rw [hStepEq]
                              apply envLocsOk_clobber_append hOk hSlotLt
                              · intro r0 hr19 hne; exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                              · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                              · exact rfl
                              · refine ⟨?_, fun _ => Nat.mod_lt _ (w_modulus_pos w')⟩
                                rw [Nat.mod_mod]
                                exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                              · exact hRegLt
                          · nomatch hStep
                        | _ => nomatch hStep
                      | AddImm w' rd rn imm12 sh12 =>
                        cases imm12 with
                        | succ _ => nomatch hStep
                        | zero =>
                          cases sh12 with
                          | true => nomatch hStep
                          | false =>
                            simp only at hStep
                            split at hStep
                            · next hCond =>
                              injection hStep with hPair; injection hPair with hTysEq hLocsEq; subst hTysEq; subst hLocsEq
                              simp only [Bool.and_eq_true, natBlt_eq_true] at hCond
                              rcases hCond with ⟨⟨⟨hrd19, hrn19⟩, hw'⟩, hoA⟩
                              have hwEq := W.eq_of_beq hw'; subst hwEq
                              rcases opndMatchesWordReg_exact hOk hoA with ⟨x, hEvA, hRegA⟩
                              have hRnNe31 : Nat.beq rn 31 = false := by
                                cases hb : Nat.beq rn 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                              have hRdNe31 : Nat.beq rd 31 = false := by
                                cases hb : Nat.beq rd 31 with | false => rfl | true => have := Nat.eq_of_beq_eq_true hb; omega
                              have hStepEq : a64StepInsn s (.AddImm w' rd rn 0 false) =
                                  { s with regs := a64RegSet s.regs rd ((x % wFrom.modulus) % w'.modulus), pc := s.pc + 4 } := by
                                rw [a64StepInsn_addImm_zero_ne31 s w' rd rn hRdNe31 hRnNe31, hRegA]
                              refine Or.inl ⟨by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq], by rw [hStepEq],
                                by rw [hStepEq], by rw [hStepEq], ?_,
                                append_reg_lt (clobberLocs_reg_lt hRegLt) (fun r0 h => by injection h with h; subst h; exact hrd19),
                                .Sel (.Mir (.Trunc wFrom w')), [oA], [.Word wFrom x], .Word w', .Word w' ((x % wFrom.modulus) % w'.modulus),
                                rfl, rfl, rfl, rfl, by simp [evalOpnds, hEvA],
                                a64PhysStepOp_trunc X wFrom w' x _ hHdr.2, ?_⟩
                              · intro rCs hCs; rw [hStepEq]
                                have ⟨hGe, hLt⟩ := calleeSaved_ge_19 hCs
                                exact a64RegSet_get_ne s.regs _ (by omega) (by omega) (by omega)
                              · rw [hStepEq]
                                apply envLocsOk_clobber_append hOk hSlotLt
                                · intro r0 hr19 hne; exact a64RegSet_get_ne s.regs _ (by omega) (by omega) hne
                                · intro _; exact a64RegSet_preserves_flags s.regs _ (by omega)
                                · exact rfl
                                · refine ⟨?_, fun _ => Nat.mod_lt _ (w_modulus_pos w')⟩
                                  rw [Nat.mod_mod]
                                  exact a64RegSet_get_self s.regs _ (by omega) (by omega)
                                · exact hRegLt
                            · nomatch hStep
                      | _ => nomatch hStep
                  | _ => simp [a64BridgeStepInst] at hStep
        | _ => nomatch hStep

private theorem a64BranchTarget_add_base (base pcOff tgtOff : Nat) (relWords : Int)
    (hRel : (pcOff : Int) + relWords * 4 = (tgtOff : Int)) :
    a64BranchTarget (base + pcOff) relWords = some (base + tgtOff) := by
  unfold a64BranchTarget
  have hEq : ((base + pcOff : Nat) : Int) + relWords * 4 = ((base + tgtOff : Nat) : Int) := by
    omega
  rw [hEq]
  have hGe : (0 : Int) ≤ ((base + tgtOff : Nat) : Int) := Int.natCast_nonneg _
  simp only [hGe, ↓reduceIte]; rfl

private theorem a64Step_of_decode {cseg : Segment} {slideBytes codeOff pcOff : Nat}
    {s : ExeState} {s0 : ExeState} {img : Image} {w : ExeWorld} {insn : A64Insn}
    (hRx : rxSegmentLoaded s0.mem cseg slideBytes)
    (hPc : s.pc = cseg.vaddr + slideBytes + (codeOff + pcOff))
    (hMem : s.mem = s0.mem)
    (hFilesz : codeOff + pcOff + 4 ≤ cseg.filesz)
    (hDec : a64Decode cseg.bytes (codeOff + pcOff) = some (insn, 4)) :
    a64MachineSem.step img w s = a64StepInsn s insn := by
  unfold a64MachineSem
  dsimp only
  rw [hPc, hMem, a64Fetch_rx_eq_img hRx hFilesz]
  unfold a64Decode at hDec
  cases hR : readLe32 cseg.bytes (codeOff + pcOff) with
  | none => rw [hR] at hDec; nomatch hDec
  | some rawW =>
    rw [hR] at hDec; dsimp only at hDec
    cases hDW : a64DecodeWord rawW with
    | none => rw [hDW] at hDec; nomatch hDec
    | some insn0 =>
      rw [hDW] at hDec; simp only [Option.some.injEq, Prod.mk.injEq] at hDec
      rcases hDec with ⟨rfl, _⟩
      dsimp only; rw [hDW]

/-! Typed unfolding helpers for `BytesD (a64Isa Wo X)` (avoids unfolding `a64Isa` during `rw`). -/

private theorem a64Bytes_run_fun_some {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId)
    (fd : Fun (BytesD (a64Isa Wo X))) (args : List Val) (s : A64PhysSt)
    (hF : q.funs.get f = some fd) (hAr : Nat.beq args.length fd.arity = true) :
    run_fun q (n + 1) f args s = run_block q (n + 1) f fd.entry args s := by
  have h := @run_fun_succ (BytesD (a64Isa Wo X)) q n f args s
  have hAr' : Nat.beq (@List.length (BytesD (a64Isa Wo X)).Val args) fd.arity = true := hAr
  rw [hF] at h; dsimp only at h; rw [hAr'] at h; exact h

private theorem a64Bytes_run_block_some {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (b : Nat)
    (fd : Fun (BytesD (a64Isa Wo X))) (blk : Block (BytesD (a64Isa Wo X)))
    (ps : List Val) (s : A64PhysSt)
    (hF : q.funs.get f = some fd) (hB : fd.blocks.getNat b = some blk)
    (hP : Nat.beq ps.length blk.params.length = true) :
    run_block q (n + 1) f b ps s =
      let d := Radix.depthFor (ps.length + countBlockRes blk.body)
      run_insts q (n + 1) f fd b blk 0 ps.length 0 d (Radix.ofListDepth d ps) blk.body s := by
  have h := @run_block_succ (BytesD (a64Isa Wo X)) q n f b ps s
  have hP' : Nat.beq (@List.length (BytesD (a64Isa Wo X)).Val ps) blk.params.length = true := hP
  rw [hF] at h; dsimp only at h; rw [hB] at h; dsimp only at h; rw [hP'] at h; exact h

private theorem a64Bytes_run_insts_nil_return {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (params : List MirRegTy) (body : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy))
    (retOpnds : List (Opnd (BytesD (a64Isa Wo X))))
    (atIdx np nr d : Nat) (env : Radix Val) (s : A64PhysSt) (retVals : List Val)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env retOpnds = some retVals) :
    run_insts q (n + 1) f fd b { params := params, body := body, term := .Return retOpnds }
      atIdx np nr d env [] s = some (.Ret retVals s) := by
  have h := @run_insts_nil_return (BytesD (a64Isa Wo X)) q n f fd b params body retOpnds atIdx np nr d env s
  rw [hEv] at h; exact h

private theorem a64Bytes_run_insts_nil_jump {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (params : List MirRegTy) (body : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy))
    (edge : Edge (BytesD (a64Isa Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : A64PhysSt) (edgeVals : List Val)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env edge.args = some edgeVals) :
    run_insts q (n + 1) f fd b { params := params, body := body, term := .Jump edge }
      atIdx np nr d env [] s = run_block q n f edge.to edgeVals s := by
  have h := @run_insts_nil_jump (BytesD (a64Isa Wo X)) q n f fd b params body edge atIdx np nr d env s
  rw [hEv] at h; exact h

private theorem a64Bytes_run_insts_nil_branch_true {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (params : List MirRegTy) (body : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy))
    (cond : Opnd (BytesD (a64Isa Wo X))) (tEdge fEdge : Edge (BytesD (a64Isa Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : A64PhysSt) (cv : Val) (edgeVals : List Val)
    (hCond : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env cond = some cv)
    (hTest : (BytesD (a64Isa Wo X)).test cv = some true)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env tEdge.args = some edgeVals) :
    run_insts q (n + 1) f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
      atIdx np nr d env [] s = run_block q n f tEdge.to edgeVals s := by
  have h := @run_insts_nil_branch (BytesD (a64Isa Wo X)) q n f fd b params body cond tEdge fEdge atIdx np nr d env s
  have hTest' : (BytesD (a64Isa Wo X)).test (cv : (BytesD (a64Isa Wo X)).Val) = some true := hTest
  rw [hCond] at h; dsimp only at h; rw [hTest'] at h; dsimp only at h; rw [hEv] at h; exact h

private theorem a64Bytes_run_insts_nil_branch_false {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (params : List MirRegTy) (body : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy))
    (cond : Opnd (BytesD (a64Isa Wo X))) (tEdge fEdge : Edge (BytesD (a64Isa Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : A64PhysSt) (cv : Val) (edgeVals : List Val)
    (hCond : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env cond = some cv)
    (hTest : (BytesD (a64Isa Wo X)).test cv = some false)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env fEdge.args = some edgeVals) :
    run_insts q (n + 1) f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
      atIdx np nr d env [] s = run_block q n f fEdge.to edgeVals s := by
  have h := @run_insts_nil_branch (BytesD (a64Isa Wo X)) q n f fd b params body cond tEdge fEdge atIdx np nr d env s
  have hTest' : (BytesD (a64Isa Wo X)).test (cv : (BytesD (a64Isa Wo X)).Val) = some false := hTest
  rw [hCond] at h; dsimp only at h; rw [hTest'] at h; dsimp only at h; rw [hEv] at h; exact h

private theorem a64Bytes_run_insts_cons_op_next {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (blk : Block (BytesD (a64Isa Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val)
    (o : BytesOp (a64Isa Wo X)) (argOpnds : List (Opnd (BytesD (a64Isa Wo X)))) (resTys : List MirRegTy)
    (rest : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy)) (s s' : A64PhysSt)
    (argVals resVals : List Val)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env argOpnds = some argVals)
    (hStep : (BytesD (a64Isa Wo X)).op o argVals s = .Next resVals s')
    (hLen : Nat.beq resVals.length resTys.length = true) :
    run_insts q (n + 1) f fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) s =
      let env' := bindResults (D := BytesD (a64Isa Wo X)) d (np + nr) resVals env
      run_insts q (n + 1) f fd b blk (atIdx + 1) np (nr + resVals.length) d env' rest s' := by
  have h := @run_insts_cons_op (BytesD (a64Isa Wo X)) q n f fd b blk atIdx np nr d env o argOpnds resTys rest s
  have hLen' : Nat.beq (@List.length (BytesD (a64Isa Wo X)).Val resVals) (@List.length (BytesD (a64Isa Wo X)).Ty resTys) = true := hLen
  rw [hEv] at h; dsimp only at h; dsimp only [BytesD] at hStep; rw [hStep] at h; dsimp only at h; rw [hLen'] at h; exact h

private theorem a64Bytes_run_insts_cons_op_stuck {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (blk : Block (BytesD (a64Isa Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val)
    (o : BytesOp (a64Isa Wo X)) (argOpnds : List (Opnd (BytesD (a64Isa Wo X)))) (resTys : List MirRegTy)
    (rest : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy)) (s : A64PhysSt)
    (argVals : List Val)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env argOpnds = some argVals)
    (hStep : (BytesD (a64Isa Wo X)).op o argVals s = .Stuck) :
    run_insts q (n + 1) f fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) s =
      some .Stuck := by
  have h := @run_insts_cons_op (BytesD (a64Isa Wo X)) q n f fd b blk atIdx np nr d env o argOpnds resTys rest s
  rw [hEv] at h; dsimp only at h; dsimp only [BytesD] at hStep; rw [hStep] at h; exact h

private theorem a64Bytes_run_insts_nil_switch_case {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (params : List MirRegTy) (body : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy))
    (scrut : Opnd (BytesD (a64Isa Wo X))) (casesTree : Tree Nat (Edge (BytesD (a64Isa Wo X))))
    (dflt : Edge (BytesD (a64Isa Wo X))) (edge : Edge (BytesD (a64Isa Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : A64PhysSt) (sv : Val) (k : Nat) (edgeVals : List Val)
    (hScrut : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env scrut = some sv)
    (hKey : (BytesD (a64Isa Wo X)).key sv = some k)
    (hCase : casesTree.getNat k = some edge)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env edge.args = some edgeVals) :
    run_insts q (n + 1) f fd b { params := params, body := body, term := .Switch scrut casesTree dflt }
      atIdx np nr d env [] s = run_block q n f edge.to edgeVals s := by
  have h := @run_insts_nil_switch (BytesD (a64Isa Wo X)) q n f fd b params body scrut casesTree dflt atIdx np nr d env s
  have hKey' : (BytesD (a64Isa Wo X)).key (sv : (BytesD (a64Isa Wo X)).Val) = some k := hKey
  rw [hScrut] at h; dsimp only at h; rw [hKey'] at h; dsimp only at h; rw [hCase] at h; dsimp only at h; rw [hEv] at h; exact h

private theorem a64Bytes_run_insts_nil_switch_dflt {Wo : Oracle} {X : Exts}
    (q : Prog (BytesD (a64Isa Wo X))) (n : Nat) (f : FunId) (fd : Fun (BytesD (a64Isa Wo X)))
    (b : Nat) (params : List MirRegTy) (body : List (Inst (BytesD (a64Isa Wo X)) × List MirRegTy))
    (scrut : Opnd (BytesD (a64Isa Wo X))) (casesTree : Tree Nat (Edge (BytesD (a64Isa Wo X))))
    (dflt : Edge (BytesD (a64Isa Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : A64PhysSt) (sv : Val) (k : Nat) (edgeVals : List Val)
    (hScrut : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env scrut = some sv)
    (hKey : (BytesD (a64Isa Wo X)).key sv = some k)
    (hNone : casesTree.getNat k = none)
    (hEv : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env dflt.args = some edgeVals) :
    run_insts q (n + 1) f fd b { params := params, body := body, term := .Switch scrut casesTree dflt }
      atIdx np nr d env [] s = run_block q n f dflt.to edgeVals s := by
  have h := @run_insts_nil_switch (BytesD (a64Isa Wo X)) q n f fd b params body scrut casesTree dflt atIdx np nr d env s
  have hKey' : (BytesD (a64Isa Wo X)).key (sv : (BytesD (a64Isa Wo X)).Val) = some k := hKey
  rw [hScrut] at h; dsimp only at h; rw [hKey'] at h; dsimp only at h; rw [hNone] at h; dsimp only at h; rw [hEv] at h; exact h

private theorem a64Bytes_get_funs {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (img : Image) (witnesses : Tree FunId LayoutWitness)
    (fid : FunId) (fd : Fun (A64PhysD Wo X)) (layW : LayoutWitness)
    (hP : p.funs.get fid = some fd) (hW : witnesses.get fid = some layW) :
    (bytes_prog (a64Isa Wo X) p img witnesses).funs.get fid =
      some (bytes_fun (a64Isa Wo X) fd img layW) := by
  unfold bytes_prog; dsimp only
  rw [get_decodeBytesFunTree]
  have hP' : @Tree.get FunId (Fun (a64Isa Wo X).Phys) _ p.funs fid = some fd := hP
  rw [hP', hW]

/-- Walk straight-line instructions `rem` of a block, stepping `a64MachineSem` in lockstep with
    `run_insts` on `decodeBytesInsts` while tracking `n + consumed ≤ totalBound`. -/
private theorem a64Bridge_walk_insts {Wo : Oracle} {X : Exts} (allowSlice : Bool)
    (img : Image) (w : ExeWorld) (s0 : ExeState) (cseg : Segment) (slideBytes : Nat)
    (fdPhys : Fun (A64PhysD Wo X)) (layW : LayoutWitness) (bw : A64BridgeWitness)
    (q : Prog (BytesD (a64Isa Wo X))) (fid : FunId) (b : Nat) (blk : Block (A64PhysD Wo X))
    (totalBound : Nat)
    (hRx : rxSegmentLoaded s0.mem cseg slideBytes)
    (hTerm : ∀ (m consumed pcOff atIdx np nr d : Nat) (env : Radix Val)
        (slotTys : List MirRegTy) (slotLocs : List A64Loc) (s : ExeState),
      consumed = blk.body.length →
      m + consumed ≤ totalBound →
      s.status = .Running →
      s.pc = cseg.vaddr + slideBytes + (layW.codeOff + pcOff) →
      s.sp = s0.sp →
      s.mem = s0.mem →
      s.trace = [] →
      s.guardBase = s0.guardBase →
      s.guardLen = s0.guardLen →
      (∀ r, r ∈ a64Conv.calleeSaved → s.regs.get r = s0.regs.get r) →
      envLocsOk allowSlice s0.mem s0.guardBase s0.guardLen np nr env slotTys slotLocs s.regs →
      a64BridgeCheckTermWith allowSlice fdPhys cseg layW bw np blk.body.length pcOff slotTys slotLocs blk.term = true →
      let sf := run_exe a64MachineSem img s w m
      sf.status = .Running ∨
      (allowSlice = true ∧ ∃ kb : Nat,
        run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
          (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
          atIdx np nr d env [] (A64PhysSt.ofTrace []) = some .Stuck) ∨
      (sf.status = .Returned ∧
       sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
       (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
       ∃ (retV : Val) (kb : Nat),
         run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
           (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
           atIdx np nr d env [] (A64PhysSt.ofTrace []) =
           some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
         retInRegs a64Conv.retRegs [retV] sf.regs)) :
    ∀ (rem : List (Inst (A64PhysD Wo X) × List MirRegTy))
      (n consumed pcOff atIdx np nr d : Nat) (env : Radix Val)
      (slotTys : List MirRegTy) (slotLocs : List A64Loc) (s : ExeState),
      consumed + rem.length = blk.body.length →
      n + consumed ≤ totalBound →
      np + nr + countBlockRes rem ≤ 16 ^ d →
      s.status = .Running →
      s.pc = cseg.vaddr + slideBytes + (layW.codeOff + pcOff) →
      s.sp = s0.sp →
      s.mem = s0.mem →
      s.trace = [] →
      s.guardBase = s0.guardBase →
      s.guardLen = s0.guardLen →
      (∀ r, r ∈ a64Conv.calleeSaved → s.regs.get r = s0.regs.get r) →
      envLocsOk allowSlice s0.mem s0.guardBase s0.guardLen np nr env slotTys slotLocs s.regs →
      (∀ k r, listGetOpt slotLocs k = some (.reg r) → r < 19) →
      a64BridgeCheckInstsWith allowSlice fdPhys cseg layW bw np blk.body.length pcOff slotTys slotLocs blk.term rem = true →
      let sf := run_exe a64MachineSem img s w n
      sf.status = .Running ∨
      (allowSlice = true ∧ ∃ kb : Nat,
        run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
          (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
          atIdx np nr d env (decodeBytesInsts (a64Isa Wo X) cseg.bytes layW pcOff rem)
          (A64PhysSt.ofTrace []) = some .Stuck) ∨
      (sf.status = .Returned ∧
       sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
       (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
       ∃ (retV : Val) (kb : Nat),
         run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
           (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
           atIdx np nr d env (decodeBytesInsts (a64Isa Wo X) cseg.bytes layW pcOff rem)
           (A64PhysSt.ofTrace []) =
           some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
         retInRegs a64Conv.retRegs [retV] sf.regs)
  | [], n, consumed, pcOff, atIdx, np, nr, d, env, slotTys, slotLocs, s,
    hConsLen, hTot, _, hRun, hPc, hSp, hMem, hTr, hGb, hGl, hCs, hEnvOk, _, hChk =>
    hTerm n consumed pcOff atIdx np nr d env slotTys slotLocs s (by simp at hConsLen; exact hConsLen)
      hTot hRun hPc hSp hMem hTr hGb hGl hCs hEnvOk hChk
  | (instP, resTys) :: rest, n, consumed, pcOff, atIdx, np, nr, d, env, slotTys, slotLocs, s,
    hConsLen, hTot, hBound, hRun, hPc, hSp, hMem, hTr, hGb, hGl, hCs, hEnvOk, hRegLt, hChk => by
    cases n with
    | zero =>
      exact Or.inl hRun
    | succ n' =>
      unfold a64BridgeCheckInstsWith at hChk
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨hFileszB, hDecChk⟩
      have hFilesz : layW.codeOff + pcOff + 4 ≤ cseg.filesz := Nat.ble_eq.mp hFileszB
      cases hDec : a64Decode cseg.bytes (layW.codeOff + pcOff) with
      | none => rw [hDec] at hDecChk; nomatch hDecChk
      | some pair =>
        rcases pair with ⟨insn, sz⟩
        rw [hDec] at hDecChk
        cases sz with
        | zero => nomatch hDecChk
        | succ s1 => cases s1 with
        | zero => nomatch hDecChk
        | succ s2 => cases s2 with
        | zero => nomatch hDecChk
        | succ s3 => cases s3 with
        | zero => nomatch hDecChk
        | succ s4 => cases s4 with
        | succ _ => nomatch hDecChk
        | zero =>
          change (match a64BridgeStepInst np slotTys slotLocs instP resTys insn with
                  | some (slotTys', slotLocs') =>
                    a64BridgeCheckInstsWith allowSlice fdPhys cseg layW bw np blk.body.length (pcOff + 4) slotTys' slotLocs' blk.term rest
                  | none => false) = true at hDecChk
          cases hStep : a64BridgeStepInst np slotTys slotLocs instP resTys insn with
          | none => rw [hStep] at hDecChk; nomatch hDecChk
          | some nextPair =>
            rcases nextPair with ⟨slotTys', slotLocs'⟩
            rw [hStep] at hDecChk; dsimp only at hDecChk
            have hStepM : a64MachineSem.step img w s = a64StepInsn s insn :=
              a64Step_of_decode hRx hPc hMem hFilesz hDec
            have hSlotLt : np + nr < 16 ^ d := by
              have hResNonEmpty : 1 ≤ resTys.length := by
                cases resTys with
                | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
                | nil =>
                  cases instP with
                  | Call _ _ | CallInd _ _ => simp [a64BridgeStepInst] at hStep
                  | Op opP _ =>
                    cases opP with
                    | Sel sop =>
                      cases sop with
                      | Mir mop => cases mop <;> simp [a64BridgeStepInst] at hStep
                      | _ => simp [a64BridgeStepInst] at hStep
                    | _ => simp [a64BridgeStepInst] at hStep
              simp only [countBlockRes] at hBound
              omega
            have hEnvS : envLocsOk allowSlice s.mem s.guardBase s.guardLen np nr env slotTys slotLocs s.regs := by
              rw [hMem, hGb, hGl]; exact hEnvOk
            rcases a64BridgeStepInst_sound hEnvS hRegLt hSlotLt hStep with
              ⟨hSt', hPc', hSp', hMem', hTr', hGb', hGl', hCs', hRegLt',
               opP, opArgs, argVals, resTy, resV,
               rfl, rfl, hNoTrap, hIsInsn, hEvArgs, hPhysStep, hEnvOk'⟩ |
              ⟨hAs, opP, opArgs, argVals, rfl, hNoTrap, hIsInsn, hEvArgs, hPhysStuck⟩
            · let s1 := a64StepInsn s insn
              have hRunAdd : run_exe a64MachineSem img s w (n' + 1) =
                  run_exe a64MachineSem img s1 w n' := by
                have h1 : n' + 1 = 1 + n' := by omega
                rw [h1, run_exe_add, run_exe_one a64MachineSem img s w hRun, hStepM]
              rw [hRunAdd]
              have hConsLen' : (consumed + 1) + rest.length = blk.body.length := by
                simp at hConsLen; omega
              have hTot' : n' + (consumed + 1) ≤ totalBound := by omega
              have hBound' : np + (nr + 1) + countBlockRes rest ≤ 16 ^ d := by
                simp only [countBlockRes, List.length_singleton] at hBound
                omega
              have hPc1 : s1.pc = cseg.vaddr + slideBytes + (layW.codeOff + (pcOff + 4)) := by
                rw [hPc', hPc]; omega
              have hCs1 : ∀ r, r ∈ a64Conv.calleeSaved → s1.regs.get r = s0.regs.get r := by
                intro r hCsMem; rw [hCs' r hCsMem, hCs r hCsMem]
              have hEnvOk1 : envLocsOk allowSlice s0.mem s0.guardBase s0.guardLen np (nr + 1)
                  (env.putDepth d (np + nr) resV) slotTys' slotLocs' s1.regs := by
                rw [← hMem, ← hGb, ← hGl, ← hMem', ← hGb', ← hGl']; exact hEnvOk'
              have hDecCons :
                  decodeBytesInsts (a64Isa Wo X) cseg.bytes layW pcOff
                    (((@Inst.Op (A64PhysD Wo X) opP opArgs), [resTy]) :: rest) =
                  (.Op (.Normal opP insn) (physOpndsToBytes (a64Isa Wo X) opArgs), [resTy]) ::
                    decodeBytesInsts (a64Isa Wo X) cseg.bytes layW (pcOff + 4) rest := by
                unfold decodeBytesInsts
                have hDec' : (a64Isa Wo X).decode cseg.bytes (layW.codeOff + pcOff) = some (insn, 4) := hDec
                have hNoTrap' : (a64Isa Wo X).isTrapIf opP = none := hNoTrap
                have hIs' : (a64Isa Wo X).is opP insn = true := hIsInsn
                rw [hDec']; dsimp only; rw [hNoTrap']; dsimp only; rw [hIs']; rfl
              have hEvBytes : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                  (physOpndsToBytes (a64Isa Wo X) opArgs) = some argVals := by
                rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env opArgs]; exact hEvArgs
              have hBytesOp : (BytesD (a64Isa Wo X)).op (.Normal opP insn) argVals (A64PhysSt.ofTrace []) =
                  .Next [resV] (A64PhysSt.ofTrace []) := by
                dsimp only [BytesD, a64Isa, a64ExecInsn]
                rw [hIsInsn]; simp only [↓reduceIte]
                exact hPhysStep
              have hIH := a64Bridge_walk_insts allowSlice img w s0 cseg slideBytes fdPhys layW bw q fid b blk totalBound
                hRx hTerm rest n' (consumed + 1) (pcOff + 4) (atIdx + 1) np (nr + 1) d
                (env.putDepth d (np + nr) resV) slotTys' slotLocs' s1
                hConsLen' hTot' hBound' (by rw [hSt', hRun]) hPc1 (by rw [hSp', hSp]) (by rw [hMem', hMem])
                (by rw [hTr', hTr]) (by rw [hGb', hGb]) (by rw [hGl', hGl]) hCs1 hEnvOk1 hRegLt' hDecChk
              rcases hIH with hStill | ⟨hAs', kb, hStuckRest⟩ | ⟨hRetSt, hRetSp, hRetMem, hRetTr, hRetCs, retV, kb, hRunRest, hRetReg⟩
              · exact Or.inl hStill
              · refine Or.inr (Or.inl ⟨hAs', kb, ?_⟩)
                cases kb with
                | zero => nomatch hStuckRest
                | succ kb' =>
                  have hStepRun := a64Bytes_run_insts_cons_op_next q kb' fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                    (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                    atIdx np nr d env (.Normal opP insn) (physOpndsToBytes (a64Isa Wo X) opArgs) [resTy]
                    (decodeBytesInsts (a64Isa Wo X) cseg.bytes layW (pcOff + 4) rest)
                    (A64PhysSt.ofTrace []) (A64PhysSt.ofTrace []) argVals [resV]
                    hEvBytes hBytesOp rfl
                  exact (congrArg (fun is => run_insts q (kb' + 1) fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                    (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk) atIdx np nr d env is (A64PhysSt.ofTrace [])) hDecCons).trans
                    (hStepRun.trans hStuckRest)
              · refine Or.inr (Or.inr ⟨hRetSt, hRetSp, hRetMem, hRetTr, hRetCs, retV, kb, ?_, hRetReg⟩)
                cases kb with
                | zero => nomatch hRunRest
                | succ kb' =>
                  have hStepRun := a64Bytes_run_insts_cons_op_next q kb' fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                    (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                    atIdx np nr d env (.Normal opP insn) (physOpndsToBytes (a64Isa Wo X) opArgs) [resTy]
                    (decodeBytesInsts (a64Isa Wo X) cseg.bytes layW (pcOff + 4) rest)
                    (A64PhysSt.ofTrace []) (A64PhysSt.ofTrace []) argVals [resV]
                    hEvBytes hBytesOp rfl
                  exact (congrArg (fun is => run_insts q (kb' + 1) fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                    (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk) atIdx np nr d env is (A64PhysSt.ofTrace [])) hDecCons).trans
                    (hStepRun.trans hRunRest)
            · refine Or.inr (Or.inl ⟨hAs, 1, ?_⟩)
              have hDecCons :
                  decodeBytesInsts (a64Isa Wo X) cseg.bytes layW pcOff
                    (((@Inst.Op (A64PhysD Wo X) opP opArgs), resTys) :: rest) =
                  (.Op (.Normal opP insn) (physOpndsToBytes (a64Isa Wo X) opArgs), resTys) ::
                    decodeBytesInsts (a64Isa Wo X) cseg.bytes layW (pcOff + 4) rest := by
                unfold decodeBytesInsts
                have hDec' : (a64Isa Wo X).decode cseg.bytes (layW.codeOff + pcOff) = some (insn, 4) := hDec
                have hNoTrap' : (a64Isa Wo X).isTrapIf opP = none := hNoTrap
                have hIs' : (a64Isa Wo X).is opP insn = true := hIsInsn
                rw [hDec']; dsimp only; rw [hNoTrap']; dsimp only; rw [hIs']; rfl
              have hEvBytes : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                  (physOpndsToBytes (a64Isa Wo X) opArgs) = some argVals := by
                rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env opArgs]; exact hEvArgs
              have hBytesOp : (BytesD (a64Isa Wo X)).op (.Normal opP insn) argVals (A64PhysSt.ofTrace []) = .Stuck := by
                dsimp only [BytesD, a64Isa, a64ExecInsn]
                rw [hIsInsn]; simp only [↓reduceIte]
                exact hPhysStuck
              exact (congrArg (fun is => run_insts q 1 fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk) atIdx np nr d env is (A64PhysSt.ofTrace [])) hDecCons).trans
                (a64Bytes_run_insts_cons_op_stuck q 0 fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                  (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                  atIdx np nr d env (.Normal opP insn) (physOpndsToBytes (a64Isa Wo X) opArgs) resTys
                  (decodeBytesInsts (a64Isa Wo X) cseg.bytes layW (pcOff + 4) rest)
                  (A64PhysSt.ofTrace []) argVals hEvBytes hBytesOp)

/-- Helper: extract block-entry `envLocsOk` from `valsMatchRegTys` and `paramsInRegsMem`. -/
private theorem envLocsOk_of_entry {allowSlice : Bool} {mem : ByteMap} {gb gl : Nat}
    {d : Nat} {tys : List MirRegTy} {pRegs : List Nat}
    {ps : List Val} {regs : Radix Nat}
    (hLenPR : pRegs.length = tys.length)
    (hBound : ps.length ≤ 16 ^ d)
    (hTys : valsMatchRegTys tys ps)
    (hRegs : paramsInRegsMem allowSlice mem gb gl pRegs ps regs) :
    envLocsOk allowSlice mem gb gl ps.length 0 (Radix.ofListDepth d ps) tys (pRegs.map A64Loc.reg) regs := by
  have hLenPs : ps.length = tys.length := valsMatchRegTys_length hTys
  refine ⟨by omega, by simp [hLenPR, hLenPs], ?_⟩
  intro k hk
  rw [Nat.add_zero] at hk
  have hGetEnv : (Radix.ofListDepth d ps).get k = some (ps[k]) :=
    radix_get_ofListDepth d ps hBound k hk
  have hGetTy : listGetOpt tys k = some (tys[k]'(by omega)) :=
    listGetOpt_eq_get tys k (by omega)
  have hGetLoc : listGetOpt (pRegs.map A64Loc.reg) k = some (.reg (pRegs[k]'(by omega))) := by
    have h1 := listGetOpt_eq_get (pRegs.map A64Loc.reg) k (by simp [hLenPR]; omega)
    simpa [Radix.size] using h1
  have hMatchAt : ∀ (ts : List MirRegTy) (rs : List Nat) (vs : List Val) (i : Nat)
      (ht : i < ts.length) (hr : i < rs.length) (hv : i < vs.length),
      valsMatchRegTys ts vs → paramsInRegsMem allowSlice mem gb gl rs vs regs →
      valHasMirRegTy (ts[i]) (vs[i]) ∧ valInRegMem allowSlice mem gb gl regs (rs[i]) (vs[i]) := by
    intro ts
    induction ts with
    | nil => intro _ _ _ ht; nomatch ht
    | cons t ts ih =>
      intro rs vs i ht hr hv hT hR
      cases rs with
      | nil => nomatch hr
      | cons r rs =>
        cases vs with
        | nil => nomatch hv
        | cons v vs =>
          cases i with
          | zero => exact ⟨hT.1, hR.1⟩
          | succ j =>
            exact ih rs vs j (Nat.lt_of_succ_lt_succ ht) (Nat.lt_of_succ_lt_succ hr)
              (Nat.lt_of_succ_lt_succ hv) hT.2 hR.2
  rcases hMatchAt tys pRegs ps k (by omega) (by omega) hk hTys hRegs with ⟨hVT, hVR⟩
  exact ⟨ps[k], tys[k]'(by omega), .reg (pRegs[k]'(by omega)), hGetEnv, hGetTy, hGetLoc, hVT, hVR⟩

private theorem reg_lt_of_map_all {pRegs : List Nat}
    (hAll : pRegs.all (fun r => natBlt r 19) = true) :
    ∀ k r, listGetOpt (pRegs.map A64Loc.reg) k = some (.reg r) → r < 19 := by
  induction pRegs with
  | nil => intro k r h; nomatch h
  | cons r0 rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, natBlt_eq_true] at hAll
    intro k r h
    cases k with
    | zero =>
      simp only [List.map_cons, listGetOpt, Option.some.injEq, A64Loc.reg.injEq] at h
      subst h; exact hAll.1
    | succ k' => exact ih hAll.2 k' r h

/-- Strong induction on architectural step count `n`: starting at any block `b` of `fdPhys`,
    `a64MachineSem` either remains `.Running`, or (when `allowSlice = true`) `BytesD` reaches `.Stuck`,
    or finishes `.Returned` with matching `BytesD` execution `run_block q kb fid b ps (A64PhysSt.ofTrace [])`. -/
private theorem a64Bridge_sim_block {Wo : Oracle} {X : Exts} (allowSlice : Bool)
    (img : Image) (w : ExeWorld) (s0 : ExeState) (cseg : Segment) (slideBytes : Nat)
    (fdPhys : Fun (A64PhysD Wo X)) (layW : LayoutWitness) (bw : A64BridgeWitness)
    (q : Prog (BytesD (a64Isa Wo X))) (fid : FunId)
    (hRx : rxSegmentLoaded s0.mem cseg slideBytes)
    (hLr0 : s0.regs.get A64_LR = some 0)
    (hGetQ : q.funs.get fid = some (bytes_fun (a64Isa Wo X) fdPhys img layW))
    (hSeg : img.segments.get layW.segIdx = some cseg)
    (hBlksOk : fdPhys.blocks.all (fun bId blk => a64BridgeCheckBlockWith allowSlice fdPhys cseg layW bw bId blk) = true) :
    ∀ (bound n : Nat), n ≤ bound →
      ∀ (b : Nat) (blk : Block (A64PhysD Wo X)) (blkOff : Nat) (pRegs : List Nat)
        (ps : List Val) (s : ExeState),
        fdPhys.blocks.getNat b = some blk →
        layW.blkOffsets.get b = some blkOff →
        bw.blockParamRegs.getNat b = some pRegs →
        valsMatchRegTys blk.params ps →
        paramsInRegsMem allowSlice s0.mem s0.guardBase s0.guardLen pRegs ps s.regs →
        s.status = .Running →
        s.pc = cseg.vaddr + slideBytes + (layW.codeOff + blkOff) →
        s.sp = s0.sp →
        s.mem = s0.mem →
        s.trace = [] →
        s.guardBase = s0.guardBase →
        s.guardLen = s0.guardLen →
        (∀ r, r ∈ a64Conv.calleeSaved → s.regs.get r = s0.regs.get r) →
        let sf := run_exe a64MachineSem img s w n
        sf.status = .Running ∨
        (allowSlice = true ∧ ∃ kb : Nat,
          run_block q kb fid b ps (A64PhysSt.ofTrace []) = some .Stuck) ∨
        (sf.status = .Returned ∧
         sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
         (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
         ∃ (retV : Val) (kb : Nat),
           run_block q kb fid b ps (A64PhysSt.ofTrace []) =
             some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
           retInRegs a64Conv.retRegs [retV] sf.regs) := by
  intro bound
  induction bound with
  | zero =>
    intro n hle _ _ _ _ _ s _ _ _ _ _ hRun _ _ _ _ _ _ _
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle; subst hn0
    exact Or.inl hRun
  | succ bound ih =>
    intro n hle b blk blkOff pRegs ps s hGetB hGetOff hGetPR hValsTy hParamsR hRun hPc hSp hMem hTr hGb hGl hCs
    have hBlkChk := Tree.all_of_getNat hBlksOk hGetB
    unfold a64BridgeCheckBlockWith at hBlkChk
    rw [hGetOff, hGetPR] at hBlkChk; dsimp only at hBlkChk
    simp only [Bool.and_eq_true] at hBlkChk
    rcases hBlkChk with ⟨⟨hLenPRB, hAllLt19⟩, hInstsChk⟩
    have hLenPR : pRegs.length = blk.params.length := Nat.eq_of_beq_eq_true hLenPRB
    have hLenPs : ps.length = blk.params.length := valsMatchRegTys_length hValsTy
    let d := Radix.depthFor (ps.length + countBlockRes blk.body)
    let env0 := Radix.ofListDepth d ps
    have hBound0 : ps.length + 0 + countBlockRes blk.body ≤ 16 ^ d := by
      rw [Nat.add_zero]; exact Radix.le_pow_depthFor _
    have hEnvOk0 : envLocsOk allowSlice s0.mem s0.guardBase s0.guardLen ps.length 0 env0 blk.params (pRegs.map A64Loc.reg) s.regs :=
      envLocsOk_of_entry hLenPR (by omega) hValsTy hParamsR
    have hRegLt0 := reg_lt_of_map_all hAllLt19
    have liftToBlock :
        ∀ (kb : Nat) (out : Out (BytesD (a64Isa Wo X))),
          run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
            (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
            0 ps.length 0 d env0
            (decodeBytesInsts (a64Isa Wo X) cseg.bytes layW blkOff blk.body)
            (A64PhysSt.ofTrace []) = some out →
          run_block q kb fid b ps (A64PhysSt.ofTrace []) = some out := by
      intro kb out hRI
      cases kb with
      | zero => nomatch hRI
      | succ kb' =>
        have hBytesBlk : (bytes_fun (a64Isa Wo X) fdPhys img layW).blocks.getNat b =
            some (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk) := by
          unfold bytes_fun
          rw [hSeg]; dsimp only
          have hGetB' : @Tree.getNat (Block (a64Isa Wo X).Phys) fdPhys.blocks b = some blk := hGetB
          rw [getNat_decodeBytesBlockTree, hGetB']; rfl
        have hParamsEq : Nat.beq ps.length (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).params.length = true := by
          unfold decodeBytesBlock; dsimp only; exact nat_beq_true_of hLenPs
        have hStepBlk := a64Bytes_run_block_some q kb' fid b (bytes_fun (a64Isa Wo X) fdPhys img layW)
          (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk) ps (A64PhysSt.ofTrace []) hGetQ hBytesBlk hParamsEq
        rw [hStepBlk]
        have hCntEq : countBlockRes (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body = countBlockRes blk.body := by
          unfold decodeBytesBlock; dsimp only
          exact countBlockRes_decodeBytesInsts (a64Isa Wo X) cseg.bytes layW _ blk.body
        have hBodyEq : (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body =
            decodeBytesInsts (a64Isa Wo X) cseg.bytes layW blkOff blk.body := by
          unfold decodeBytesBlock; rw [hGetOff]
        have hDepthEq : Radix.depthFor (ps.length + countBlockRes (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body) = d := by
          rw [hCntEq]
        dsimp only
        rw [hDepthEq, hBodyEq]
        exact hRI
    have hWalk := a64Bridge_walk_insts allowSlice img w s0 cseg slideBytes fdPhys layW bw q fid b blk (bound + 1) hRx
      (fun m consumed pcOff atIdx np nr d' env slotTys slotLocs st hConsEq hMLe hStRun hStPc hStSp hStMem hStTr hStGb hStGl hStCs hStEnv hTermChk => by
        subst hConsEq
        cases hTerm : blk.term with
        | Trap _ | TailCall _ _ =>
          rw [hTerm] at hTermChk; unfold a64BridgeCheckTermWith at hTermChk; nomatch hTermChk
        | Return retOpnds =>
          rw [hTerm] at hTermChk; unfold a64BridgeCheckTermWith at hTermChk
          cases retOpnds with
          | nil => nomatch hTermChk
          | cons oRet restRets =>
            cases restRets with
            | cons _ _ => nomatch hTermChk
            | nil =>
              dsimp only at hTermChk
              simp only [Bool.and_eq_true] at hTermChk
              rcases hTermChk with ⟨⟨hFileszB, hRet0⟩, hDecRet⟩
              have hFilesz : layW.codeOff + pcOff + 4 ≤ cseg.filesz := Nat.ble_eq.mp hFileszB
              cases hD : a64Decode cseg.bytes (layW.codeOff + pcOff) with
              | none => rw [hD] at hDecRet; nomatch hDecRet
              | some pair =>
                rcases pair with ⟨rInsn, rSz⟩
                rw [hD] at hDecRet
                cases rInsn with
                | Ret =>
                  cases rSz with
                  | zero => nomatch hDecRet
                  | succ s1 => cases s1 with
                  | zero => nomatch hDecRet
                  | succ s2 => cases s2 with
                  | zero => nomatch hDecRet
                  | succ s3 => cases s3 with
                  | zero => nomatch hDecRet
                  | succ s4 => cases s4 with
                  | succ _ => nomatch hDecRet
                  | zero =>
                    cases m with
                    | zero => exact Or.inl hStRun
                    | succ m' =>
                      rcases opndInRetReg0_sound hStEnv hRet0 with ⟨retV, hEvRet, hRetPlaced⟩
                      have hStepM := a64Step_of_decode (img := img) (w := w) hRx hStPc hStMem hFilesz hD
                      have hLrSt : st.regs.get A64_LR = some 0 := by
                        have hMemLr : A64_LR ∈ a64Conv.calleeSaved := by decide
                        rw [hStCs A64_LR hMemLr, hLr0]
                      have hStepRet : a64StepInsn st .Ret = { st with pc := 0, status := .Returned } := by
                        unfold a64StepInsn a64RegGet
                        have hNe31 : Nat.beq A64_LR 31 = false := by decide
                        rw [hNe31, hLrSt]; rfl
                      have hRunM : run_exe a64MachineSem img st w (m' + 1) =
                          { st with pc := 0, status := .Returned } := by
                        have h1 : m' + 1 = 1 + m' := by omega
                        rw [h1, run_exe_add, run_exe_one a64MachineSem img st w hStRun, hStepM, hStepRet]
                        exact run_exe_stopped a64MachineSem img _ w (by simp) m'
                      rw [hRunM]
                      refine Or.inr (Or.inr ⟨rfl, hStSp, hStMem, hStTr, hStCs, retV, 1, ?_, hRetPlaced⟩)
                      have hDecBlk : decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk =
                          { params := blk.params,
                            body := (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body,
                            term := .Return [physOpndToBytes (a64Isa Wo X) oRet] } := by
                        unfold decodeBytesBlock; rw [hTerm]; rfl
                      have hEvRetList : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                          [physOpndToBytes (a64Isa Wo X) oRet] = some [retV] := by
                        have h := evalOpnds_physToBytes (a64Isa Wo X) np nr env [oRet]
                        have hEvRet' : evalOpnd (D := (a64Isa Wo X).Phys) np nr env oRet = some retV := hEvRet
                        change evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                          (physOpndsToBytes (a64Isa Wo X) [oRet]) = some [retV]
                        rw [h]; simp [evalOpnds, hEvRet']; rfl
                      rw [hDecBlk]
                      exact a64Bytes_run_insts_nil_return q 0 fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                        blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                        [physOpndToBytes (a64Isa Wo X) oRet] atIdx np nr d' env (A64PhysSt.ofTrace []) [retV] hEvRetList
                | _ => nomatch hDecRet
        | Jump e =>
          rw [hTerm] at hTermChk; unfold a64BridgeCheckTermWith at hTermChk; dsimp only at hTermChk
          cases hDstB : fdPhys.blocks.getNat e.to with
          | none => rw [hDstB] at hTermChk; nomatch hTermChk
          | some dstBlk =>
          cases hDstR : bw.blockParamRegs.getNat e.to with
          | none => rw [hDstB, hDstR] at hTermChk; nomatch hTermChk
          | some dstRegs =>
          cases hDstOff : layW.blkOffsets.get e.to with
          | none => rw [hDstB, hDstR, hDstOff] at hTermChk; nomatch hTermChk
          | some dstOff =>
            rw [hDstB, hDstR, hDstOff] at hTermChk; dsimp only at hTermChk
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hTermChk
            rcases hTermChk with ⟨hEdgeChk, hFallOrB⟩
            rcases checkEdgeArgsMatch_sound hStEnv hEdgeChk with ⟨edgeVals, hEvEdge, hDstTy, hDstPR⟩
            have hLiftStep : ∀ (kb : Nat) (out : Out (BytesD (a64Isa Wo X))),
                run_block q kb fid e.to edgeVals (A64PhysSt.ofTrace []) = some out →
                run_insts q (kb + 1) fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                  (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                  atIdx np nr d' env [] (A64PhysSt.ofTrace []) = some out := by
              intro kb out hBlkRun
              have hDecBlk : decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk =
                  { params := blk.params,
                    body := (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body,
                    term := .Jump (physEdgeToBytes (a64Isa Wo X) e) } := by
                unfold decodeBytesBlock; rw [hTerm]; rfl
              have hEvEdgeB : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                  (physEdgeToBytes (a64Isa Wo X) e).args = some edgeVals := by
                dsimp only [physEdgeToBytes]
                rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env e.args]; exact hEvEdge
              rw [hDecBlk]
              exact (a64Bytes_run_insts_nil_jump q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                (physEdgeToBytes (a64Isa Wo X) e) atIdx np nr d' env (A64PhysSt.ofTrace []) edgeVals hEvEdgeB).trans hBlkRun
            have liftJump : ∀ (sf : ExeState),
                (sf.status = .Running ∨
                 (allowSlice = true ∧ ∃ kb : Nat, run_block q kb fid e.to edgeVals (A64PhysSt.ofTrace []) = some .Stuck) ∨
                 (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                  (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                  ∃ (retV : Val) (kb : Nat),
                    run_block q kb fid e.to edgeVals (A64PhysSt.ofTrace []) =
                      some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                    retInRegs a64Conv.retRegs [retV] sf.regs)) →
                (sf.status = .Running ∨
                 (allowSlice = true ∧ ∃ kb : Nat,
                   run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                     (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                     atIdx np nr d' env [] (A64PhysSt.ofTrace []) = some .Stuck) ∨
                 (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                  (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                  ∃ (retV : Val) (kb : Nat),
                    run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                      (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                      atIdx np nr d' env [] (A64PhysSt.ofTrace []) =
                      some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                    retInRegs a64Conv.retRegs [retV] sf.regs)) := by
              intro sf hRes
              rcases hRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, h1, h2, h3, h4, retV, kb, hBlkRun, hRetReg⟩
              · exact Or.inl hR
              · exact Or.inr (Or.inl ⟨hAs', kb + 1, hLiftStep kb .Stuck hSt⟩)
              · exact Or.inr (Or.inr ⟨hRet, h1, h2, h3, h4, retV, kb + 1, hLiftStep kb _ hBlkRun, hRetReg⟩)
            rcases hFallOrB with ⟨hBodyPosB, hPcEqB⟩ | ⟨hFileszB, hDecB⟩
            · have hBodyPos : 0 < blk.body.length := natBlt_eq_true.mp hBodyPosB
              have hPcEq : pcOff = dstOff := Nat.eq_of_beq_eq_true hPcEqB
              have hMLt : m ≤ bound := by omega
              exact liftJump _ (ih m hMLt e.to dstBlk dstOff dstRegs edgeVals st
                hDstB hDstOff hDstR hDstTy hDstPR hStRun (by rw [hStPc, hPcEq]) hStSp hStMem hStTr hStGb hStGl hStCs)
            · cases m with
              | zero => exact Or.inl hStRun
              | succ m' =>
                have hFilesz : layW.codeOff + pcOff + 4 ≤ cseg.filesz := Nat.ble_eq.mp hFileszB
                cases hD : a64Decode cseg.bytes (layW.codeOff + pcOff) with
                | none => rw [hD] at hDecB; nomatch hDecB
                | some pair =>
                  rcases pair with ⟨jInsn, jSz⟩
                  rw [hD] at hDecB
                  cases jInsn with
                  | B relWords =>
                    cases jSz with
                    | zero => nomatch hDecB
                    | succ s1 => cases s1 with
                    | zero => nomatch hDecB
                    | succ s2 => cases s2 with
                    | zero => nomatch hDecB
                    | succ s3 => cases s3 with
                    | zero => nomatch hDecB
                    | succ s4 => cases s4 with
                    | succ _ => nomatch hDecB
                    | zero =>
                      have hRel : (pcOff : Int) + relWords * 4 = (dstOff : Int) := of_decide_eq_true hDecB
                      have hStepM := a64Step_of_decode (img := img) (w := w) hRx hStPc hStMem hFilesz hD
                      have hBasePc : st.pc = (cseg.vaddr + slideBytes + layW.codeOff) + pcOff := by
                        rw [hStPc]; omega
                      have hTgt : a64BranchTarget st.pc relWords =
                          some (cseg.vaddr + slideBytes + (layW.codeOff + dstOff)) := by
                        rw [hBasePc, a64BranchTarget_add_base _ pcOff dstOff relWords hRel]
                        congr 1; omega
                      have hRunStep : run_exe a64MachineSem img st w (m' + 1) =
                          run_exe a64MachineSem img { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + dstOff) } w m' := by
                        have h1 : m' + 1 = 1 + m' := by omega
                        rw [h1, run_exe_add, run_exe_one a64MachineSem img st w hStRun, hStepM]
                        dsimp only [a64StepInsn]; rw [hTgt]
                      rw [hRunStep]
                      exact liftJump _ (ih m' (by omega) e.to dstBlk dstOff dstRegs edgeVals
                        { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + dstOff) }
                        hDstB hDstOff hDstR hDstTy hDstPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs)
                  | _ => nomatch hDecB
        | Branch cond eT eF =>
          rw [hTerm] at hTermChk; unfold a64BridgeCheckTermWith at hTermChk
          simp only [Bool.and_eq_true] at hTermChk
          rcases hTermChk with ⟨hFileszB, hBrChk⟩
          have hFilesz : layW.codeOff + pcOff + 4 ≤ cseg.filesz := Nat.ble_eq.mp hFileszB
          cases hTB : fdPhys.blocks.getNat eT.to with
          | none => rw [hTB] at hBrChk; nomatch hBrChk
          | some tBlk =>
          cases hTR : bw.blockParamRegs.getNat eT.to with
          | none => rw [hTB, hTR] at hBrChk; nomatch hBrChk
          | some tRegs =>
          cases hTOff : layW.blkOffsets.get eT.to with
          | none => rw [hTB, hTR, hTOff] at hBrChk; nomatch hBrChk
          | some tOff =>
          cases hFB : fdPhys.blocks.getNat eF.to with
          | none => rw [hTB, hTR, hTOff, hFB] at hBrChk; nomatch hBrChk
          | some fBlk =>
          cases hFR : bw.blockParamRegs.getNat eF.to with
          | none => rw [hTB, hTR, hTOff, hFB, hFR] at hBrChk; nomatch hBrChk
          | some fRegs =>
          cases hFOff : layW.blkOffsets.get eF.to with
          | none => rw [hTB, hTR, hTOff, hFB, hFR, hFOff] at hBrChk; nomatch hBrChk
          | some fOff =>
          cases hD : a64Decode cseg.bytes (layW.codeOff + pcOff) with
          | none => rw [hTB, hTR, hTOff, hFB, hFR, hFOff, hD] at hBrChk; nomatch hBrChk
          | some pair =>
            rcases pair with ⟨brInsn, brSz⟩
            rw [hTB, hTR, hTOff, hFB, hFR, hFOff, hD] at hBrChk
            cases brInsn with
            | BCond cc relWords =>
              cases brSz with
              | zero => nomatch hBrChk
              | succ s1 => cases s1 with
              | zero => nomatch hBrChk
              | succ s2 => cases s2 with
              | zero => nomatch hBrChk
              | succ s3 => cases s3 with
              | zero => nomatch hBrChk
              | succ s4 => cases s4 with
              | succ _ => nomatch hBrChk
              | zero =>
                simp only [Bool.and_eq_true, Bool.or_eq_true] at hBrChk
                rcases hBrChk with ⟨⟨hEdgeT, hEdgeF⟩, hDirOrInv⟩
                cases m with
                | zero => exact Or.inl hStRun
                | succ m' =>
                  rcases checkEdgeArgsMatch_sound hStEnv hEdgeT with ⟨tVals, hEvT, hTTy, hTPR⟩
                  rcases checkEdgeArgsMatch_sound hStEnv hEdgeF with ⟨fVals, hEvF, hFTy, hFPR⟩
                  have hStepM := a64Step_of_decode (img := img) (w := w) hRx hStPc hStMem hFilesz hD
                  have h1 : m' + 1 = 1 + m' := by omega
                  rw [h1, run_exe_add, run_exe_one a64MachineSem img st w hStRun, hStepM]
                  have hDecBlk : decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk =
                      { params := blk.params,
                        body := (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body,
                        term := .Branch (physOpndToBytes (a64Isa Wo X) cond)
                          (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF) } := by
                    unfold decodeBytesBlock; rw [hTerm]; rfl
                  have hEvTB : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                      (physEdgeToBytes (a64Isa Wo X) eT).args = some tVals := by
                    dsimp only [physEdgeToBytes]
                    rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env eT.args]; exact hEvT
                  have hEvFB : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                      (physEdgeToBytes (a64Isa Wo X) eF).args = some fVals := by
                    dsimp only [physEdgeToBytes]
                    rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env eF.args]; exact hEvF
                  rcases hDirOrInv with ⟨⟨hCondFlag, hRelT⟩, hFalseLayout⟩ | ⟨⟨⟨hCc14B, hCondFlagInv⟩, hRelF⟩, hTrueLayout⟩
                  · rcases opndIsFlagCond_sound hStEnv hCondFlag with ⟨cBool, hEvCond, _, hEvalFlag⟩
                    cases cBool with
                    | true =>
                      have hRel : (pcOff : Int) + relWords * 4 = (tOff : Int) := of_decide_eq_true hRelT
                      have hBasePc : st.pc = (cseg.vaddr + slideBytes + layW.codeOff) + pcOff := by
                        rw [hStPc]; omega
                      have hTgt : a64BranchTarget st.pc relWords =
                          some (cseg.vaddr + slideBytes + (layW.codeOff + tOff)) := by
                        rw [hBasePc, a64BranchTarget_add_base _ pcOff tOff relWords hRel]
                        congr 1; omega
                      have hStepT : a64StepInsn st (.BCond cc relWords) =
                          { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + tOff) } := by
                        dsimp only [a64StepInsn]; rw [hEvalFlag]; simp only [↓reduceIte, hTgt]
                      rw [hStepT]
                      have hEvCondB : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env
                          (physOpndToBytes (a64Isa Wo X) cond) = some (.Bool true) := by
                        rw [evalOpnd_physToBytes (a64Isa Wo X) np nr env cond]; exact hEvCond
                      have hIHRes := ih m' (by omega) eT.to tBlk tOff tRegs tVals
                        { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + tOff) }
                        hTB hTOff hTR hTTy hTPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs
                      rcases hIHRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                      · exact Or.inl hR
                      · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                        rw [hDecBlk]
                        exact (a64Bytes_run_insts_nil_branch_true q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                          blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                          (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                          atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool true) tVals hEvCondB rfl hEvTB).trans hSt
                      · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                        rw [hDecBlk]
                        exact (a64Bytes_run_insts_nil_branch_true q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                          blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                          (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                          atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool true) tVals hEvCondB rfl hEvTB).trans hBlkRun
                    | false =>
                      have hStepF : a64StepInsn st (.BCond cc relWords) = { st with pc := st.pc + 4 } := by
                        dsimp only [a64StepInsn]; rw [hEvalFlag]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hStepF]
                      have hEvCondB : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env
                          (physOpndToBytes (a64Isa Wo X) cond) = some (.Bool false) := by
                        rw [evalOpnd_physToBytes (a64Isa Wo X) np nr env cond]; exact hEvCond
                      have liftFalse : ∀ (sf : ExeState),
                          (sf.status = .Running ∨
                           (allowSlice = true ∧ ∃ kb : Nat, run_block q kb fid eF.to fVals (A64PhysSt.ofTrace []) = some .Stuck) ∨
                           (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                            (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                            ∃ (retV : Val) (kb : Nat),
                              run_block q kb fid eF.to fVals (A64PhysSt.ofTrace []) =
                                some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                              retInRegs a64Conv.retRegs [retV] sf.regs)) →
                          (sf.status = .Running ∨
                           (allowSlice = true ∧ ∃ kb : Nat,
                             run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                               (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                               atIdx np nr d' env [] (A64PhysSt.ofTrace []) = some .Stuck) ∨
                           (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                            (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                            ∃ (retV : Val) (kb : Nat),
                              run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                                atIdx np nr d' env [] (A64PhysSt.ofTrace []) =
                                some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                              retInRegs a64Conv.retRegs [retV] sf.regs)) := by
                        intro sf hRes
                        rcases hRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                        · exact Or.inl hR
                        · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                          rw [hDecBlk]
                          exact (a64Bytes_run_insts_nil_branch_false q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                            blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                            (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                            atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool false) fVals hEvCondB rfl hEvFB).trans hSt
                        · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                          rw [hDecBlk]
                          exact (a64Bytes_run_insts_nil_branch_false q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                            blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                            (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                            atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool false) fVals hEvCondB rfl hEvFB).trans hBlkRun
                      rcases hFalseLayout with hFallF | ⟨hFilesz8B, hDecB2⟩
                      · have hEqF : pcOff + 4 = fOff := Nat.eq_of_beq_eq_true hFallF
                        have hPcF : st.pc + 4 = cseg.vaddr + slideBytes + (layW.codeOff + fOff) := by
                          rw [hStPc]; omega
                        exact liftFalse _ (ih m' (by omega) eF.to fBlk fOff fRegs fVals
                          { st with pc := st.pc + 4 }
                          hFB hFOff hFR hFTy hFPR hStRun hPcF hStSp hStMem hStTr hStGb hStGl hStCs)
                      · cases m' with
                        | zero => exact Or.inl hStRun
                        | succ m'' =>
                          have hFilesz8 : layW.codeOff + (pcOff + 4) + 4 ≤ cseg.filesz := by
                            have := Nat.ble_eq.mp hFilesz8B; omega
                          cases hD2 : a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
                          | none => rw [hD2] at hDecB2; nomatch hDecB2
                          | some pair2 =>
                            rcases pair2 with ⟨bInsn2, bSz2⟩
                            rw [hD2] at hDecB2
                            cases bInsn2 with
                            | B rel2 =>
                              cases bSz2 with
                              | zero => nomatch hDecB2
                              | succ t1 => cases t1 with
                              | zero => nomatch hDecB2
                              | succ t2 => cases t2 with
                              | zero => nomatch hDecB2
                              | succ t3 => cases t3 with
                              | zero => nomatch hDecB2
                              | succ t4 => cases t4 with
                              | succ _ => nomatch hDecB2
                              | zero =>
                                have hRel2 : ((pcOff + 4 : Nat) : Int) + rel2 * 4 = (fOff : Int) :=
                                  of_decide_eq_true hDecB2
                                let st1 : ExeState := { st with pc := st.pc + 4 }
                                have hSt1Pc : st1.pc = cseg.vaddr + slideBytes + (layW.codeOff + (pcOff + 4)) := by
                                  dsimp only [st1]; rw [hStPc]; omega
                                have hD2' : a64Decode cseg.bytes (layW.codeOff + (pcOff + 4)) = some (.B rel2, 4) := by
                                  have hAssoc : layW.codeOff + (pcOff + 4) = layW.codeOff + pcOff + 4 := by omega
                                  rw [hAssoc]; exact hD2
                                have hStepM2 := a64Step_of_decode (img := img) (w := w) hRx hSt1Pc hStMem hFilesz8 hD2'
                                have hBasePc2 : st1.pc = (cseg.vaddr + slideBytes + layW.codeOff) + (pcOff + 4) := by
                                  rw [hSt1Pc]; omega
                                have hTgt2 : a64BranchTarget st1.pc rel2 =
                                    some (cseg.vaddr + slideBytes + (layW.codeOff + fOff)) := by
                                  rw [hBasePc2, a64BranchTarget_add_base _ (pcOff + 4) fOff rel2 hRel2]
                                  congr 1; omega
                                have h2 : m'' + 1 = 1 + m'' := by omega
                                rw [h2, run_exe_add, run_exe_one a64MachineSem img st1 w hStRun, hStepM2]
                                have hStepB2 : a64StepInsn st1 (.B rel2) =
                                    { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + fOff) } := by
                                  dsimp only [a64StepInsn]; rw [hTgt2]
                                rw [hStepB2]
                                exact liftFalse _ (ih m'' (by omega) eF.to fBlk fOff fRegs fVals
                                  { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + fOff) }
                                  hFB hFOff hFR hFTy hFPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs)
                            | _ => nomatch hDecB2
                  · have hCc14 : cc < 14 := natBlt_eq_true.mp hCc14B
                    rcases opndIsFlagCond_sound hStEnv hCondFlagInv with ⟨cBool, hEvCond, hFv, hEvalFlagInv⟩
                    have hEvalFlag : evalA64Cond cc
                        (a64RegGet st.regs A64_N) (a64RegGet st.regs A64_Z)
                        (a64RegGet st.regs A64_C) (a64RegGet st.regs A64_V) = !cBool := by
                      have hXor := evalA64Cond_xor_one (Nat.xor cc 1)
                        (a64RegGet st.regs A64_N) (a64RegGet st.regs A64_Z)
                        (a64RegGet st.regs A64_C) (a64RegGet st.regs A64_V)
                        (nat_xor_one_lt_14 hCc14) hFv.1 hFv.2.1 hFv.2.2.1 hFv.2.2.2
                      rw [nat_xor_one_invol hCc14, hEvalFlagInv] at hXor
                      exact hXor
                    cases cBool with
                    | false =>
                      have hRel : (pcOff : Int) + relWords * 4 = (fOff : Int) := of_decide_eq_true hRelF
                      have hBasePc : st.pc = (cseg.vaddr + slideBytes + layW.codeOff) + pcOff := by
                        rw [hStPc]; omega
                      have hTgt : a64BranchTarget st.pc relWords =
                          some (cseg.vaddr + slideBytes + (layW.codeOff + fOff)) := by
                        rw [hBasePc, a64BranchTarget_add_base _ pcOff fOff relWords hRel]
                        congr 1; omega
                      have hStepF : a64StepInsn st (.BCond cc relWords) =
                          { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + fOff) } := by
                        dsimp only [a64StepInsn]; rw [hEvalFlag]; simp only [Bool.not_false, ↓reduceIte, hTgt]
                      rw [hStepF]
                      have hEvCondB : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env
                          (physOpndToBytes (a64Isa Wo X) cond) = some (.Bool false) := by
                        rw [evalOpnd_physToBytes (a64Isa Wo X) np nr env cond]; exact hEvCond
                      have hIHRes := ih m' (by omega) eF.to fBlk fOff fRegs fVals
                        { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + fOff) }
                        hFB hFOff hFR hFTy hFPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs
                      rcases hIHRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                      · exact Or.inl hR
                      · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                        rw [hDecBlk]
                        exact (a64Bytes_run_insts_nil_branch_false q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                          blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                          (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                          atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool false) fVals hEvCondB rfl hEvFB).trans hSt
                      · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                        rw [hDecBlk]
                        exact (a64Bytes_run_insts_nil_branch_false q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                          blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                          (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                          atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool false) fVals hEvCondB rfl hEvFB).trans hBlkRun
                    | true =>
                      have hStepT : a64StepInsn st (.BCond cc relWords) = { st with pc := st.pc + 4 } := by
                        dsimp only [a64StepInsn]; rw [hEvalFlag]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [hStepT]
                      have hEvCondB : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env
                          (physOpndToBytes (a64Isa Wo X) cond) = some (.Bool true) := by
                        rw [evalOpnd_physToBytes (a64Isa Wo X) np nr env cond]; exact hEvCond
                      have liftTrue : ∀ (sf : ExeState),
                          (sf.status = .Running ∨
                           (allowSlice = true ∧ ∃ kb : Nat, run_block q kb fid eT.to tVals (A64PhysSt.ofTrace []) = some .Stuck) ∨
                           (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                            (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                            ∃ (retV : Val) (kb : Nat),
                              run_block q kb fid eT.to tVals (A64PhysSt.ofTrace []) =
                                some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                              retInRegs a64Conv.retRegs [retV] sf.regs)) →
                          (sf.status = .Running ∨
                           (allowSlice = true ∧ ∃ kb : Nat,
                             run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                               (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                               atIdx np nr d' env [] (A64PhysSt.ofTrace []) = some .Stuck) ∨
                           (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                            (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                            ∃ (retV : Val) (kb : Nat),
                              run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                                atIdx np nr d' env [] (A64PhysSt.ofTrace []) =
                                some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                              retInRegs a64Conv.retRegs [retV] sf.regs)) := by
                        intro sf hRes
                        rcases hRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                        · exact Or.inl hR
                        · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                          rw [hDecBlk]
                          exact (a64Bytes_run_insts_nil_branch_true q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                            blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                            (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                            atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool true) tVals hEvCondB rfl hEvTB).trans hSt
                        · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                          rw [hDecBlk]
                          exact (a64Bytes_run_insts_nil_branch_true q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                            blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                            (physOpndToBytes (a64Isa Wo X) cond) (physEdgeToBytes (a64Isa Wo X) eT) (physEdgeToBytes (a64Isa Wo X) eF)
                            atIdx np nr d' env (A64PhysSt.ofTrace []) (.Bool true) tVals hEvCondB rfl hEvTB).trans hBlkRun
                      rcases hTrueLayout with hFallT | ⟨hFilesz8B, hDecB2⟩
                      · have hEqT : pcOff + 4 = tOff := Nat.eq_of_beq_eq_true hFallT
                        have hPcT : st.pc + 4 = cseg.vaddr + slideBytes + (layW.codeOff + tOff) := by
                          rw [hStPc]; omega
                        exact liftTrue _ (ih m' (by omega) eT.to tBlk tOff tRegs tVals
                          { st with pc := st.pc + 4 }
                          hTB hTOff hTR hTTy hTPR hStRun hPcT hStSp hStMem hStTr hStGb hStGl hStCs)
                      · cases m' with
                        | zero => exact Or.inl hStRun
                        | succ m'' =>
                          have hFilesz8 : layW.codeOff + (pcOff + 4) + 4 ≤ cseg.filesz := by
                            have := Nat.ble_eq.mp hFilesz8B; omega
                          cases hD2 : a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
                          | none => rw [hD2] at hDecB2; nomatch hDecB2
                          | some pair2 =>
                            rcases pair2 with ⟨bInsn2, bSz2⟩
                            rw [hD2] at hDecB2
                            cases bInsn2 with
                            | B rel2 =>
                              cases bSz2 with
                              | zero => nomatch hDecB2
                              | succ t1 => cases t1 with
                              | zero => nomatch hDecB2
                              | succ t2 => cases t2 with
                              | zero => nomatch hDecB2
                              | succ t3 => cases t3 with
                              | zero => nomatch hDecB2
                              | succ t4 => cases t4 with
                              | succ _ => nomatch hDecB2
                              | zero =>
                                have hRel2 : ((pcOff + 4 : Nat) : Int) + rel2 * 4 = (tOff : Int) :=
                                  of_decide_eq_true hDecB2
                                let st1 : ExeState := { st with pc := st.pc + 4 }
                                have hSt1Pc : st1.pc = cseg.vaddr + slideBytes + (layW.codeOff + (pcOff + 4)) := by
                                  dsimp only [st1]; rw [hStPc]; omega
                                have hD2' : a64Decode cseg.bytes (layW.codeOff + (pcOff + 4)) = some (.B rel2, 4) := by
                                  have hAssoc : layW.codeOff + (pcOff + 4) = layW.codeOff + pcOff + 4 := by omega
                                  rw [hAssoc]; exact hD2
                                have hStepM2 := a64Step_of_decode (img := img) (w := w) hRx hSt1Pc hStMem hFilesz8 hD2'
                                have hBasePc2 : st1.pc = (cseg.vaddr + slideBytes + layW.codeOff) + (pcOff + 4) := by
                                  rw [hSt1Pc]; omega
                                have hTgt2 : a64BranchTarget st1.pc rel2 =
                                    some (cseg.vaddr + slideBytes + (layW.codeOff + tOff)) := by
                                  rw [hBasePc2, a64BranchTarget_add_base _ (pcOff + 4) tOff rel2 hRel2]
                                  congr 1; omega
                                have h2 : m'' + 1 = 1 + m'' := by omega
                                rw [h2, run_exe_add, run_exe_one a64MachineSem img st1 w hStRun, hStepM2]
                                have hStepB2 : a64StepInsn st1 (.B rel2) =
                                    { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + tOff) } := by
                                  dsimp only [a64StepInsn]; rw [hTgt2]
                                rw [hStepB2]
                                exact liftTrue _ (ih m'' (by omega) eT.to tBlk tOff tRegs tVals
                                  { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + tOff) }
                                  hTB hTOff hTR hTTy hTPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs)
                            | _ => nomatch hDecB2
            | _ => nomatch hBrChk
        | Switch scrut casesTree dflt =>
          rw [hTerm] at hTermChk; unfold a64BridgeCheckTermWith at hTermChk
          cases casesTree with
          | leaf => nomatch hTermChk
          | node lTree key eZero rTree =>
            cases lTree with
            | node _ _ _ _ => nomatch hTermChk
            | leaf =>
              cases key with
              | succ _ => nomatch hTermChk
              | zero =>
                cases rTree with
                | node _ _ _ _ => nomatch hTermChk
                | leaf =>
                  dsimp only at hTermChk
                  simp only [Bool.and_eq_true] at hTermChk
                  rcases hTermChk with ⟨⟨hAsTrue, hFileszB⟩, hSwChk⟩
                  subst hAsTrue
                  have hFilesz : layW.codeOff + pcOff + 4 ≤ cseg.filesz := Nat.ble_eq.mp hFileszB
                  cases hZB : fdPhys.blocks.getNat eZero.to with
                  | none => rw [hZB] at hSwChk; nomatch hSwChk
                  | some zBlk =>
                  cases hZR : bw.blockParamRegs.getNat eZero.to with
                  | none => rw [hZB, hZR] at hSwChk; nomatch hSwChk
                  | some zRegs =>
                  cases hZOff : layW.blkOffsets.get eZero.to with
                  | none => rw [hZB, hZR, hZOff] at hSwChk; nomatch hSwChk
                  | some zOff =>
                  cases hNZB : fdPhys.blocks.getNat dflt.to with
                  | none => rw [hZB, hZR, hZOff, hNZB] at hSwChk; nomatch hSwChk
                  | some nzBlk =>
                  cases hNZR : bw.blockParamRegs.getNat dflt.to with
                  | none => rw [hZB, hZR, hZOff, hNZB, hNZR] at hSwChk; nomatch hSwChk
                  | some nzRegs =>
                  cases hNZOff : layW.blkOffsets.get dflt.to with
                  | none => rw [hZB, hZR, hZOff, hNZB, hNZR, hNZOff] at hSwChk; nomatch hSwChk
                  | some nzOff =>
                  cases hD : a64Decode cseg.bytes (layW.codeOff + pcOff) with
                  | none => rw [hZB, hZR, hZOff, hNZB, hNZR, hNZOff, hD] at hSwChk; nomatch hSwChk
                  | some pair =>
                    rcases pair with ⟨swInsn, swSz⟩
                    rw [hZB, hZR, hZOff, hNZB, hNZR, hNZOff, hD] at hSwChk
                    have hDecBlk : decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk =
                        { params := blk.params,
                          body := (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body,
                          term := .Switch (physOpndToBytes (a64Isa Wo X) scrut)
                            (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                            (physEdgeToBytes (a64Isa Wo X) dflt) } := by
                      unfold decodeBytesBlock; rw [hTerm]; rfl
                    cases swInsn with
                    | Cbz wTest rt relWords =>
                      cases swSz with
                      | zero => nomatch hSwChk
                      | succ s1 => cases s1 with
                      | zero => nomatch hSwChk
                      | succ s2 => cases s2 with
                      | zero => nomatch hSwChk
                      | succ s3 => cases s3 with
                      | zero => nomatch hSwChk
                      | succ s4 => cases s4 with
                      | succ _ => nomatch hSwChk
                      | zero =>
                        simp only [Bool.and_eq_true, Bool.or_eq_true] at hSwChk
                        rcases hSwChk with ⟨⟨⟨⟨hScrutOk, hRelZ⟩, hEdgeZ⟩, hEdgeNZ⟩, hNzLayout⟩
                        cases m with
                        | zero => exact Or.inl hStRun
                        | succ m' =>
                          rcases opndMatchesAnyWordReg_sound hStEnv hScrutOk with ⟨wS, xS, hEvScrut, _, hRegTest⟩
                          rcases checkEdgeArgsMatch_sound hStEnv hEdgeZ with ⟨zVals, hEvZ, hZTy, hZPR⟩
                          rcases checkEdgeArgsMatch_sound hStEnv hEdgeNZ with ⟨nzVals, hEvNZ, hNZTy, hNZPR⟩
                          have hStepM := a64Step_of_decode (img := img) (w := w) hRx hStPc hStMem hFilesz hD
                          have h1 : m' + 1 = 1 + m' := by omega
                          rw [h1, run_exe_add, run_exe_one a64MachineSem img st w hStRun, hStepM]
                          have hEvScrutB : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env
                              (physOpndToBytes (a64Isa Wo X) scrut) = some (.Word wS xS) := by
                            rw [evalOpnd_physToBytes (a64Isa Wo X) np nr env scrut]; exact hEvScrut
                          have hEvZB : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                              (physEdgeToBytes (a64Isa Wo X) eZero).args = some zVals := by
                            dsimp only [physEdgeToBytes]
                            rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env eZero.args]; exact hEvZ
                          have hEvNZB : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                              (physEdgeToBytes (a64Isa Wo X) dflt).args = some nzVals := by
                            dsimp only [physEdgeToBytes]
                            rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env dflt.args]; exact hEvNZ
                          cases xS with
                          | zero =>
                            have hRel : (pcOff : Int) + relWords * 4 = (zOff : Int) := of_decide_eq_true hRelZ
                            have hBasePc : st.pc = (cseg.vaddr + slideBytes + layW.codeOff) + pcOff := by
                              rw [hStPc]; omega
                            have hTgt : a64BranchTarget st.pc relWords =
                                some (cseg.vaddr + slideBytes + (layW.codeOff + zOff)) := by
                              rw [hBasePc, a64BranchTarget_add_base _ pcOff zOff relWords hRel]
                              congr 1; omega
                            have hStepZ : a64StepInsn st (.Cbz wTest rt relWords) =
                                { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + zOff) } := by
                              dsimp only [a64StepInsn]; rw [hRegTest]; simp only [Nat.beq_refl, ↓reduceIte, hTgt]
                            rw [hStepZ]
                            have hCase0 : (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf)).getNat 0 =
                                some (physEdgeToBytes (a64Isa Wo X) eZero) := by
                              rw [getNat_physSwitchTreeToBytes]; rfl
                            have hIHRes := ih m' (by omega) eZero.to zBlk zOff zRegs zVals
                              { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + zOff) }
                              hZB hZOff hZR hZTy hZPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs
                            rcases hIHRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                            · exact Or.inl hR
                            · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                              rw [hDecBlk]
                              exact (a64Bytes_run_insts_nil_switch_case q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                (physOpndToBytes (a64Isa Wo X) scrut)
                                (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                (physEdgeToBytes (a64Isa Wo X) dflt) (physEdgeToBytes (a64Isa Wo X) eZero)
                                atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS 0) 0 zVals hEvScrutB rfl hCase0 hEvZB).trans hSt
                            · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                              rw [hDecBlk]
                              exact (a64Bytes_run_insts_nil_switch_case q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                (physOpndToBytes (a64Isa Wo X) scrut)
                                (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                (physEdgeToBytes (a64Isa Wo X) dflt) (physEdgeToBytes (a64Isa Wo X) eZero)
                                atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS 0) 0 zVals hEvScrutB rfl hCase0 hEvZB).trans hBlkRun
                          | succ xP =>
                            have hNe0 : Nat.beq (xP + 1) 0 = false := rfl
                            have hStepNZ : a64StepInsn st (.Cbz wTest rt relWords) = { st with pc := st.pc + 4 } := by
                              dsimp only [a64StepInsn]; rw [hRegTest, hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
                            rw [hStepNZ]
                            have hCaseNone : (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf)).getNat (xP + 1) = none := by
                              rw [getNat_physSwitchTreeToBytes]
                              have hN : (Tree.node Tree.leaf 0 eZero Tree.leaf).getNat (xP + 1) = none := by
                                simp only [Tree.getNat, Tree.getBy, natBlt]
                                cases Nat.ble (xP + 1 + 1) 0 <;> rfl
                              exact congrArg (Option.map (physEdgeToBytes (a64Isa Wo X))) hN
                            have liftNZ : ∀ (sf : ExeState),
                                (sf.status = .Running ∨
                                 (true = true ∧ ∃ kb : Nat, run_block q kb fid dflt.to nzVals (A64PhysSt.ofTrace []) = some .Stuck) ∨
                                 (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                                  (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                                  ∃ (retV : Val) (kb : Nat),
                                    run_block q kb fid dflt.to nzVals (A64PhysSt.ofTrace []) =
                                      some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                                    retInRegs a64Conv.retRegs [retV] sf.regs)) →
                                (sf.status = .Running ∨
                                 (true = true ∧ ∃ kb : Nat,
                                   run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                     (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                                     atIdx np nr d' env [] (A64PhysSt.ofTrace []) = some .Stuck) ∨
                                 (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                                  (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                                  ∃ (retV : Val) (kb : Nat),
                                    run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                      (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                                      atIdx np nr d' env [] (A64PhysSt.ofTrace []) =
                                      some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                                    retInRegs a64Conv.retRegs [retV] sf.regs)) := by
                              intro sf hRes
                              rcases hRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                              · exact Or.inl hR
                              · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                                rw [hDecBlk]
                                exact (a64Bytes_run_insts_nil_switch_dflt q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                  blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                  (physOpndToBytes (a64Isa Wo X) scrut)
                                  (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                  (physEdgeToBytes (a64Isa Wo X) dflt)
                                  atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS (xP + 1)) (xP + 1) nzVals hEvScrutB rfl hCaseNone hEvNZB).trans hSt
                              · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                                rw [hDecBlk]
                                exact (a64Bytes_run_insts_nil_switch_dflt q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                  blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                  (physOpndToBytes (a64Isa Wo X) scrut)
                                  (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                  (physEdgeToBytes (a64Isa Wo X) dflt)
                                  atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS (xP + 1)) (xP + 1) nzVals hEvScrutB rfl hCaseNone hEvNZB).trans hBlkRun
                            rcases hNzLayout with hFallNZ | ⟨hFilesz8B, hDecB2⟩
                            · have hEqNZ : pcOff + 4 = nzOff := Nat.eq_of_beq_eq_true hFallNZ
                              have hPcNZ : st.pc + 4 = cseg.vaddr + slideBytes + (layW.codeOff + nzOff) := by
                                rw [hStPc]; omega
                              exact liftNZ _ (ih m' (by omega) dflt.to nzBlk nzOff nzRegs nzVals
                                { st with pc := st.pc + 4 }
                                hNZB hNZOff hNZR hNZTy hNZPR hStRun hPcNZ hStSp hStMem hStTr hStGb hStGl hStCs)
                            · cases m' with
                              | zero => exact Or.inl hStRun
                              | succ m'' =>
                                have hFilesz8 : layW.codeOff + (pcOff + 4) + 4 ≤ cseg.filesz := by
                                  have := Nat.ble_eq.mp hFilesz8B; omega
                                cases hD2 : a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
                                | none => rw [hD2] at hDecB2; nomatch hDecB2
                                | some pair2 =>
                                  rcases pair2 with ⟨bInsn2, bSz2⟩
                                  rw [hD2] at hDecB2
                                  cases bInsn2 with
                                  | B rel2 =>
                                    cases bSz2 with
                                    | zero => nomatch hDecB2
                                    | succ t1 => cases t1 with
                                    | zero => nomatch hDecB2
                                    | succ t2 => cases t2 with
                                    | zero => nomatch hDecB2
                                    | succ t3 => cases t3 with
                                    | zero => nomatch hDecB2
                                    | succ t4 => cases t4 with
                                    | succ _ => nomatch hDecB2
                                    | zero =>
                                      have hRel2 : ((pcOff + 4 : Nat) : Int) + rel2 * 4 = (nzOff : Int) :=
                                        of_decide_eq_true hDecB2
                                      let st1 : ExeState := { st with pc := st.pc + 4 }
                                      have hSt1Pc : st1.pc = cseg.vaddr + slideBytes + (layW.codeOff + (pcOff + 4)) := by
                                        dsimp only [st1]; rw [hStPc]; omega
                                      have hD2' : a64Decode cseg.bytes (layW.codeOff + (pcOff + 4)) = some (.B rel2, 4) := by
                                        have hAssoc : layW.codeOff + (pcOff + 4) = layW.codeOff + pcOff + 4 := by omega
                                        rw [hAssoc]; exact hD2
                                      have hStepM2 := a64Step_of_decode (img := img) (w := w) hRx hSt1Pc hStMem hFilesz8 hD2'
                                      have hBasePc2 : st1.pc = (cseg.vaddr + slideBytes + layW.codeOff) + (pcOff + 4) := by
                                        rw [hSt1Pc]; omega
                                      have hTgt2 : a64BranchTarget st1.pc rel2 =
                                          some (cseg.vaddr + slideBytes + (layW.codeOff + nzOff)) := by
                                        rw [hBasePc2, a64BranchTarget_add_base _ (pcOff + 4) nzOff rel2 hRel2]
                                        congr 1; omega
                                      have h2 : m'' + 1 = 1 + m'' := by omega
                                      rw [h2, run_exe_add, run_exe_one a64MachineSem img st1 w hStRun, hStepM2]
                                      have hStepB2 : a64StepInsn st1 (.B rel2) =
                                          { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + nzOff) } := by
                                        dsimp only [a64StepInsn]; rw [hTgt2]
                                      rw [hStepB2]
                                      exact liftNZ _ (ih m'' (by omega) dflt.to nzBlk nzOff nzRegs nzVals
                                        { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + nzOff) }
                                        hNZB hNZOff hNZR hNZTy hNZPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs)
                                  | _ => nomatch hDecB2
                    | Cbnz wTest rt relWords =>
                      cases swSz with
                      | zero => nomatch hSwChk
                      | succ s1 => cases s1 with
                      | zero => nomatch hSwChk
                      | succ s2 => cases s2 with
                      | zero => nomatch hSwChk
                      | succ s3 => cases s3 with
                      | zero => nomatch hSwChk
                      | succ s4 => cases s4 with
                      | succ _ => nomatch hSwChk
                      | zero =>
                        simp only [Bool.and_eq_true, Bool.or_eq_true] at hSwChk
                        rcases hSwChk with ⟨⟨⟨⟨hScrutOk, hRelNZ⟩, hEdgeZ⟩, hEdgeNZ⟩, hZLayout⟩
                        cases m with
                        | zero => exact Or.inl hStRun
                        | succ m' =>
                          rcases opndMatchesAnyWordReg_sound hStEnv hScrutOk with ⟨wS, xS, hEvScrut, _, hRegTest⟩
                          rcases checkEdgeArgsMatch_sound hStEnv hEdgeZ with ⟨zVals, hEvZ, hZTy, hZPR⟩
                          rcases checkEdgeArgsMatch_sound hStEnv hEdgeNZ with ⟨nzVals, hEvNZ, hNZTy, hNZPR⟩
                          have hStepM := a64Step_of_decode (img := img) (w := w) hRx hStPc hStMem hFilesz hD
                          have h1 : m' + 1 = 1 + m' := by omega
                          rw [h1, run_exe_add, run_exe_one a64MachineSem img st w hStRun, hStepM]
                          have hEvScrutB : evalOpnd (D := BytesD (a64Isa Wo X)) np nr env
                              (physOpndToBytes (a64Isa Wo X) scrut) = some (.Word wS xS) := by
                            rw [evalOpnd_physToBytes (a64Isa Wo X) np nr env scrut]; exact hEvScrut
                          have hEvZB : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                              (physEdgeToBytes (a64Isa Wo X) eZero).args = some zVals := by
                            dsimp only [physEdgeToBytes]
                            rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env eZero.args]; exact hEvZ
                          have hEvNZB : evalOpnds (D := BytesD (a64Isa Wo X)) np nr env
                              (physEdgeToBytes (a64Isa Wo X) dflt).args = some nzVals := by
                            dsimp only [physEdgeToBytes]
                            rw [evalOpnds_physToBytes (a64Isa Wo X) np nr env dflt.args]; exact hEvNZ
                          cases xS with
                          | zero =>
                            have hStepZ : a64StepInsn st (.Cbnz wTest rt relWords) = { st with pc := st.pc + 4 } := by
                              dsimp only [a64StepInsn]; rw [hRegTest]; simp only [Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            rw [hStepZ]
                            have hCase0 : (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf)).getNat 0 =
                                some (physEdgeToBytes (a64Isa Wo X) eZero) := by
                              rw [getNat_physSwitchTreeToBytes]; rfl
                            have liftZ : ∀ (sf : ExeState),
                                (sf.status = .Running ∨
                                 (true = true ∧ ∃ kb : Nat, run_block q kb fid eZero.to zVals (A64PhysSt.ofTrace []) = some .Stuck) ∨
                                 (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                                  (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                                  ∃ (retV : Val) (kb : Nat),
                                    run_block q kb fid eZero.to zVals (A64PhysSt.ofTrace []) =
                                      some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                                    retInRegs a64Conv.retRegs [retV] sf.regs)) →
                                (sf.status = .Running ∨
                                 (true = true ∧ ∃ kb : Nat,
                                   run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                     (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                                     atIdx np nr d' env [] (A64PhysSt.ofTrace []) = some .Stuck) ∨
                                 (sf.status = .Returned ∧ sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.trace = [] ∧
                                  (∀ r, r ∈ a64Conv.calleeSaved → sf.regs.get r = s0.regs.get r) ∧
                                  ∃ (retV : Val) (kb : Nat),
                                    run_insts q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                      (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk)
                                      atIdx np nr d' env [] (A64PhysSt.ofTrace []) =
                                      some (.Ret [retV] (A64PhysSt.ofTrace [])) ∧
                                    retInRegs a64Conv.retRegs [retV] sf.regs)) := by
                              intro sf hRes
                              rcases hRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                              · exact Or.inl hR
                              · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                                rw [hDecBlk]
                                exact (a64Bytes_run_insts_nil_switch_case q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                  blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                  (physOpndToBytes (a64Isa Wo X) scrut)
                                  (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                  (physEdgeToBytes (a64Isa Wo X) dflt) (physEdgeToBytes (a64Isa Wo X) eZero)
                                  atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS 0) 0 zVals hEvScrutB rfl hCase0 hEvZB).trans hSt
                              · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                                rw [hDecBlk]
                                exact (a64Bytes_run_insts_nil_switch_case q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                  blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                  (physOpndToBytes (a64Isa Wo X) scrut)
                                  (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                  (physEdgeToBytes (a64Isa Wo X) dflt) (physEdgeToBytes (a64Isa Wo X) eZero)
                                  atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS 0) 0 zVals hEvScrutB rfl hCase0 hEvZB).trans hBlkRun
                            rcases hZLayout with hFallZ | ⟨hFilesz8B, hDecB2⟩
                            · have hEqZ : pcOff + 4 = zOff := Nat.eq_of_beq_eq_true hFallZ
                              have hPcZ : st.pc + 4 = cseg.vaddr + slideBytes + (layW.codeOff + zOff) := by
                                rw [hStPc]; omega
                              exact liftZ _ (ih m' (by omega) eZero.to zBlk zOff zRegs zVals
                                { st with pc := st.pc + 4 }
                                hZB hZOff hZR hZTy hZPR hStRun hPcZ hStSp hStMem hStTr hStGb hStGl hStCs)
                            · cases m' with
                              | zero => exact Or.inl hStRun
                              | succ m'' =>
                                have hFilesz8 : layW.codeOff + (pcOff + 4) + 4 ≤ cseg.filesz := by
                                  have := Nat.ble_eq.mp hFilesz8B; omega
                                cases hD2 : a64Decode cseg.bytes (layW.codeOff + pcOff + 4) with
                                | none => rw [hD2] at hDecB2; nomatch hDecB2
                                | some pair2 =>
                                  rcases pair2 with ⟨bInsn2, bSz2⟩
                                  rw [hD2] at hDecB2
                                  cases bInsn2 with
                                  | B rel2 =>
                                    cases bSz2 with
                                    | zero => nomatch hDecB2
                                    | succ t1 => cases t1 with
                                    | zero => nomatch hDecB2
                                    | succ t2 => cases t2 with
                                    | zero => nomatch hDecB2
                                    | succ t3 => cases t3 with
                                    | zero => nomatch hDecB2
                                    | succ t4 => cases t4 with
                                    | succ _ => nomatch hDecB2
                                    | zero =>
                                      have hRel2 : ((pcOff + 4 : Nat) : Int) + rel2 * 4 = (zOff : Int) :=
                                        of_decide_eq_true hDecB2
                                      let st1 : ExeState := { st with pc := st.pc + 4 }
                                      have hSt1Pc : st1.pc = cseg.vaddr + slideBytes + (layW.codeOff + (pcOff + 4)) := by
                                        dsimp only [st1]; rw [hStPc]; omega
                                      have hD2' : a64Decode cseg.bytes (layW.codeOff + (pcOff + 4)) = some (.B rel2, 4) := by
                                        have hAssoc : layW.codeOff + (pcOff + 4) = layW.codeOff + pcOff + 4 := by omega
                                        rw [hAssoc]; exact hD2
                                      have hStepM2 := a64Step_of_decode (img := img) (w := w) hRx hSt1Pc hStMem hFilesz8 hD2'
                                      have hBasePc2 : st1.pc = (cseg.vaddr + slideBytes + layW.codeOff) + (pcOff + 4) := by
                                        rw [hSt1Pc]; omega
                                      have hTgt2 : a64BranchTarget st1.pc rel2 =
                                          some (cseg.vaddr + slideBytes + (layW.codeOff + zOff)) := by
                                        rw [hBasePc2, a64BranchTarget_add_base _ (pcOff + 4) zOff rel2 hRel2]
                                        congr 1; omega
                                      have h2 : m'' + 1 = 1 + m'' := by omega
                                      rw [h2, run_exe_add, run_exe_one a64MachineSem img st1 w hStRun, hStepM2]
                                      have hStepB2 : a64StepInsn st1 (.B rel2) =
                                          { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + zOff) } := by
                                        dsimp only [a64StepInsn]; rw [hTgt2]
                                      rw [hStepB2]
                                      exact liftZ _ (ih m'' (by omega) eZero.to zBlk zOff zRegs zVals
                                        { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + zOff) }
                                        hZB hZOff hZR hZTy hZPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs)
                                  | _ => nomatch hDecB2
                          | succ xP =>
                            have hRel : (pcOff : Int) + relWords * 4 = (nzOff : Int) := of_decide_eq_true hRelNZ
                            have hBasePc : st.pc = (cseg.vaddr + slideBytes + layW.codeOff) + pcOff := by
                              rw [hStPc]; omega
                            have hTgt : a64BranchTarget st.pc relWords =
                                some (cseg.vaddr + slideBytes + (layW.codeOff + nzOff)) := by
                              rw [hBasePc, a64BranchTarget_add_base _ pcOff nzOff relWords hRel]
                              congr 1; omega
                            have hNe0 : Nat.beq (xP + 1) 0 = false := rfl
                            have hStepNZ : a64StepInsn st (.Cbnz wTest rt relWords) =
                                { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + nzOff) } := by
                              dsimp only [a64StepInsn]; rw [hRegTest, hNe0]; simp only [Bool.not_false, ↓reduceIte, hTgt]
                            rw [hStepNZ]
                            have hCaseNone : (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf)).getNat (xP + 1) = none := by
                              rw [getNat_physSwitchTreeToBytes]
                              have hN : (Tree.node Tree.leaf 0 eZero Tree.leaf).getNat (xP + 1) = none := by
                                simp only [Tree.getNat, Tree.getBy, natBlt]
                                cases Nat.ble (xP + 1 + 1) 0 <;> rfl
                              exact congrArg (Option.map (physEdgeToBytes (a64Isa Wo X))) hN
                            have hIHRes := ih m' (by omega) dflt.to nzBlk nzOff nzRegs nzVals
                              { st with pc := cseg.vaddr + slideBytes + (layW.codeOff + nzOff) }
                              hNZB hNZOff hNZR hNZTy hNZPR hStRun rfl hStSp hStMem hStTr hStGb hStGl hStCs
                            rcases hIHRes with hR | ⟨hAs', kb, hSt⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hBlkRun, hRetReg⟩
                            · exact Or.inl hR
                            · refine Or.inr (Or.inl ⟨hAs', kb + 1, ?_⟩)
                              rw [hDecBlk]
                              exact (a64Bytes_run_insts_nil_switch_dflt q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                (physOpndToBytes (a64Isa Wo X) scrut)
                                (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                (physEdgeToBytes (a64Isa Wo X) dflt)
                                atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS (xP + 1)) (xP + 1) nzVals hEvScrutB rfl hCaseNone hEvNZB).trans hSt
                            · refine Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb + 1, ?_, hRetReg⟩)
                              rw [hDecBlk]
                              exact (a64Bytes_run_insts_nil_switch_dflt q kb fid (bytes_fun (a64Isa Wo X) fdPhys img layW) b
                                blk.params (decodeBytesBlock (a64Isa Wo X) cseg.bytes layW b blk).body
                                (physOpndToBytes (a64Isa Wo X) scrut)
                                (physSwitchTreeToBytes (a64Isa Wo X) (.node .leaf 0 eZero .leaf))
                                (physEdgeToBytes (a64Isa Wo X) dflt)
                                atIdx np nr d' env (A64PhysSt.ofTrace []) (.Word wS (xP + 1)) (xP + 1) nzVals hEvScrutB rfl hCaseNone hEvNZB).trans hBlkRun
                    | _ => nomatch hSwChk)
      blk.body n 0 blkOff 0 ps.length 0 d env0 blk.params (pRegs.map A64Loc.reg) s
      (Nat.zero_add _) (by omega) hBound0 hRun hPc hSp hMem hTr hGb hGl hCs hEnvOk0 hRegLt0 (hLenPs ▸ hInstsChk)
    rcases hWalk with hStill | ⟨hAs', kb, hStuckInsts⟩ | ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, hRunInsts, hRetReg⟩
    · exact Or.inl hStill
    · exact Or.inr (Or.inl ⟨hAs', kb, liftToBlock kb .Stuck hStuckInsts⟩)
    · exact Or.inr (Or.inr ⟨hRet, hSpR, hMemR, hTrR, hCsR, retV, kb, liftToBlock kb _ hRunInsts, hRetReg⟩)

private theorem paramsInRegsMem_false_of_argsInRegs {mem : ByteMap} {gb gl : Nat} {regs : Radix Nat} :
    ∀ {rs : List Nat} {vs : List Val},
      vs.length ≤ rs.length →
      argsInRegs rs vs regs →
      paramsInRegsMem false mem gb gl (rs.take vs.length) vs regs
  | _, [], _, _ => trivial
  | [], _ :: _, hLen, _ => by simp at hLen
  | r :: rs, v :: vs, hLen, hArgs => by
    simp only [List.length_cons, List.take_succ_cons]
    cases v with
    | Word w n =>
      exact ⟨⟨hArgs.1, fun h => nomatch h⟩, paramsInRegsMem_false_of_argsInRegs (by simp at hLen; omega) hArgs.2⟩
    | Bool b | Ptr p =>
      exact ⟨hArgs.1, paramsInRegsMem_false_of_argsInRegs (by simp at hLen; omega) hArgs.2⟩
    | Unit =>
      exact ⟨trivial, paramsInRegsMem_false_of_argsInRegs (by simp at hLen; omega) hArgs⟩
    | Agg _ _ | Arr _ | Fn _ | Tok _ => exact False.elim hArgs

/-- **General, Verified A64 Register-CFG `BytesMachineBridge` Theorem (`a64_bytes_machine_bridge`)**:
    For ANY register-CFG A64 function passing `a64BridgeCheck fdPhys img layW bw = true`,
    establishes `Pcb.BytesMachineBridge a64MachineSem (a64Isa Wo X) ...` once and for all! -/
theorem a64_bytes_machine_bridge {Wo : Oracle} {X : Exts}
    (img : Image) (ext : Contracts) (syscallExts : Tree ExternId UInt64)
    (witnesses : Tree FunId LayoutWitness) (ifaces : Tree FunId MachIface)
    (pPhys : ExeWorld → Prog (A64PhysD Wo X))
    (fid : FunId) (sym : SymId) (fSpec : ExportSpec)
    (fdPhys : Fun (A64PhysD Wo X)) (fi : MachIface) (layW : LayoutWitness)
    (bw : A64BridgeWitness)
    (hGetIf : ifaces.get fid = some fi)
    (hGetW : witnesses.get fid = some layW)
    (hGetPhys : ∀ w, w.keeps ext → (pPhys w).funs.get fid = some fdPhys)
    (hMeta :
      (fi.exported && Nat.beq fi.abiId.toNat 0 && Nat.beq fi.arity fSpec.paramTys.length &&
       fSpec.retTy.isSome &&
       match img.syms.get sym with
       | some si => Nat.beq si.segIdx layW.segIdx && Nat.beq si.off layW.codeOff
       | none => false) = true)
    (hPre : ∀ args, args.length = fi.arity → fSpec.requiresPred args [] →
      evalPreClauses fi.preClauses args [])
    (hTyped : ∀ args, args.length = fi.arity → fSpec.requiresPred args [] →
      match fdPhys.blocks.getNat fdPhys.entry with
      | some blk => valsMatchRegTys blk.params args
      | none => False)
    (hBridgeChk : a64BridgeCheck fdPhys img layW bw = true) :
    Pcb.BytesMachineBridge a64MachineSem (a64Isa Wo X) img ext syscallExts witnesses ifaces pPhys fid sym fSpec := by
  simp only [Bool.and_eq_true] at hMeta
  rcases hMeta with ⟨⟨⟨⟨hExp, hAbiB⟩, hArityB⟩, hRetSome⟩, hSymMeta⟩
  have hAbi0 : fi.abiId = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hAbiB))
  have hFiArity : fi.arity = fSpec.paramTys.length := Nat.eq_of_beq_eq_true hArityB
  unfold a64BridgeCheck a64BridgeCheckWith at hBridgeChk
  cases hSegLay : img.segments.get layW.segIdx with
  | none => rw [hSegLay] at hBridgeChk; nomatch hBridgeChk
  | some cseg0 =>
    rw [hSegLay] at hBridgeChk; dsimp only at hBridgeChk
    simp only [Bool.and_eq_true] at hBridgeChk
    rcases hBridgeChk with ⟨⟨⟨_hPermRX, hArLe8B⟩, hEntryChk⟩, hBlksOk⟩
    have hArLe8 : fdPhys.arity ≤ a64Conv.argRegs.length := Nat.ble_eq.mp hArLe8B
    cases hEntryOff : layW.blkOffsets.get fdPhys.entry with
    | none => rw [hEntryOff] at hEntryChk; nomatch hEntryChk
    | some entryOff =>
    cases hEntryBlk : fdPhys.blocks.getNat fdPhys.entry with
    | none => rw [hEntryOff, hEntryBlk] at hEntryChk; nomatch hEntryChk
    | some entryBlk =>
    cases hEntryRegs : bw.blockParamRegs.getNat fdPhys.entry with
    | none => rw [hEntryOff, hEntryBlk, hEntryRegs] at hEntryChk; nomatch hEntryChk
    | some entryRegs =>
      rw [hEntryOff, hEntryBlk, hEntryRegs] at hEntryChk; dsimp only at hEntryChk
      simp only [Bool.and_eq_true] at hEntryChk
      rcases hEntryChk with ⟨⟨hOff0B, hArBlkB⟩, hRegsTakeB⟩
      have hOff0 : entryOff = 0 := Nat.eq_of_beq_eq_true hOff0B; subst hOff0
      have hArBlk : fdPhys.arity = entryBlk.params.length := Nat.eq_of_beq_eq_true hArBlkB
      have hRegsTake : entryRegs = a64Conv.argRegs.take fdPhys.arity := of_decide_eq_true hRegsTakeB
      refine
        { iface_lookup := ⟨fi, hGetIf, hExp, hAbi0, hFiArity, hPre⟩
          step_reflect := ?_ }
      intro w slide s0 args fi' sinfo cseg n hKeeps hIf' hSym' hSeg' hCEntry hReqPred
      rw [hGetIf] at hIf'; injection hIf' with hFiEq; subst hFiEq
      rw [hSym'] at hSymMeta; simp only [Bool.and_eq_true] at hSymMeta
      have hSegIdxEq : sinfo.segIdx = layW.segIdx := Nat.eq_of_beq_eq_true hSymMeta.1
      have hOffEq : sinfo.off = layW.codeOff := Nat.eq_of_beq_eq_true hSymMeta.2
      rw [hSegIdxEq, hSegLay] at hSeg'; injection hSeg' with hCsegEq; subst hCsegEq
      have hArgsFiLen : args.length = fi.arity := by rw [hFiArity]; exact hCEntry.arity_eq
      have hValsTy : valsMatchRegTys entryBlk.params args := by
        have hT := hTyped args hArgsFiLen hReqPred
        rw [hEntryBlk] at hT; exact hT
      have hArgsArity : args.length = fdPhys.arity := by
        have hLenEP : args.length = entryBlk.params.length := valsMatchRegTys_length hValsTy
        omega
      have hEntryPR : paramsInRegsMem false s0.mem s0.guardBase s0.guardLen entryRegs args s0.regs := by
        rw [hRegsTake, ← hArgsArity]
        exact paramsInRegsMem_false_of_argsInRegs (by omega) hCEntry.args_placed
      let q := bytes_prog (a64Isa Wo X) (pPhys w) img witnesses
      have hGetQ : q.funs.get fid = some (bytes_fun (a64Isa Wo X) fdPhys img layW) :=
        a64Bytes_get_funs (pPhys w) img witnesses fid fdPhys layW (hGetPhys w hKeeps) hGetW
      have hPc0 : s0.pc = cseg0.vaddr + slide.byteOffset img + (layW.codeOff + 0) := by
        rw [hCEntry.pc_at_entry, hOffEq]; omega
      have hLr0 : s0.regs.get A64_LR = some 0 := hCEntry.lr_sentinel
      have hSim := a64Bridge_sim_block false img w s0 cseg0 (slide.byteOffset img)
        fdPhys layW bw q fid hCEntry.rx_loaded hLr0 hGetQ hSegLay hBlksOk
        n n (Nat.le_refl n) fdPhys.entry entryBlk 0 entryRegs args s0
        hEntryBlk hEntryOff hEntryRegs hValsTy hEntryPR
        hCEntry.status_running hPc0 rfl rfl hCEntry.trace_empty rfl rfl (fun _ _ => rfl)
      dsimp only at hSim ⊢
      rcases hSim with hStill | ⟨hFalse, _⟩ | ⟨hRetSt, hSpEq, hMemEq, hTrEq, hCsEq, retV, kb, hRunBlk, hRetReg⟩
      · rw [hStill]; trivial
      · nomatch hFalse
      · rw [hRetSt]
        have hEntryRepr : (bytesDialectBoundary (a64Isa Wo X)).entryRepr fi fid args (A64PhysSt.ofTrace []) args [] :=
          ⟨rfl, rfl, hArgsFiLen, hPre args hArgsFiLen hReqPred⟩
        have hRunFun : run_fun q (kb + 1) fid args (A64PhysSt.ofTrace []) =
            some (.Ret [retV] (A64PhysSt.ofTrace [])) := by
          cases kb with
          | zero => nomatch hRunBlk
          | succ kb' =>
            have hArB : Nat.beq args.length (bytes_fun (a64Isa Wo X) fdPhys img layW).arity = true := by
              simp [bytes_fun, hArgsArity]
            exact (a64Bytes_run_fun_some q (kb' + 1) fid (bytes_fun (a64Isa Wo X) fdPhys img layW)
              args (A64PhysSt.ofTrace []) hGetQ hArB).trans
              (run_block_mono q (Nat.le_succ _) fid fdPhys.entry args (A64PhysSt.ofTrace []) hRunBlk)
        refine ⟨args, A64PhysSt.ofTrace [], [retV], A64PhysSt.ofTrace [], kb + 1, hEntryRepr, hRunFun, ?_⟩
        intro absRet ct hRetRepr
        rcases hRetRepr with ⟨hEqRet, hEqSt, _⟩
        subst hEqRet
        have hCtNil : ct = [] := (congrArg A64PhysSt.trace hEqSt).symm
        subst hCtNil
        refine ⟨?_, ?_⟩
        · exact
            { sp_preserved := hSpEq
              calleeSaved_preserved := hCsEq
              frame_preserved := fun addr _ => by rw [hMemEq]
              ret_arity_ok := by
                cases hRT : fSpec.retTy with
                | none => rw [hRT] at hRetSome; nomatch hRetSome
                | some _ => rfl
              ret_placed := hRetReg }
        · rw [hTrEq]; exact .nil

/-! ## 5. General `Core₀` Deterministic `core_eq_model` & `core_eq_safe` Builder -/

/-- Unified determinism of `Pcb.runCore` across arbitrary fuel bounds `n1` and `n2`. -/
theorem runCore_det {D : Dialect} (p : Prog D) {n1 n2 : Nat}
    (tag : RunTag D) {o1 o2 : Out D}
    (h1 : runCore p n1 tag = some o1)
    (h2 : runCore p n2 tag = some o2) :
    o1 = o2 := by
  have hm1 := Pcb.runCore_mono p (Nat.le_add_right n1 n2) tag h1
  have hm2 := Pcb.runCore_mono p (Nat.le_add_left n2 n1) tag h2
  rw [hm1] at hm2
  injection hm2

/-- Decidable check that an instruction makes no function calls (`Call` / `CallInd`). -/
@[inline] def instIsNoCall {D : Dialect} : Inst D → Bool
  | .Op _ _      => true
  | .Call _ _    => false
  | .CallInd _ _ => false

/-- Decidable check that a straight-line instruction list contains no calls. -/
def instsHaveNoCalls {D : Dialect} : List (Inst D × List D.Ty) → Bool
  | [] => true
  | (inst, _) :: rest => instIsNoCall inst && instsHaveNoCalls rest

/-- Decidable check that a terminator is not a `TailCall`. -/
@[inline] def termIsNoCall {D : Dialect} : Term D → Bool
  | .Jump _       => true
  | .Branch _ _ _ => true
  | .Switch _ _ _ => true
  | .Return _     => true
  | .Trap _       => true
  | .TailCall _ _ => false

/-- Decidable check that a block makes no direct, indirect, or tail calls. -/
@[inline] def blockHasNoCalls {D : Dialect} (blk : Block D) : Bool :=
  instsHaveNoCalls blk.body && termIsNoCall blk.term

/-- Decidable check that every block in `fd` makes no calls. -/
def funHasNoCalls {D : Dialect} (fd : Fun D) : Bool :=
  fd.blocks.all (fun _ blk => blockHasNoCalls blk)

private theorem subcallsInstsStep_of_no_calls {D : Dialect} (p : Prog D)
    (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSub : RunTag D → Prop)
    (fid : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (hPrevBlk : ∀ b' ps' s', prevSub (.block fid b' ps' s'))
    (hTerm : termIsNoCall blk.term = true) :
    ∀ (rem : List (Inst D × List D.Ty)) (atIdx np nr d : Nat) (env : Radix D.Val) (s : D.St),
      instsHaveNoCalls rem = true →
      subcallsInstsStep p req prevRun prevSub fid fd b blk atIdx np nr d env rem s
  | [], atIdx, np, nr, d, env, s, _ => by
    unfold subcallsInstsStep subcallsTermStep
    dsimp only
    cases hT : blk.term with
    | Return _ | Trap _ => trivial
    | TailCall _ _ => rw [hT] at hTerm; nomatch hTerm
    | Jump e =>
      dsimp only
      cases evalOpnds np nr env e.args with
      | none => trivial
      | some edgeVals => exact hPrevBlk e.to edgeVals s
    | Branch cond eT eF =>
      dsimp only
      cases evalOpnd np nr env cond with
      | none => trivial
      | some cv =>
        dsimp only
        cases D.test cv with
        | none => trivial
        | some bv =>
          cases bv with
          | true =>
            dsimp only
            cases evalOpnds np nr env eT.args with
            | none => trivial
            | some edgeVals => exact hPrevBlk eT.to edgeVals s
          | false =>
            dsimp only
            cases evalOpnds np nr env eF.args with
            | none => trivial
            | some edgeVals => exact hPrevBlk eF.to edgeVals s
    | Switch scrut casesTree dflt =>
      dsimp only
      cases evalOpnd np nr env scrut with
      | none => trivial
      | some sv =>
        dsimp only
        cases D.key sv with
        | none => trivial
        | some k =>
          dsimp only
          cases casesTree.getNat k with
          | none =>
            cases evalOpnds np nr env dflt.args with
            | none => trivial
            | some edgeVals => exact hPrevBlk dflt.to edgeVals s
          | some e =>
            cases evalOpnds np nr env e.args with
            | none => trivial
            | some edgeVals => exact hPrevBlk e.to edgeVals s
  | (inst, resTys) :: rest, atIdx, np, nr, d, env, s, hNoCalls => by
    unfold instsHaveNoCalls at hNoCalls
    simp only [Bool.and_eq_true] at hNoCalls
    rcases hNoCalls with ⟨hInstOk, hRestOk⟩
    cases inst with
    | Call _ _ | CallInd _ _ => nomatch hInstOk
    | Op o argOpnds =>
      unfold subcallsInstsStep
      dsimp only
      cases evalOpnds np nr env argOpnds with
      | none => trivial
      | some argVals =>
        dsimp only
        cases D.op o argVals s with
        | Trap _ | Exhausted | Stuck => trivial
        | Next resVals s' =>
          dsimp only
          cases Nat.beq resVals.length resTys.length with
          | false => trivial
          | true =>
            exact subcallsInstsStep_of_no_calls p req prevRun prevSub fid fd b blk hPrevBlk hTerm
              rest (atIdx + 1) np (nr + resVals.length) d (bindResults d (np + nr) resVals env) s' hRestOk

/-- Every call-free function vacuously satisfies `subcallsReqCore` at every fuel bound `n`. -/
theorem subcallsReqCore_of_no_calls {D : Dialect} (p : Prog D)
    (req : FunId → List D.Val → D.St → Prop)
    {fid : FunId} {fd : Fun D}
    (hGet : p.funs.get fid = some fd)
    (hNoCalls : funHasNoCalls fd = true) :
    ∀ (n : Nat) (args : List D.Val) (s : D.St),
      subcallsReqCore p req n (.fun_ fid args s) := by
  have hBoth : ∀ (n : Nat),
      (∀ b ps s, subcallsReqCore p req n (.block fid b ps s)) ∧
      (∀ args s, subcallsReqCore p req n (.fun_ fid args s)) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩
    | succ k ih =>
      have hBlk : ∀ b ps s, subcallsReqCore p req (k + 1) (.block fid b ps s) := by
        intro b ps s
        simp only [subcallsReqCore_succ, subcallsStep, enterBlockSubcallsStep]
        rw [hGet]; dsimp only
        cases hGetB : fd.blocks.getNat b with
        | none => trivial
        | some blk =>
          dsimp only
          cases Nat.beq ps.length blk.params.length with
          | false => trivial
          | true =>
            have hBlkNo := Tree.all_of_getNat hNoCalls hGetB
            unfold blockHasNoCalls at hBlkNo
            simp only [Bool.and_eq_true] at hBlkNo
            exact subcallsInstsStep_of_no_calls p req (runCore p k) (subcallsReqCore p req k)
              fid fd b blk ih.1 hBlkNo.2 blk.body 0 ps.length 0
              (Radix.depthFor (ps.length + countBlockRes blk.body))
              (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps) s hBlkNo.1
      refine ⟨hBlk, fun args s => ?_⟩
      simp only [subcallsReqCore_succ, subcallsStep]
      rw [hGet]; dsimp only
      cases Nat.beq args.length fd.arity with
      | false => trivial
      | true =>
        have hE := hBlk fd.entry args s
        simp only [subcallsReqCore_succ, subcallsStep, hGet] at hE
        exact hE
  intro n args s
  exact (hBoth n).2 args s

/-- **General Input-Dependent-Fuel `Core₀` `core_eq_model` Builder (`core_eq_model_of_fuel`)**:
    For ANY call-free `Core₀` function `fd` (including loops!) that deterministically evaluates
    at argument-dependent fuel `fuel args tr` to `mFn args tr` satisfying `ens`, builds
    `Pcb.core_eq_model p fid (modelOfTotal mFn) ens`! -/
theorem core_eq_model_of_fuel {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop)
    (fuel : List Val → CoreTrace → Nat)
    (hGet : p.funs.get fid = some fd)
    (hNoCalls : funHasNoCalls fd = true)
    (hEval : ∀ args tr, args.length = fd.arity → progReq p fid args tr →
      run_fun p (fuel args tr) fid args tr = some (.Ret (mFn args tr).1 (mFn args tr).2))
    (hPost : ∀ args tr, args.length = fd.arity → progReq p fid args tr →
      ens args tr (mFn args tr).1 (mFn args tr).2) :
    core_eq_model p fid (modelOfTotal mFn) ens where
  fun_exists := ⟨fd, hGet⟩
  links := fun fd' args tr hGet' hLen hPre => by
    rw [hGet] at hGet'; injection hGet' with hFdEq; subst hFdEq
    have hRunN := hEval args tr hLen hPre
    refine
      { mono := fuelMono_modelOfTotal mFn args tr
        fwd := fun n =>
          { not_stuck := fun hStuck => by
              have hEq := run_det p fid args tr hStuck hRunN; nomatch hEq
            not_exhausted := fun hEx => by
              have hEq := run_det p fid args tr hEx hRunN; nomatch hEq
            subcalls_safe := subcallsReqCore_of_no_calls p (progReq p) hGet hNoCalls n args tr
            fwd_ret := fun res tr' hRet => by
              have hEq := run_det p fid args tr hRet hRunN
              injection hEq with h1 h2
              rw [h1, h2]
              exact ⟨0, rfl⟩
            fwd_trap := fun code hTrap => by
              have hEq := run_det p fid args tr hTrap hRunN; nomatch hEq }
        bwd := fun _ =>
          { bwd_ret := fun res tr' hM => by
              unfold modelOfTotal at hM
              injection hM with hOk
              injection hOk with hPair
              have h1 : (mFn args tr).1 = res := congrArg Prod.fst hPair
              have h2 : (mFn args tr).2 = tr' := congrArg Prod.snd hPair
              rw [← h1, ← h2]
              exact ⟨fuel args tr, hRunN⟩
            bwd_trap := fun _ hM => nomatch hM } }
  trap_free_when_no_trap_row := fun _ args tr _ _ _ _ => modelOfTotal_trapFree mFn args tr
  post_ok := fun fd' args tr _ res tr' hGet' hLen hPre hM => by
    rw [hGet] at hGet'; injection hGet' with hFdEq; subst hFdEq
    unfold modelOfTotal at hM
    injection hM with hOk
    injection hOk with hPair
    have h1 : (mFn args tr).1 = res := congrArg Prod.fst hPair
    have h2 : (mFn args tr).2 = tr' := congrArg Prod.snd hPair
    rw [← h1, ← h2]
    exact hPost args tr hLen hPre

/-- Corollary: input-dependent-fuel call-free `Core₀` `core_eq_safe` builder. -/
theorem core_eq_safe_of_fuel {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (fuel : List Val → CoreTrace → Nat)
    (hGet : p.funs.get fid = some fd)
    (hNoCalls : funHasNoCalls fd = true)
    (hEval : ∀ args tr, args.length = fd.arity → progReq p fid args tr →
      run_fun p (fuel args tr) fid args tr = some (.Ret (mFn args tr).1 (mFn args tr).2)) :
    core_eq_safe p fid :=
  core_eq.to_safe ⟨modelOfTotal mFn,
    core_eq_model_of_fuel p fid fd mFn (fun _ _ _ _ => True) fuel hGet hNoCalls hEval
      (fun _ _ _ _ => trivial)⟩

/-- **General Deterministic `Core₀` `core_eq_model` Builder (`core_eq_model_of_det`)**:
    For ANY call-free `Core₀` function `fd` that deterministically evaluates at fixed fuel `N`
    to `mFn args tr` satisfying postcondition `ens`, builds the full bidirectional
    `Pcb.core_eq_model p fid (modelOfTotal mFn) ens`! -/
theorem core_eq_model_of_det {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop)
    (N : Nat)
    (hGet : p.funs.get fid = some fd)
    (hNoCalls : funHasNoCalls fd = true)
    (hEval : ∀ args tr, args.length = fd.arity → progReq p fid args tr →
      run_fun p N fid args tr = some (.Ret (mFn args tr).1 (mFn args tr).2))
    (hPost : ∀ args tr, args.length = fd.arity → progReq p fid args tr →
      ens args tr (mFn args tr).1 (mFn args tr).2) :
    core_eq_model p fid (modelOfTotal mFn) ens :=
  core_eq_model_of_fuel p fid fd mFn ens (fun _ _ => N) hGet hNoCalls hEval hPost

/-- Corollary: deterministic call-free `Core₀` `core_eq_safe` builder. -/
theorem core_eq_safe_of_det {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (N : Nat)
    (hGet : p.funs.get fid = some fd)
    (hNoCalls : funHasNoCalls fd = true)
    (hEval : ∀ args tr, args.length = fd.arity → progReq p fid args tr →
      run_fun p N fid args tr = some (.Ret (mFn args tr).1 (mFn args tr).2)) :
    core_eq_safe p fid :=
  core_eq.to_safe ⟨modelOfTotal mFn,
    core_eq_model_of_det p fid fd mFn (fun _ _ _ _ => True) N hGet hNoCalls hEval
      (fun _ _ _ _ => trivial)⟩

/-- Default pure/empty oracle (returns `[]` for all extern calls). -/
def a64EmptyOracle : Oracle :=
  { answer := fun _ _ _ => [] }

/-- Map values inside a `Tree K V` preserving keys and structure. -/
def treeMapVals {K V1 V2 : Type} (f : V1 → V2) : Tree K V1 → Tree K V2
  | .leaf => .leaf
  | .node l k v r => .node (treeMapVals f l) k (f v) (treeMapVals f r)

theorem treeMapVals_getBy {K V1 V2 : Type} (lt eq : K → K → Bool)
    (f : V1 → V2) (k0 : K) :
    ∀ (t : Tree K V1),
      (treeMapVals f t).getBy lt eq k0 = (t.getBy lt eq k0).map f
  | .leaf => rfl
  | .node l k v r => by
    unfold treeMapVals
    rw [Tree.getBy_node, Tree.getBy_node]
    cases eq k0 k with
    | true => rfl
    | false =>
      cases lt k0 k with
      | true => exact treeMapVals_getBy lt eq f k0 l
      | false => exact treeMapVals_getBy lt eq f k0 r

theorem treeMapVals_get {K V1 V2 : Type} [ord : KeyOrd K] (f : V1 → V2) (t : Tree K V1) (k : K) :
    (treeMapVals f t).get k = (t.get k).map f :=
  treeMapVals_getBy ord.lt ord.eq f k t

theorem treeMapVals_getNat {V1 V2 : Type} (f : V1 → V2) (t : Tree Nat V1) (k : Nat) :
    (treeMapVals f t).getNat k = (t.getNat k).map f :=
  treeMapVals_getBy natBlt Nat.beq f k t

private theorem funTree_all_of_get {V : Type} {t : Tree FunId V} {p : FunId → V → Bool}
    {fid : FunId} {v : V} (hAll : t.all p = true) (hGet : t.get fid = some v) :
    p fid v = true :=
  Tree.all_of_getBy (fun a b h => by
    cases a with | mk a0 => cases b with | mk b0 =>
    cases a0 with | ofBitVec av => cases b0 with | ofBitVec bv =>
    exact congrArg (fun x => FunId.mk (UInt64.ofBitVec x))
      (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h))) hAll hGet

/-- Structural oracle cast for `CoreD` operands, edges, terms, instructions, blocks, functions, programs. -/
def castCoreOpnd {Wo1 Wo2 : Oracle} {X : Exts} : Opnd (CoreD Wo1 X) → Opnd (CoreD Wo2 X)
  | .Param k => .Param k
  | .Res k   => .Res k
  | .Lit v   => .Lit v

def castCoreEdge {Wo1 Wo2 : Oracle} {X : Exts} (e : Edge (CoreD Wo1 X)) : Edge (CoreD Wo2 X) :=
  { to := e.to, args := e.args.map castCoreOpnd }

def castCoreTerm {Wo1 Wo2 : Oracle} {X : Exts} : Term (CoreD Wo1 X) → Term (CoreD Wo2 X)
  | .Jump e           => .Jump (castCoreEdge e)
  | .Branch c t f     => .Branch (castCoreOpnd c) (castCoreEdge t) (castCoreEdge f)
  | .Switch s cs d    => .Switch (castCoreOpnd s) (treeMapVals castCoreEdge cs) (castCoreEdge d)
  | .TailCall cal as_ => .TailCall cal (as_.map castCoreOpnd)
  | .Return rs        => .Return (rs.map castCoreOpnd)
  | .Trap tc          => .Trap tc

def castCoreInst {Wo1 Wo2 : Oracle} {X : Exts} : Inst (CoreD Wo1 X) → Inst (CoreD Wo2 X)
  | .Op o as_        => .Op o (as_.map castCoreOpnd)
  | .Call cal as_    => .Call cal (as_.map castCoreOpnd)
  | .CallInd fn as_  => .CallInd (castCoreOpnd fn) (as_.map castCoreOpnd)

def castCoreBlock {Wo1 Wo2 : Oracle} {X : Exts} (blk : Block (CoreD Wo1 X)) : Block (CoreD Wo2 X) :=
  { params := blk.params
    body := blk.body.map (fun p => (castCoreInst p.1, p.2))
    term := castCoreTerm blk.term }

def castCoreFun {Wo1 Wo2 : Oracle} {X : Exts} (fd : Fun (CoreD Wo1 X)) : Fun (CoreD Wo2 X) :=
  { arity := fd.arity
    blocks := treeMapVals castCoreBlock fd.blocks
    entry := fd.entry
    sites := fd.sites
    spec := fd.spec }

def castCoreProg (Wo1 Wo2 : Oracle) {X : Exts} (p : Prog (CoreD Wo1 X)) : Prog (CoreD Wo2 X) :=
  { funs := treeMapVals castCoreFun p.funs, externs := p.externs }

def castCoreOut {Wo1 Wo2 : Oracle} {X : Exts} : Out (CoreD Wo1 X) → Out (CoreD Wo2 X)
  | .Ret vs tr    => .Ret vs tr
  | .Trapped tc   => .Trapped tc
  | .Exhausted    => .Exhausted
  | .Stuck        => .Stuck

private theorem evalOpnd_castCore {Wo1 Wo2 : Oracle} {X : Exts} (np nr : Nat) (env : Radix Val)
    (o : Opnd (CoreD Wo1 X)) :
    evalOpnd (D := CoreD Wo2 X) np nr env (castCoreOpnd o) = evalOpnd (D := CoreD Wo1 X) np nr env o := by
  cases o <;> rfl

private theorem evalOpnds_castCore {Wo1 Wo2 : Oracle} {X : Exts} (np nr : Nat) (env : Radix Val) :
    ∀ (os : List (Opnd (CoreD Wo1 X))),
      evalOpnds (D := CoreD Wo2 X) np nr env (os.map castCoreOpnd) =
      evalOpnds (D := CoreD Wo1 X) np nr env os
  | [] => rfl
  | o :: os => by
    dsimp only [List.map, evalOpnds]
    rw [evalOpnd_castCore, evalOpnds_castCore np nr env os]
    cases evalOpnd (D := CoreD Wo1 X) np nr env o with
    | none => rfl
    | some v =>
      cases evalOpnds (D := CoreD Wo1 X) np nr env os <;> rfl

private theorem countBlockRes_castCore {Wo1 Wo2 : Oracle} {X : Exts} :
    ∀ (body : List (Inst (CoreD Wo1 X) × List TyIx)),
      countBlockRes (D := CoreD Wo2 X) (body.map (fun p => (castCoreInst p.1, p.2))) =
      countBlockRes (D := CoreD Wo1 X) body
  | [] => rfl
  | (_, tys) :: rest => by
    simp only [List.map, countBlockRes, countBlockRes_castCore rest]

private theorem funHasNoCalls_castCore {Wo1 Wo2 : Oracle} {X : Exts} (fd : Fun (CoreD Wo1 X)) :
    funHasNoCalls (castCoreFun (Wo2 := Wo2) fd) = funHasNoCalls fd := by
  have hInsts : ∀ (body : List (Inst (CoreD Wo1 X) × List TyIx)),
      instsHaveNoCalls (D := CoreD Wo2 X) (body.map (fun p => (castCoreInst p.1, p.2))) =
      instsHaveNoCalls (D := CoreD Wo1 X) body := by
    intro body; induction body with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨inst, tys⟩
      cases inst with
      | Op _ _ =>
        simp only [List.map, instsHaveNoCalls, instIsNoCall, castCoreInst, Bool.true_and]
        exact ih
      | Call _ _ | CallInd _ _ => rfl
  have hTerm : ∀ (t : Term (CoreD Wo1 X)),
      termIsNoCall (D := CoreD Wo2 X) (castCoreTerm t) = termIsNoCall (D := CoreD Wo1 X) t := by
    intro t; cases t <;> rfl
  have hTree : ∀ (t : Tree Nat (Block (CoreD Wo1 X))),
      (treeMapVals (castCoreBlock (Wo2 := Wo2)) t).all (fun _ blk => blockHasNoCalls blk) =
      t.all (fun _ blk => blockHasNoCalls blk) := by
    intro t; induction t with
    | leaf => rfl
    | node l k v r ihL ihR =>
      unfold treeMapVals
      rw [Tree.all_node, Tree.all_node, ihL, ihR]
      simp only [blockHasNoCalls, castCoreBlock, hInsts, hTerm]
  exact hTree fd.blocks

private theorem bindResults_core_eq {Wo1 Wo2 : Oracle} {X : Exts} (d : Nat) :
    ∀ (idx : Nat) (vs : List Val) (env : Radix Val),
      bindResults (D := CoreD Wo2 X) d idx vs env = bindResults (D := CoreD Wo1 X) d idx vs env
  | _, [], _ => rfl
  | idx, v :: vs, env => bindResults_core_eq d (idx + 1) vs (env.putDepth d idx v)

private theorem runInstsStep_castCoreProg {Wo1 Wo2 : Oracle} {X : Exts}
    (p : Prog (CoreD Wo1 X))
    (prev1 : RunTag (CoreD Wo1 X) → Option (Out (CoreD Wo1 X)))
    (prev2 : RunTag (CoreD Wo2 X) → Option (Out (CoreD Wo2 X)))
    (f : FunId) (fd : Fun (CoreD Wo1 X)) (b : Nat) (blk : Block (CoreD Wo1 X))
    (hPrevBlk : ∀ (b' : Nat) (ps : List Val) (tr : CoreTrace),
      (prev1 (.block f b' ps tr)).map castCoreOut = prev2 (.block f b' ps tr))
    (hTermNo : termIsNoCall blk.term = true) :
    ∀ (rem : List (Inst (CoreD Wo1 X) × List TyIx))
      (atIdx np nr d : Nat) (env : Radix Val) (tr : CoreTrace),
      instsHaveNoCalls rem = true →
      (runInstsStep (D := CoreD Wo1 X) p prev1 f fd b blk atIdx np nr d env rem tr).map castCoreOut =
      runInstsStep (D := CoreD Wo2 X) (castCoreProg Wo1 Wo2 p) prev2 f (castCoreFun fd) b (castCoreBlock blk)
        atIdx np nr d env (rem.map (fun q => (castCoreInst q.1, q.2))) tr
  | [], atIdx, np, nr, _, env, tr, _ => by
    dsimp only [List.map, runInstsStep, runTermStep, castCoreBlock]
    cases hT : blk.term with
    | TailCall _ _ => rw [hT] at hTermNo; nomatch hTermNo
    | Trap _ => rfl
    | Return rs =>
      dsimp only [castCoreTerm]; rw [evalOpnds_castCore]
      cases evalOpnds np nr env rs <;> rfl
    | Jump e =>
      dsimp only [castCoreTerm, castCoreEdge]; rw [evalOpnds_castCore]
      cases evalOpnds np nr env e.args with
      | none => rfl
      | some edgeVals => exact hPrevBlk e.to edgeVals tr
    | Branch cond eT eF =>
      dsimp only [castCoreTerm, castCoreEdge]; rw [evalOpnd_castCore, evalOpnds_castCore, evalOpnds_castCore]
      cases evalOpnd np nr env cond with
      | none => rfl
      | some cv =>
        cases cv with
        | Bool bv =>
          cases bv with
          | true =>
            dsimp only
            cases evalOpnds np nr env eT.args with
            | none => rfl
            | some edgeVals => exact hPrevBlk eT.to edgeVals tr
          | false =>
            dsimp only
            cases evalOpnds np nr env eF.args with
            | none => rfl
            | some edgeVals => exact hPrevBlk eF.to edgeVals tr
        | Word _ _ | Ptr _ | Unit | Agg _ _ | Arr _ | Fn _ | Tok _ => rfl
    | Switch scrut casesTree dflt =>
      dsimp only [castCoreTerm, castCoreEdge]; rw [evalOpnd_castCore]
      cases evalOpnd np nr env scrut with
      | none => rfl
      | some sv =>
        cases sv with
        | Word _ k | Agg k _ =>
          dsimp only
          rw [treeMapVals_getNat]
          cases casesTree.getNat k with
          | none =>
            dsimp only [Option.map]; rw [evalOpnds_castCore]
            cases evalOpnds np nr env dflt.args with
            | none => rfl
            | some edgeVals => exact hPrevBlk dflt.to edgeVals tr
          | some e =>
            dsimp only [Option.map, castCoreEdge]; rw [evalOpnds_castCore]
            cases evalOpnds np nr env e.args with
            | none => rfl
            | some edgeVals => exact hPrevBlk e.to edgeVals tr
        | Bool _ | Ptr _ | Unit | Arr _ | Fn _ | Tok _ => rfl
  | (inst, resTys) :: rest, atIdx, np, nr, d, env, tr, hNoCalls => by
    unfold instsHaveNoCalls at hNoCalls
    simp only [Bool.and_eq_true] at hNoCalls
    rcases hNoCalls with ⟨hInstOk, hRestOk⟩
    cases inst with
    | Call _ _ | CallInd _ _ => nomatch hInstOk
    | Op o argOpnds =>
      change (runInstsStep p prev1 f fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) tr).map castCoreOut =
        runInstsStep (castCoreProg Wo1 Wo2 p) prev2 f (castCoreFun fd) b (castCoreBlock blk)
          atIdx np nr d env ((.Op o (argOpnds.map castCoreOpnd), resTys) :: rest.map (fun q => (castCoreInst q.1, q.2))) tr
      unfold runInstsStep; dsimp only; rw [evalOpnds_castCore]
      cases evalOpnds np nr env argOpnds with
      | none => rfl
      | some argVals =>
        dsimp only
        cases coreStepOp X o argVals tr with
        | Trap kind =>
          dsimp only [castCoreFun]
          cases findSite fd.sites { blk := b, «at» := atIdx } <;> rfl
        | Exhausted | Stuck => rfl
        | Next resVals tr' =>
          dsimp only
          cases Nat.beq resVals.length resTys.length with
          | false => rfl
          | true =>
            dsimp only
            rw [bindResults_core_eq (Wo1 := Wo1) (Wo2 := Wo2)]
            exact runInstsStep_castCoreProg p prev1 prev2 f fd b blk hPrevBlk hTermNo
              rest (atIdx + 1) np (nr + resVals.length) d (bindResults (D := CoreD Wo1 X) d (np + nr) resVals env) tr' hRestOk

/-- For any call-free `Core₀` program, `run_fun` is preserved identically by `castCoreProg`. -/
theorem run_fun_castCoreProg {Wo1 Wo2 : Oracle} {X : Exts}
    (p : Prog (CoreD Wo1 X))
    (hNoCalls : p.funs.all (fun _ fd => funHasNoCalls fd) = true) :
    ∀ (n : Nat) (f : FunId) (args : List Val) (tr : CoreTrace),
      (run_fun p n f args tr).map castCoreOut =
      run_fun (castCoreProg Wo1 Wo2 p) n f args tr := by
  have hBoth : ∀ n : Nat,
      (∀ f b ps tr, (runCore p n (.block f b ps tr)).map castCoreOut =
        runCore (castCoreProg Wo1 Wo2 p) n (.block f b ps tr)) ∧
      (∀ f args tr, (runCore p n (.fun_ f args tr)).map castCoreOut =
        runCore (castCoreProg Wo1 Wo2 p) n (.fun_ f args tr)) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    | succ k ih =>
      have hBlk : ∀ f b ps tr,
          (runCore p (k + 1) (.block f b ps tr)).map castCoreOut =
          runCore (castCoreProg Wo1 Wo2 p) (k + 1) (.block f b ps tr) := by
        intro f b ps tr
        simp only [runCore_succ, runStep, castCoreProg, treeMapVals_get]
        cases hGet : p.funs.get f with
        | none => rfl
        | some fd =>
          dsimp only [Option.map, castCoreFun, enterBlockStep]
          rw [treeMapVals_getNat]
          cases hGetB : fd.blocks.getNat b with
          | none => rfl
          | some blk =>
            dsimp only [Option.map, castCoreBlock]
            cases Nat.beq ps.length blk.params.length with
            | false => rfl
            | true =>
              dsimp only
              rw [countBlockRes_castCore]
              have hFunNo := funTree_all_of_get hNoCalls hGet
              have hBlkNo := Tree.all_of_getNat hFunNo hGetB
              unfold blockHasNoCalls at hBlkNo
              simp only [Bool.and_eq_true] at hBlkNo
              exact runInstsStep_castCoreProg p (runCore p k) (runCore (castCoreProg Wo1 Wo2 p) k)
                f fd b blk (ih.1 f) hBlkNo.2 blk.body 0 ps.length 0
                (Radix.depthFor (ps.length + countBlockRes blk.body))
                (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps) tr hBlkNo.1
      refine ⟨hBlk, fun f args tr => ?_⟩
      simp only [runCore_succ, runStep, castCoreProg, treeMapVals_get]
      cases hGet : p.funs.get f with
      | none => rfl
      | some fd =>
        dsimp only [Option.map, castCoreFun]
        cases Nat.beq args.length fd.arity with
        | false => rfl
        | true =>
          have hE := hBlk f fd.entry args tr
          simp only [runCore_succ, runStep, castCoreProg, treeMapVals_get, hGet, Option.map] at hE
          exact hE
  intro n f args tr
  exact (hBoth n).2 f args tr

/-- `progReq` is preserved identically by `castCoreProg`. -/
theorem progReq_castCoreProg {Wo1 Wo2 : Oracle} {X : Exts}
    (p : Prog (CoreD Wo1 X)) (fid : FunId) (args : List Val) (tr : CoreTrace) :
    progReq (castCoreProg Wo1 Wo2 p) fid args tr ↔ progReq p fid args tr := by
  unfold progReq castCoreProg
  rw [treeMapVals_get]
  cases p.funs.get fid with
  | none => exact Iff.rfl
  | some fd => exact Iff.rfl

/-- Decidable check that every `Return` terminator in a call-free `CoreD` function has length `retArity`. -/
def coreFunRetArityOk {Wo : Oracle} {X : Exts} (retArity : Nat) (fd : Fun (CoreD Wo X)) : Bool :=
  fd.blocks.all (fun _ blk =>
    match blk.term with
    | .Return rs => Nat.beq rs.length retArity
    | .TailCall _ _ => false
    | _ => true)

private theorem evalOpnds_length_eq {D : Dialect} (np nr : Nat) (env : Radix D.Val) :
    ∀ {os : List (Opnd D)} {vs : List D.Val},
      evalOpnds np nr env os = some vs → vs.length = os.length
  | [], _, h => by injection h with h; subst h; rfl
  | o :: os, _, h => by
    unfold evalOpnds at h
    cases hO : evalOpnd np nr env o with
    | none => rw [hO] at h; nomatch h
    | some v =>
      rw [hO] at h; dsimp only at h
      cases hOs : evalOpnds np nr env os with
      | none => rw [hOs] at h; nomatch h
      | some vs' =>
        rw [hOs] at h; injection h with hEq; subst hEq
        simp [evalOpnds_length_eq np nr env hOs]

private theorem runInstsStep_ret_arity {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (prev : RunTag (CoreD Wo X) → Option (Out (CoreD Wo X)))
    (f : FunId) (fd : Fun (CoreD Wo X)) (b : Nat) (blk : Block (CoreD Wo X)) (retArity : Nat)
    (hPrevBlk : ∀ b' ps' tr' vs trOut, prev (.block f b' ps' tr') = some (.Ret vs trOut) → vs.length = retArity)
    (hTermRet : (match blk.term with | .Return rs => Nat.beq rs.length retArity | .TailCall _ _ => false | _ => true) = true) :
    ∀ (rem : List (Inst (CoreD Wo X) × List TyIx))
      (atIdx np nr d : Nat) (env : Radix Val) (tr : CoreTrace) (vs : List Val) (trOut : CoreTrace),
      instsHaveNoCalls rem = true →
      runInstsStep p prev f fd b blk atIdx np nr d env rem tr = some (.Ret vs trOut) →
      vs.length = retArity
  | [], _, np, nr, _, env, tr, vs, trOut, _, hRun => by
    unfold runInstsStep runTermStep at hRun
    cases hT : blk.term with
    | TailCall _ _ => rw [hT] at hTermRet; nomatch hTermRet
    | Trap _ => rw [hT] at hRun; nomatch hRun
    | Return rs =>
      rw [hT] at hRun hTermRet; dsimp only at hRun hTermRet
      cases hEv : evalOpnds np nr env rs with
      | none => rw [hEv] at hRun; nomatch hRun
      | some rvs =>
        rw [hEv] at hRun; injection hRun with hOut; injection hOut with hVs _
        subst hVs
        rw [evalOpnds_length_eq np nr env hEv]
        exact Nat.eq_of_beq_eq_true hTermRet
    | Jump e =>
      rw [hT] at hRun; dsimp only at hRun
      cases hEv : evalOpnds np nr env e.args with
      | none => rw [hEv] at hRun; nomatch hRun
      | some evs => rw [hEv] at hRun; exact hPrevBlk e.to evs tr vs trOut hRun
    | Branch cond eT eF =>
      rw [hT] at hRun; dsimp only at hRun
      cases hC : evalOpnd np nr env cond with
      | none => rw [hC] at hRun; nomatch hRun
      | some cv =>
        rw [hC] at hRun; dsimp only at hRun
        cases cv with
        | Bool bv =>
          cases bv with
          | true =>
            dsimp only at hRun
            cases hEv : evalOpnds np nr env eT.args with
            | none => rw [hEv] at hRun; nomatch hRun
            | some evs => rw [hEv] at hRun; exact hPrevBlk eT.to evs tr vs trOut hRun
          | false =>
            dsimp only at hRun
            cases hEv : evalOpnds np nr env eF.args with
            | none => rw [hEv] at hRun; nomatch hRun
            | some evs => rw [hEv] at hRun; exact hPrevBlk eF.to evs tr vs trOut hRun
        | Word _ _ | Ptr _ | Unit | Agg _ _ | Arr _ | Fn _ | Tok _ => nomatch hRun
    | Switch scrut casesTree dflt =>
      rw [hT] at hRun; dsimp only at hRun
      cases hS : evalOpnd np nr env scrut with
      | none => rw [hS] at hRun; nomatch hRun
      | some sv =>
        rw [hS] at hRun; dsimp only at hRun
        cases sv with
        | Word _ k | Agg k _ =>
          dsimp only at hRun
          cases hCs : casesTree.getNat k with
          | none =>
            rw [hCs] at hRun; dsimp only at hRun
            cases hEv : evalOpnds np nr env dflt.args with
            | none => rw [hEv] at hRun; nomatch hRun
            | some evs => rw [hEv] at hRun; exact hPrevBlk dflt.to evs tr vs trOut hRun
          | some e =>
            rw [hCs] at hRun; dsimp only at hRun
            cases hEv : evalOpnds np nr env e.args with
            | none => rw [hEv] at hRun; nomatch hRun
            | some evs => rw [hEv] at hRun; exact hPrevBlk e.to evs tr vs trOut hRun
        | Bool _ | Ptr _ | Unit | Arr _ | Fn _ | Tok _ => nomatch hRun
  | (inst, resTys) :: rest, atIdx, np, nr, d, env, tr, vs, trOut, hNoCalls, hRun => by
    unfold instsHaveNoCalls at hNoCalls
    simp only [Bool.and_eq_true] at hNoCalls
    rcases hNoCalls with ⟨hInstOk, hRestOk⟩
    cases inst with
    | Call _ _ | CallInd _ _ => nomatch hInstOk
    | Op o argOpnds =>
      unfold runInstsStep at hRun; dsimp only at hRun
      cases hEv : evalOpnds np nr env argOpnds with
      | none => rw [hEv] at hRun; nomatch hRun
      | some argVals =>
        rw [hEv] at hRun; dsimp only at hRun
        cases hOp : coreStepOp X o argVals tr with
        | Trap _ =>
          rw [hOp] at hRun; dsimp only at hRun
          cases hF : findSite fd.sites { blk := b, «at» := atIdx } <;> (rw [hF] at hRun; nomatch hRun)
        | Exhausted | Stuck => rw [hOp] at hRun; nomatch hRun
        | Next resVals tr' =>
          rw [hOp] at hRun; dsimp only at hRun
          cases hL : Nat.beq resVals.length resTys.length with
          | false => rw [hL] at hRun; nomatch hRun
          | true =>
            rw [hL] at hRun; dsimp only at hRun
            exact runInstsStep_ret_arity p prev f fd b blk retArity hPrevBlk hTermRet
              rest (atIdx + 1) np (nr + resVals.length) d (bindResults (D := CoreD Wo X) d (np + nr) resVals env) tr' vs trOut hRestOk hRun

private theorem run_fun_ret_arity {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X)) (retArity : Nat)
    (hGet : p.funs.get f = some fd)
    (hNoCalls : funHasNoCalls fd = true)
    (hRetOk : coreFunRetArityOk retArity fd = true) :
    ∀ (n : Nat) (args : List Val) (tr : CoreTrace) (vs : List Val) (trOut : CoreTrace),
      run_fun p n f args tr = some (.Ret vs trOut) → vs.length = retArity := by
  have hBoth : ∀ n : Nat,
      (∀ b ps tr vs trOut, runCore p n (.block f b ps tr) = some (.Ret vs trOut) → vs.length = retArity) ∧
      (∀ args tr vs trOut, runCore p n (.fun_ f args tr) = some (.Ret vs trOut) → vs.length = retArity) := by
    intro n
    induction n with
    | zero => exact ⟨(fun _ _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
    | succ k ih =>
      have hBlk : ∀ b ps tr vs trOut,
          runCore p (k + 1) (.block f b ps tr) = some (.Ret vs trOut) → vs.length = retArity := by
        intro b ps tr vs trOut hRun
        simp only [runCore_succ, runStep, hGet] at hRun
        dsimp only [enterBlockStep] at hRun
        cases hB : fd.blocks.getNat b with
        | none => rw [hB] at hRun; nomatch hRun
        | some blk =>
          rw [hB] at hRun; dsimp only at hRun
          cases hP : Nat.beq ps.length blk.params.length with
          | false => rw [hP] at hRun; nomatch hRun
          | true =>
            rw [hP] at hRun; dsimp only at hRun
            have hBlkNo := Tree.all_of_getNat hNoCalls hB
            unfold blockHasNoCalls at hBlkNo
            simp only [Bool.and_eq_true] at hBlkNo
            have hTermRet := Tree.all_of_getNat hRetOk hB
            exact runInstsStep_ret_arity p (runCore p k) f fd b blk retArity ih.1 hTermRet
              blk.body 0 ps.length 0 (Radix.depthFor (ps.length + countBlockRes blk.body))
              (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps) tr vs trOut hBlkNo.1 hRun
      refine ⟨hBlk, fun args tr vs trOut hRun => ?_⟩
      simp only [runCore_succ, runStep, hGet] at hRun
      cases hA : Nat.beq args.length fd.arity with
      | false => rw [hA] at hRun; nomatch hRun
      | true =>
        rw [hA] at hRun; dsimp only at hRun
        apply hBlk fd.entry args tr vs trOut
        simp only [runCore_succ, runStep, hGet]
        exact hRun
  intro n args tr vs trOut hRun
  exact (hBoth n).2 args tr vs trOut hRun

/-- Zero-cost `PassChain` bridge switching the `Oracle` of a call-free `Core₀` program from
    `castCoreProg Wo0 Wo1 p0` (for any `Wo1 = w.toOracle`) back to `p0 : Prog (CoreD Wo0 X)`. -/
theorem core_oracle_indep_refines {Wo0 Wo1 : Oracle} {X : Exts}
    (p0 : Prog (CoreD Wo0 X)) (ifaces : Tree FunId MachIface)
    (hNoCalls : p0.funs.all (fun _ fd => funHasNoCalls fd) = true)
    (hRetOk : p0.funs.all (fun fid fd =>
      match ifaces.get fid with
      | some fi => coreFunRetArityOk fi.retArity fd
      | none => true) = true) :
    refines_bwd (A := CoreD Wo1 X) (B := CoreD Wo0 X) (castCoreProg Wo0 Wo1 p0) p0
      (iface_rel_prog (A := CoreD Wo1 X) (B := CoreD Wo0 X) ifaces) := by
  intro f a s b t hIn _
  rcases hIn with ⟨fi, hIf, hEntry⟩
  rcases hEntry with ⟨absArgs, tr, hLen, hPre, hEqA, hEqB⟩
  rcases hEqA with ⟨hA, hS, _, _⟩
  rcases hEqB with ⟨hB, hT, _, _⟩
  subst hA; subst hS; subst hB; subst hT
  refine ⟨fun _ n => ?_, fun n o hRunB => ?_⟩
  · dsimp only [iface_rel_prog, iface_rel]
    cases hGet : p0.funs.get f with
    | none =>
      unfold subcalls_req_upto
      cases n with
      | zero => trivial
      | succ k => simp [subcallsReqCore_succ, subcallsStep, hGet]
    | some fd =>
      exact subcallsReqCore_of_no_calls p0 (progReq p0) hGet (funTree_all_of_get hNoCalls hGet) n b t
  · dsimp only [iface_rel_prog, iface_rel] at hRunB ⊢
    have hEq := run_fun_castCoreProg (Wo1 := Wo0) (Wo2 := Wo1) p0 hNoCalls n f b t
    rw [hRunB] at hEq
    refine ⟨n, castCoreOut o, hEq.symm, ?_⟩
    rw [hIf]
    cases o with
    | Stuck | Exhausted => trivial
    | Trapped _ => exact rfl
    | Ret retVals tr' =>
      have hRetLen : retVals.length = fi.retArity := by
        cases hGet : p0.funs.get f with
        | none =>
          cases n with
          | zero => nomatch hRunB
          | succ k => simp [run_fun, runCore_succ, runStep, hGet] at hRunB
        | some fd =>
          have hNo := funTree_all_of_get hNoCalls hGet
          have hOk := funTree_all_of_get hRetOk hGet
          rw [hIf] at hOk
          exact run_fun_ret_arity p0 f fd fi.retArity hGet hNo hOk n b t retVals tr' hRunB
      exact ⟨retVals, tr', hRetLen, ⟨rfl, rfl, hRetLen⟩, ⟨rfl, rfl, hRetLen⟩⟩

/-- Transport an input-dependent-fuel `core_eq_model` proof on a fixed pure `p0 : Prog (CoreD Wo0 X)`
    to `castCoreProg Wo0 Wo1 p0` for ANY world oracle `Wo1`! -/
theorem core_eq_model_castCoreProg_fuel {Wo0 Wo1 : Oracle} {X : Exts}
    (p0 : Prog (CoreD Wo0 X)) (fid : FunId) (fd : Fun (CoreD Wo0 X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop)
    (fuel : List Val → CoreTrace → Nat)
    (hGet : p0.funs.get fid = some fd)
    (hNoCalls : p0.funs.all (fun _ fd' => funHasNoCalls fd') = true)
    (hEval : ∀ args tr, args.length = fd.arity → progReq p0 fid args tr →
      run_fun p0 (fuel args tr) fid args tr = some (.Ret (mFn args tr).1 (mFn args tr).2))
    (hPost : ∀ args tr, args.length = fd.arity → progReq p0 fid args tr →
      ens args tr (mFn args tr).1 (mFn args tr).2) :
    core_eq_model (castCoreProg Wo0 Wo1 p0) fid (modelOfTotal mFn) ens := by
  have hGet1 : (castCoreProg Wo0 Wo1 p0).funs.get fid = some (castCoreFun fd) := by
    unfold castCoreProg; rw [treeMapVals_get, hGet]; rfl
  have hNo1 : funHasNoCalls (castCoreFun (Wo2 := Wo1) fd) = true := by
    rw [funHasNoCalls_castCore]; exact funTree_all_of_get hNoCalls hGet
  apply core_eq_model_of_fuel (castCoreProg Wo0 Wo1 p0) fid (castCoreFun fd) mFn ens fuel hGet1 hNo1
  · intro args tr hLen hPre
    have hPre0 := (progReq_castCoreProg p0 fid args tr).mp hPre
    have hR0 := hEval args tr hLen hPre0
    have hCast := run_fun_castCoreProg (Wo1 := Wo0) (Wo2 := Wo1) p0 hNoCalls (fuel args tr) fid args tr
    rw [hR0] at hCast
    exact hCast.symm
  · intro args tr hLen hPre
    exact hPost args tr hLen ((progReq_castCoreProg p0 fid args tr).mp hPre)

/-- Transport a `core_eq_model` proof on a fixed pure `p0 : Prog (CoreD Wo0 X)` to
    `castCoreProg Wo0 Wo1 p0` for ANY world oracle `Wo1`! -/
theorem core_eq_model_castCoreProg {Wo0 Wo1 : Oracle} {X : Exts}
    (p0 : Prog (CoreD Wo0 X)) (fid : FunId) (fd : Fun (CoreD Wo0 X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop)
    (N : Nat)
    (hGet : p0.funs.get fid = some fd)
    (hNoCalls : p0.funs.all (fun _ fd' => funHasNoCalls fd') = true)
    (hEval : ∀ args tr, args.length = fd.arity → progReq p0 fid args tr →
      run_fun p0 N fid args tr = some (.Ret (mFn args tr).1 (mFn args tr).2))
    (hPost : ∀ args tr, args.length = fd.arity → progReq p0 fid args tr →
      ens args tr (mFn args tr).1 (mFn args tr).2) :
    core_eq_model (castCoreProg Wo0 Wo1 p0) fid (modelOfTotal mFn) ens :=
  core_eq_model_castCoreProg_fuel p0 fid fd mFn ens (fun _ _ => N) hGet hNoCalls hEval hPost

/-! ## 6. Human-Readable Typed Wrapper: `A64`, `NamedImage`, `AsmFn`, `asmFn_of_fn_certified` -/

/-- Canonical architectural AArch64 machine semantics alias (`A64 := a64MachineSem`). -/
def A64 : Pcb.MachineSem := a64MachineSem

/-- Executable image paired with a human-readable symbol-name lookup table. -/
structure NamedImage where
  image    : Pcb.Image
  symNames : String → Option Pcb.SymId

/-- N-ary `UInt64` contract signature typeclass for `AsmFn` (`0..8` AAPCS64 register arguments
    returning `UInt64` in `x0`). Synthesizes automatically for any curried `UInt64 → ... → Prop`
    precondition and `UInt64 → ... → UInt64 → Prop` postcondition. -/
class AsmFnSig (Req Ens : Type) where
  arity    : Nat
  applyReq : Req → List UInt64 → Prop
  applyEns : Ens → List UInt64 → UInt64 → Prop

instance instAsmFnSigZero : AsmFnSig Prop (UInt64 → Prop) where
  arity := 0
  applyReq := fun req _ => req
  applyEns := fun ens _ r => ens r

instance instAsmFnSigSucc {Req Ens : Type} [S : AsmFnSig Req Ens] :
    AsmFnSig (UInt64 → Req) (UInt64 → Ens) where
  arity := S.arity + 1
  applyReq := fun req args =>
    match args with
    | x :: rest => S.applyReq (req x) rest
    | [] => False
  applyEns := fun ens args r =>
    match args with
    | x :: rest => S.applyEns (ens x) rest r
    | [] => False

/-- Human-readable typed end-to-end correctness theorem for any N-ary (`0..8`) `UInt64` C-ABI
    function `symName` in `nimg` under architectural machine semantics `M`. -/
def AsmFn (M : Pcb.MachineSem) (nimg : NamedImage) (symName : String)
    {Req Ens : Type} [S : AsmFnSig Req Ens]
    («requires» : Req) («ensures» : Ens) : Prop :=
  ∃ (sym : Pcb.SymId) (sinfo : Pcb.Symbol) (cseg : Pcb.Segment),
    nimg.symNames symName = some sym ∧
    nimg.image.syms.get sym = some sinfo ∧
    sinfo.defined = true ∧
    sinfo.isCode = true ∧
    nimg.image.segments.get sinfo.segIdx = some cseg ∧
    cseg.perm = .RX ∧
    ∀ (w : Pcb.ExeWorld) (slide : Pcb.Slide) (s0 : Pcb.ExeState) (args : List UInt64),
      s0.status = .Running →
      s0.trace = [] →
      s0.pc = cseg.vaddr + sinfo.off + slide.byteOffset nimg.image →
      s0.sp % 16 = 0 →
      args.length = S.arity →
      (∀ i (hi : i < args.length), s0.regs.get i = some (args[i]'hi).toNat) →
      s0.regs.get 30 = some 0 →
      Pcb.rxSegmentLoaded s0.mem cseg (slide.byteOffset nimg.image) →
      S.applyReq «requires» args →
      ∀ n : Nat,
        let s := Pcb.run_exe M nimg.image s0 w n
        match s.status with
        | .Running => True
        | .Exhausted => False
        | .Fault => False
        | .Trapped _ _ _ => False
        | .Exited _ => False
        | .Returned =>
          s.sp = s0.sp ∧
          (∀ r, r ∈ a64Conv.calleeSaved → s.regs.get r = s0.regs.get r) ∧
          (∀ addr, addr ≥ s0.sp → s.mem.get addr = s0.mem.get addr) ∧
          ∃ r : UInt64,
            s.regs.get 0 = some r.toNat ∧
            S.applyEns «ensures» args r

private theorem uint64_toNat_mod_w64 (x : UInt64) : x.toNat % W.W64.modulus = x.toNat :=
  Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem argsInRegs_range'_u64 (regs : Radix Nat) :
    ∀ (start n : Nat) (args : List UInt64),
      args.length ≤ n →
      (∀ i (hi : i < args.length), regs.get (start + i) = some (args[i]'hi).toNat) →
      argsInRegs (List.range' start n) (args.map (fun u => .Word .W64 u.toNat)) regs
  | _, _, [], _, _ => by simp [argsInRegs]
  | _, 0, _ :: _, hLe, _ => nomatch hLe
  | start, n + 1, x :: rest, hLe, hRegs => by
    dsimp only [List.range', List.map, argsInRegs]
    refine ⟨?_, ?_⟩
    · rw [uint64_toNat_mod_w64 x]
      simpa using hRegs 0 (Nat.zero_lt_succ _)
    · apply argsInRegs_range'_u64 regs (start + 1) n rest (by simpa using hLe)
      intro i hi
      have h := hRegs (i + 1) (Nat.succ_lt_succ hi)
      have hIdx : start + 1 + i = start + (i + 1) := by omega
      rw [hIdx]
      exact h

/-- **General N-ary Typed End-to-End Wrapper Theorem (`asmFn_of_fn_certified`)**:
    Converts a PCB `Pcb.fn_certified A64 a64Conv ...` theorem for ANY arity `0..8` into the clean,
    world-independent, human-readable `AsmFn A64 nimg symName req ens` statement! -/
theorem asmFn_of_fn_certified
    (nimg : NamedImage) (symName : String) (sym : SymId)
    (ext : Contracts) (fSpec : ExportSpec)
    {Req Ens : Type} [S : AsmFnSig Req Ens]
    (req : Req) (ens : Ens)
    (hSymName : nimg.symNames symName = some sym)
    (hParamLen : fSpec.paramTys.length = S.arity)
    (hNoThreads : ext.allowsThreads = false)
    (hFresh : ext.imports.all (fun _ ic => !ic.returnsToken || ic.hasFreshness) = true)
    (hNoExhaust : ¬ Pcb.natInfGt fSpec.frameNeed (Pcb.stack_size nimg.image))
    (hReqConv : ∀ args : List UInt64, args.length = S.arity → S.applyReq req args →
      fSpec.requiresPred (args.map (fun u => .Word .W64 u.toNat)) [])
    (hNoTrap : ∀ (w : ExeWorld) (args : List UInt64) (k : Nat) (tc : TrapCode),
      w.keeps ext → args.length = S.arity → S.applyReq req args →
      fSpec.model w (args.map (fun u => .Word .W64 u.toNat)) [] k ≠ some (.trap tc))
    (hEnsConv : ∀ (args : List UInt64) (retVals : List Val) (ct : CoreTrace),
      args.length = S.arity → S.applyReq req args →
      fSpec.ensuresPred (args.map (fun u => .Word .W64 u.toNat)) [] retVals ct →
      ∃ r : UInt64, retVals = [.Word .W64 r.toNat] ∧ S.applyEns ens args r)
    (hCert : Pcb.fn_certified A64 a64Conv nimg.image sym ext.layouts ext.numTys ext fSpec)
    (hArityLe : S.arity ≤ 8 := by decide) :
    AsmFn A64 nimg symName req ens := by
  rcases hCert with ⟨hWfLayout, sinfo, hSym, hDef, hIsCode, cseg, hSeg, hPerm, hRunCert⟩
  have hSat : Pcb.ext_satisfiable ext :=
    ext_satisfiable_of_answers ext { answer := fun _ _ _ => [] } (fun _ => True)
      hNoThreads hWfLayout hFresh trivial
  rcases hSat with ⟨w0, hW0Keeps⟩
  refine ⟨sym, sinfo, cseg, hSymName, hSym, hDef, hIsCode, hSeg, hPerm, ?_⟩
  intro w slide s0 args hRun0 hTr0 hPc0 hSp16 hArgsLen hArgsRegs hLr0 hRx hReq n
  let valArgs : List Val := args.map (fun u => .Word .W64 u.toNat)
  have hCEntry : CEntryOk a64Conv ext.layouts ext.numTys fSpec (slide.byteOffset nimg.image) cseg sinfo.off s0 valArgs :=
    { status_running := hRun0
      trace_empty := hTr0
      pc_at_entry := hPc0
      sp_aligned := hSp16
      arity_eq := by simp [valArgs, hArgsLen, hParamLen]
      wf_layouts := hWfLayout
      args_placed := by
        have hRange : a64Conv.argRegs = List.range' 0 8 := rfl
        rw [hRange]
        exact argsInRegs_range'_u64 s0.regs 0 8 args (by omega) (fun i hi => by simpa using hArgsRegs i hi)
      rx_loaded := hRx
      lr_sentinel := hLr0 }
  have hStep := hRunCert w0 slide s0 valArgs hW0Keeps hCEntry (hReqConv args hArgsLen hReq) n
  have hIndep : run_exe A64 nimg.image s0 w n = run_exe A64 nimg.image s0 w0 n :=
    run_exe_a64_world_indep nimg.image nimg.image s0 w w0 n
  dsimp only
  rw [hIndep]
  dsimp only at hStep
  cases hSt : (run_exe A64 nimg.image s0 w0 n).status with
  | Running => trivial
  | Exhausted =>
    rw [hSt] at hStep
    exact hNoExhaust hStep
  | Fault =>
    rw [hSt] at hStep
    exact hStep
  | Trapped pc imm16 x0 =>
    rw [hSt] at hStep
    rcases hStep with ⟨tc, k, _, hTrapM⟩
    exact hNoTrap w0 args k tc hW0Keeps hArgsLen hReq hTrapM
  | Exited retByte =>
    rw [hSt] at hStep
    rcases hStep with ⟨retVals, ct, _, _, _, hEns, hEx⟩
    rcases hEnsConv args retVals ct hArgsLen hReq hEns with ⟨r, hEqW64, _⟩
    rw [hEqW64] at hEx
    rcases hEx with hW8 | ⟨_, hUnit⟩
    · nomatch hW8
    · nomatch hUnit
  | Returned =>
    rw [hSt] at hStep
    rcases hStep with ⟨retVals, ct, _, hCRet, _, hEns⟩
    rcases hEnsConv args retVals ct hArgsLen hReq hEns with ⟨r, hEqW64, hEnsR⟩
    have hRet0 : (run_exe A64 nimg.image s0 w0 n).regs.get 0 = some r.toNat := by
      have hp := hCRet.ret_placed
      rw [hEqW64] at hp
      dsimp only [a64Conv, retInRegs] at hp
      rw [uint64_toNat_mod_w64 r] at hp
      exact hp
    exact ⟨hCRet.sp_preserved, hCRet.calleeSaved_preserved, hCRet.frame_preserved, r, hRet0, hEnsR⟩

/-! ## 7. Looped `&[u32]` Slice-Reading Bridge & Zero-Hypothesis `AsmFnSliceU32` Wrapper -/

/-- Entry state predicate for an exported `&[u32]` slice-taking A64 function (`x0 = ptr`, `x1 = xs.length`,
    slice mapped in `s0.mem` at `[ptr, ptr + 4 * xs.length)` disjoint from the stack guard page). -/
structure SliceU32EntryOk (conv : Conv) (layouts : LayoutTable) (numTys : Nat)
    (f : ExportSpec) (slideBytes : Nat) (cseg : Segment) (symOff : Nat)
    (s0 : ExeState) (ptr : Nat) (xs : List UInt32) : Prop where
  status_running : s0.status = .Running
  trace_empty    : s0.trace = []
  pc_at_entry    : s0.pc = cseg.vaddr + symOff + slideBytes
  sp_aligned     : s0.sp % 16 = 0
  arity_eq       : f.paramTys.length = 2
  wf_layouts     : wf_layout layouts numTys = true
  ptr_in_x0      : s0.regs.get 0 = some ptr
  len_in_x1      : s0.regs.get 1 = some xs.length
  slice_loaded   : sliceU32Loaded s0.mem ptr xs
  slice_no_guard : exeInGuard s0 ptr (4 * xs.length) = false
  rx_loaded      : rxSegmentLoaded s0.mem cseg slideBytes
  lr_sentinel    : match conv.linkReg with | some lr => s0.regs.get lr = some 0 | none => True

/-- Slice-taking counterpart of `Pcb.fn_certified` for `&[u32]` functions passed as `(x0 = ptr, x1 = len)`
    with `sliceU32Loaded s0.mem ptr xs` and Core arguments `[sliceU32ToVal xs, .Word .W64 xs.length]`. -/
def fn_certified_slice_u32 (M : MachineSem) (conv : Conv) (img : Image) (sym : SymId)
    (layouts : LayoutTable) (numTys : Nat) (ext : Contracts) (f : ExportSpec) : Prop :=
  wf_layout layouts numTys = true ∧
  ∃ sinfo : Symbol,
    img.syms.get sym = some sinfo ∧
    sinfo.defined = true ∧
    sinfo.isCode = true ∧
    ∃ cseg : Segment,
      img.segments.get sinfo.segIdx = some cseg ∧
      cseg.perm = .RX ∧
      ∀ (w : ExeWorld) (slide : Slide) (s0 : ExeState) (ptr : Nat) (xs : List UInt32),
        w.keeps ext →
        SliceU32EntryOk conv layouts numTys f (slide.byteOffset img) cseg sinfo.off s0 ptr xs →
        f.requiresPred [sliceU32ToVal xs, .Word .W64 xs.length] [] →
        ∀ n : Nat,
          let s := run_exe M img s0 w n
          let args : List Val := [sliceU32ToVal xs, .Word .W64 xs.length]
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

/-- Slice-taking counterpart of `Pcb.BytesMachineBridge` connecting `a64MachineSem` (reading `&[u32]`
    elements directly from `s.mem` at `ptr + 4 * i`) to `BytesD (a64Isa Wo X)`. -/
structure SliceU32MachineBridge (M : MachineSem) (I : Isa)
    (img : Image) (ext : Contracts) (syscallExts : Tree ExternId UInt64)
    (witnesses : Tree FunId LayoutWitness) (ifaces : Tree FunId MachIface)
    (pPhys : ExeWorld → Prog I.Phys) (fid : FunId) (sym : SymId) (fSpec : ExportSpec) : Prop where
  iface_lookup :
    ∃ fi : MachIface,
      ifaces.get fid = some fi ∧
      fi.exported = true ∧
      fi.abiId = 0 ∧
      fi.arity = fSpec.paramTys.length ∧
      (∀ args, args.length = fi.arity → fSpec.requiresPred args [] →
        evalPreClauses fi.preClauses args [])
  step_reflect :
    ∀ (w : ExeWorld) (slide : Slide) (s0 : ExeState) (ptr : Nat) (xs : List UInt32)
      (fi : MachIface) (sinfo : Symbol) (cseg : Segment) (n : Nat),
      w.keeps ext →
      ifaces.get fid = some fi →
      img.syms.get sym = some sinfo →
      img.segments.get sinfo.segIdx = some cseg →
      SliceU32EntryOk I.conv ext.layouts ext.numTys fSpec (slide.byteOffset img) cseg sinfo.off s0 ptr xs →
      fSpec.requiresPred [sliceU32ToVal xs, .Word .W64 xs.length] [] →
      let args : List Val := [sliceU32ToVal xs, .Word .W64 xs.length]
      let s := run_exe M img s0 w n
      let q := bytes_prog I (pPhys w) img witnesses
      (∃ (bArgs : List (BytesD I).Val) (bSt : (BytesD I).St) (kb : Nat),
        (bytesDialectBoundary I).entryRepr fi fid bArgs bSt args [] ∧
        run_fun q kb fid bArgs bSt = some .Stuck) ∨
      match s.status with
      | .Running => True
      | .Exhausted => natInfGt fSpec.frameNeed (stack_size img)
      | .Fault => False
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

private theorem checkPlacementsSorted_mem_a64 {img : Image} {objSlices : Tree FunId ByteMap} :
    ∀ {prevOpt : Option FunId} {ps : List FunPlacement},
      checkPlacementsSorted img objSlices prevOpt ps = true →
      ∀ fp, fp ∈ ps → checkOnePlacement img objSlices fp = true
  | _, [], _, _, hMem => nomatch hMem
  | _, fp0 :: rest, hOk, fp, hMem => by
    unfold checkPlacementsSorted at hOk
    simp only [Bool.and_eq_true] at hOk
    cases List.mem_cons.mp hMem with
    | inl hEq => subst hEq; exact hOk.1.2
    | inr hIn => exact checkPlacementsSorted_mem_a64 hOk.2 fp hIn

/-- Slice-specialized `core_eq_model` restricted to valid `&[u32]` slice inputs
    `args = [sliceU32ToVal xs, .Word .W64 xs.length]` (since `evalPreClauses` cannot
    universally quantify over every element of a `Val.Arr`). -/
structure core_eq_model_slice_u32 {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId)
    (m : List Val → CoreTrace → CoreModelComp)
    (req : List Val → CoreTrace → Prop)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop) : Prop where
  fun_exists : ∃ fd, p.funs.get f = some fd
  links : ∀ (fd : Fun (CoreD Wo X)) (xs : List UInt32),
    p.funs.get f = some fd →
    xs.length < W.W64.modulus →
    req [sliceU32ToVal xs, .Word .W64 xs.length] [] →
    TagLinks p (.fun_ f [sliceU32ToVal xs, .Word .W64 xs.length] [])
      (m [sliceU32ToVal xs, .Word .W64 xs.length] [])
  post_ok : ∀ (fd : Fun (CoreD Wo X)) (xs : List UInt32) (k : Nat) (r : List Val) (t' : CoreTrace),
    p.funs.get f = some fd →
    xs.length < W.W64.modulus →
    req [sliceU32ToVal xs, .Word .W64 xs.length] [] →
    m [sliceU32ToVal xs, .Word .W64 xs.length] [] k = some (Outcome.ok (r, t')) →
    ens [sliceU32ToVal xs, .Word .W64 xs.length] [] r t'

/-- Input-dependent-fuel `core_eq_model_slice_u32` builder for call-free looped `&[u32]`
    Core₀ functions: only requires evaluating `p` on valid `xs : List UInt32`! -/
theorem core_eq_model_slice_u32_of_fuel {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (req : List Val → CoreTrace → Prop)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop)
    (fuel : List UInt32 → Nat)
    (hGet : p.funs.get fid = some fd)
    (hNoCalls : funHasNoCalls fd = true)
    (hEval : ∀ xs : List UInt32, xs.length < W.W64.modulus →
      req [sliceU32ToVal xs, .Word .W64 xs.length] [] →
      run_fun p (fuel xs) fid [sliceU32ToVal xs, .Word .W64 xs.length] [] =
        some (.Ret (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).1
                   (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).2))
    (hPost : ∀ xs : List UInt32, xs.length < W.W64.modulus →
      req [sliceU32ToVal xs, .Word .W64 xs.length] [] →
      ens [sliceU32ToVal xs, .Word .W64 xs.length] []
        (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).1
        (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).2) :
    core_eq_model_slice_u32 p fid (modelOfTotal mFn) req ens where
  fun_exists := ⟨fd, hGet⟩
  links := fun fd' xs hGet' hLen hReq => by
    rw [hGet] at hGet'; injection hGet' with hFdEq; subst hFdEq
    let args : List Val := [sliceU32ToVal xs, .Word .W64 xs.length]
    have hRunN := hEval xs hLen hReq
    refine
      { mono := fuelMono_modelOfTotal mFn args []
        fwd := fun n =>
          { not_stuck := fun hStuck => by
              have hEq := run_det p fid args [] hStuck hRunN; nomatch hEq
            not_exhausted := fun hEx => by
              have hEq := run_det p fid args [] hEx hRunN; nomatch hEq
            subcalls_safe := subcallsReqCore_of_no_calls p (progReq p) hGet hNoCalls n args []
            fwd_ret := fun res tr' hRet => by
              have hEq := run_det p fid args [] hRet hRunN
              injection hEq with h1 h2
              rw [h1, h2]
              exact ⟨0, rfl⟩
            fwd_trap := fun code hTrap => by
              have hEq := run_det p fid args [] hTrap hRunN; nomatch hEq }
        bwd := fun _ =>
          { bwd_ret := fun res tr' hM => by
              unfold modelOfTotal at hM
              injection hM with hOk
              injection hOk with hPair
              have h1 : (mFn args []).1 = res := congrArg Prod.fst hPair
              have h2 : (mFn args []).2 = tr' := congrArg Prod.snd hPair
              rw [← h1, ← h2]
              exact ⟨fuel xs, hRunN⟩
            bwd_trap := fun _ hM => nomatch hM } }
  post_ok := fun fd' xs _ res tr' hGet' hLen hReq hM => by
    rw [hGet] at hGet'; injection hGet' with hFdEq; subst hFdEq
    unfold modelOfTotal at hM
    injection hM with hOk
    injection hOk with hPair
    have h1 : (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).1 = res := congrArg Prod.fst hPair
    have h2 : (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).2 = tr' := congrArg Prod.snd hPair
    rw [← h1, ← h2]
    exact hPost xs hLen hReq

/-- Transport `core_eq_model_slice_u32` from a fixed pure `p0 : Prog (CoreD Wo0 X)` to
    `castCoreProg Wo0 Wo1 p0` for ANY world oracle `Wo1`! -/
theorem core_eq_model_slice_u32_castCoreProg_fuel {Wo0 Wo1 : Oracle} {X : Exts}
    (p0 : Prog (CoreD Wo0 X)) (fid : FunId) (fd : Fun (CoreD Wo0 X))
    (mFn : List Val → CoreTrace → List Val × CoreTrace)
    (req : List Val → CoreTrace → Prop)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop)
    (fuel : List UInt32 → Nat)
    (hGet : p0.funs.get fid = some fd)
    (hNoCalls : p0.funs.all (fun _ fd' => funHasNoCalls fd') = true)
    (hEval : ∀ xs : List UInt32, xs.length < W.W64.modulus →
      req [sliceU32ToVal xs, .Word .W64 xs.length] [] →
      run_fun p0 (fuel xs) fid [sliceU32ToVal xs, .Word .W64 xs.length] [] =
        some (.Ret (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).1
                   (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).2))
    (hPost : ∀ xs : List UInt32, xs.length < W.W64.modulus →
      req [sliceU32ToVal xs, .Word .W64 xs.length] [] →
      ens [sliceU32ToVal xs, .Word .W64 xs.length] []
        (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).1
        (mFn [sliceU32ToVal xs, .Word .W64 xs.length] []).2) :
    core_eq_model_slice_u32 (castCoreProg Wo0 Wo1 p0) fid (modelOfTotal mFn) req ens := by
  have hGet1 : (castCoreProg Wo0 Wo1 p0).funs.get fid = some (castCoreFun fd) := by
    unfold castCoreProg; rw [treeMapVals_get, hGet]; rfl
  have hNo1 : funHasNoCalls (castCoreFun (Wo2 := Wo1) fd) = true := by
    rw [funHasNoCalls_castCore]; exact funTree_all_of_get hNoCalls hGet
  apply core_eq_model_slice_u32_of_fuel (castCoreProg Wo0 Wo1 p0) fid (castCoreFun fd) mFn req ens fuel hGet1 hNo1
  · intro xs hLen hReq
    have hR0 := hEval xs hLen hReq
    have hCast := run_fun_castCoreProg (Wo1 := Wo0) (Wo2 := Wo1) p0 hNoCalls (fuel xs) fid
      [sliceU32ToVal xs, .Word .W64 xs.length] []
    rw [hR0] at hCast
    exact hCast.symm
  · exact hPost

/-- **Top-level Composition for Looped `&[u32]` Slice Functions (`top_fn_slice_u32_of_slice_model`)**:
    Composes `link_check`, `data_check`, `core_eq_model_slice_u32`, `PassChain`, and
    `SliceU32MachineBridge` into `fn_certified_slice_u32`. -/
theorem top_fn_slice_u32_of_slice_model (M : MachineSem) (I : Isa) {X : Exts}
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
      core_eq_model_slice_u32 (pCoreW w) fSpec.fid (fSpec.model w) fSpec.requiresPred fSpec.ensuresPred)
    (hCorePre : ∀ (w : ExeWorld) (args : List Val),
      w.keeps ext →
      args.length = fSpec.paramTys.length →
      fSpec.requiresPred args [] →
      progReq (pCoreW w) fSpec.fid args [])
    (hChain : ∀ w : ExeWorld, w.keeps ext →
      PassChain ifaces (pCoreW w) (bytes_prog I (pPhys w) img witnesses))
    (hBridge : SliceU32MachineBridge M I img ext syscallExts witnesses ifaces pPhys fSpec.fid sym fSpec) :
    fn_certified_slice_u32 M I.conv img sym ext.layouts ext.numTys ext fSpec := by
  have _hLinkSound := link_sound img fixupMap relocs objSlices placements hLink
  have hDataSound := data_sound img fixupMap ext.layouts ext.numTys roAddrs fnAddrs consts hData
  have hWfLayouts : wf_layout ext.layouts ext.numTys = true := hDataSound.1
  rcases hSymPlacement with ⟨fp, hFpMem, _hFpFid, hFpSym⟩
  unfold link_check at hLink
  simp only [Bool.and_eq_true] at hLink
  have hOnePlace := checkPlacementsSorted_mem_a64 hLink.2 fp hFpMem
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
    intro w slide s0 ptr xs hKeeps hSEntry hReqPred n
    let args : List Val := [sliceU32ToVal xs, .Word .W64 xs.length]
    dsimp only
    rcases hBridge.iface_lookup with ⟨fi, hIfGet, _hExp, _hAbi0, hFiArity, hPreClauses⟩
    have hRef := PassChain.sound (hChain w hKeeps)
    have hEqModel := hCoreEq w hKeeps
    rcases hEqModel.fun_exists with ⟨fd, hGetFd⟩
    have hArgsLen : args.length = fSpec.paramTys.length := by simp [args, hSEntry.arity_eq]
    have hLenLt : xs.length < W.W64.modulus := by have := hSEntry.slice_loaded.1; omega
    have hProgReq := hCorePre w args hKeeps hArgsLen hReqPred
    have hLink := hEqModel.links fd xs hGetFd hLenLt hReqPred
    have hSafeCore : safe_req (pCoreW w) fSpec.fid args [] :=
      (safe_req_iff (pCoreW w) fSpec.fid args []).mpr
        ⟨hProgReq, fun k => (hLink.fwd k).not_stuck, fun k => (hLink.fwd k).subcalls_safe⟩
    have hArgsFiLen : args.length = fi.arity := by rw [hFiArity]; exact hArgsLen
    have hEvalPre : evalPreClauses fi.preClauses args [] := hPreClauses args hArgsFiLen hReqPred
    have hStep := hBridge.step_reflect w slide s0 ptr xs fi sinfo cseg n
      hKeeps hIfGet hSymGet hSegSinfo hSEntry hReqPred
    dsimp only at hStep
    rcases hStep with ⟨bArgs, bSt, kb, hEntryB, hRunStuckB⟩ | hStep
    · have hInitRel : (iface_rel_prog (A := CoreD w.toOracle X) (B := BytesD I) ifaces).init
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
      exact False.elim (hNotStuckCore hRunCore)
    · cases hSt : (run_exe M img s0 w n).status with
      | Running => trivial
      | Exhausted => rw [hSt] at hStep; exact hStep
      | Fault => rw [hSt] at hStep; exact hStep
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
          rcases (hLink.fwd mc).fwd_ret rA ct hRunCore with ⟨km, hModelOk⟩
          have hEns := hEqModel.post_ok fd xs km rA ct hGetFd hLenLt hReqPred hModelOk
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
          rcases (hLink.fwd mc).fwd_ret rA ct hRunCore with ⟨km, hModelOk⟩
          have hEns := hEqModel.post_ok fd xs km rA ct hGetFd hLenLt hReqPred hModelOk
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
          rcases (hLink.fwd mc).fwd_trap tc hRunCore with ⟨km, hModelTrap⟩
          exact ⟨tc, km, hResSite, hModelTrap⟩

/-- **Top-level Composition for Looped `&[u32]` Slice Functions (`top_fn_slice_u32`)**:
    Composes `link_check`, `data_check`, `core_eq_model`, `PassChain`, and `SliceU32MachineBridge`
    into `fn_certified_slice_u32` (exact counterpart of `Pcb.top_fn`!). -/
theorem top_fn_slice_u32 (M : MachineSem) (I : Isa) {X : Exts}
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
    (hBridge : SliceU32MachineBridge M I img ext syscallExts witnesses ifaces pPhys fSpec.fid sym fSpec)
    (hParamLen : fSpec.paramTys.length = 2 := by rfl) :
    fn_certified_slice_u32 M I.conv img sym ext.layouts ext.numTys ext fSpec := by
  apply top_fn_slice_u32_of_slice_model M I img fixupMap relocs objSlices placements
    roAddrs fnAddrs consts ext syscallExts ifaces witnesses pCoreW pPhys sym fSpec
    hLink hData hSymPlacement ?_ hCorePre hChain hBridge
  intro w hKeeps
  have hM := hCoreEq w hKeeps
  refine
    { fun_exists := hM.fun_exists
      links := fun fd xs hGet _ hReq =>
        hM.links fd [sliceU32ToVal xs, .Word .W64 xs.length] [] hGet
          (by rw [hCoreArity w fd hKeeps hGet, hParamLen]; rfl)
          (hCorePre w _ hKeeps (by rw [hParamLen]; rfl) hReq)
      post_ok := fun fd xs k r t' hGet _ hReq hOk =>
        hM.post_ok fd [sliceU32ToVal xs, .Word .W64 xs.length] [] k r t' hGet
          (by rw [hCoreArity w fd hKeeps hGet, hParamLen]; rfl)
          (hCorePre w _ hKeeps (by rw [hParamLen]; rfl) hReq)
          hOk }

/-- **General, Verified Looped `&[u32]` Slice Bridge Theorem (`a64_slice_u32_bridge`)**:
    For ANY looped `&[u32]` slice-reading A64 function passing `a64BridgeCheckSliceU32 fdPhys img layW bw = true`,
    establishes `SliceU32MachineBridge a64MachineSem (a64Isa Wo X) ...` once and for all! -/
theorem a64_slice_u32_bridge {Wo : Oracle} {X : Exts}
    (img : Image) (ext : Contracts) (syscallExts : Tree ExternId UInt64)
    (witnesses : Tree FunId LayoutWitness) (ifaces : Tree FunId MachIface)
    (pPhys : ExeWorld → Prog (A64PhysD Wo X))
    (fid : FunId) (sym : SymId) (fSpec : ExportSpec)
    (fdPhys : Fun (A64PhysD Wo X)) (fi : MachIface) (layW : LayoutWitness)
    (bw : A64BridgeWitness)
    (hGetIf : ifaces.get fid = some fi)
    (hGetW : witnesses.get fid = some layW)
    (hGetPhys : ∀ w, w.keeps ext → (pPhys w).funs.get fid = some fdPhys)
    (hMeta :
      (fi.exported && Nat.beq fi.abiId.toNat 0 && Nat.beq fi.arity 2 &&
       Nat.beq fSpec.paramTys.length 2 && fSpec.retTy.isSome &&
       match img.syms.get sym with
       | some si => Nat.beq si.segIdx layW.segIdx && Nat.beq si.off layW.codeOff
       | none => false) = true)
    (hPre : ∀ args, args.length = fi.arity → fSpec.requiresPred args [] →
      evalPreClauses fi.preClauses args [])
    (hEntryParams :
      match fdPhys.blocks.getNat fdPhys.entry with
      | some blk => blk.params = [.Slice, .Word .W64]
      | none => False)
    (hBridgeChk : a64BridgeCheckSliceU32 fdPhys img layW bw = true) :
    SliceU32MachineBridge a64MachineSem (a64Isa Wo X) img ext syscallExts witnesses ifaces pPhys fid sym fSpec := by
  simp only [Bool.and_eq_true] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨hExp, hAbiB⟩, hFiAr2B⟩, hSpecAr2B⟩, hRetSome⟩, hSymMeta⟩
  have hAbi0 : fi.abiId = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hAbiB))
  have hFiAr2 : fi.arity = 2 := Nat.eq_of_beq_eq_true hFiAr2B
  have hSpecAr2 : fSpec.paramTys.length = 2 := Nat.eq_of_beq_eq_true hSpecAr2B
  have hFiArity : fi.arity = fSpec.paramTys.length := by omega
  unfold a64BridgeCheckSliceU32 a64BridgeCheckWith at hBridgeChk
  cases hSegLay : img.segments.get layW.segIdx with
  | none => rw [hSegLay] at hBridgeChk; nomatch hBridgeChk
  | some cseg0 =>
    rw [hSegLay] at hBridgeChk; dsimp only at hBridgeChk
    simp only [Bool.and_eq_true] at hBridgeChk
    rcases hBridgeChk with ⟨⟨⟨_hPermRX, _hArLe8B⟩, hEntryChk⟩, hBlksOk⟩
    cases hEntryOff : layW.blkOffsets.get fdPhys.entry with
    | none => rw [hEntryOff] at hEntryChk; nomatch hEntryChk
    | some entryOff =>
    cases hEntryBlk : fdPhys.blocks.getNat fdPhys.entry with
    | none => rw [hEntryOff, hEntryBlk] at hEntryChk; nomatch hEntryChk
    | some entryBlk =>
    cases hEntryRegs : bw.blockParamRegs.getNat fdPhys.entry with
    | none => rw [hEntryOff, hEntryBlk, hEntryRegs] at hEntryChk; nomatch hEntryChk
    | some entryRegs =>
      rw [hEntryOff, hEntryBlk, hEntryRegs] at hEntryChk; dsimp only at hEntryChk
      simp only [Bool.and_eq_true] at hEntryChk
      rcases hEntryChk with ⟨⟨hOff0B, hArBlkB⟩, hRegsTakeB⟩
      have hOff0 : entryOff = 0 := Nat.eq_of_beq_eq_true hOff0B; subst hOff0
      have hArBlk : fdPhys.arity = entryBlk.params.length := Nat.eq_of_beq_eq_true hArBlkB
      have hRegsTake : entryRegs = a64Conv.argRegs.take fdPhys.arity := of_decide_eq_true hRegsTakeB
      rw [hEntryBlk] at hEntryParams
      have hAr2 : fdPhys.arity = 2 := by rw [hArBlk, hEntryParams]; rfl
      have hRegs01 : entryRegs = [0, 1] := by rw [hRegsTake, hAr2]; rfl
      refine
        { iface_lookup := ⟨fi, hGetIf, hExp, hAbi0, hFiArity, hPre⟩
          step_reflect := ?_ }
      intro w slide s0 ptr xs fi' sinfo cseg n hKeeps hIf' hSym' hSeg' hSEntry hReqPred
      rw [hGetIf] at hIf'; injection hIf' with hFiEq; subst hFiEq
      rw [hSym'] at hSymMeta; simp only [Bool.and_eq_true] at hSymMeta
      have hSegIdxEq : sinfo.segIdx = layW.segIdx := Nat.eq_of_beq_eq_true hSymMeta.1
      have hOffEq : sinfo.off = layW.codeOff := Nat.eq_of_beq_eq_true hSymMeta.2
      rw [hSegIdxEq, hSegLay] at hSeg'; injection hSeg' with hCsegEq; subst hCsegEq
      let args : List Val := [sliceU32ToVal xs, .Word .W64 xs.length]
      have hArgsFiLen : args.length = fi.arity := by simp [args, hFiAr2]
      have hValsTy : valsMatchRegTys entryBlk.params args := by
        rw [hEntryParams]; exact ⟨trivial, rfl, trivial⟩
      have hLenLt64 : xs.length < W.W64.modulus := by have := hSEntry.slice_loaded.1; omega
      have hNoGDisj : xs.length = 0 ∨ s0.guardLen = 0 ∨
          ptr + 4 * xs.length ≤ s0.guardBase ∨ s0.guardBase + s0.guardLen ≤ ptr := by
        have hG := hSEntry.slice_no_guard
        unfold exeInGuard at hG
        by_cases hLen0 : xs.length = 0
        · exact Or.inl hLen0
        · by_cases hGL0 : s0.guardLen = 0
          · exact Or.inr (Or.inl hGL0)
          · have h1 : natBlt 0 (4 * xs.length) = true := natBlt_eq_true.mpr (by omega)
            have h2 : natBlt 0 s0.guardLen = true := natBlt_eq_true.mpr (by omega)
            rw [h1, h2] at hG
            simp only [Bool.true_and, Bool.and_eq_false_iff, natBlt_eq_false] at hG
            rcases hG with hGe | hLe
            · exact Or.inr (Or.inr (Or.inr (by omega)))
            · exact Or.inr (Or.inr (Or.inl (by omega)))
      have hEntryPR : paramsInRegsMem true s0.mem s0.guardBase s0.guardLen entryRegs args s0.regs := by
        rw [hRegs01]
        refine ⟨⟨rfl, ptr, xs, hSEntry.ptr_in_x0, rfl, hSEntry.slice_loaded, hNoGDisj⟩, ?_, trivial⟩
        refine ⟨?_, fun _ => hLenLt64⟩
        rw [Nat.mod_eq_of_lt hLenLt64]
        exact hSEntry.len_in_x1
      let q := bytes_prog (a64Isa Wo X) (pPhys w) img witnesses
      have hGetQ : q.funs.get fid = some (bytes_fun (a64Isa Wo X) fdPhys img layW) :=
        a64Bytes_get_funs (pPhys w) img witnesses fid fdPhys layW (hGetPhys w hKeeps) hGetW
      have hPc0 : s0.pc = cseg0.vaddr + slide.byteOffset img + (layW.codeOff + 0) := by
        rw [hSEntry.pc_at_entry, hOffEq]; omega
      have hLr0 : s0.regs.get A64_LR = some 0 := hSEntry.lr_sentinel
      have hEntryRepr : (bytesDialectBoundary (a64Isa Wo X)).entryRepr fi fid args (A64PhysSt.ofTrace []) args [] :=
        ⟨rfl, rfl, hArgsFiLen, hPre args hArgsFiLen hReqPred⟩
      have hArB : Nat.beq args.length (bytes_fun (a64Isa Wo X) fdPhys img layW).arity = true := by
        simp [bytes_fun, args, hAr2]
      have hSim := a64Bridge_sim_block true img w s0 cseg0 (slide.byteOffset img)
        fdPhys layW bw q fid hSEntry.rx_loaded hLr0 hGetQ hSegLay hBlksOk
        n n (Nat.le_refl n) fdPhys.entry entryBlk 0 entryRegs args s0
        hEntryBlk hEntryOff hEntryRegs hValsTy hEntryPR
        hSEntry.status_running hPc0 rfl rfl hSEntry.trace_empty rfl rfl (fun _ _ => rfl)
      dsimp only at hSim ⊢
      rcases hSim with hStill | ⟨_, kb, hStuckBlk⟩ | ⟨hRetSt, hSpEq, hMemEq, hTrEq, hCsEq, retV, kb, hRunBlk, hRetReg⟩
      · exact Or.inr (by rw [hStill]; trivial)
      · refine Or.inl ⟨args, A64PhysSt.ofTrace [], kb + 1, hEntryRepr, ?_⟩
        cases kb with
        | zero => nomatch hStuckBlk
        | succ kb' =>
          exact (a64Bytes_run_fun_some q (kb' + 1) fid (bytes_fun (a64Isa Wo X) fdPhys img layW)
            args (A64PhysSt.ofTrace []) hGetQ hArB).trans
            (run_block_mono q (Nat.le_succ _) fid fdPhys.entry args (A64PhysSt.ofTrace []) hStuckBlk)
      · refine Or.inr ?_
        rw [hRetSt]
        have hRunFun : run_fun q (kb + 1) fid args (A64PhysSt.ofTrace []) =
            some (.Ret [retV] (A64PhysSt.ofTrace [])) := by
          cases kb with
          | zero => nomatch hRunBlk
          | succ kb' =>
            exact (a64Bytes_run_fun_some q (kb' + 1) fid (bytes_fun (a64Isa Wo X) fdPhys img layW)
              args (A64PhysSt.ofTrace []) hGetQ hArB).trans
              (run_block_mono q (Nat.le_succ _) fid fdPhys.entry args (A64PhysSt.ofTrace []) hRunBlk)
        refine ⟨args, A64PhysSt.ofTrace [], [retV], A64PhysSt.ofTrace [], kb + 1, hEntryRepr, hRunFun, ?_⟩
        intro absRet ct hRetRepr
        rcases hRetRepr with ⟨hEqRet, hEqSt, _⟩
        subst hEqRet
        have hCtNil : ct = [] := (congrArg A64PhysSt.trace hEqSt).symm
        subst hCtNil
        refine ⟨?_, ?_⟩
        · exact
            { sp_preserved := hSpEq
              calleeSaved_preserved := hCsEq
              frame_preserved := fun addr _ => by rw [hMemEq]
              ret_arity_ok := by
                cases hRT : fSpec.retTy with
                | none => rw [hRT] at hRetSome; nomatch hRetSome
                | some _ => rfl
              ret_placed := hRetReg }
        · rw [hTrEq]; exact .nil

/-- Human-readable typed end-to-end correctness theorem for a `&[u32]` slice-reading A64
    function `symName` in `nimg` (`x0 = ptr`, `x1 = xs.length`, returning `UInt64` in `x0`). -/
def AsmFnSliceU32 (M : Pcb.MachineSem) (nimg : NamedImage) (symName : String)
    («requires» : List UInt32 → Prop)
    («ensures»  : List UInt32 → UInt64 → Prop) : Prop :=
  ∃ (sym : Pcb.SymId) (sinfo : Pcb.Symbol) (cseg : Pcb.Segment),
    nimg.symNames symName = some sym ∧
    nimg.image.syms.get sym = some sinfo ∧
    sinfo.defined = true ∧
    sinfo.isCode = true ∧
    nimg.image.segments.get sinfo.segIdx = some cseg ∧
    cseg.perm = .RX ∧
    ∀ (w : Pcb.ExeWorld) (slide : Pcb.Slide) (s0 : Pcb.ExeState)
      (ptr : Nat) (xs : List UInt32),
      s0.status = .Running →
      s0.trace = [] →
      s0.pc = cseg.vaddr + sinfo.off + slide.byteOffset nimg.image →
      s0.sp % 16 = 0 →
      s0.regs.get 0 = some ptr →
      s0.regs.get 1 = some xs.length →
      s0.regs.get 30 = some 0 →
      sliceU32Loaded s0.mem ptr xs →
      exeInGuard s0 ptr (4 * xs.length) = false →
      Pcb.rxSegmentLoaded s0.mem cseg (slide.byteOffset nimg.image) →
      «requires» xs →
      ∀ n : Nat,
        let s := Pcb.run_exe M nimg.image s0 w n
        match s.status with
        | .Running => True
        | .Exhausted => False
        | .Fault => False
        | .Trapped _ _ _ => False
        | .Exited _ => False
        | .Returned =>
          s.sp = s0.sp ∧
          (∀ r, r ∈ a64Conv.calleeSaved → s.regs.get r = s0.regs.get r) ∧
          (∀ addr, addr ≥ s0.sp → s.mem.get addr = s0.mem.get addr) ∧
          ∃ r : UInt64,
            s.regs.get 0 = some r.toNat ∧
            «ensures» xs r

/-- **Typed End-to-End Wrapper Theorem for `&[u32]` Slice Functions (`asmFnSliceU32_of_fn_certified`)**:
    Converts `fn_certified_slice_u32 A64 a64Conv ...` into the clean, world-independent,
    zero-hypothesis `AsmFnSliceU32 A64 nimg symName req ens` statement! -/
theorem asmFnSliceU32_of_fn_certified
    (nimg : NamedImage) (symName : String) (sym : SymId)
    (ext : Contracts) (fSpec : ExportSpec)
    (req : List UInt32 → Prop)
    (ens : List UInt32 → UInt64 → Prop)
    (hSymName : nimg.symNames symName = some sym)
    (hParamLen : fSpec.paramTys.length = 2)
    (hNoThreads : ext.allowsThreads = false)
    (hFresh : ext.imports.all (fun _ ic => !ic.returnsToken || ic.hasFreshness) = true)
    (hNoExhaust : ¬ Pcb.natInfGt fSpec.frameNeed (Pcb.stack_size nimg.image))
    (hReqConv : ∀ xs : List UInt32, xs.length < W.W64.modulus → req xs →
      fSpec.requiresPred [sliceU32ToVal xs, .Word .W64 xs.length] [])
    (hNoTrap : ∀ (w : ExeWorld) (xs : List UInt32) (k : Nat) (tc : TrapCode),
      w.keeps ext → xs.length < W.W64.modulus → req xs →
      fSpec.model w [sliceU32ToVal xs, .Word .W64 xs.length] [] k ≠ some (.trap tc))
    (hEnsConv : ∀ (xs : List UInt32) (retVals : List Val) (ct : CoreTrace),
      xs.length < W.W64.modulus → req xs →
      fSpec.ensuresPred [sliceU32ToVal xs, .Word .W64 xs.length] [] retVals ct →
      ∃ r : UInt64, retVals = [.Word .W64 r.toNat] ∧ ens xs r)
    (hCert : fn_certified_slice_u32 A64 a64Conv nimg.image sym ext.layouts ext.numTys ext fSpec) :
    AsmFnSliceU32 A64 nimg symName req ens := by
  rcases hCert with ⟨hWfLayout, sinfo, hSym, hDef, hIsCode, cseg, hSeg, hPerm, hRunCert⟩
  have hSat : Pcb.ext_satisfiable ext :=
    ext_satisfiable_of_answers ext { answer := fun _ _ _ => [] } (fun _ => True)
      hNoThreads hWfLayout hFresh trivial
  rcases hSat with ⟨w0, hW0Keeps⟩
  refine ⟨sym, sinfo, cseg, hSymName, hSym, hDef, hIsCode, hSeg, hPerm, ?_⟩
  intro w slide s0 ptr xs hRun0 hTr0 hPc0 hSp16 hX0 hX1 hLr0 hSlice hNoG hRx hReq n
  have hLenLt : xs.length < W.W64.modulus := by have := hSlice.1; omega
  have hSEntry : SliceU32EntryOk a64Conv ext.layouts ext.numTys fSpec (slide.byteOffset nimg.image) cseg sinfo.off s0 ptr xs :=
    { status_running := hRun0
      trace_empty := hTr0
      pc_at_entry := hPc0
      sp_aligned := hSp16
      arity_eq := hParamLen
      wf_layouts := hWfLayout
      ptr_in_x0 := hX0
      len_in_x1 := hX1
      slice_loaded := hSlice
      slice_no_guard := hNoG
      rx_loaded := hRx
      lr_sentinel := hLr0 }
  have hStep := hRunCert w0 slide s0 ptr xs hW0Keeps hSEntry (hReqConv xs hLenLt hReq) n
  have hIndep : run_exe A64 nimg.image s0 w n = run_exe A64 nimg.image s0 w0 n :=
    run_exe_a64_world_indep nimg.image nimg.image s0 w w0 n
  dsimp only
  rw [hIndep]
  dsimp only at hStep
  cases hSt : (run_exe A64 nimg.image s0 w0 n).status with
  | Running => trivial
  | Exhausted =>
    rw [hSt] at hStep
    exact hNoExhaust hStep
  | Fault =>
    rw [hSt] at hStep
    exact hStep
  | Trapped pc imm16 x0 =>
    rw [hSt] at hStep
    rcases hStep with ⟨tc, k, _, hTrapM⟩
    exact hNoTrap w0 xs k tc hW0Keeps hLenLt hReq hTrapM
  | Exited retByte =>
    rw [hSt] at hStep
    rcases hStep with ⟨retVals, ct, _, _, _, hEns, hEx⟩
    rcases hEnsConv xs retVals ct hLenLt hReq hEns with ⟨r, hEqW64, _⟩
    rw [hEqW64] at hEx
    rcases hEx with hW8 | ⟨_, hUnit⟩
    · nomatch hW8
    · nomatch hUnit
  | Returned =>
    rw [hSt] at hStep
    rcases hStep with ⟨retVals, ct, _, hCRet, _, hEns⟩
    rcases hEnsConv xs retVals ct hLenLt hReq hEns with ⟨r, hEqW64, hEnsR⟩
    have hRet0 : (run_exe A64 nimg.image s0 w0 n).regs.get 0 = some r.toNat := by
      have hp := hCRet.ret_placed
      rw [hEqW64] at hp
      dsimp only [a64Conv, retInRegs] at hp
      rw [uint64_toNat_mod_w64 r] at hp
      exact hp
    exact ⟨hCRet.sp_preserved, hCRet.calleeSaved_preserved, hCRet.frame_preserved, r, hRet0, hEnsR⟩

end
end Machine
