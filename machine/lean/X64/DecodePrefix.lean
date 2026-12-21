/- The decoder looks no further than the instruction it returns: bytes after a window it
   accepts do not change the result. The machine fetches up to 15 bytes while they are
   executable, so this lets a function's code be decoded whatever follows it in memory. -/
import machine.lean.X64.Decode

namespace X64

theorem cond_some {α : Type} {c : Bool} {a a' b b' : Option α} {r : α} (h : cond c a b = some r)
    (ha : a = some r → a' = some r) (hb : b = some r → b' = some r) : cond c a' b' = some r := by
  cases c
  · exact hb h
  · exact ha h

theorem leN_append (x : List Nat) : ∀ (n : Nat) (bs rest : List Nat) (v : Nat),
    leN n bs = some (v, rest) → leN n (bs ++ x) = some (v, rest ++ x) := by
  intro n
  induction n with
  | zero =>
    intro bs rest v h
    simp only [leN, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]⟩
  | succ n ih =>
    intro bs rest v h
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [leN, List.cons_append] at h ⊢
      cases hr : leN n bs with
      | none => rw [hr] at h; cases h
      | some q =>
        obtain ⟨w, rr⟩ := q
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [ih _ _ _ hr]
        simp only [h.1, h.2]

theorem decRR_append (x : List Nat) {rex : Nat} {bs : List Nat} {r} (h : decRR rex bs = some r) :
    decRR rex (bs ++ x) = some r := by
  cases bs with
  | nil => cases h
  | cons m bs => exact h

theorem decExt_append (x : List Nat) {rex : Nat} {bs : List Nat} {r} (h : decExt rex bs = some r) :
    decExt rex (bs ++ x) = some r := by
  cases bs with
  | nil => cases h
  | cons m bs => exact h

theorem decDisp_append (x : List Nat) {md rm : Nat} {bs : List Nat} {r}
    (h : decDisp md rm bs = some r) : decDisp md rm (bs ++ x) = some r := by
  rcases md with _ | _ | _ | md
  · exact h
  · cases bs with
    | nil => cases h
    | cons d bs => exact h
  · simp only [decDisp] at h ⊢
    cases hl : leN 4 bs with
    | none => rw [hl] at h; cases h
    | some q =>
      obtain ⟨d, rest⟩ := q
      rw [hl] at h
      rw [leN_append x 4 bs rest d hl]
      exact h
  · cases h

theorem decMem_append (x : List Nat) {rex : Nat} {bs : List Nat} {r} (h : decMem rex bs = some r) :
    decMem rex (bs ++ x) = some r := by
  cases bs with
  | nil => cases h
  | cons m bs =>
    simp only [decMem, List.cons_append] at h ⊢
    refine cond_some h (fun h => h) (fun h => cond_some h (fun h => ?_) (fun h => ?_))
    · cases bs with
      | nil => cases h
      | cons s bs =>
        simp only [List.cons_append] at h ⊢
        refine cond_some h (fun h => ?_) (fun h => h)
        cases hd : decDisp (m / 64) (m % 8) bs with
        | none => rw [hd] at h; cases h
        | some q => rw [hd] at h; rw [decDisp_append x hd]; exact h
    · cases hd : decDisp (m / 64) (m % 8) bs with
      | none => rw [hd] at h; cases h
      | some q => rw [hd] at h; rw [decDisp_append x hd]; exact h

theorem decLea_append (x : List Nat) {rex : Nat} {bs : List Nat} {r} (h : decLea rex bs = some r) :
    decLea rex (bs ++ x) = some r := by
  cases bs with
  | nil => cases h
  | cons m bs =>
    simp only [decLea, List.cons_append] at h ⊢
    refine cond_some h (fun h => h) (fun h => cond_some h (fun h => ?_) (fun h => ?_))
    · refine cond_some h (fun h => ?_) (fun h => h)
      cases hl : leN 4 bs with
      | none => rw [hl] at h; cases h
      | some q =>
        obtain ⟨d, rest⟩ := q
        rw [hl] at h
        rw [leN_append x 4 bs rest d hl]
        exact h
    · refine cond_some h (fun h => ?_) (fun h => h)
      cases bs with
      | nil => cases h
      | cons s bs =>
        simp only [List.cons_append] at h ⊢
        refine cond_some h (fun h => h) (fun h => ?_)
        cases hd : decDisp (m / 64) (s % 8) bs with
        | none => rw [hd] at h; cases h
        | some q => rw [hd] at h; rw [decDisp_append x hd]; exact h

/-- A match on `leN 4` that succeeded succeeds in the same way with more bytes. -/
theorem onLeN_append {α : Type} (x : List Nat) (n : Nat) {bs : List Nat}
    {f : Nat → Option α} {r : α}
    (h : (match leN n bs with | some (v, _) => f v | none => none) = some r) :
    (match leN n (bs ++ x) with | some (v, _) => f v | none => none) = some r := by
  cases hl : leN n bs with
  | none => rw [hl] at h; cases h
  | some q =>
    obtain ⟨v, rest⟩ := q
    rw [hl] at h
    rw [leN_append x n bs rest v hl]
    exact h

theorem dec0F_append (x : List Nat) {rex : Nat} {bs : List Nat} {r} (h : dec0F rex bs = some r) :
    dec0F rex (bs ++ x) = some r := by
  cases bs with
  | nil => cases h
  | cons op bs =>
    simp only [dec0F, List.cons_append] at h ⊢
    refine cond_some h (fun h => h) (fun h => ?_)
    refine cond_some h (fun h => h) (fun h => ?_)
    refine cond_some h (fun h => ?_) (fun h => ?_)
    · refine cond_some h (fun h => h) (fun h => ?_)
      exact onLeN_append x 4 (f := fun d => some (Instr.jcc (op - 0x80) (imm32s d), 6)) h
    · -- the rest looks at one ModRM byte at most
      cases bs with
      | nil =>
        refine cond_some h (fun h => ?_) (fun h => ?_)
        · cases h
        refine cond_some h (fun h => by cases h) (fun h => ?_)
        refine cond_some h (fun h => by cases h) (fun h => ?_)
        refine cond_some h (fun h => by cases h) (fun h => ?_)
        refine cond_some h (fun h => ?_) (fun h => by cases h)
        refine cond_some h (fun h => h) (fun h => by cases h)
      | cons m bs => exact h

theorem decOp_append (x : List Nat) {rex : Nat} {bs : List Nat} {r} (h : decOp rex bs = some r) :
    decOp rex (bs ++ x) = some r := by
  cases bs with
  | nil => cases h
  | cons op bs =>
    have alu : ∀ (o : AluOp) (bs : List Nat),
        (match decRR rex bs with
          | some (reg, rm) => some (Instr.aluRR o (wsz rex) rm reg, 2)
          | none => none) = some r →
        (match decRR rex (bs ++ x) with
          | some (reg, rm) => some (Instr.aluRR o (wsz rex) rm reg, 2)
          | none => none) = some r := by
      intro o bs h
      cases bs with
      | nil => cases h
      | cons m bs => exact h
    simp only [decOp, List.cons_append] at h ⊢
    refine cond_some h (alu .add bs) (fun h => ?_)
    refine cond_some h (alu .or_ bs) (fun h => ?_)
    refine cond_some h (alu .and_ bs) (fun h => ?_)
    refine cond_some h (alu .sub bs) (fun h => ?_)
    refine cond_some h (alu .xor bs) (fun h => ?_)
    refine cond_some h (alu .cmp bs) (fun h => ?_)
    refine cond_some h (alu .test_ bs) (fun h => ?_)
    refine cond_some h (fun h => ?mov89) (fun h => ?_); rotate_left
    refine cond_some h (fun h => ?mov8B) (fun h => ?_); rotate_left
    refine cond_some h (fun h => ?mov8) (fun h => ?_); rotate_left
    refine cond_some h (decLea_append x) (fun h => ?_)
    refine cond_some h (fun h => ?op83) (fun h => ?_); rotate_left
    refine cond_some h (fun h => ?op81) (fun h => ?_); rotate_left
    refine cond_some h (dec0F_append x) (fun h => ?_)
    refine cond_some h (fun h => h) (fun h => ?_)
    refine cond_some h (fun h => ?jcc8) (fun h => ?_); rotate_left
    refine cond_some h (fun h => h) (fun h => ?_)
    refine cond_some h (fun h => h) (fun h => ?_)
    refine cond_some h (fun h => ?movRI) (fun h => ?_); rotate_left
    refine cond_some h (fun h => ?shiftI) (fun h => ?_); rotate_left
    refine cond_some h (fun h => ?shiftCl) (fun h => ?_); rotate_left
    refine cond_some h (fun h => h) (fun h => ?_)
    refine cond_some h (fun h => ?callJmp) (fun h => ?_); rotate_left
    refine cond_some h (fun h => ?opF7) (fun h => ?_); rotate_left
    refine cond_some h (fun h => ?opFF) (fun h => h)
    case mov89 =>
      cases bs with
      | nil => cases h
      | cons m bs =>
        simp only [List.cons_append] at h ⊢
        cases hr : decRR rex (m :: bs) with
        | some q =>
          rw [hr] at h
          have hr' : decRR rex (m :: (bs ++ x)) = some q := hr
          rw [hr']; exact h
        | none =>
          rw [hr] at h
          have hr' : decRR rex (m :: (bs ++ x)) = none := hr
          rw [hr']
          simp only at h ⊢
          cases hm : decMem rex (m :: bs) with
          | none => rw [hm] at h; cases h
          | some q =>
            rw [hm] at h
            have hm' : decMem rex (m :: (bs ++ x)) = some q := decMem_append x hm
            rw [hm']; exact h
    case mov8B =>
      cases hm : decMem rex bs with
      | none => rw [hm] at h; cases h
      | some q => rw [hm] at h; rw [decMem_append x hm]; exact h
    case mov8 =>
      cases hm : decMem rex bs with
      | none => rw [hm] at h; cases h
      | some q => rw [hm] at h; rw [decMem_append x hm]; exact h
    case op83 =>
      cases bs with
      | nil => cases h
      | cons m bs =>
        simp only [List.cons_append] at h ⊢
        cases he : decExt rex (m :: bs) with
        | some q =>
          obtain ⟨ext, rm⟩ := q
          rw [he] at h
          have he' : decExt rex (m :: (bs ++ x)) = some (ext, rm) := he
          rw [he']
          simp only at h ⊢
          cases bs with
          | nil => cases ha : aluExt ext <;> rw [ha] at h <;> cases h
          | cons i bs => cases ha : aluExt ext <;> rw [ha] at h <;> exact h
        | none =>
          rw [he] at h
          have he' : decExt rex (m :: (bs ++ x)) = none := he
          rw [he']
          simp only at h ⊢
          -- the stack probe: `83 0C 24 00`
          rcases bs with _ | ⟨s, _ | ⟨i, tl⟩⟩
          · simp at h
          · simp at h
          · by_cases hm : m = 0x0C
            · by_cases hs : s = 0x24
              · by_cases hi : i = 0x00
                · subst hm hs hi
                  simpa only [List.cons_append] using h
                · simp [hi] at h
              · simp [hs] at h
            · simp [hm] at h
    case op81 =>
      cases bs with
      | nil => cases h
      | cons m bs =>
        simp only [List.cons_append] at h ⊢
        cases he : decExt rex (m :: bs) with
        | none => rw [he] at h; cases h
        | some q =>
          obtain ⟨ext, rm⟩ := q
          rw [he] at h
          have he' : decExt rex (m :: (bs ++ x)) = some (ext, rm) := he
          rw [he']
          simp only at h ⊢
          cases ha : aluExt ext with
          | none => rw [ha] at h; cases h
          | some o =>
            rw [ha] at h
            cases hl : leN 4 bs with
            | none => rw [hl] at h; cases h
            | some q =>
              obtain ⟨v, rest⟩ := q
              rw [hl] at h
              rw [leN_append x 4 bs rest v hl]
              exact h
    case jcc8 =>
      cases bs with
      | nil => cases h
      | cons d bs => exact h
    case movRI =>
      refine cond_some h (fun h => ?_) (fun h => h)
      refine cond_some h (fun h => ?_) (fun h => ?_)
      · exact onLeN_append x 8
          (f := fun v => some (Instr.movRI .s64 (op - 0xB8 + 8 * rexB rex) v, 9)) h
      · exact onLeN_append x 4
          (f := fun v => some (Instr.movRI .s32 (op - 0xB8 + 8 * rexB rex) v, 5)) h
    case shiftI =>
      cases bs with
      | nil => cases h
      | cons m bs =>
        simp only [List.cons_append] at h ⊢
        cases he : decExt rex (m :: bs) with
        | none => rw [he] at h; cases h
        | some q =>
          rw [he] at h
          have he' : decExt rex (m :: (bs ++ x)) = some q := he
          rw [he']
          cases bs with
          | nil => cases h
          | cons c bs => exact h
    case shiftCl =>
      cases bs with
      | nil => cases h
      | cons m bs => exact h
    case callJmp =>
      refine cond_some h (fun h => h) (fun h => ?_)
      exact onLeN_append x 4 (f := fun d =>
        bif Nat.beq op 0xE8 then some (Instr.call (imm32s d), 5) else some (Instr.jmp (imm32s d), 5)) h
    case opF7 =>
      cases bs with
      | nil => cases h
      | cons m bs => exact h
    case opFF =>
      cases bs with
      | nil => cases h
      | cons m bs => exact h

theorem splitRex_append (x : List Nat) {bs : List Nat} (h : bs ≠ []) :
    splitRex (bs ++ x) = ((splitRex bs).1, (splitRex bs).2 ++ x) := by
  cases bs with
  | nil => exact absurd rfl h
  | cons b t =>
    simp only [splitRex, List.cons_append]
    cases (Nat.ble 0x40 b && Nat.ble b 0x4F) <;> rfl

theorem decF2_append (x : List Nat) {bs : List Nat} {r} (h : decF2 bs = some r) :
    decF2 (bs ++ x) = some r := by
  have hne : bs ≠ [] := by
    intro e; subst e; simp [decF2, splitRex] at h
  unfold decF2 at h ⊢
  rw [splitRex_append x hne]
  generalize splitRex bs = p at h ⊢
  obtain ⟨rex, rest⟩ := p
  simp only at h ⊢
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨op, m⟩⟩⟩
  · cases h
  · simp at h
  · simp at h
  · by_cases ha : a = 0x0F
    · by_cases hb : b = 0x38
      · subst ha hb
        simp only [List.cons_append] at h ⊢
        refine cond_some h (fun h => ?_) (fun h => cond_some h (fun h => ?_) (fun h => h))
        · cases hr : decRR rex m with
          | none => rw [hr] at h; cases h
          | some q => rw [hr] at h; rw [decRR_append x hr]; exact h
        · cases m with
          | nil => cases h
          | cons b m => exact h
      · simp [hb] at h
    · simp [ha] at h

theorem decF3_append (x : List Nat) {bs : List Nat} {r} (h : decF3 bs = some r) :
    decF3 (bs ++ x) = some r := by
  have hne : bs ≠ [] := by
    intro e; subst e; simp [decF3, splitRex] at h
  unfold decF3 at h ⊢
  rw [splitRex_append x hne]
  generalize splitRex bs = p at h ⊢
  obtain ⟨rex, rest⟩ := p
  simp only at h ⊢
  rcases rest with _ | ⟨a, _ | ⟨op, m⟩⟩
  · cases h
  · simp at h
  · by_cases ha : a = 0x0F
    · subst ha
      simp only [List.cons_append] at h ⊢
      split at h
      · next c reg rm hc hr =>
        rw [hc, decRR_append x hr]; exact h
      · cases h
    · simp [ha] at h

theorem dec66_append (x : List Nat) {bs : List Nat} {r} (h : dec66 bs = some r) :
    dec66 (bs ++ x) = some r := by
  unfold dec66 at h
  split at h
  · next t =>
    -- `66 F2`: crc32 with a 16-bit source
    have hne : t ≠ [] := by
      intro e; subst e; simp [splitRex] at h
    show dec66 (0xF2 :: (t ++ x)) = some r
    simp only [dec66]
    rw [splitRex_append x hne]
    generalize splitRex t = p at h ⊢
    obtain ⟨rex, rest⟩ := p
    simp only at h ⊢
    rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, m⟩⟩⟩
    · cases h
    · simp at h
    · simp at h
    · by_cases ha : a = 0x0F
      · by_cases hb : b = 0x38
        · by_cases hc : c = 0xF1
          · subst ha hb hc
            simp only [List.cons_append] at h ⊢
            cases hr : decRR rex m with
            | none => rw [hr] at h; cases h
            | some q => rw [hr] at h; rw [decRR_append x hr]; exact h
          · simp [hc] at h
        · simp [hb] at h
      · simp [ha] at h
  · next hF2 =>
    have hne : bs ≠ [] := by
      intro e; subst e; simp [splitRex] at h
    have e : dec66 (bs ++ x) =
        match splitRex (bs ++ x) with
        | (rex, rest) =>
          match rest with
          | op :: m =>
            bif Nat.beq op 0x89 || Nat.beq op 0x8B then
              match decMem rex m with
              | some (reg, base, d, n) =>
                bif !rexW rex && (beqB (has rex) (Nat.ble 8 reg || Nat.ble 8 base)) then
                  bif Nat.beq op 0x89 then some (.store .s16 base d reg, n + 2 + rexLen rex)
                  else some (.load .s16 reg base d, n + 2 + rexLen rex)
                else none
              | none => none
            else none
          | [] => none := by
      unfold dec66
      split
      · next t ht =>
        cases bs with
        | nil => exact absurd rfl hne
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at ht
          exact absurd (by rw [ht.1]) (hF2 bs)
      · rfl
    rw [e, splitRex_append x hne]
    generalize splitRex bs = p at h ⊢
    obtain ⟨rex, rest⟩ := p
    simp only at h ⊢
    cases rest with
    | nil => cases h
    | cons op m =>
      simp only [List.cons_append] at h ⊢
      refine cond_some h (fun h => ?_) (fun h => h)
      cases hm : decMem rex m with
      | none => rw [hm] at h; cases h
      | some q => rw [hm] at h; rw [decMem_append x hm]; exact h

/-- What `decode` accepts, it accepts with any bytes after it. -/
theorem decode_append (x : List Nat) {bs : List Nat} {r : Instr × Nat} (h : decode bs = some r) :
    decode (bs ++ x) = some r := by
  cases bs with
  | nil => cases h
  | cons b t =>
    simp only [decode, List.cons_append] at h ⊢
    refine cond_some h (dec66_append x) (fun h => ?_)
    refine cond_some h (decF2_append x) (fun h => ?_)
    refine cond_some h (decF3_append x) (fun h => ?_)
    have e : splitRex (b :: (t ++ x)) = ((splitRex (b :: t)).1, (splitRex (b :: t)).2 ++ x) :=
      splitRex_append x (bs := b :: t) (by intro c; cases c)
    rw [e]
    generalize splitRex (b :: t) = p at h ⊢
    obtain ⟨rex, rest⟩ := p
    simp only at h ⊢
    cases hd : decOp rex rest with
    | none => rw [hd] at h; cases h
    | some q => rw [hd] at h; rw [decOp_append x hd]; exact h

end X64
