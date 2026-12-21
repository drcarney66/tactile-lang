/- Proof of `CcCoreStatement.lean`: the code returns `SumSpec.sumList` (`CcProof.lean`) and so
   does the elaborated Core0 program (`examples/sum_loop/Proof.lean`), whose `fn` has the same
   arity, entry and blocks as `tlc`'s term; `rfl` checks that below. -/
import machine.lean.X64.CcCoreStatement
import machine.lean.X64.CcProof
import examples.sum_loop.Proof

namespace X64.Cc

/-- A slice argument of a call is shorter than `2 ^ 62`: its words lie below `2 ^ 64` and outside
    the stack. -/
theorem sliceArg_length_lt {code args : List Nat} {addr : Nat} {xs : List UInt32} {s : State}
    (he : AtEntry code args addr 80 s) (hs : SliceArg args xs 80 s) : xs.length < 2 ^ 62 := by
  have h62 : (2 : Nat) ^ 62 = 4611686018427387904 := rfl
  have h64 : two64 = 18446744073709551616 := rfl
  have hfits := hs.fits
  have htop := he.top
  rw [h62]
  apply Nat.lt_of_not_le
  intro hlong
  have hstack := (hs.access (s.reg 4) (by omega) (by omega)).2
  omega

theorem SumsU32.agrees_with_core0 (code : List Nat) (h : SumsU32 code) : AgreesWithCore0 code := by
  intro o addr p xs s hp hentry hslice
  obtain ⟨k, hk⟩ := h o addr p xs s hp hentry hslice
  have hlen := sliceArg_length_lt hentry hslice
  refine ⟨k, (SumSpec.sumList xs).toNat, hk, fun Wo E spec P f hf s0 => ⟨?_, ?_⟩⟩
  · exact SumLoop.terminates_of_blocks Wo E P f _ hf rfl rfl rfl xs hlen s0
  · exact fun n out hrun => SumLoop.returns_of_blocks Wo E P f _ hf rfl rfl rfl xs hlen s0 n out hrun

theorem Correct.agrees_with_core0 {code tags vals : List Nat} (h : Correct code tags vals)
    (hp : SumProgram tags vals) : AgreesWithCore0 code :=
  SumsU32.agrees_with_core0 code (h.sums_u32 code tags vals hp)

end X64.Cc
