-- #![oracle(lean_ok)]
-- Audit hole H17: the A64 model the certificates are checked against must not run a word as an
-- instruction it is not.  Each word below decoded on the old model (register-offset loads ignored
-- the extend field, `rev` ran as `ands`, unallocated and UNPREDICTABLE encodings ran), and a store
-- outside the stack or an SP-misaligned access did not fault.
import machine.lean.MachineA64

namespace H17

open Machine Pcb

theorem ldr_uxtw_rejected : a64DecodeWord 0xb8625820 = none := by decide
theorem ldr_sxtw_rejected : a64DecodeWord 0xb862d820 = none := by decide
theorem rev_rejected : a64DecodeWord 0xdac00c20 = none := by decide
theorem add_w_shift_32_rejected : a64DecodeWord 0x0b008000 = none := by decide
theorem movz_w_hw_2_rejected : a64DecodeWord 0x52c00020 = none := by decide
theorem ldp_same_dest_rejected : a64DecodeWord 0x294103e0 = none := by decide
theorem ubfm_w_n_rejected : a64DecodeWord 0x53400000 = none := by decide

/-- The forms the model does cover still decode. -/
theorem ldr_x_offset_decodes : a64DecodeWord 0xb8626820 = some (.LdrReg .W32 0 1 2 false) := by decide
theorem ldr_x_scaled_decodes : a64DecodeWord 0xb8627820 = some (.LdrReg .W32 0 1 2 true) := by decide
theorem add_w_shift_31_decodes :
    a64DecodeWord 0x0b007c00 = some (.AluRegShifted .W32 .Add false 0 0 0 0 31) := by decide

/-- A stack `[0x100000, 0x110000)` above a guard page, `x1 = x1`, `x0 = 7`. -/
def st (x1 sp : Nat) (mem : ByteMap) : ExeState :=
  { regs := a64RegSet (a64RegSet .empty 0 7) 1 x1, mem := mem, pc := 0x1000, sp := sp,
    stackBase := 0x100000, stackLen := 0x10000, guardBase := 0xff000, guardLen := 0x1000,
    status := .Running, trace := [] }

/-- Decode `word`, step, and report the status. -/
noncomputable def statusOf (word : Nat) (s : ExeState) : Option ExeStatus :=
  (a64DecodeWord word).map fun i => (a64StepInsn s i).status

/-- `str x0, [x1]` with `x1 = 0`: a null store faults. -/
theorem null_store_faults :
    statusOf 0xf9000020 (st 0 0x100100 (.bytes .empty)) = some .Fault := by decide

/-- `str x0, [x1]` into the code segment (not the stack) faults. -/
theorem code_store_faults :
    statusOf 0xf9000020 (st 0x1000 0x100100 (.bytes .empty)) = some .Fault := by decide

/-- `ldr x0, [sp]` with `sp % 16 = 8` faults, although the bytes are mapped. -/
theorem misaligned_sp_load_faults :
    statusOf 0xf94003e0 (st 0 0x100008 (writeWordBytes (.bytes .empty) 0x100008 .W64 5)) =
      some .Fault := by decide

/-- `str x0, [sp]` with an aligned `sp` inside the stack still writes. -/
theorem stack_store_runs :
    (a64DecodeWord 0xf90003e0).map
        (fun i => let s := a64StepInsn (st 0 0x100100 (.bytes .empty)) i
                  (s.status, readWordBytes s.mem 0x100100 .W64)) =
      some (.Running, some 7) := by decide

end H17

#print axioms H17.ldr_uxtw_rejected
#print axioms H17.ldr_sxtw_rejected
#print axioms H17.rev_rejected
#print axioms H17.add_w_shift_32_rejected
#print axioms H17.movz_w_hw_2_rejected
#print axioms H17.ldp_same_dest_rejected
#print axioms H17.ubfm_w_n_rejected
#print axioms H17.ldr_x_offset_decodes
#print axioms H17.ldr_x_scaled_decodes
#print axioms H17.add_w_shift_31_decodes
#print axioms H17.null_store_faults
#print axioms H17.code_store_faults
#print axioms H17.misaligned_sp_load_faults
#print axioms H17.stack_store_runs
