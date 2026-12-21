# Kernel fuzzing findings

Paths are relative to `tools/fuzz-kernel/`. `tlc` is the in-tree kernel, Lean is `tl_replay`.

## Accepted a proof of False (fixed)

- K1, nanoda: exported recursor rules were not type checked. `rec_rule_false.py`
- K2, `kernel/spec`: an axiom or inductive it could not justify was admitted. `spec_false_axiom.tl.in`, `spec_false_induct.tl.in`
- K3, `tlc --replay`: large elimination from a proposition. `elim_prop_false.py`

## Accepted what Lean refuses (fixed)

- K4, `tlc`: constructor types were reduced before they were checked. A redex, `let` or alias passed for a binder; a declared type could be applied to terms that only reduce to the parameters, or be nested behind a definition; `isRec` and `isReflexive` were derived from reduced field types. `repro/tlc_ctor_return_redex.ndjson`, `repro/tlc_ctor_type_redex.ndjson`, `../../tests/kernel_replay/closure_ctor_*.ndjson`

  No proof of False came of it: the universe, positivity and elimination checks and the recursor all used the same reduced telescope. The old kernel refused a wrapped negative occurrence, a wrapped oversized field, and large elimination from a proposition with a wrapped data field.

## Open

- The kernel proof gate passes wrong kernel code: 35 of 133 mutants of `bignat.tl` and `level.tl` survive, 11 of them unsound (earlier run). `mutants.py`
- `tlc` is exponential on `fib 25`. `repro/tlc_recursion_exponential.ndjson`
- Lean and nanoda refuse a valid `Prod`. `repro/level_leq_ctor_universe.ndjson`
- Lean level comparison is incomplete. `repro/lean_level_incomplete.ndjson`
- nanoda is lenient: `repro/nanoda_ignores_all.ndjson`, `repro/nanoda_ignores_is_reflexive.ndjson`, `repro/nanoda_ctor_redex.ndjson`, `repro/nanoda_rec_redex.ndjson`, `repro/nanoda_ctor_occurrence_level.ndjson` (a declared type applied to `max u u` for `u`)
- nanoda is strict on binder info: `repro/nanoda_rule_binder_info.ndjson`

`run.py --long` still fails on the nanoda redex and `isReflexive` leniencies.
