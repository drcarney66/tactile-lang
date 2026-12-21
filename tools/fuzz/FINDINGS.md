# Program fuzzing findings

Paths are relative to `tools/fuzz/`.

## Open

- F2, x86_64: an `if` as the argument of `wrapping_*` gives a wrong value. `findings/F2_x86_if_as_method_argument.tl.in`
- F3, x86_64: a wide shift in a nested argument traps. `findings/F3_x86_wide_shift_in_method_argument.tl.in`
- F6, x86_64: signed results are mis-extended and traps are lost. `findings/F6_x86_signed_result_zero_extended.tl.in`, `findings/F6b_x86_missing_narrow_trap.tl.in`, `findings/F6c_x86_overflowed_compare.tl.in`
- F7, `--no-verify` prints `verdict=pass` for a refuted contract. `findings/F7_c_noverify_says_pass.tl.in`
- F8, C and x86_64: method chains take exponential time to compile. `findings/F8_exponential_method_chain.tl.in`

## Fixed or refused

- F1 `findings/F1_c_noverify_undefined_name.tl.in`
- F4 `findings/F4_x86_negated_min_literal.tl.in`
- F5 `findings/F5_x86_signed_for_range.tl.in`

## Coverage so far

Verdict oracle: 2,527 programs and 5,941 mutants. C execution, levels 1 to 5: 2,520 programs run.
x86_64 execution, levels 1 and 2: 6,049 run, but the back end refuses 83 to 98% of generated
programs. Line oracle, level 1: 6,650 deletions and 5,349 mutants. Level 4 and 5 C refusals are
not triaged.
