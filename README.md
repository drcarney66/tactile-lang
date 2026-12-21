# Tactile

Tactile is a systems language whose compiler is written in Tactile. Functions carry contracts
(`requires`, `ensures`, loop invariants, termination measures), proofs are checked by a kernel
for the calculus of inductive constructions, and code is emitted natively. Source files use the
`.tl` extension; the compiler is `tlc`.

## Layout

| Path | Contents |
|---|---|
| `compiler/` | `tlc`: front end, elaboration, instantiation, lowering, Core0 model and safety checks, A64 and C back ends, object writers, driver |
| `kernel/` | the in-tree proof kernel (expressions, levels, inductives, type checker) |
| `lang/`, `std/` | language items and the standard library, including the POSIX runtime shim `std/os/rt/tl_rt_posix.c` |
| `term/`, `tactics/`, `tactics_api/`, `door/`, `derive/`, `export/` | kernel terms, tactics, the tactic interface, derives, and NDJSON export of proofs |
| `ir/`, `machine/`, `pcb/` | the dialect IR, the machine dialects (A64, x64), and the proof-carrying block calculus with its Lean proofs |
| `tcb/` | the trusted base: specifications, checker policy, the Lean base closure, and the Lean replay checker `tcb/replay/Replay.lean` with its rejection fixtures |
| `store/` | the content-addressed proof store |
| `tools/` | `tools/bootstrap.sh` and the userland tools (formatter, linter, test runner, language server) |
| `seeds/` | the C seed `seeds/c/` and `seeds/lock.toml`, which pins it and the native object it builds |
| `tests/`, `examples/`, `bench/`, `syntax/exercises/` | tests, examples, benchmarks, syntax exercises |

## Bootstrap

The flake provides every tool the bootstrap uses (clang, LLVM tools, Lean 4.35.0, nanoda). The
native back end targets AArch64 macOS.

```sh
nix develop
./tools/bootstrap.sh promote   # C seed -> stage1 -> stage2 == stage3; seeds/c must regenerate byte-identical
./tools/bootstrap.sh verify    # seed check, fixed point, cold C rebuild, then the 19-stage check suite
```

`promote` compiles `seeds/c/*.c` with `clang -std=c99 -pedantic-errors -Werror`, uses that
compiler to build `tlc`, rebuilds `tlc` with itself until two stages are byte-identical, checks
that the C seed built the same object, and regenerates the C seed from the result; it must equal
the checked-in `seeds/c/`. `TL_REGEN_C_SEED=1 ./tools/bootstrap.sh promote` replaces the seed
instead; regenerate only at a fixed point, never edit it by hand.

## Current state

- The tree self-hosts: the C seed builds the compiler, which rebuilds itself to a byte-identical
  fixed point, and the check suite passes.
- Proofs are checked by the in-tree kernel and can be replayed on the Lean kernel and on nanoda.
  The checks accept only proofs whose axioms are `propext` and `Quot.sound`.
- There are two build paths.
  - The workspace path (A64 and C back ends, working on the AST) builds the compiler, std and the
    tools. It involves no proofs. The C back end stops where the single-file path does: integer
    overflow, a zero divisor, `MIN / -1`, shifts by the width or more, checked narrowing, and
    out-of-range indexing and slicing. The A64 back end emits no run-time stop for integer
    overflow, narrowing, oversized shifts or out-of-range indexing.
  - The single-file Core0 path proves contracts and emits those stops, but today yields a
    linkable object for about 3% of the tree's lines.
- Safe allocating functions stop on out-of-memory and on sizes that do not fit; callers carry
  no memory preconditions.
- About 1,200 functions carry `requires` and about 5,660 carry `ensures`. A call's `requires` is
  proved within one file but not yet across crates. Clauses on generic functions, trait
  implementations and ghost functions are not yet proved. Raw-pointer validity has no
  mechanism yet.

## Direction: everything through Core

One path. Every function is lowered to Core0. The proof obligations (every trap site, call
precondition, postcondition, loop invariant, termination measure, struct invariant and pointer
use) are generated from Core0, and the code is emitted from the same Core0. Each obligation ends
either as a kernel-checked theorem or as a run-time check; there is no third outcome, so no
program can execute undefined behaviour. When that path builds the whole tree, the AST back ends
are deleted.
