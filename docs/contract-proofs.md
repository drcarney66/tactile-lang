# Compiler correctness by contracts: the smallest instance

`compiler/proved/cc_expr.tl` compiles expressions over `u64` parameters and constants with `+`,
`-`, `wrapping_add`, the six comparisons, `if`, `let`, a bounded `fold` and reads of a `&[u32]` parameter to x86_64
machine code. Its correctness is a theorem about the compiler itself: the contracts on its functions
compose into the `ensures` of `compile`. Nothing is certified per output.

## The theorem

tlc turns `compile` into a function of the kernel's logic (its model) and proves

```
∀ (tags vals : List Nat), tags.length = vals.length →
  X64.Cc.Correct (compile tags vals) tags vals
```

`X64.Cc.Correct code tags vals` is defined in `machine/lean/X64/CcStatement.lean`:

1. every element of `code` is a byte; and
2. for every expression `e`, argument list `args` and slice `xs` such that
   - `(tags, vals)` is `e` in postfix order (tag 0 constant, 1 parameter, 2 add, 3 sub, 4 comparison;
     the operand of add and sub is ignored, that of a comparison says which it is: `<`, `<=`, `>`,
     `>=`, `==` or `!=`, with value 1 or 0; 5 `if`, 6 `else`, 7 `end`: `if c {a} else {b}` is
     `c 5 a 6 b 7`, the value of `a` if `c` is not 0 and of `b` if it is, and the other branch is not
     run, so it cannot trap; 8 ends a `let` and 9 reads a bound value: `let x = e; body` is
     `e body 8`, which evaluates `e` first, so it traps if `e` does even when `body` never uses `x`;
     the operand of 9 is how far down the stack the value is, which `Encodes` fixes from the
     stack's shape: which of its values are bound and which are pending operands; 10 to 13 are a
     `fold`: `fold(n, init, body)` is `n init 10 11 12 body 13`, which runs `body` for each index
     below `n`, with the index bound and, innermost, the accumulator, which starts at `init` and
     becomes the body's value; the value is the last accumulator, and it traps if `n`, `init` or a
     round does; 14 reads the slice: `get i` is `i 14`, element `i` of `xs` widened to `u64`, and it
     traps past the end; 15 is `wrapping_add`, the low 64 bits of the sum),
   - constants are below 2^64, and parameters name one of the arguments, among the first six,
   - there are at most six arguments, each below 2^64,

   every machine state that is a call of `code` with `args` (and, if `e` contains a `get`, that
   passes `xs`) runs, in the x86_64 model, to:
   - if the value of `e` exists: a return to the caller's address with the value in `rax`, `rsp`
     popped, `rbx`, `rbp` and `r12`-`r15` unchanged, no output, and no memory changed outside
     the `8 * tags.length` bytes below `rsp`;
   - if an operator that `e` runs traps (`+` past 64 bits, `-` below zero, or `get` past the end):
     a stop on a `ud2` inside `code`, with no output.

A call (`AtEntry`) is: the bytes loaded executable at some address, the arguments in `rdi`,
`rsi`, `rdx`, `rcx`, `r8`, `r9`, `rsp` pointing at the return address, and `8 * tags.length`
bytes of writable stack below it.

A call passes `xs` (`SliceArg`) if it is the first parameter, a `&[u32]`: `rdi` is its address and
`rsi`, so `args[1]`, its length; its elements are there, little-endian, in readable memory outside
the stack; and it does not wrap around the address space. These are the slice assumptions of
`M1Statement.lean`. For an expression without `get` nothing is assumed about a slice, so the claim
is what it was before there was `get` (`Correct.without_slice`).

The statement can be satisfied and can fail: every well-scoped expression has an encoding, call
states exist, with any slice, and a bare `ret` is not correct for the constant 7 (`encodes_total`,
`atEntry_entryState`, `sliceArg_sliceState`, `not_correct_ret`).

It says nothing about `(tags, vals)` that encode no expression beyond clause 1, and it is
partial correctness for `compile`: if the compiler aborts (out of memory) there is no code.

## M1: `sum_u32_widened`

`compile_sum`, the compiler applied to the postfix program of the loop of `sum_u32_widened`,
`fold(xs.len(), 0, acc.wrapping_add(xs[i] as u64))`, has this theorem, checked by the three kernels:

```
∀ (tags vals : List Nat), tags.length = vals.length → X64.Cc.SumProgram tags vals →
  X64.Cc.SumsU32 (compile_sum tags vals)
```

`machine/lean/X64/CcSumStatement.lean` defines the two: `SumProgram` is the program as two literal
lists, and `SumsU32 code` says that every call of `code` on a `&[u32]` (`AtEntry` and `SliceArg`
as above) returns `(SumSpec.sumList xs).toNat`, with `SumSpec` the one `M1Statement.lean` uses,
`examples/sum_loop/Spec.lean`. It is proven from `Correct`, so it says nothing that the compiler
theorem did not, and `M1Statement.lean`'s claim about the bytes tlc emits for the Tactile function
is a different one and still open.

## From the source to the bytes: Core0

The two lists of `SumProgram` were matched to the source by reading. `compile_sum` has a second
`ensures` that does not depend on that, `X64.Cc.AgreesWithCore0 (compile_sum tags vals)`
(`machine/lean/X64/CcCoreStatement.lean`): every call of the code on a `&[u32]` returns a word `v`,
and in every program that holds the Core0 function `tlc` elaborates from `sum_u32_widened`,
`Pcb.run_fun` on the same slice returns `v` for some fuel and never ends any other way. Neither
`SumSpec` nor the lists appear in it.

The Core0 function is `Tlc.Core.sum_u32_widened`, written at build time by
`tlc --emit-core <out.lean> <file.tl>` (`compiler/driver/core_lean.tl`), which prints the arity,
entry, blocks and sites of each function as a Lean term and refuses a function that uses an
operation, value or terminator it does not cover: its name is then a `Unit`, so that nothing can
be stated about it. It covers what this example uses: `len`, `<`,
indexing, widening, `wrapping_add`, checked `+`, `jump`, `branch` and `return`. `spec` is left
open; the evaluator never reads it.

The proof (`CcCore.lean`) meets in the middle. The code returns `SumSpec.sumList`
(`Correct.sums_u32`), and so does the elaborated function (`examples/sum_loop/Proof.lean`: partial
correctness by `vc_sound`, termination by `vc_total`, whose cover uses no invariant).
`Proof.lean` writes the blocks by hand; that they are `tlc`'s is an `rfl` in `CcCore.lean`, so a
change of the source or of elaboration that changes them fails the build, and
`tests/cc_base/run.sh` checks that one changed literal does.

This is a theorem about one program. There is no translation from Core0 to the compiler's postfix
input, so a second program needs its own lists and its own proofs of both sides.

Two claims that must fail are theorems too: the code does not return the sum of the tail
(`not_sums_tail`), and the same program with the trapping `+` does not satisfy `SumsU32`, as it
traps on 2^32 + 2 elements `u32::MAX` (`trapping_sum_not`).

## What is trusted

- **The statement**: `CcStatement.lean` and the machine model it imports (`Machine`, `Decode`,
  `Instr`, `Basic`), and for M1 also `CcSumStatement.lean` and `examples/sum_loop/Spec.lean`.
  `tests/cc_base/statement.golden` pins the 563 constants they rest on, and
  the exporter (`tools/x64_base/Export.lean`) is trusted to write them into the base as Lean
  has them.
- **For `AgreesWithCore0`**, from the source text to the bytes: that `tlc`'s front end and Core0
  elaboration give the source its meaning; that `core_lean.tl` prints what they built; and that
  `Pcb.run_fun` and `Pcb.encU32s` (`pcb/lean`) are what Core0 means. The golden file pins the
  printed program too. `SumSpec.lean`, `Proof.lean` and the two lists are not needed.
- **That the model is the CPU.** Tested, not proven.
- **That tlc's model of `compile` is what `compile` means.** tlc's front end and model generator
  produce the function the theorem is about; no kernel checks them against the source.
- **That the binary running `compile` follows its source.** The back end that compiles the
  compiler is not proven.
- **The kernel binding**: `#[kernel("NAME", contract)]` reads unsigned integers as `Nat`, and
  slices, arrays and `Seq` as `List`.
- **One of the kernels** (the internal one, Lean and nanoda all accept), and Lean's `propext`
  and `Quot.sound`. These are the axioms of the pinned Init base; the proof adds none, and has
  no `sorry` and no certificate.
- **The caller**: loading the bytes executable and calling them as `AtEntry` describes.

`CcProof.lean` and every contract in the compiler are not trusted: the kernels check them.

## How it is put together

- `CcProof.lean` defines what the contracts name (`Body`: the code of the first `n` entries;
  `OpStep`: one entry) and proves the lemmas, among them `Correct.of_body`, which runs the code.
- `if` has no jump targets. r11 counts the `if`s being skipped; every operator starts with
  `test r11, r11; jnz` over its bytes, and `if`, `else` and `end` move the count. The code of an
  entry therefore depends on its tag and operand alone, and the compiler keeps no stack of
  positions. The price: a branch not taken is still walked, operator by operator.
- A `fold` is the first backward jump. `10` puts the index and the accumulator on the stack; `11`
  is the head of the loop, which `call`s the body while the index is below the count; `12`, where
  the call returns, keeps the value, adds one to the index and jumps back; `13` returns from the
  body and, when the loop is done, drops the index and the count. A `call` needs no position, so
  the compiler still keeps none, and every `ret` matches its `call`. Any 64-bit count is covered:
  the proof is by the rounds left, so it shows that the loop ends, and no bound on `n` is
  assumed. A skipped `fold` walks its body once, as a skipped branch does.
- `get` pops the index, compares it with rsi, stops on a `ud2` unless it is below, and loads the
  `u32` at rdi plus four times the index. The code never writes rdi or rsi, so `get` needs no state
  and `param 1` is the length.
- A `let`'s value stays on the stack. `8` drops it from under the body's value, like an operator
  that returns its second operand, and `9` copies the value at the given offset. The offset is
  part of the input, so the compiler still keeps no state; whoever produces the input computes it.
- Each `law` of `cc_expr.tl` is one of those lemmas by name; each function states its part as
  `ensures` and calls the lemma inside `assert ... by`.
- `tools/cc_base/build.sh` builds the Lean base, replays it on the three kernels, checks its
  pinned hash, and runs `tests/cc_base/run.sh`. Run it in `nix develop` with `TLC` (a tlc built
  from this tree), `TL_REPLAY_BIN` and `TL_NANODA` set. That `tlc` should be a fixpoint build:
  the one `tools/quickbuild.sh` makes needs more than 95 GB to replay the base on the internal
  kernel, the fixpoint one about 40 GB.

The tests also check that:

- 934 mutants of the compiler, its contracts and its lemmas are refused, among them `+`
  emitting `sub`, `-` emitting `add`, `<` emitting `setbe`, and `+` or `-` without its `jnc`/`ud2`,
  each in the code alone and with the lemma changed to match, a `let` that keeps the bound value,
  a bound value read from the wrong address, a `fold` whose index steps by 2, that runs one round
  too many or that returns after its last round, a `get` that reads one past the end, has no bounds
  check or indexes from the length, a `wrapping_add` that subtracts, a `compile_sum` that takes any
  program, a Core0 law that assumes no sum, and a wrong guard length or `if` byte;
- Lean refuses `CcProof.lean` rewritten for a wrong opcode (`+`, `-` and `wrapping_add`) or a
  dropped trap (`+` and `-`), a wrong condition (`<`), an `if` that runs `else` when the condition
  holds, a `fold` that runs one round too many, a `get` that reads one past the end, or a `let`
  that keeps the bound value, and refuses `CcCore.lean` when one literal of the printed Core0
  program is changed;
- the natively built compiler's bytes, run on this CPU, agree with a reference evaluator on
  300,000 random programs (2.4 million calls, about 665,000 of them traps; about 47,000 times an
  untaken branch would have trapped, about 36,000 traps were in the bound expression of a `let`
  whose body reads no bound value, the `fold`s ran about 2.9 million rounds, with about 6,000
  traps after a first round, `get` read about 111,000 elements and trapped past the end about
  176,000 times, and `wrapping_add` wrapped about 43,000 times where `+` would have trapped).
  `sum_u32_widened` is among them, on slices of up to 16384 elements that end at an unmapped page;
  checked instead against the sum of the tail, the control, it is reported wrong.

## Prover gaps, smallest first

1. **A law and a function translate the same truncation differently.** In a law,
   `u8::truncate(v / 2^56)` loses its `% 256` (from the range of `v`, which the law's theorem
   does not state, so the kernel rejects it against the Lean lemma). In a function,
   `u8::truncate((v / 2^56) % 256)` keeps both. The top byte of a constant is therefore written
   with `% 256` in the law and without it in the code.
2. **Long byte chains.** A specification expression has a depth limit that a chain of 23 pushes
   in a law exceeds, and `crush` does not match 26 appends made in a body against such a chain.
   `emit_ite` and `emit_else_` build their bytes in two helpers each, and `op_ite` and `op_else_`
   take the sequence in between. The head of a `fold`, 45 bytes, is built in three: the middle
   sequence cannot be written from the start within the limit, so a Lean relation (`EnterTail`)
   names the last two parts.
3. **A `let ghost` of a value built in the body cannot be passed to a lemma**: the function model
   does not bind it. The loop step is its own function (`emit_entry`) for this reason, and
   `emit_ite` passes `op_ite` an expression over its parameter.
4. **The walker cannot express a bound ghost function.** An `assert` about `op_step` is provable
   only by the function's model; if that fails, the walker reports that the `assert` "cannot be
   expressed", which hides the real failure.
5. **An exec function can call only `contract` laws.** Other laws are elaborated after the
   functions, so their theorems do not exist yet.

Two gaps were closed to get here: `assert ... by { law(..); }` now adds the law's conclusion in
an exec function (`core_safety.tl`), and `contract` laws are elaborated before the functions
(`spec_ast.tl`).

### A compiler bug found on the way

The bootstrap seed (`seeds/c`) **silently miscompiles** a function that binds a variable named
`law`: it exits 0 and drops the code from that binding on. The current tlc rejects the same
program (`expected-pattern`). The seed builds tlc from the working tree, so a `law` binder in
the compiler's own source disappears from the built tlc without a word; this turned the first
version of the lemma support into a no-op. The binder is renamed; the seed is not fixed.

```
pub fn f(x: Option<u64>) -> (r: u64) with trap {
    let Option::Some(law) = x else { return 1u64; };
    law + 2u64                          // the seed emits `return 0` for all of `f`
}
```
