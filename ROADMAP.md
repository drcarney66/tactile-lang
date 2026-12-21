# Verification roadmap

Goal: prove the Tactile kernel correct against lean4lean's theory, and prove the compiler itself.
Target platform: x86_64 Linux (static ELF). arm64 is not a target for now.
From a survey of this tree and lean4lean, 2026-12-19. Line estimates are uncertain by at least 2x.

## Target theorems

**T1, kernel soundness.** For the pinned x86_64 image of a standalone checker, in the Lean machine model: if it exits 0 on some input, the declarations those bytes denote are well-typed in lean4lean's declarative theory, restricted to a safe fragment (no `mutualDef`, no unsafe inductive, no axioms but `propext` and `Quot.sound`). Not claimed: completeness, agreement with lean4lean's checker, termination, consistency of the theory.

**T2, compiler correctness.** Proved by contracts on the compiler's own code, with no certificate per output: if `tlc` writes image I for Core0 program D, every finished run of I behaves as D does in the Core0 semantics; and if it also says `verdict=pass`, every contract clause of D has a kernel-checked proof. Partial correctness only. Until the proven compiler compiles itself, the binary that runs it is trusted.

Trusted for both: Lean and nanoda to check T1 and T2; the statement definitions; the x86_64 and ELF loader models; Linux syscall contracts; hardware. T2 also trusts that D means what the source says unless M15 is done.

## Milestones

Each must pass its acceptance test and fail its negative test.

| ID | Deliverable | Negative test | After | Size (lines) |
|----|-------------|---------------|-------|--------------|
| M0 | Honest verdict: holes closed; per-clause manifest, `pass` only if complete; checks run on Linux | a one-token contract edit gives a named non-pass | - | in progress + 1-3k |
| X | x86_64 Linux path: Core0 to MIR to the existing `machine/x64` back end to a static ELF that runs natively | a seeded miscompile fails an execution test | M0 | unknown until surveyed |
| M1 | `tlc` proves `sum_u32_widened`'s bytes satisfy its `ensures` against `SumSpec.sumList` imported from Lean, checked by three kernels | `acc == 0`, a flipped bit, a removed invariant, a wrong-typed binding | M0, X, M5 | 3-6k |
| M2 | lean4lean theory as a pinned base; NDJSON-to-declaration relation; T1 written in Lean; `kernel/spec` replaced; kernel changes needed before any proof | the False-probe inductive does not satisfy T1 | M0 | 1-3k |
| M3 | `level.tl`, `bignat.tl` on faithful Core0, obligations from the quoted program | a lost closure update fails | M1 | 5-10k |
| M4 | Universe levels proven on the real code | `min` for `max`, `<` for `<=` | M2, M3 | 8-15k |
| M5 | Lean x86_64 model tested against the CPU | flipped bit, swapped relocation, planted wrong condition code | X | 10-20k Lean |
| M6 | Model coverage: syscalls, exit, data, stores; full instruction bridge | a program with a planted semantic bug in the model is caught | M5 | 8-15k Lean |
| M7 | Whole tree on Core0; delete the obligation walker and AST back ends | an unlowerable construct is an error | M3 | 10-20k |
| M8 | Safety: progress theorem, `std` pointer ownership, runtime contracts | seeded out-of-bounds read | M7 | 3-8k + std |
| M9 | Expressions and substitution (`expr.tl`) | off-by-one lift cutoff | M4 | 10-20k |
| M10 | whnf, def-eq, infer (`tc.tl`) | proof irrelevance without the `Prop` check | M9 | 15-30k |
| M11 | Declaration checker: T1 at source level, units without inductives | value type check skipped | M2, M10 | 3-8k |
| M12 | Verified checker binary, units without inductives | patched binary | M6, M7, M8, M11 | 1-3k |
| M13 | Inductives, Quot, base: full T1 (probably the largest item) | positivity and large-elimination mutants | M11, M12 | 30-100k+ |
| M14 | T2 on `tlc` itself | a seeded miscompile breaks the compiler's proof | M5-M8, M13 | correctness contracts over the compiler |
| M15 | Optional: surface semantics, so D is no longer trusted | planted elaboration bug | M7 | 10-20k Lean |

Early end-to-end results: M1, M4, M11, M12.

## kernel/spec is lean4lean

`kernel/spec` is to be lean4lean's theory (draft PR #54) definition for definition: the same names, constructors in the same order, the same recursion. tlc proves the kernel against the spec, and lean4lean is the spec's mirror in Lean, so that the kernel proof extracts to theorems about lean4lean's definitions. `tools/mirror` proves in Lean that what matches is equal; the rest is listed below. flake.nix pins lean4lean (9d319dc, ported to Lean 4.35.0 by `tools/mirror/lean4lean-lean-4.35.patch`) and builds its theory.

- Drift check: `tools/mirror/check.sh` (inside `nix develop`) exports the spec unit, replays it in Lean's kernel and proves each definition equal to lean4lean's, through the translations `toLevel`, `toExpr` and `toName` (`Mirror.lean`). Every inductive and definition of the spec must be proved or be listed as tl-only or pending, so a changed or new one fails (`mirror.spec`, `neg.mirror.inst-var`, `neg.mirror.struct-eta`, `neg.mirror.wf-empty`). Every declaration of `Mirror.lean` and `Extract.lean`, not only the theorems the coverage names, uses only Lean's standard axioms (`neg.mirror.sorry`). `IsDefEq` is proved equivalent to lean4lean's in both directions, over the tl image `ofVEnv E` of every lean4lean environment `E`; `Covers env E` says a tl environment holds only what `E` holds.
- Extraction: `check.sh --extract` replays the whole kernel unit instead (spec, models of the code, laws), as tlc exports it in lean4export NDJSON. A law composed with the mirror lemmas is a Lean theorem over lean4lean's definitions (`Extract.lean`: the executable `is_leq_fast` and `is_eq_fast`, as tlc models their code, answer true only for `VLevel.LE` and `VLevel.Equiv` levels; the spec models of lifting, instantiation and universe instantiation in the arena are `VExpr.liftN`, `inst`, `insts`, `instL`, and tying those to the code waits for contracts on functions that change `self`; the laws concluding `IsDefEq` or `HasType` are about lean4lean's judgment over every environment covering the tl one). The extracted theorems use only Lean's standard axioms.

Matched: `Theory/VLevel.lean` (`Lean.Level` as tl `LeanLevel`, for `ofLevel`); of `Theory/VExpr.lean` and its telescopes, `VExpr` (with `proj`), `liftVar`, `instVar`, `mkApps`, `liftN`, `lift`, `ClosedN`, `instL`, `LevelWF`, `inst` (tl `instN`, and `inst` for `k = 0`), `insts`, `wrapLams`, `wrapForalls`; `forallArity`; the records `VConstant`, `VDefEq`, `VConstVal`, `VDefVal` with their fields and `VDefVal.toDefEq`; `VProjectionInfo` with `numFields` and `fieldType`, and `VProjectionEntry`; `Theory/Typing/Basic.lean` (`Lookup`, `IsDefEq` with its 17 rules and `IsDefEqCtx` as families of `Prop`; `HasType`, `IsType`, `IsDefEqU` and the `WF`s of expressions, constants and defining equations, `VDefVal.WF`, `PatTyped` and `PatWF`); `OnCtx`; the environment operations `empty`, `contains`, `addConst`, `addDefEq`, `addPat`, `addProjection`, `addProjections` and `VEnv.LE` (equal through `ofVEnv`, `LE` as an equivalence); the quotient (`Theory/Quot.lean`: its four constants, `quotDefEq`, `QuotReady` and `addQuot`); `addConstVals`, `addConsts` and `addDefEqs`; every rule of `VDecl.WF` and `VEnv.WF'` (tl `VDeclWF` and `VEnvWFDecls`), both ways up to the two premises tl leaves `False`, `VInductDecl.WF` and `ProjectionStage`, so tl's well-formed environments are those lean4lean reaches without an inductive declaration (`VEnv.WF_rule`); the inductive records (`VRecRule`, `VInductiveType`, `VRecursor`, `VInductDecl`, `VInductBlock` with `install`); and `Theory/Inductive/AddInduct.lean`'s `addRecRule`, the stages of `addInduct` and `addInduct`, with `SimplePattern`, `toPattern`, `varN`, `iotaPaths` and `iotaRHS`. Of `Theory/Typing/Pattern.lean`, what `VEnv.pats` needs: `Pattern` and `Matches`, `Path`, `RHS` with `apply`, `Uses`, `Generic` and `TemplateHeaded`, and `Check` with `Realizes`. lean4lean's `Path`, `RHS p` and `Check p` depend on the pattern; tl's `PatPath`, `PatRHS` and `PatCheck` are plain types whose values satisfying `Pattern.Path`, `PatRHS.WF` and `PatCheck.WF` are lean4lean's (`ofPath`, `ofRHS`, `ofCheck`), so `pats` holds lean4lean's schematic rules (`VPatRule`). `Lean.Name` is `VName`, constructor for constructor with the same `String` payload, and the quotient and axiom name constants are lean4lean's names (the compiler builds the decision procedure behind `==` on those strings, proved in each unit that uses it). Of `Verify/Typing/Expr.lean`, the literal terms (`VExpr.nat`, `natZero`, `natSucc`, `natLit`, `bool`, `boolTrue`, `boolFalse`, `boolLit`), the names they use and the reflection predicates `VEnv.ReflectsNatNat`, `ReflectsNatNatNat`, `ReflectsNatNatBool` with their `Term` forms.

Remaining, in order. A definition moves from the pending list of `Mirror.lean` to a theorem as its slice lands; the helpers of `VExpr.lean` not yet in tl (spines, pi and lambda telescopes, head tests, substitutions) come with the slice that uses them.

1. Declarations: `VDecl`, `VDecl.WF`, `VEnv.WF'` (tl `VEnvWFDecls`) and `WF` are specified, but `VInductDecl.WF` and `ProjectionStage` are `False`, so tl accepts no inductive declaration (`neg.spec-false.induct`). T1's safe fragment (`SafeDecl`, `ValidDecl`, `ValidStream`) admits no axiom until `propext`, `Quot.sound` and the inductives they mention are specified.
2. Nat literals: `Nat.add`, `sub`, `mul`, `shiftLeft` and `shiftRight` acceleration is proved from their defining equations, for every operand the kernel computes, as lean4lean's `Verify/Primitive.lean` does; the equations are premises until inductives let the declarations supply them. `pow`, `beq`, `ble`, `div`, `mod`, `gcd` and the bitwise operations have no reflection proof (`ReflectsNatBitwise` and `ReflectsBoolBoolBool` are not in the spec).
3. Inductives: `VInductDecl.WF`, that is the formation judgments (`Theory/Inductive/Formation.lean`), the compilation that fixes the recursors and their rules (`RecsCompiled`) and the shape clauses; then `ProjectionStage`.

The reduction chains (`WhnfSteps`) take projection and ι steps by lean4lean's `projIota` and `pat` rules (`WhnfStep::ProjIota`, `WhnfStep::Pat`), over any environment holding the projection entry or the rule. The ι laws (`whnf_iota_sound`) are about the rule `addRecRule` registers (`iota_rule`, a `pats` entry), and `Extract.lean` states that over lean4lean (`addRecRule_iota`). The older `Proj` step and the `whnf_proj_*` laws still take the rule as a given `env.defeqs` entry, which no lean4lean declaration adds, so they say nothing about lean4lean's environments: they remain to be restated over `projIota`. `NatAccel` takes the operation's reflection on literals at the reduction's context (`nat_reflects`), which the `whnf_nat_*` laws derive from its defining equations; `nat_reflects_term` gives lean4lean's `ReflectsNatNatNat` from it at the empty context. No step is yet derived from the kernel's reduction code.

## The route: contracts through the code

First instance (done, [docs/contract-proofs.md](docs/contract-proofs.md)): `compiler/proved/` compiles `u64` expressions with `+`, wrapping `+`, `-`, comparisons, `if`, `let`, a bounded `fold` and `&[u32]` element reads to x86_64. The contracts on its functions compose into one theorem about every input, checked by three kernels. For `sum_u32_widened`, the compiled code provably returns `SumSpec.sumList`, and returns what the Core0 program `tlc` elaborates from the source returns (CcCoreStatement.lean), which is M1 by this route. M1Statement.lean, about `tlc`'s own bytes, is unproven.

Next, each step keeping the whole theorem:

- Grow the proven compiler one construct at a time (a front end from Core0 to its postfix input next; real jumps for `if`, which still guards every operator instead).
- Let contracts speak about functions that change `self`. The prover cannot yet, so the kernel proofs (M3, M4) cannot cover the code that builds levels and terms.
- Widen the x86_64 back end of `tlc`: it still refuses most generated programs.

## Open holes beyond the first audit (part of M0)

- The Core0 builder lowers `?` to its operand, handlers to the scrutinee and closures to unit, and still reports `verdict=pass`. Core0 of the kernel and compiler is therefore a different program.
- A library crate's second file is not checked.
- The proving path runs no borrow check: a use-after-move gets `verdict=pass` (`neg.borrowck-in-prove` in `tools/check-linux.known.tsv`).
- Reported by the survey, not re-run: same-named methods emit duplicate symbols.
- The borrow checker accepts a slice of a loop-body array carried into the next iteration, and both back ends then miscompile it.
- `wrapping_*` results lose their signedness: `y.wrapping_sub(0i32) as i64` zero-extends.
- The front end resolves a path it cannot resolve to `0` (an associated constant, a `const` parameter) and looks a method up by `Type::name` alone, so same-named types in different modules share methods. Core0 is then a different program, and a contract about it gets `verdict=pass` on arm64. The x86_64 path refuses both.
- `-x` lowers to `0 - x`, so the negated literal of a signed `MIN` traps. The x86_64 path refuses it.
- The Core0 `for` loop compares signed range bounds as unsigned, runs a range with no end zero times, and overflows its counter after `..=` up to `MAX`. The x86_64 path refuses these.

The M1 statement (`machine/lean/X64/M1Statement.lean`) is written; the certificate checker built for it (`check_sound`) is not the route any more. The statement takes any return address. A call of the function must stay in its bytes and write to no file descriptor until it returns by its own `ret` to that address, with `rsp` and the System V callee-saved registers as at the call; the model records the slot the call wrote (`State.retSlot`) and ends a run as `returned` when a `ret` pops from it or above. `check_sound` proves all of that for a checked function. The statement is 158 lines, because ELF loading and symbol lookup are trusted too. It takes the function's extent from the symbol's `st_size`, so a symbol whose size covered a caller would let the function jump there unnoticed. It does not claim anything about writes to the image's writable segments.

## Findings that shape the plan

- lean4lean's `VEnv.WF` alone is not soundness: `mutualDef` admits `False`, and unsafe inductives skip positivity.
- Per the survey, lean4lean's checker theorems rest on two axioms that prove `False`. Its declarative theory needs only `propext` and `Quot.sound`, and the patched Tactile kernel accepts the draft PR #54 export.
- There is no Lean x86_64 model yet. `machine/x64` has a back end the driver does not use.
- The released `tlc` is built by the AST path, which never produces Core0; the Core0 path yields a linkable object for about 3% of lines.

## Decisions

- Semantics are what the machine does. Specs, proofs, reference definitions and models conform to it, for addition and every other operation. Where one disagrees with the machine it is a bug to fix, not a choice to make.
- The mirrored TCB is Lean definitions imported into the Tactile kernel. Mirror-equivalence proofs may be Lean for now.
- `pass` only when every clause has a checked proof.
- "lean4lean equivalence" means soundness against its theory, not the same accept/reject behaviour.
- The theory of lean4lean's draft PR #54 is trusted at a pinned commit, after human review.
- `kernel/spec` mirrors that theory definition for definition (2026-12-21); lean4lean is the mirror the kernel proof extracts to.
- `Classical.choice` is allowed in the T1 and T2 proofs only.
- No certificates (2026-12-20). The compiler counts as proven when contracts on its own code imply its output is right for every input.
- Everything is fuzzed, small cases first: every line and obligation must carry through to the binary.
- M1 is one function, partial correctness. Its statement quantifies over the return address: a sentinel would not do, since a program can compare its return address with any value. The function is the bytes its ELF symbol gives (`st_value`, `st_size`).
- x86_64 Linux is the target; arm64 is not needed now.

## Later

Not scheduled; nothing below is implemented or proved.

- Surface syntax for sealed functions and shared mutation ([docs/shared-mutation-sketch.md](docs/shared-mutation-sketch.md)): a `writes` clause for framing, `heap fn` with `owns` for tree-shaped pointer structures, `invariant on` for shared data, and library `par`/`join` with linear tallies. Order: enforce sealing; add the contracts callers then need (element writes, field frames, closure contracts, an I/O log); make token facts provable; fork-join on separate data; then locks and atomics. Threads need a multi-threaded Core0 semantics, machine model and T2 statement, which is most of the work.
- Checking that written contracts become the expected proof obligations ([docs/contract-fidelity-sketch.md](docs/contract-fidelity-sketch.md)): a ledger of every clause and proof-owing operation, listed from the syntax independently of the lowering, that alone may print `pass`; poison tests (replace a clause with `false`, or add `assert false`, and require a failure); a satisfying input for each `requires`.
