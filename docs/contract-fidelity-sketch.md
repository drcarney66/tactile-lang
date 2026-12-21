# Sketch: contracts as the obligations a writer expects

Future work, not scheduled. See [ROADMAP.md](../ROADMAP.md). One design pass and one skeptic pass; nothing here is implemented.

## Answer

No bijection runs from source to assembly and back: optimizers delete and merge, and contracts leave nothing in the binary. Use three things instead.

1. **Source and obligations: a two-way match.** Every clause and proof-owing operation has a checked theorem or a named exemption, and every theorem names the text it came from.
2. **Obligations and binary: one-way refinement** (T2, prove `tlc` once). Then nothing needs to come back out.
3. **Test the match from outside.** Checks built on the generator only show that it agrees with itself.

## Order of work

1. Reject unknown attributes and unknown `cfg` values. Refuse calls to a `cfg`'d-out function.
2. Apply `cfg` in `a64_mono` and reject duplicate definitions.
3. Poison tests. No compiler change, about 1 s a run on a small file. If a poisoned program still passes, either the code is unreachable or nothing checks it.
   - `ensures`, invariant or `assert`: replace it with `false`.
   - `requires`: point one call site at a copy of the callee with `requires false`. Poisoning the clause itself proves nothing when nobody calls the function.
   - Blocks: insert `assert false`.
   A rough prototype of the second found the ghost-code hole. Poison one site at a time where possible, since a checked site can hide an unchecked one. `tlc` reports only the first failure; reporting all would help.
4. Demand a satisfying input for each `requires`. Failing to prove False is not enough.
5. Keep run-time checks on arm64 (`--no-elide-notrap`) until the ownership holes are fixed.
6. Accept and reject examples per spec. This is the only item that tests intent.
7. The ledger, then the pin, then a second execution path with clauses as asserts.

## The ledger (item 7)

- A row is (item, kind, clause, site), with a policy (prove, keep run-time check, assume NAME, refuse REASON) and a result (theorem and statement hash, or Core0 site).
- Rows: each written clause; each call site times `requires`, ghost code included; each return times `ensures`; each invariant point; each trapping operation; each effect row; each assumption (std `ensures`, built-in models, `main`'s `requires`).
- Only the ledger may print `pass`. Do not build it on `tlc --leaves`, which prints `pass` without proving.
- List the expected rows from the AST with one `match` with no wildcard, importing no lowering. Match on the syntax enum itself: `tlc`'s front end accepts non-exhaustive tuple and integer matches (only the prover refuses them).
- Pin: commit the ledger with statements printed back. Any change is a named non-pass.

## Limits

- A census is not enough. A spec or limit can count as used while missing the code it was meant for. Only a poison test aimed at that code, or a reader of the printed statement, catches these.
- Nothing mechanical catches a clause that says less than you meant: `ensures r != 0u64 ==> r == x` holds of a body returning 0.
- Comparing two back ends never compares a binary with a proof.
- A dropped clause makes a whole-function theorem easier, so "the kernel counts the obligations" holds only from Core0 down.
- Trusted: lexer, parser, expansion, resolver, types, borrow and linearity checkers (the proof treats references as values), the expectation table, Core0 meaning until M15, machine models, kernels, named assumptions, and whoever reads the pinned statements.

