# Source-to-binary fuzzer

`e2e.py` generates programs, runs the compiler on them and compares what comes out with an
independent reference interpreter (`tlfuzz/interp.py`) that does what the machine does.

| Command   | Oracle                                                                               |
|-----------|--------------------------------------------------------------------------------------|
| `exec`    | the x86_64 and C binaries do what the reference does                                 |
| `lines`   | a deleted line or changed operation is refused, or the binary changes as it should   |
| `verdict` | `verdict=pass` means no input breaks a contract; a refutation has a witness          |
| `shrink`  | reduces the failures saved by `--save`                                               |
| `emit`    | prints the program of one seed                                                       |

    python3 tools/fuzz/e2e.py exec  --tlc build/quick/tlc --root . --level 1 --seeds 0:2000 --jobs 8 --save f.pkl
    python3 tools/fuzz/e2e.py shrink --tlc build/quick/tlc --root . --load f.pkl --dir min/

`--root` is the checkout the compiler was built from; its `lang/`, `std/` and base are used.
Run it under `ulimit -s unlimited` with `tlc`, `clang` and `python3` from `nix develop`.

`verdict --shapes mut` checks only functions that change `&mut` arguments, with a caller that reads
them back (the other shapes: `expr`, `loop`, `call`, `data`; `mut` is not in the default mix).

`--level` 1 to 5 grows the language fragment (see `tlfuzz/gen.py`). Start at 1 and go up only when a
level runs clean. `--avoid` leaves out constructs with a recorded defect:
`assoc_const`, `min_literal`, `signed_truncate_widen`, `x86_wrapping_methods`, `x86_method_arg`, `field_order`,
`struct_update`, `record_variant_order`, `record_pattern_order`, `literal_pattern`, `or_pattern`,
`nested_pattern`, `match_guard`, `struct_let_pattern`, `shadowing`, `mut_arg_index`.

`--target x86_64-linux` exists only on the x86 back end branch; run `--backends c` elsewhere.

Every distinct failure gets a minimal program in `findings/` and a line in `FINDINGS.md`.
