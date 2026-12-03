# Cross-Family Referee Audit — `ramsey-6-6-4`

This document records the Gate 4 blind cross-family audit (`gate4_verdict.json`)
and clean-room replay receipts (`REPLAY_TRANSCRIPT.txt`, `VERIFICATION_BUNDLE.json`)
for `Ramsey664.ramsey_6_6_4_ge_633`.

- **Verdict:** `PASS`
- **Referee model:** `gpt-6.2-astra` (distinct model family from proof authoring)
- **Frozen `Challenge.lean` SHA-256:** `6680232a913ce3756aec02e5d9d5536f3f1db24cc421fd36deac900bc65864fd`
- **Toolchain:** `leanprover/lean4:v4.34.1` (+ Mathlib `v4.34.1`)
- **Axioms:** `["Classical.choice", "Quot.sound", "propext"]`

## Referee Summary (`gate4_verdict.json`)

> The theorem states the 632-vertex witness exactly: only values of `c` on
> 4-subsets matter, and both constant colors are excluded on every 6-set.
> `Solution` does not import `Challenge`. `Check0`–`Check7` supply 106 `rfl`
> proofs (14+14+6×13), and `CheckAll` covers `repList`. The tree induction
> covers every in-range leaf; the ordered-pair lemma puts `y` before `z` in
> the candidate list, so `checkPairs` cannot skip a monochromatic pair.
> Adjacent-swap invariance makes the coloring independent of enumeration. The
> six base-triple permutations reach a checked representative, injectivity
> permits ordering the remaining two coordinates, and the three base ratios
> plus twelve identities account for all fifteen edges. The Python checker
> decodes the supplied chunks, validates nonzero inverses, regenerates the
> orbits and tests candidate pairs without a solver or bare asserts. The
> transcript records every requested local rebuild, the standard-axiom lint
> result, kernel checks and the optimized Python pass.

## Non-Blocking Notes Recorded by Referee

1. `nanoda_bin` reported zero typechecker errors on the exported proof
   (`6117` declarations, `unpermitted_axiom_hard_error: true`, permitted axioms
   `propext`, `Classical.choice`, `Quot.sound`) along with one pretty-printer
   diagnostic (`"Unable to print axioms"`). The separate `Challenge.lean`
   build emitted the expected template `sorry` warning.
2. The referee audited the text of the source files and replay transcript rather
   than re-executing the build itself.
3. `verify_independent.py` checks the `colBit` and `invNat` accessor bodies in
   `RamseyData.lean` by substring match; the Lean kernel check (`lake build`,
   `leanchecker`, `nanoda_bin`) is what authenticates the Lean source itself.

## Independent Verification Receipts

- **Lean 4 kernel & `leanchecker`:** `lake build Solution`,
  `lake env lean -DwarningAsError=true Solution.lean`, and
  `lake env leanchecker Solution` all exited 0.
- **External kernel (`lean4export` + `nanoda_bin`):** exported
  `Ramsey664.ramsey_6_6_4_ge_633` (25,573,334 bytes, SHA-256
  `27f2ecf8a9db6f0f99aa95dbd0a284815e012f9b46a8777788dd03fe4d480e5f`);
  `nanoda_bin` checked 6,117 declarations with 0 typechecker errors.
- **Independent Python verifier (`python3 -O verify_independent.py`):**
  106 cross-ratio classes (54 color 0, 52 color 1), 3,282 surviving candidate
  points, 52,689 pairs checked across all 106 representatives, plus 50,000
  unnormalized random 6-subsets checked directly by homogeneous determinants;
  0 monochromatic 6-subsets found.
- **Reference C++ verifier (`verify_projective.cpp` from `arXiv:2611.25143`):**
  run verbatim on `q = 631` and `table_631.txt` in `PGL_normalized_0_1_infinity`
  mode: visited all `41,278,754` (`C(629, 3)`) normalized 6-subsets in `1.99 s`,
  `forbidden_color0: 0`, `forbidden_color1: 0`, `pass: true`.
