# Lower bound $R(6, 6; 4) \ge 633$

This repository contains an explicit $\mathrm{PGL}(2, 631)$-invariant 2-coloring
of the 4-element subsets of the projective line $\mathbb{P}^1(\mathbb{F}_{631})$
(632 vertices) with no monochromatic 6-element subset, together with a complete
Lean 4 proof, independent Python checker, and companion note.

This improves the previous lower bound $R(6, 6; 4) \ge 601$ of Lysenstøen
(`arXiv:2611.25143`, on $\mathbb{P}^1(\mathbb{F}_{599})$). Combined with
Theorem A of Lysenstøen (`arXiv:2612.00040`), $R(s+2, t+2; 5) > 2^{R(s,t;4)-1}$
for $s, t \ge 4$, it implies the 5-uniform bound $R(8, 8; 5) > 2^{632}$
(stated in the companion note, not re-formalized here).

## Formal Statement

The frozen statement in `Challenge.lean` (SHA-256
`6680232a913ce3756aec02e5d9d5536f3f1db24cc421fd36deac900bc65864fd`) is:

```lean
namespace Ramsey664

theorem ramsey_6_6_4_ge_633 :
    ∃ c : Finset (Fin 632) → Bool,
      ∀ S : Finset (Fin 632), S.card = 6 →
        ¬ (∀ e : Finset (Fin 632), e ⊆ S → e.card = 4 → c e = false) ∧
        ¬ (∀ e : Finset (Fin 632), e ⊆ S → e.card = 4 → c e = true)
```

`Solution.lean` proves `Ramsey664.ramsey_6_6_4_ge_633` in Lean 4 (`v4.34.1` +
Mathlib `v4.34.1`) without `sorry` or `native_decide`, using only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Construction Summary

- Ground set: $\mathbb{P}^1(\mathbb{F}_{631}) = \mathbb{F}_{631} \cup \{\infty\}$,
  encoded as `Fin 632` ($0,\dots,630$ for $\mathbb{F}_{631}$ and $631$ for $\infty$).
- Coloring rule: for four distinct points, compute their cross-ratio
  $x \in \mathbb{F}_{631} \setminus \{0, 1\}$ and assign a color constant on the
  $S_3$-orbit $\{x, 1/x, 1-x, 1/(1-x), x/(x-1), (x-1)/x\}$.
- Since $631 \equiv 1 \pmod{6}$, the 629 elements of $\mathbb{F}_{631} \setminus \{0, 1\}$
  split into 106 orbits: 104 generic orbits of size 6, the harmonic orbit
  $\{2, 316, 630\}$ of size 3 (color 1), and the equianharmonic orbit $\{44, 588\}$
  of size 2 (color 0).
- The coloring assigns color 0 to 54 classes (320 elements; 3,349,852,800
  4-subsets) and color 1 to 52 classes (309 elements; 3,234,701,610 4-subsets).
- The 631-character table is stored in `table_631.txt` (positions 0 and 1 are
  unused placeholders `0`; positions `2..630` give the color of each cross-ratio).

## Verification

To rebuild and check everything locally (Lean 4 `v4.34.1`):

```bash
lake exe cache get
lake build Challenge
lake build Solution
lake env lean -DwarningAsError=true Solution.lean
lake env leanchecker Solution
python3 -O verify_independent.py
```

Every finite check over the 106 orbit representatives is proved by kernel
reflexivity (`rfl`) across `Check0.lean`–`Check7.lean` and `CheckAll.lean`.
In addition:

- `lean4export` + `nanoda_bin` checked the exported proof (`6,117` declarations,
  zero typechecker errors, permitted axioms `propext`, `Classical.choice`,
  `Quot.sound`).
- `verify_independent.py` extracts the bit-packed tables directly from
  `RamseyData.lean`, verifies all modular inverses and $S_3$-invariance,
  exhaustively checks all 106 representatives (covering all $\binom{629}{3} =
  41{,}278{,}754$ PGL-normalized 6-subsets), and spot-checks 50,000 random
  unnormalized 6-subsets directly via homogeneous determinants.
- Lysenstøen's `verify_projective.cpp` (`arXiv:2611.25143` ancillary file),
  run on `631` and `table_631.txt` with sizes `(6, 6)`, checked all
  41,278,754 normalized 6-subsets in 1.99 s with 0 monochromatic 6-subsets in
  either color.

## Repository Contents

- `Challenge.lean` — frozen theorem statement (no proof)
- `Solution.lean` — complete Lean 4 proof
- `RamseyData.lean`, `Check0.lean`–`Check7.lean`, `CheckAll.lean` — packed table and kernel `rfl` checks
- `table_631.txt` — plain 631-character coloring table
- `verify_independent.py` — standalone Python checker (`python3 -O` safe)
- `paper/ramsey_6_6_4_ge_633.tex` — companion note with full class table and corollary
- `comparator.json`, `formalization.yaml` — formalization metadata
- `VERIFICATION_BUNDLE.json`, `REFEREE_AUDIT.md` — 5-gate verification and audit records
- `IDENTITY_COMMITMENT.txt` — public cryptographic identity commitment (`whetstone-math`)
- `LICENSE` — Apache License 2.0

## Provenance and AI Assistance

The local search over $\mathrm{PGL}(2, q)$-invariant colorings, the Lean 4
formalization, the independent Python checker, and the companion note were
prepared with AI assistance under human direction and review. An automated
cross-family referee audit (`gpt-6.2-astra`) is recorded in
`REFEREE_AUDIT.md`. All mathematical claims are mechanically checked by Lean 4,
`leanchecker`, `nanoda_bin`, `verify_independent.py`, and `verify_projective.cpp`.
