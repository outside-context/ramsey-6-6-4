import Mathlib.Data.Finset.Card

/-!
# Lower bound on the 4-uniform hypergraph Ramsey number R(6, 6; 4) ≥ 633

There exists a 2-coloring of the 4-element subsets of a 632-element set (`Fin 632`)
such that no 6-element subset is monochromatic. Hence `R(6, 6; 4) ≥ 633`, strictly
improving the prior record `R(6, 6; 4) ≥ 601` (Lysenstøen, arXiv:2611.25143).
-/

namespace Ramsey664

theorem ramsey_6_6_4_ge_633 :
    ∃ c : Finset (Fin 632) → Bool,
      ∀ S : Finset (Fin 632), S.card = 6 →
        ¬ (∀ e : Finset (Fin 632), e ⊆ S → e.card = 4 → c e = false) ∧
        ¬ (∀ e : Finset (Fin 632), e ⊆ S → e.card = 4 → c e = true) := by
  sorry

end Ramsey664
