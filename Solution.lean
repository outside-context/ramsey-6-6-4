import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import RamseyData
import CheckAll

/-!
# Formal Proof of R(6, 6; 4) ≥ 633

Constructive proof via a `PGL(2, 631)`-invariant 2-coloring of the 4-element subsets
of the projective line `L_631 = F_631 ∪ {∞}` (632 points), represented as `Fin 632`.
Every finite verification step is proved by kernel reflexivity (`rfl`) with zero
`native_decide`, zero `sorry`, and standard axioms only.
-/

namespace Ramsey664

private abbrev F := ZMod 631
private abbrev Pt := Fin 632

private instance : Fact (Nat.Prime 631) := ⟨by norm_num⟩

-- Tiny Bool/Nat helper lemmas
private theorem blt_eq_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

private theorem blt_eq_false_iff (a b : Nat) : Nat.blt a b = false ↔ b ≤ a := by
  rw [Bool.eq_false_iff, ne_eq, blt_eq_true_iff, Nat.not_lt]

private theorem beq_eq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by
  simp

private theorem beq_eq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, beq_eq_true_iff]

-- ============================================================================
-- Section 1: Soundness of binary-tree finite checks in RamseyData
-- ============================================================================

private theorem allTree_sound (f : Nat → Bool) :
    ∀ (d lo : Nat), allTree f d lo = true →
      ∀ a : Nat, lo ≤ a → a < lo + 2 ^ d → a < qVal → f a = true
  | 0, lo, h, a, hlo, hhi, hq => by
    have ha : a = lo := by omega
    subst ha
    have hlt : Nat.blt a qVal = true := (blt_eq_true_iff a qVal).mpr hq
    simp only [allTree, hlt] at h
    exact h
  | d + 1, lo, h, a, hlo, hhi, hq => by
    simp only [allTree] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases hcmp : Nat.blt (lo + 2 ^ d) qVal
    · rw [hcmp] at h
      have hge : qVal ≤ lo + 2 ^ d := (blt_eq_false_iff _ _).mp hcmp
      exact allTree_sound f d lo h a hlo (by omega) hq
    · rw [hcmp] at h
      simp only [Bool.and_eq_true] at h
      by_cases hlt : a < lo + 2 ^ d
      · exact allTree_sound f d lo h.1 a hlo hlt hq
      · exact allTree_sound f d (lo + 2 ^ d) h.2 a (by omega) (by omega) hq

private theorem invNat_spec {a : Nat} (ha : a < 631) (h0 : a ≠ 0) :
    (a * invNat a) % 631 = 1 ∧ invNat a < 631 := by
  have h := allTree_sound checkInvProp 10 0 invProp_ok a (Nat.zero_le _) (by omega) ha
  have hbeq : Nat.beq a 0 = false := (beq_eq_false_iff a 0).mpr h0
  simp only [checkInvProp, hbeq, Bool.and_eq_true, beq_eq_true_iff, blt_eq_true_iff, qVal] at h
  exact h

private theorem colBit_inv {a : Nat} (ha : a < 631) (h2 : 2 ≤ a) :
    colBit (invNat a) = colBit a := by
  have h := allTree_sound checkColInvProp 10 0 colInvProp_ok a (Nat.zero_le _) (by omega) ha
  have hblt : Nat.blt a 2 = false := (blt_eq_false_iff a 2).mpr h2
  simp only [checkColInvProp, hblt, Bool.and_eq_true, beq_eq_true_iff] at h
  have h1 := h.1
  cases hci : colBit (invNat a) <;> cases hca : colBit a <;> simp_all

private theorem colBit_one_sub {a : Nat} (ha : a < 631) (h2 : 2 ≤ a) :
    colBit ((632 - a) % 631) = colBit a := by
  have h := allTree_sound checkColInvProp 10 0 colInvProp_ok a (Nat.zero_le _) (by omega) ha
  have hblt : Nat.blt a 2 = false := (blt_eq_false_iff a 2).mpr h2
  simp only [checkColInvProp, hblt, Bool.and_eq_true, beq_eq_true_iff, qVal] at h
  have h2' := h.2
  cases hco : colBit ((632 - a) % 631) <;> cases hca : colBit a <;> simp_all

private theorem isRep_mem_repList {a : Nat} (ha : a < 631) (hr : isRep a = true) :
    a ∈ repList := by
  have h := allTree_sound checkIsRepMem 10 0 isRepMem_ok a (Nat.zero_le _) (by omega) ha
  simp only [checkIsRepMem, hr] at h
  exact List.mem_of_elem_eq_true h

private theorem orbit_has_rep {a : Nat} (ha : a < 631) (h2 : 2 ≤ a) :
    isRep a = true ∨
    isRep (invNat a) = true ∨
    isRep ((632 - a) % 631) = true ∨
    isRep (invNat ((632 - a) % 631)) = true ∨
    isRep ((a * invNat (a - 1)) % 631) = true ∨
    isRep (((a - 1) * invNat a) % 631) = true := by
  have h := allTree_sound checkOrbitRepProp 10 0 orbitRepProp_ok a (Nat.zero_le _) (by omega) ha
  have hblt : Nat.blt a 2 = false := (blt_eq_false_iff a 2).mpr h2
  simp only [checkOrbitRepProp, hblt, Bool.or_eq_true, qVal] at h
  rcases h with ((((h1 | h2') | h3) | h4) | h5) | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2')
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

-- ============================================================================
-- Section 2: Soundness of collectTree and checkPairs
-- ============================================================================

private theorem candAt_mem {x xm1 x_over_xm1 y : Nat} {c : Bool}
    (hy2 : 2 ≤ y) (hyq : y < qVal) (hyx : y ≠ x)
    (h1 : colBit y = c)
    (h2 : colBit ((x * invNat y) % qVal) = c)
    (h3 : colBit (((x_over_xm1 * (y - 1)) % qVal * invNat y) % qVal) = c)
    (h4 : colBit ((xm1 * invNat (y - 1)) % qVal) = c) :
    ⟨y, invNat y, invNat (y - 1)⟩ ∈ candAt x xm1 x_over_xm1 c y := by
  have hc1 : Nat.blt y 2 = false := (blt_eq_false_iff y 2).mpr hy2
  have hc2 : Nat.blt y qVal = true := (blt_eq_true_iff y qVal).mpr hyq
  have hc3 : Nat.beq y x = false := (beq_eq_false_iff y x).mpr hyx
  simp only [candAt, hc1, hc2, hc3, Bool.not_true, Bool.false_or, h1, h2, h3, h4,
    Bool.xor_self, List.mem_singleton]

private theorem collectTree_mem (x xm1 x_over_xm1 : Nat) (c : Bool) :
    ∀ (d lo y : Nat), lo ≤ y → y < lo + 2 ^ d → y < qVal →
      (⟨y, invNat y, invNat (y - 1)⟩ ∈ candAt x xm1 x_over_xm1 c y) →
      ⟨y, invNat y, invNat (y - 1)⟩ ∈ collectTree x xm1 x_over_xm1 c d lo
  | 0, lo, y, hlo, hhi, _, hmem => by
    have : y = lo := by omega
    subst this
    exact hmem
  | d + 1, lo, y, hlo, hhi, hq, hmem => by
    simp only [collectTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases hcmp : Nat.blt (lo + 2 ^ d) qVal
    · have hge : qVal ≤ lo + 2 ^ d := (blt_eq_false_iff _ _).mp hcmp
      exact collectTree_mem x xm1 x_over_xm1 c d lo y hlo (by omega) hq hmem
    · simp only [List.mem_append]
      by_cases hlt : y < lo + 2 ^ d
      · exact Or.inl (collectTree_mem x xm1 x_over_xm1 c d lo y hlo hlt hq hmem)
      · exact Or.inr (collectTree_mem x xm1 x_over_xm1 c d (lo + 2 ^ d) y (by omega) (by omega) hq hmem)

private theorem collectTree_pair_order (x xm1 x_over_xm1 : Nat) (c : Bool) :
    ∀ (d lo y z : Nat), lo ≤ y → y < z → z < lo + 2 ^ d → z < qVal →
      (⟨y, invNat y, invNat (y - 1)⟩ ∈ candAt x xm1 x_over_xm1 c y) →
      (⟨z, invNat z, invNat (z - 1)⟩ ∈ candAt x xm1 x_over_xm1 c z) →
      ∃ pre mid post,
        collectTree x xm1 x_over_xm1 c d lo =
          pre ++ ⟨y, invNat y, invNat (y - 1)⟩ :: mid ++ ⟨z, invNat z, invNat (z - 1)⟩ :: post
  | 0, lo, y, z, hlo, hyz, hhi, _, _, _ => by omega
  | d + 1, lo, y, z, hlo, hyz, hhi, hq, hmy, hmz => by
    simp only [collectTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases hcmp : Nat.blt (lo + 2 ^ d) qVal
    · have hge : qVal ≤ lo + 2 ^ d := (blt_eq_false_iff _ _).mp hcmp
      exact collectTree_pair_order x xm1 x_over_xm1 c d lo y z hlo hyz (by omega) hq hmy hmz
    · by_cases hzlt : z < lo + 2 ^ d
      · obtain ⟨pre, mid, post, hEq⟩ :=
          collectTree_pair_order x xm1 x_over_xm1 c d lo y z hlo hyz hzlt hq hmy hmz
        refine ⟨pre, mid, post ++ collectTree x xm1 x_over_xm1 c d (lo + 2 ^ d), ?_⟩
        rw [hEq]
        simp [List.append_assoc]
      · by_cases hylt : y < lo + 2 ^ d
        · have hyL := collectTree_mem x xm1 x_over_xm1 c d lo y hlo hylt (by omega) hmy
          have hzR := collectTree_mem x xm1 x_over_xm1 c d (lo + 2 ^ d) z (by omega) (by omega) hq hmz
          obtain ⟨p1, s1, hL⟩ := List.append_of_mem hyL
          obtain ⟨p2, s2, hR⟩ := List.append_of_mem hzR
          refine ⟨p1, s1 ++ p2, s2, ?_⟩
          rw [hL, hR]
          simp [List.append_assoc]
        · obtain ⟨pre, mid, post, hEq⟩ :=
            collectTree_pair_order x xm1 x_over_xm1 c d (lo + 2 ^ d) y z (by omega) hyz (by omega) hq hmy hmz
          refine ⟨collectTree x xm1 x_over_xm1 c d lo ++ pre, mid, post, ?_⟩
          rw [hEq]
          simp [List.append_assoc]

private theorem anyBad_false_of_mem {x y ym1 y_over_ym1 y_m_x : Nat} {c : Bool} {cz : Cand} :
    ∀ {L : List Cand}, anyBad x y ym1 y_over_ym1 y_m_x c L = false → cz ∈ L →
      pairBad x y ym1 y_over_ym1 y_m_x c cz = false
  | [], _, hmem => by cases hmem
  | hd :: tl, h, hmem => by
    simp only [anyBad] at h
    cases hpb : pairBad x y ym1 y_over_ym1 y_m_x c hd
    · rw [hpb] at h
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · exact hpb
      · exact anyBad_false_of_mem h htl
    · rw [hpb] at h
      cases h

private theorem checkPairs_pair_false {x : Nat} {c : Bool} {cy cz : Cand} :
    ∀ {pre mid post : List Cand},
      checkPairs x c (pre ++ cy :: mid ++ cz :: post) = true →
      pairBad x cy.y (cy.y - 1) ((cy.y * cy.invYm1) % qVal) ((cy.y + qVal - x) % qVal) c cz = false
  | [], mid, post, h => by
    simp only [List.nil_append, List.cons_append, checkPairs] at h
    cases hab : anyBad x cy.y (cy.y - 1) ((cy.y * cy.invYm1) % qVal) ((cy.y + qVal - x) % qVal) c (mid ++ cz :: post)
    · exact anyBad_false_of_mem hab (by simp)
    · rw [hab] at h
      cases h
  | hd :: tl, mid, post, h => by
    simp only [List.cons_append, checkPairs] at h
    cases hab : anyBad x hd.y (hd.y - 1) ((hd.y * hd.invYm1) % qVal) ((hd.y + qVal - x) % qVal) c (tl ++ cy :: mid ++ cz :: post)
    · rw [hab] at h
      exact checkPairs_pair_false h
    · rw [hab] at h
      cases h

private theorem checkRep_no_mono {x y z : Nat}
    (hrep : x ∈ repList)
    (hy2 : 2 ≤ y) (hyz : y < z) (hzq : z < 631) (hyx : y ≠ x) (hzx : z ≠ x)
    (h4_1 : colBit y = colBit x)
    (h4_2 : colBit ((x * invNat y) % 631) = colBit x)
    (h4_3 : colBit (((((x * invNat (x - 1)) % 631) * (y - 1)) % 631 * invNat y) % 631) = colBit x)
    (h4_4 : colBit (((x - 1) * invNat (y - 1)) % 631) = colBit x)
    (h4_5 : colBit z = colBit x)
    (h4_6 : colBit ((x * invNat z) % 631) = colBit x)
    (h4_7 : colBit (((((x * invNat (x - 1)) % 631) * (z - 1)) % 631 * invNat z) % 631) = colBit x)
    (h4_8 : colBit (((x - 1) * invNat (z - 1)) % 631) = colBit x)
    (h6_1 : colBit ((y * invNat z) % 631) = colBit x)
    (h6_2 : colBit (((y - 1) * invNat (z - 1)) % 631) = colBit x)
    (h6_3 : colBit (((((y * invNat (y - 1)) % 631) * (z - 1)) % 631 * invNat z) % 631) = colBit x)
    (h6_4 : colBit ((((z + 631 - x) % 631) * invNat (z - y)) % 631) = colBit x)
    (h6_5 : colBit ((((y * ((z + 631 - x) % 631)) % 631) * ((invNat z * invNat ((y + 631 - x) % 631)) % 631)) % 631) = colBit x)
    (h6_6 : colBit (((((y - 1) * ((z + 631 - x) % 631)) % 631) * ((invNat (z - 1) * invNat ((y + 631 - x) % 631)) % 631)) % 631) = colBit x) :
    False := by
  have hcr : checkRep x = true := checkRep_of_mem hrep
  simp only [checkRep] at hcr
  have hyq : y < qVal := by dsimp [qVal]; omega
  have hmy := candAt_mem (x := x) (xm1 := x - 1) (x_over_xm1 := (x * invNat (x - 1)) % qVal)
    (c := colBit x) hy2 hyq hyx h4_1 h4_2 h4_3 h4_4
  have hmz := candAt_mem (x := x) (xm1 := x - 1) (x_over_xm1 := (x * invNat (x - 1)) % qVal)
    (c := colBit x) (by omega) hzq hzx h4_5 h4_6 h4_7 h4_8
  obtain ⟨pre, mid, post, hEq⟩ :=
    collectTree_pair_order x (x - 1) ((x * invNat (x - 1)) % qVal) (colBit x)
      10 0 y z (Nat.zero_le _) hyz (by omega) hzq hmy hmz
  rw [hEq] at hcr
  have hpb := checkPairs_pair_false hcr
  simp only [pairBad, qVal, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, Bool.xor_self, Bool.not_false] at hpb
  cases hpb

-- ============================================================================
-- Section 3: Field ZMod 631 <-> Nat arithmetic bridge
-- ============================================================================

private def colF (u : F) : Bool := colBit u.val

private theorem val_lt_631 (u : F) : u.val < 631 := ZMod.val_lt u

private theorem invNat_eq_inv_val {u : F} (hu : u ≠ 0) : invNat u.val = u⁻¹.val := by
  have h0 : u.val ≠ 0 := fun h => hu ((ZMod.val_eq_zero u).mp h)
  obtain ⟨hmul, hlt⟩ := invNat_spec (val_lt_631 u) h0
  have hcast : u * (invNat u.val : F) = 1 := by
    have h1 : ((u.val * invNat u.val : Nat) : F) = (1 : F) := by
      rw [← ZMod.natCast_mod, hmul]
      rfl
    rw [Nat.cast_mul, ZMod.natCast_zmod_val] at h1
    exact h1
  have hinv : (invNat u.val : F) = u⁻¹ := by
    calc (invNat u.val : F) = u⁻¹ * (u * (invNat u.val : F)) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    _ = u⁻¹ := by rw [hcast, mul_one]
  rw [← hinv, ZMod.val_natCast_of_lt hlt]

private theorem val_div_eq {u v : F} (hv : v ≠ 0) :
    (u / v).val = (u.val * invNat v.val) % 631 := by
  rw [div_eq_mul_inv, invNat_eq_inv_val hv, ZMod.val_mul]

private theorem val_ge_two {u : F} (h0 : u ≠ 0) (h1 : u ≠ 1) : 2 ≤ u.val := by
  have hv0 : u.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero u).mp h)
  have hv1 : u.val ≠ 1 := by
    intro h
    apply h1
    rw [← ZMod.natCast_zmod_val u, h]
    rfl
  omega

private theorem val_sub_one {u : F} (h0 : u ≠ 0) : (u - 1).val = u.val - 1 := by
  have hv0 : u.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero u).mp h)
  have hlt : u.val - 1 < 631 := by have := val_lt_631 u; omega
  have hcast : ((u.val - 1 : Nat) : F) = u - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ u.val), ZMod.natCast_zmod_val, Nat.cast_one]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private theorem val_one_sub {u : F} : (1 - u).val = (632 - u.val) % 631 := by
  have hlt := val_lt_631 u
  have hcast : ((632 - u.val : Nat) : F) = 1 - u := by
    rw [Nat.cast_sub (by omega : u.val ≤ 632), ZMod.natCast_zmod_val]
    have h632 : ((632 : Nat) : F) = 1 := by decide
    rw [h632]
  rw [← hcast, ZMod.val_natCast]

private theorem val_sub_eq {u v : F} : (u - v).val = (u.val + 631 - v.val) % 631 := by
  have hlt := val_lt_631 v
  have hcast : ((u.val + 631 - v.val : Nat) : F) = u - v := by
    rw [Nat.cast_sub (by omega : v.val ≤ u.val + 631), Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have h631 : ((631 : Nat) : F) = 0 := by decide
    rw [h631, add_zero]
  rw [← hcast, ZMod.val_natCast]

private theorem val_sub_of_lt {u v : F} (h : v.val < u.val) : (u - v).val = u.val - v.val := by
  have hlt := val_lt_631 u
  have hcast : ((u.val - v.val : Nat) : F) = u - v := by
    rw [Nat.cast_sub (by omega : v.val ≤ u.val), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem colF_inv {u : F} (h0 : u ≠ 0) (h1 : u ≠ 1) : colF u⁻¹ = colF u := by
  simp only [colF]
  rw [← invNat_eq_inv_val h0]
  exact colBit_inv (val_lt_631 u) (val_ge_two h0 h1)

private theorem colF_one_sub {u : F} (h0 : u ≠ 0) (h1 : u ≠ 1) : colF (1 - u) = colF u := by
  simp only [colF, val_one_sub]
  exact colBit_one_sub (val_lt_631 u) (val_ge_two h0 h1)

-- ============================================================================
-- Section 4: Projective line L_631, homogeneous determinants, cross-ratios
-- ============================================================================

private def hom (p : Pt) : F × F :=
  if p.val < 631 then ((p.val : F), 1) else (1, 0)

private def hdet (u v : F × F) : F := u.1 * v.2 - u.2 * v.1

private theorem hdet_ne_zero {a b : Pt} (hab : a ≠ b) : hdet (hom a) (hom b) ≠ 0 := by
  unfold hom hdet
  split_ifs with ha hb hb
  · simp only [mul_one, one_mul, sub_ne_zero]
    intro heq
    apply hab
    apply Fin.ext
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact h1
  · simp
  · simp
  · exfalso
    apply hab
    apply Fin.ext
    omega

private def cr4 (a b c d : Pt) : F :=
  (hdet (hom a) (hom c) * hdet (hom b) (hom d)) /
  (hdet (hom a) (hom d) * hdet (hom b) (hom c))

private theorem plucker (u v w z : F × F) :
    hdet u w * hdet v z - hdet u z * hdet v w = hdet u v * hdet w z := by
  unfold hdet; ring

private theorem cr4_ne_zero {a b c d : Pt}
    (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) (hbc : b ≠ c) :
    cr4 a b c d ≠ 0 := by
  unfold cr4
  exact div_ne_zero
    (mul_ne_zero (hdet_ne_zero hac) (hdet_ne_zero hbd))
    (mul_ne_zero (hdet_ne_zero had) (hdet_ne_zero hbc))

private theorem cr4_ne_one {a b c d : Pt}
    (hab : a ≠ b) (_hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (_hbd : b ≠ d) (hcd : c ≠ d) :
    cr4 a b c d ≠ 1 := by
  unfold cr4
  have hden : hdet (hom a) (hom d) * hdet (hom b) (hom c) ≠ 0 :=
    mul_ne_zero (hdet_ne_zero had) (hdet_ne_zero hbc)
  intro heq
  have hmul : hdet (hom a) (hom c) * hdet (hom b) (hom d) =
      hdet (hom a) (hom d) * hdet (hom b) (hom c) := (div_eq_one_iff_eq hden).mp heq
  have hpl := plucker (hom a) (hom b) (hom c) (hom d)
  rw [hmul, sub_self] at hpl
  have hnz : hdet (hom a) (hom b) * hdet (hom c) (hom d) ≠ 0 :=
    mul_ne_zero (hdet_ne_zero hab) (hdet_ne_zero hcd)
  exact hnz hpl.symm

private def colPt4 (a b c d : Pt) : Bool := colF (cr4 a b c d)

private theorem cr4_swap01 {a b c d : Pt}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    cr4 b a c d = (cr4 a b c d)⁻¹ := by
  unfold cr4
  have h1 := hdet_ne_zero hac; have h2 := hdet_ne_zero had
  have h3 := hdet_ne_zero hbc; have h4 := hdet_ne_zero hbd
  field_simp

private theorem cr4_swap23 {a b c d : Pt}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    cr4 a b d c = (cr4 a b c d)⁻¹ := by
  unfold cr4
  have h1 := hdet_ne_zero hac; have h2 := hdet_ne_zero had
  have h3 := hdet_ne_zero hbc; have h4 := hdet_ne_zero hbd
  field_simp

private theorem cr4_swap12 {a b c d : Pt}
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    cr4 a c b d = 1 - cr4 a b c d := by
  unfold cr4
  have h1 := hdet_ne_zero had; have h2 := hdet_ne_zero hbc
  have h4 := hdet_ne_zero hbd
  have hcb : hdet (hom c) (hom b) ≠ 0 := hdet_ne_zero hbc.symm
  field_simp
  unfold hdet; ring

private theorem colPt4_swap01 {a b c d : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    colPt4 b a c d = colPt4 a b c d := by
  simp only [colPt4, cr4_swap01 hac had hbc hbd]
  exact colF_inv (cr4_ne_zero hac hbd had hbc) (cr4_ne_one hab hac had hbc hbd hcd)

private theorem colPt4_swap23 {a b c d : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    colPt4 a b d c = colPt4 a b c d := by
  simp only [colPt4, cr4_swap23 hac had hbc hbd]
  exact colF_inv (cr4_ne_zero hac hbd had hbc) (cr4_ne_one hab hac had hbc hbd hcd)

private theorem colPt4_swap12 {a b c d : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    colPt4 a c b d = colPt4 a b c d := by
  simp only [colPt4, cr4_swap12 had hbc hbd]
  exact colF_one_sub (cr4_ne_zero hac hbd had hbc) (cr4_ne_one hab hac had hbc hbd hcd)

private def coloring (e : Finset Pt) : Bool :=
  match e.sort (· ≤ ·) with
  | [a, b, c, d] => colPt4 a b c d
  | _ => false

-- Clean bubble-sort proof: any 4 distinct elements can be sorted by swap01/swap12/swap23
private theorem colPt4_sort4 (x y z w : Pt)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ p q r s : Pt, p < q ∧ q < r ∧ r < s ∧
      [x, y, z, w].Perm [p, q, r, s] ∧ colPt4 x y z w = colPt4 p q r s := by
  -- 3-pass insertion/bubble: first put max into slot 3, then sort slots 0..2
  -- Bubble pass 1: compare (0,1), (1,2), (2,3) -> largest element lands at slot 3!
  have pass01 : ∀ (a b c d : Pt), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ a' b', a' < b' ∧ a' ≠ c ∧ a' ≠ d ∧ b' ≠ c ∧ b' ≠ d ∧
        (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧
        [a, b, c, d].Perm [a', b', c, d] ∧ colPt4 a b c d = colPt4 a' b' c d := by
    intro a b c d hab hac had hbc hbd hcd
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hac, had, hbc, hbd, Or.inl ⟨rfl, rfl⟩, List.Perm.refl _, rfl⟩
    · exact ⟨b, a, h, hbc, hbd, hac, had, Or.inr ⟨rfl, rfl⟩, List.Perm.swap b a [c, d],
        (colPt4_swap01 hab hac had hbc hbd hcd).symm⟩
  have pass12 : ∀ (a b c d : Pt), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ b' c', b' < c' ∧ a ≠ b' ∧ a ≠ c' ∧ b' ≠ d ∧ c' ≠ d ∧
        (b' = b ∧ c' = c ∨ b' = c ∧ c' = b) ∧
        [a, b, c, d].Perm [a, b', c', d] ∧ colPt4 a b c d = colPt4 a b' c' d := by
    intro a b c d hab hac had hbc hbd hcd
    rcases lt_or_gt_of_ne hbc with h | h
    · exact ⟨b, c, h, hab, hac, hbd, hcd, Or.inl ⟨rfl, rfl⟩, List.Perm.refl _, rfl⟩
    · exact ⟨c, b, h, hac, hab, hcd, hbd, Or.inr ⟨rfl, rfl⟩,
        List.Perm.cons a (List.Perm.swap c b [d]),
        (colPt4_swap12 hab hac had hbc hbd hcd).symm⟩
  have pass23 : ∀ (a b c d : Pt), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ c' d', c' < d' ∧ a ≠ c' ∧ a ≠ d' ∧ b ≠ c' ∧ b ≠ d' ∧
        (c' = c ∧ d' = d ∨ c' = d ∧ d' = c) ∧
        [a, b, c, d].Perm [a, b, c', d'] ∧ colPt4 a b c d = colPt4 a b c' d' := by
    intro a b c d hab hac had hbc hbd hcd
    rcases lt_or_gt_of_ne hcd with h | h
    · exact ⟨c, d, h, hac, had, hbc, hbd, Or.inl ⟨rfl, rfl⟩, List.Perm.refl _, rfl⟩
    · exact ⟨d, c, h, had, hac, hbd, hbc, Or.inr ⟨rfl, rfl⟩,
        List.Perm.cons a (List.Perm.cons b (List.Perm.swap d c [])),
        (colPt4_swap23 hab hac had hbc hbd hcd).symm⟩
  -- Pass 1: (0,1), (1,2), (2,3) -> d1 > a1, b2, c2
  obtain ⟨a1, b1, h1ab, h1ac, h1ad, h1bc, h1bd, _, p1, c1⟩ := pass01 x y z w hxy hxz hxw hyz hyw hzw
  obtain ⟨b2, c2, h2bc, h2ab, h2ac, h2bd, h2cd, h2or, p2, c2'⟩ := pass12 a1 b1 z w (ne_of_lt h1ab) h1ac h1ad h1bc h1bd hzw
  obtain ⟨c3, d3, h3cd, h3ac, h3ad, h3bc, h3bd, h3or, p3, c3'⟩ := pass23 a1 b2 c2 w h2ab h2ac h1ad (ne_of_lt h2bc) h2bd h2cd
  -- Now d3 is strictly greater than a1, b2, c3!
  have ha1_d3 : a1 < d3 := by
    have h1 : a1 < c2 := by rcases h2or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact lt_trans h1ab h2bc; exact h1ab
    rcases h3or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact lt_trans h1 h3cd; exact h1
  have hb2_d3 : b2 < d3 := by rcases h3or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact lt_trans h2bc h3cd; exact h2bc
  -- Pass 2: (0,1), (1,2) -> c5 > a4, b5 (and both < d3!)
  obtain ⟨a4, b4, h4ab, h4ac, h4ad, h4bc, h4bd, h4or, p4, c4'⟩ := pass01 a1 b2 c3 d3 h2ab h3ac h3ad h3bc h3bd (ne_of_lt h3cd)
  obtain ⟨b5, c5, h5bc, h5ab, h5ac, h5bd, h5cd, h5or, p5, c5'⟩ := pass12 a4 b4 c3 d3 (ne_of_lt h4ab) h4ac h4ad h4bc h4bd (ne_of_lt h3cd)
  -- Pass 3: (0,1) -> a6 < b6 < c5 < d3!
  obtain ⟨a6, b6, h6ab, h6ac, h6ad, h6bc, h6bd, h6or, p6, c6'⟩ := pass01 a4 b5 c5 d3 h5ab h5ac h4ad (ne_of_lt h5bc) h5bd h5cd
  have hb6_c5 : b6 < c5 := by
    have ha4_c5 : a4 < c5 := by rcases h5or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact lt_trans h4ab h5bc; exact h4ab
    rcases h6or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h5bc; exact ha4_c5
  have hc5_d3 : c5 < d3 := by
    have hb4_d3 : b4 < d3 := by rcases h4or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb2_d3; exact ha1_d3
    rcases h5or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h3cd; exact hb4_d3
  exact ⟨a6, b6, c5, d3, h6ab, hb6_c5, hc5_d3,
    p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6)))),
    by rw [c1, c2', c3', c4', c5', c6']⟩

private theorem colPt4_eq_of_perm4 {a b c d a' b' c' d' : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hperm : [a, b, c, d].Perm [a', b', c', d']) :
    colPt4 a b c d = colPt4 a' b' c' d' := by
  have hnd : [a, b, c, d].Nodup := by
    simp [List.nodup_cons, hab, hac, had, hbc, hbd, hcd]
  have hnd' : [a', b', c', d'].Nodup := hperm.nodup_iff.mp hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hnd'
  have ha'b' : a' ≠ b' := hnd'.1.1
  have ha'c' : a' ≠ c' := hnd'.1.2.1
  have ha'd' : a' ≠ d' := hnd'.1.2.2
  have hb'c' : b' ≠ c' := hnd'.2.1.1
  have hb'd' : b' ≠ d' := hnd'.2.1.2
  have hc'd' : c' ≠ d' := hnd'.2.2.1
  obtain ⟨p1, q1, r1, s1, h1pq, h1qr, h1rs, hp1, hc1⟩ := colPt4_sort4 a b c d hab hac had hbc hbd hcd
  obtain ⟨p2, q2, r2, s2, h2pq, h2qr, h2rs, hp2, hc2⟩ := colPt4_sort4 a' b' c' d' ha'b' ha'c' ha'd' hb'c' hb'd' hc'd'
  have hpp : [p1, q1, r1, s1].Perm [p2, q2, r2, s2] := hp1.symm.trans (hperm.trans hp2)
  have hs1 : [p1, q1, r1, s1].Pairwise (· ≤ ·) := by
    simp [le_of_lt h1pq, le_of_lt h1qr, le_of_lt h1rs,
      le_of_lt (lt_trans h1pq h1qr), le_of_lt (lt_trans h1qr h1rs),
      le_of_lt (lt_trans (lt_trans h1pq h1qr) h1rs)]
  have hs2 : [p2, q2, r2, s2].Pairwise (· ≤ ·) := by
    simp [le_of_lt h2pq, le_of_lt h2qr, le_of_lt h2rs,
      le_of_lt (lt_trans h2pq h2qr), le_of_lt (lt_trans h2qr h2rs),
      le_of_lt (lt_trans (lt_trans h2pq h2qr) h2rs)]
  have heq : [p1, q1, r1, s1] = [p2, q2, r2, s2] :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hs1 hs2 hpp
  simp only [List.cons.injEq, and_true] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  rw [hc1, hc2]

private theorem coloring_quad {a b c d : Pt}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    coloring ({a, b, c, d} : Finset Pt) = colPt4 a b c d := by
  unfold coloring
  set L := ({a, b, c, d} : Finset Pt).sort (· ≤ ·) with hL
  have hlen : L.length = 4 := by
    rw [hL, Finset.length_sort]
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  match hLeq : L with
  | [a', b', c', d'] =>
    have hnd1 : [a, b, c, d].Nodup := by
      simp [List.nodup_cons, hab, hac, had, hbc, hbd, hcd]
    have hnd2 : [a', b', c', d'].Nodup := by
      rw [hL]; exact Finset.sort_nodup _ _
    have hperm : [a, b, c, d].Perm [a', b', c', d'] := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro x
      rw [hL, Finset.mem_sort]
      simp
    exact (colPt4_eq_of_perm4 hab hac had hbc hbd hcd hperm).symm
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

-- ============================================================================
-- Section 5: 15 Cross-Ratio Rational Identities & S_3 Orbit Normalization
-- ============================================================================

private theorem cr4_inj {p0 p1 p2 a b : Pt}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0a : p0 ≠ a) (_h1a : p1 ≠ a) (h0b : p0 ≠ b) (_h1b : p1 ≠ b)
    (heq : cr4 p0 p1 p2 a = cr4 p0 p1 p2 b) : a = b := by
  by_contra hab
  unfold cr4 at heq
  have hd02 := hdet_ne_zero h02
  have hd0a := hdet_ne_zero h0a
  have hd12 := hdet_ne_zero h12
  have hd0b := hdet_ne_zero h0b
  have h1 := (div_eq_div_iff (mul_ne_zero hd0a hd12) (mul_ne_zero hd0b hd12)).mp heq
  have h2 : hdet (hom p0) (hom p2) * hdet (hom p1) (hom p2) *
      (hdet (hom p1) (hom a) * hdet (hom p0) (hom b) - hdet (hom p1) (hom b) * hdet (hom p0) (hom a)) = 0 := by
    linear_combination h1
  have h3 : hdet (hom p1) (hom a) * hdet (hom p0) (hom b) - hdet (hom p1) (hom b) * hdet (hom p0) (hom a) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (mul_ne_zero hd02 hd12)
    · exact h
  have hpl : hdet (hom p1) (hom a) * hdet (hom p0) (hom b) - hdet (hom p1) (hom b) * hdet (hom p0) (hom a) =
      hdet (hom p1) (hom p0) * hdet (hom a) (hom b) := by
    unfold hdet; ring
  rw [hpl] at h3
  exact mul_ne_zero (hdet_ne_zero h01.symm) (hdet_ne_zero hab) h3

private theorem hdet_swap (u v : F × F) : hdet u v = -hdet v u := by
  unfold hdet; ring

private theorem cr4_sub_one {p0 p1 p2 a : Pt}
    (h0a : p0 ≠ a) (h12 : p1 ≠ p2) :
    cr4 p0 p1 p2 a - 1 =
      (hdet (hom p0) (hom p1) * hdet (hom p2) (hom a)) /
      (hdet (hom p0) (hom a) * hdet (hom p1) (hom p2)) := by
  unfold cr4
  have h1 := hdet_ne_zero h0a; have h2 := hdet_ne_zero h12
  field_simp
  unfold hdet; ring

private theorem cr4_sub_cr4 {p0 p1 p2 a b : Pt}
    (h0a : p0 ≠ a) (h0b : p0 ≠ b) (h12 : p1 ≠ p2) :
    cr4 p0 p1 p2 a - cr4 p0 p1 p2 b =
      (hdet (hom p0) (hom p2) * hdet (hom p1) (hom p0) * hdet (hom a) (hom b)) /
      (hdet (hom p0) (hom a) * hdet (hom p0) (hom b) * hdet (hom p1) (hom p2)) := by
  unfold cr4
  have h1 := hdet_ne_zero h0a; have h2 := hdet_ne_zero h0b; have h3 := hdet_ne_zero h12
  field_simp
  unfold hdet; ring

private theorem cr4_s3_orb {p0 p1 p2 p3 : Pt}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    let x := cr4 p0 p1 p2 p3
    cr4 p1 p0 p2 p3 = x⁻¹ ∧
    cr4 p0 p2 p1 p3 = 1 - x ∧
    cr4 p2 p0 p1 p3 = (1 - x)⁻¹ ∧
    cr4 p2 p1 p0 p3 = x / (x - 1) ∧
    cr4 p1 p2 p0 p3 = (x - 1) / x := by
  intro x
  have h01' := hdet_ne_zero h01; have h02' := hdet_ne_zero h02; have h03' := hdet_ne_zero h03
  have h12' := hdet_ne_zero h12; have h13' := hdet_ne_zero h13; have h23' := hdet_ne_zero h23
  have h10' := hdet_ne_zero h01.symm; have h20' := hdet_ne_zero h02.symm; have h21' := hdet_ne_zero h12.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact cr4_swap01 h02 h03 h12 h13
  · exact cr4_swap12 h03 h12 h13
  · rw [cr4_swap01 h01 h03 h12.symm h23, cr4_swap12 h03 h12 h13]
  · dsimp only [x]
    rw [cr4_sub_one h03 h12]
    unfold cr4
    field_simp
    rw [hdet_swap (hom p2) (hom p0), hdet_swap (hom p1) (hom p0)]
    ring
  · dsimp only [x]
    rw [cr4_sub_one h03 h12]
    unfold cr4
    field_simp
    rw [hdet_swap (hom p1) (hom p0), hdet_swap (hom p2) (hom p0)]
    ring

private theorem cr4_12_ids {p0 p1 p2 p3 p4 p5 : Pt}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h04 : p0 ≠ p4) (h05 : p0 ≠ p5)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h15 : p1 ≠ p5)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h25 : p2 ≠ p5)
    (h34 : p3 ≠ p4) (h35 : p3 ≠ p5) (h45 : p4 ≠ p5) :
    let x := cr4 p0 p1 p2 p3
    let y := cr4 p0 p1 p2 p4
    let z := cr4 p0 p1 p2 p5
    cr4 p0 p1 p4 p3 = x / y ∧
    cr4 p0 p1 p5 p3 = x / z ∧
    cr4 p0 p1 p5 p4 = y / z ∧
    cr4 p0 p2 p4 p3 = (x - 1) / (y - 1) ∧
    cr4 p0 p2 p5 p3 = (x - 1) / (z - 1) ∧
    cr4 p0 p2 p5 p4 = (y - 1) / (z - 1) ∧
    cr4 p1 p2 p3 p4 = (x * (y - 1)) / (y * (x - 1)) ∧
    cr4 p1 p2 p3 p5 = (x * (z - 1)) / (z * (x - 1)) ∧
    cr4 p1 p2 p4 p5 = (y * (z - 1)) / (z * (y - 1)) ∧
    cr4 p0 p5 p4 p3 = (z - x) / (z - y) ∧
    cr4 p1 p3 p4 p5 = (y * (z - x)) / (z * (y - x)) ∧
    cr4 p2 p3 p4 p5 = ((y - 1) * (z - x)) / ((z - 1) * (y - x)) := by
  intro x y z
  have h01' := hdet_ne_zero h01; have h02' := hdet_ne_zero h02; have h03' := hdet_ne_zero h03
  have h04' := hdet_ne_zero h04; have h05' := hdet_ne_zero h05; have h12' := hdet_ne_zero h12
  have h13' := hdet_ne_zero h13; have h14' := hdet_ne_zero h14; have h15' := hdet_ne_zero h15
  have h23' := hdet_ne_zero h23; have h24' := hdet_ne_zero h24; have h25' := hdet_ne_zero h25
  have h34' := hdet_ne_zero h34; have h35' := hdet_ne_zero h35; have h45' := hdet_ne_zero h45
  have h10' := hdet_ne_zero h01.symm; have h43' := hdet_ne_zero h34.symm
  have h53' := hdet_ne_zero h35.symm; have h54' := hdet_ne_zero h45.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [x, y]; unfold cr4; field_simp
  · dsimp only [x, z]; unfold cr4; field_simp
  · dsimp only [y, z]; unfold cr4; field_simp
  · dsimp only [x, y]; rw [cr4_sub_one h03 h12, cr4_sub_one h04 h12]; unfold cr4; field_simp
  · dsimp only [x, z]; rw [cr4_sub_one h03 h12, cr4_sub_one h05 h12]; unfold cr4; field_simp
  · dsimp only [y, z]; rw [cr4_sub_one h04 h12, cr4_sub_one h05 h12]; unfold cr4; field_simp
  · dsimp only [x, y]; rw [cr4_sub_one h04 h12, cr4_sub_one h03 h12]; unfold cr4; field_simp
  · dsimp only [x, z]; rw [cr4_sub_one h05 h12, cr4_sub_one h03 h12]; unfold cr4; field_simp
  · dsimp only [y, z]; rw [cr4_sub_one h05 h12, cr4_sub_one h04 h12]; unfold cr4; field_simp
  · dsimp only [x, y, z]; rw [cr4_sub_cr4 h05 h03 h12, cr4_sub_cr4 h05 h04 h12]; unfold cr4; field_simp
  · dsimp only [x, y, z]; rw [cr4_sub_cr4 h05 h03 h12, cr4_sub_cr4 h04 h03 h12]; unfold cr4; field_simp
    rw [hdet_swap (hom p5) (hom p3), hdet_swap (hom p4) (hom p3)]
    ring
  · dsimp only [x, y, z]
    rw [cr4_sub_one h04 h12, cr4_sub_one h05 h12, cr4_sub_cr4 h05 h03 h12, cr4_sub_cr4 h04 h03 h12]
    unfold cr4; field_simp
    rw [hdet_swap (hom p5) (hom p3), hdet_swap (hom p4) (hom p3)]
    ring

private theorem no_mono_normalized {S : Finset Pt} {q0 q1 q2 p3 p4 p5 : Pt} {b : Bool}
    (hq0 : q0 ∈ S) (hq1 : q1 ∈ S) (hq2 : q2 ∈ S) (hp3 : p3 ∈ S) (hp4 : p4 ∈ S) (hp5 : p5 ∈ S)
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h03 : q0 ≠ p3) (h04 : q0 ≠ p4) (h05 : q0 ≠ p5)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ p3) (h14 : q1 ≠ p4) (h15 : q1 ≠ p5)
    (h23 : q2 ≠ p3) (h24 : q2 ≠ p4) (h25 : q2 ≠ p5)
    (h34 : p3 ≠ p4) (h35 : p3 ≠ p5) (h45 : p4 ≠ p5)
    (hrep : (cr4 q0 q1 q2 p3).val ∈ repList)
    (hyz_lt : (cr4 q0 q1 q2 p4).val < (cr4 q0 q1 q2 p5).val)
    (hmono : ∀ u v w t : Pt, u ∈ S → v ∈ S → w ∈ S → t ∈ S →
      u ≠ v → u ≠ w → u ≠ t → v ≠ w → v ≠ t → w ≠ t →
      colPt4 u v w t = b) : False := by
  set x : F := cr4 q0 q1 q2 p3
  set y : F := cr4 q0 q1 q2 p4
  set z : F := cr4 q0 q1 q2 p5
  have hx0 : x ≠ 0 := cr4_ne_zero h02 h13 h03 h12
  have hy0 : y ≠ 0 := cr4_ne_zero h02 h14 h04 h12
  have hz0 : z ≠ 0 := cr4_ne_zero h02 h15 h05 h12
  have hx1 : x ≠ 1 := cr4_ne_one h01 h02 h03 h12 h13 h23
  have hy1 : y ≠ 1 := cr4_ne_one h01 h02 h04 h12 h14 h24
  have hz1 : z ≠ 1 := cr4_ne_one h01 h02 h05 h12 h15 h25
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hym1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hyx_ne : y ≠ x := fun h => h34 (cr4_inj h01 h02 h12 h03 h13 h04 h14 h.symm)
  have hzx_ne : z ≠ x := fun h => h35 (cr4_inj h01 h02 h12 h03 h13 h05 h15 h.symm)
  have hzy_ne : z ≠ y := fun h => h45 (cr4_inj h01 h02 h12 h04 h14 h05 h15 h.symm)
  have hyx_sub : y - x ≠ 0 := sub_ne_zero.mpr hyx_ne
  have hzy_sub : z - y ≠ 0 := sub_ne_zero.mpr hzy_ne
  have hb_x : colF x = b := hmono q0 q1 q2 p3 hq0 hq1 hq2 hp3 h01 h02 h03 h12 h13 h23
  have hb_y : colF y = b := hmono q0 q1 q2 p4 hq0 hq1 hq2 hp4 h01 h02 h04 h12 h14 h24
  have hb_z : colF z = b := hmono q0 q1 q2 p5 hq0 hq1 hq2 hp5 h01 h02 h05 h12 h15 h25
  obtain ⟨id1, id2, id3, id4, id5, id6, id7, id8, id9, id10, id11, id12⟩ :=
    cr4_12_ids h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have hc1 : colF (x / y) = colF x := by
    rw [← id1, hb_x]; exact hmono q0 q1 p4 p3 hq0 hq1 hp4 hp3 h01 h04 h03 h14 h13 h34.symm
  have hc2 : colF (x / z) = colF x := by
    rw [← id2, hb_x]; exact hmono q0 q1 p5 p3 hq0 hq1 hp5 hp3 h01 h05 h03 h15 h13 h35.symm
  have hc3 : colF (y / z) = colF x := by
    rw [← id3, hb_x]; exact hmono q0 q1 p5 p4 hq0 hq1 hp5 hp4 h01 h05 h04 h15 h14 h45.symm
  have hc4 : colF ((x - 1) / (y - 1)) = colF x := by
    rw [← id4, hb_x]; exact hmono q0 q2 p4 p3 hq0 hq2 hp4 hp3 h02 h04 h03 h24 h23 h34.symm
  have hc5 : colF ((x - 1) / (z - 1)) = colF x := by
    rw [← id5, hb_x]; exact hmono q0 q2 p5 p3 hq0 hq2 hp5 hp3 h02 h05 h03 h25 h23 h35.symm
  have hc6 : colF ((y - 1) / (z - 1)) = colF x := by
    rw [← id6, hb_x]; exact hmono q0 q2 p5 p4 hq0 hq2 hp5 hp4 h02 h05 h04 h25 h24 h45.symm
  have hc7 : colF ((x * (y - 1)) / (y * (x - 1))) = colF x := by
    rw [← id7, hb_x]; exact hmono q1 q2 p3 p4 hq1 hq2 hp3 hp4 h12 h13 h14 h23 h24 h34
  have hc8 : colF ((x * (z - 1)) / (z * (x - 1))) = colF x := by
    rw [← id8, hb_x]; exact hmono q1 q2 p3 p5 hq1 hq2 hp3 hp5 h12 h13 h15 h23 h25 h35
  have hc9 : colF ((y * (z - 1)) / (z * (y - 1))) = colF x := by
    rw [← id9, hb_x]; exact hmono q1 q2 p4 p5 hq1 hq2 hp4 hp5 h12 h14 h15 h24 h25 h45
  have hc10 : colF ((z - x) / (z - y)) = colF x := by
    rw [← id10, hb_x]; exact hmono q0 p5 p4 p3 hq0 hp5 hp4 hp3 h05 h04 h03 h45.symm h35.symm h34.symm
  have hc11 : colF ((y * (z - x)) / (z * (y - x))) = colF x := by
    rw [← id11, hb_x]; exact hmono q1 p3 p4 p5 hq1 hp3 hp4 hp5 h13 h14 h15 h34 h35 h45
  have hc12 : colF (((y - 1) * (z - x)) / ((z - 1) * (y - x))) = colF x := by
    rw [← id12, hb_x]; exact hmono q2 p3 p4 p5 hq2 hp3 hp4 hp5 h23 h24 h25 h34 h35 h45
  have hval_xy1 : ((x * (y - 1)) / (y * (x - 1))).val =
      ((((x.val * invNat (x.val - 1)) % 631) * (y.val - 1)) % 631 * invNat y.val) % 631 := by
    have hrew : (x * (y - 1)) / (y * (x - 1)) = ((x / (x - 1)) * (y - 1)) / y := by field_simp
    rw [hrew, val_div_eq hy0, ZMod.val_mul, val_div_eq hxm1, val_sub_one hx0, val_sub_one hy0]
  have hval_xz1 : ((x * (z - 1)) / (z * (x - 1))).val =
      ((((x.val * invNat (x.val - 1)) % 631) * (z.val - 1)) % 631 * invNat z.val) % 631 := by
    have hrew : (x * (z - 1)) / (z * (x - 1)) = ((x / (x - 1)) * (z - 1)) / z := by field_simp
    rw [hrew, val_div_eq hz0, ZMod.val_mul, val_div_eq hxm1, val_sub_one hx0, val_sub_one hz0]
  have hval_yz1 : ((y * (z - 1)) / (z * (y - 1))).val =
      ((((y.val * invNat (y.val - 1)) % 631) * (z.val - 1)) % 631 * invNat z.val) % 631 := by
    have hrew : (y * (z - 1)) / (z * (y - 1)) = ((y / (y - 1)) * (z - 1)) / z := by field_simp
    rw [hrew, val_div_eq hz0, ZMod.val_mul, val_div_eq hym1, val_sub_one hy0, val_sub_one hz0]
  have hval_zxy : ((z - x) / (z - y)).val =
      (((z.val + 631 - x.val) % 631) * invNat (z.val - y.val)) % 631 := by
    rw [val_div_eq hzy_sub, val_sub_eq (u := z) (v := x), val_sub_of_lt hyz_lt]
  have hval_c11 : ((y * (z - x)) / (z * (y - x))).val =
      (((y.val * ((z.val + 631 - x.val) % 631)) % 631) *
        ((invNat z.val * invNat ((y.val + 631 - x.val) % 631)) % 631)) % 631 := by
    have hrew : (y * (z - x)) / (z * (y - x)) = (y * (z - x)) * (z⁻¹ * (y - x)⁻¹) := by field_simp
    rw [hrew, ZMod.val_mul, ZMod.val_mul, ZMod.val_mul,
        ← invNat_eq_inv_val hz0, ← invNat_eq_inv_val hyx_sub, val_sub_eq, val_sub_eq]
  have hval_c12 : (((y - 1) * (z - x)) / ((z - 1) * (y - x))).val =
      ((((y.val - 1) * ((z.val + 631 - x.val) % 631)) % 631) *
        ((invNat (z.val - 1) * invNat ((y.val + 631 - x.val) % 631)) % 631)) % 631 := by
    have hrew : ((y - 1) * (z - x)) / ((z - 1) * (y - x)) =
        ((y - 1) * (z - x)) * ((z - 1)⁻¹ * (y - x)⁻¹) := by field_simp
    rw [hrew, ZMod.val_mul, ZMod.val_mul, ZMod.val_mul,
        ← invNat_eq_inv_val hzm1, ← invNat_eq_inv_val hyx_sub,
        val_sub_one hy0, val_sub_one hz0, val_sub_eq, val_sub_eq]
  have hyx_val : y.val ≠ x.val := fun h => hyx_ne (ZMod.val_injective 631 h)
  have hzx_val : z.val ≠ x.val := fun h => hzx_ne (ZMod.val_injective 631 h)
  exact checkRep_no_mono hrep (val_ge_two hy0 hy1) hyz_lt (val_lt_631 z) hyx_val hzx_val
    (by simpa [colF] using hb_y.trans hb_x.symm)
    (by simpa [colF, val_div_eq hy0] using hc1)
    (by simpa [colF, hval_xy1] using hc7)
    (by simpa [colF, val_div_eq hym1, val_sub_one hx0, val_sub_one hy0] using hc4)
    (by simpa [colF] using hb_z.trans hb_x.symm)
    (by simpa [colF, val_div_eq hz0] using hc2)
    (by simpa [colF, hval_xz1] using hc8)
    (by simpa [colF, val_div_eq hzm1, val_sub_one hx0, val_sub_one hz0] using hc5)
    (by simpa [colF, val_div_eq hz0] using hc3)
    (by simpa [colF, val_div_eq hzm1, val_sub_one hy0, val_sub_one hz0] using hc6)
    (by simpa [colF, hval_yz1] using hc9)
    (by simpa [colF, hval_zxy] using hc10)
    (by simpa [colF, hval_c11] using hc11)
    (by simpa [colF, hval_c12] using hc12)

private theorem no_mono_with_rep {S : Finset Pt} {q0 q1 q2 p3 p4 p5 : Pt} {b : Bool}
    (hq0 : q0 ∈ S) (hq1 : q1 ∈ S) (hq2 : q2 ∈ S) (hp3 : p3 ∈ S) (hp4 : p4 ∈ S) (hp5 : p5 ∈ S)
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h03 : q0 ≠ p3) (h04 : q0 ≠ p4) (h05 : q0 ≠ p5)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ p3) (h14 : q1 ≠ p4) (h15 : q1 ≠ p5)
    (h23 : q2 ≠ p3) (h24 : q2 ≠ p4) (h25 : q2 ≠ p5)
    (h34 : p3 ≠ p4) (h35 : p3 ≠ p5) (h45 : p4 ≠ p5)
    (hrep : (cr4 q0 q1 q2 p3).val ∈ repList)
    (hmono : ∀ u v w t : Pt, u ∈ S → v ∈ S → w ∈ S → t ∈ S →
      u ≠ v → u ≠ w → u ≠ t → v ≠ w → v ≠ t → w ≠ t →
      colPt4 u v w t = b) : False := by
  have hyz_ne : (cr4 q0 q1 q2 p4).val ≠ (cr4 q0 q1 q2 p5).val := fun h =>
    h45 (cr4_inj h01 h02 h12 h04 h14 h05 h15 (ZMod.val_injective 631 h))
  rcases lt_or_gt_of_ne hyz_ne with hlt | hgt
  · exact no_mono_normalized (b := b) hq0 hq1 hq2 hp3 hp4 hp5
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hrep hlt hmono
  · exact no_mono_normalized (b := b) hq0 hq1 hq2 hp3 hp5 hp4
      h01 h02 h03 h05 h04 h12 h13 h15 h14 h23 h25 h24 h35 h34 h45.symm hrep hgt hmono

-- ============================================================================
-- Section 6: Main Theorem — Exact match to Challenge.lean
-- ============================================================================

private theorem no_mono_6 (S : Finset Pt) (hS : S.card = 6) (b : Bool)
    (hmono : ∀ e : Finset Pt, e ⊆ S → e.card = 4 → coloring e = b) : False := by
  set L := S.sort (· ≤ ·) with hL
  have hlen : L.length = 6 := by rw [hL, Finset.length_sort, hS]
  match hLeq : L with
  | [p0, p1, p2, p3, p4, p5] =>
    have hnd : [p0, p1, p2, p3, p4, p5].Nodup := by
      rw [hL]; exact Finset.sort_nodup _ _
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hnd
    have h01 : p0 ≠ p1 := hnd.1.1
    have h02 : p0 ≠ p2 := hnd.1.2.1
    have h03 : p0 ≠ p3 := hnd.1.2.2.1
    have h04 : p0 ≠ p4 := hnd.1.2.2.2.1
    have h05 : p0 ≠ p5 := hnd.1.2.2.2.2
    have h12 : p1 ≠ p2 := hnd.2.1.1
    have h13 : p1 ≠ p3 := hnd.2.1.2.1
    have h14 : p1 ≠ p4 := hnd.2.1.2.2.1
    have h15 : p1 ≠ p5 := hnd.2.1.2.2.2
    have h23 : p2 ≠ p3 := hnd.2.2.1.1
    have h24 : p2 ≠ p4 := hnd.2.2.1.2.1
    have h25 : p2 ≠ p5 := hnd.2.2.1.2.2
    have h34 : p3 ≠ p4 := hnd.2.2.2.1.1
    have h35 : p3 ≠ p5 := hnd.2.2.2.1.2
    have h45 : p4 ≠ p5 := hnd.2.2.2.2.1
    have hmem : ∀ z, z ∈ [p0, p1, p2, p3, p4, p5] → z ∈ S := by
      intro z hz
      exact (Finset.mem_sort (s := S) (r := (· ≤ ·))).mp (by rw [← hL]; exact hz)
    have hp0 : p0 ∈ S := hmem p0 (by simp)
    have hp1 : p1 ∈ S := hmem p1 (by simp)
    have hp2 : p2 ∈ S := hmem p2 (by simp)
    have hp3 : p3 ∈ S := hmem p3 (by simp)
    have hp4 : p4 ∈ S := hmem p4 (by simp)
    have hp5 : p5 ∈ S := hmem p5 (by simp)
    have hmonoPt : ∀ u v w t : Pt, u ∈ S → v ∈ S → w ∈ S → t ∈ S →
        u ≠ v → u ≠ w → u ≠ t → v ≠ w → v ≠ t → w ≠ t →
        colPt4 u v w t = b := by
      intro u v w t hu hv hw ht huv huw hut hvw hvt hwt
      rw [← coloring_quad huv huw hut hvw hvt hwt]
      apply hmono {u, v, w, t}
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> assumption
      · simp [Finset.card_insert_of_notMem, huv, huw, hut, hvw, hvt, hwt]
    set x : F := cr4 p0 p1 p2 p3
    have hx0 : x ≠ 0 := cr4_ne_zero h02 h13 h03 h12
    have hx1 : x ≠ 1 := cr4_ne_one h01 h02 h03 h12 h13 h23
    have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    obtain ⟨horb1, horb2, horb3, horb4, horb5⟩ := cr4_s3_orb h01 h02 h03 h12 h13 h23
    have hcov := orbit_has_rep (val_lt_631 x) (val_ge_two hx0 hx1)
    rcases hcov with h | h | h | h | h | h
    · exact no_mono_with_rep (b := b) hp0 hp1 hp2 hp3 hp4 hp5
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        (isRep_mem_repList (val_lt_631 x) h) hmonoPt
    · have hv : (cr4 p1 p0 p2 p3).val = invNat x.val := by
        rw [horb1, ← invNat_eq_inv_val hx0]
      exact no_mono_with_rep (b := b) hp1 hp0 hp2 hp3 hp4 hp5
        h01.symm h12 h13 h14 h15 h02 h03 h04 h05 h23 h24 h25 h34 h35 h45
        (isRep_mem_repList (val_lt_631 _) (by rw [hv]; exact h)) hmonoPt
    · have hv : (cr4 p0 p2 p1 p3).val = (632 - x.val) % 631 := by
        rw [horb2, val_one_sub]
      exact no_mono_with_rep (b := b) hp0 hp2 hp1 hp3 hp4 hp5
        h02 h01 h03 h04 h05 h12.symm h23 h24 h25 h13 h14 h15 h34 h35 h45
        (isRep_mem_repList (val_lt_631 _) (by rw [hv]; exact h)) hmonoPt
    · have hv : (cr4 p2 p0 p1 p3).val = invNat ((632 - x.val) % 631) := by
        rw [horb3, ← val_one_sub, ← invNat_eq_inv_val h1mx]
      exact no_mono_with_rep (b := b) hp2 hp0 hp1 hp3 hp4 hp5
        h02.symm h12.symm h23 h24 h25 h01 h03 h04 h05 h13 h14 h15 h34 h35 h45
        (isRep_mem_repList (val_lt_631 _) (by rw [hv]; exact h)) hmonoPt
    · have hv : (cr4 p2 p1 p0 p3).val = (x.val * invNat (x.val - 1)) % 631 := by
        rw [horb4, val_div_eq hxm1, val_sub_one hx0]
      exact no_mono_with_rep (b := b) hp2 hp1 hp0 hp3 hp4 hp5
        h12.symm h02.symm h23 h24 h25 h01.symm h13 h14 h15 h03 h04 h05 h34 h35 h45
        (isRep_mem_repList (val_lt_631 _) (by rw [hv]; exact h)) hmonoPt
    · have hv : (cr4 p1 p2 p0 p3).val = ((x.val - 1) * invNat x.val) % 631 := by
        rw [horb5, val_div_eq hx0, val_sub_one hx0]
      exact no_mono_with_rep (b := b) hp1 hp2 hp0 hp3 hp4 hp5
        h12 h01.symm h13 h14 h15 h02.symm h23 h24 h25 h03 h04 h05 h34 h35 h45
        (isRep_mem_repList (val_lt_631 _) (by rw [hv]; exact h)) hmonoPt
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen
  | [_, _, _, _] => simp at hlen
  | [_, _, _, _, _] => simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

theorem ramsey_6_6_4_ge_633 :
    ∃ c : Finset (Fin 632) → Bool,
      ∀ S : Finset (Fin 632), S.card = 6 →
        ¬ (∀ e : Finset (Fin 632), e ⊆ S → e.card = 4 → c e = false) ∧
        ¬ (∀ e : Finset (Fin 632), e ⊆ S → e.card = 4 → c e = true) :=
  ⟨coloring, fun S hS => ⟨no_mono_6 S hS false, no_mono_6 S hS true⟩⟩

end Ramsey664
