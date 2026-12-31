/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup
public import Mathlib.Algebra.Group.ULift

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definition Sanity and Hypothesis-Satisfiability Witnesses for `Challenge.lean`

Every test is a named `theorem` referencing the `CaraianiSemigroupChallenge`
definitions and proved using only Lean's standard axioms (zero `sorry`, zero
`native_decide`). Generated and checked by AI systems.

* Examples that meet the parameter conditions of the 30 quantified theorems in `Challenge.lean`,
  leaving out the cited external hypotheses (the 10 `baseCert_q*` theorems are closed
  propositions with 0 binders; cited external hypotheses
  `ElliottKishThm2` and `WitnessRangeHypSharp_q17..q31` are listed in `fidelity.json`).
* Affirmative and negative definition calibration tests for all 27 non-`Sort`
  definitions on the Trusted Definition Surface of `Challenge.lean`.
-/

@[expose] public section

namespace CaraianiSemigroupSanity

open CaraianiSemigroupChallenge

/-! ### Helper membership lemmas referencing `Challenge.lean` definitions -/

private lemma hGen_mem_Wq_spec (q : ℕ) : hGen ∈ Wq q :=
  Subsemigroup.subset_closure (Or.inl rfl)

private lemma gGen_mem_Wq_spec {q m : ℕ} (hm : Odd m) : gGen q m ∈ Wq q :=
  Subsemigroup.subset_closure (Or.inr ⟨m, hm, rfl⟩)

private lemma Wq_all_pos (q : ℕ) {x : ℚ} (hx : x ∈ Wq q) : (0 : ℚ) < x := by
  unfold Wq at hx
  refine Subsemigroup.closure_induction ?_ (fun _ _ _ _ ha hb => mul_pos ha hb) hx
  rintro y (rfl | ⟨m, ⟨k, rfl⟩, rfl⟩)
  · unfold hGen; norm_num
  · unfold gGen; positivity

private lemma Wq_zero_le_half {x : ℚ} (hx : x ∈ Wq 0) : x ≤ 1 / 2 := by
  have hpos_le : (0 : ℚ) < x ∧ x ≤ 1 / 2 := by
    unfold Wq at hx
    refine Subsemigroup.closure_induction ?_ ?_ hx
    · rintro y (rfl | ⟨m, ⟨k, rfl⟩, rfl⟩)
      · unfold hGen; norm_num
      · unfold gGen
        have hm : (1 : ℚ) ≤ ((2 * k + 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
        have h2m : (0 : ℚ) < 2 * ((2 * k + 1 : ℕ) : ℚ) := by linarith
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ h2m]
        linarith
    · intro a b _ _ ha hb
      exact ⟨mul_pos ha.1 hb.1, by nlinarith⟩
  exact hpos_le.2

/-! ### Examples for the parameter conditions of the 30 quantified `Challenge.lean` theorems

The cited external hypotheses are left out. -/

theorem lemma0_numerator_coprime_nonvacuous :
    ∃ (q : ℕ) (_ : q.Prime) (x : ℚ) (_ : x ∈ Wq q), True :=
  ⟨3, by decide, hGen, hGen_mem_Wq_spec 3, trivial⟩

theorem lemmaB_steps_full_nonvacuous :
    ∃ (q p : ℕ) (_ : q.Prime) (_ : Odd q) (_ : p.Prime) (_ : p ≠ q), True :=
  ⟨3, 5, by decide, ⟨1, rfl⟩, by decide, by decide, trivial⟩

theorem lemmaC_induction_nonvacuous :
    ∃ (q y : ℕ) (_ : q.Prime) (_ : Odd q) (_ : (1 : ℚ) ∈ Wq q)
      (_ : ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q)
      (_ : ∀ p : ℕ, y < p → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p), True :=
  ⟨3, 31, by decide, ⟨1, rfl⟩, baseCert_q3.1, baseCert_q3.2, fun p hy hp hpq =>
    (Nat.lt_or_ge p (P_sharp 3)).elim (fun h => witnessRange_q3_sharp p hy h hp hpq)
      (fun h => theorem1_step_sharp (by decide) ⟨1, rfl⟩ hp h), trivial⟩

theorem lemma1_fejer_all_nonvacuous :
    ∃ (_L : ℕ), True :=
  ⟨3, trivial⟩

theorem lemma2_twisted_hyperbola_nonvacuous :
    ∃ (p L₁ L₂ : ℕ) (_ : p.Prime) (_ : p ≠ 2) (_ : L₁ ≤ p) (_ : L₂ ≤ p)
      (c : ZMod p) (_ : c ≠ 0) (a₁ a₂ _b₁ _b₂ _τ₁ _τ₂ : ℤ)
      (_ : (a₁ : ZMod p) ≠ 0) (_ : (a₂ : ZMod p) ≠ 0) (_α₁ _α₂ : ℝ), True :=
  ⟨3, 1, 1, by decide, by decide, by decide, by decide,
    (1 : ZMod 3), by decide,
    1, 1, 0, 0, 0, 0,
    by simp only [Int.cast_one]; decide,
    by simp only [Int.cast_one]; decide,
    0, 0, trivial⟩

theorem lemma_composite_kloosterman_l1_nonvacuous :
    ∃ (q : ℕ) (_ : NeZero q) (_ : NeZero (q ^ 2)) (_ : q.Prime) (_ : Odd q), True :=
  ⟨3, ⟨by decide⟩, ⟨by decide⟩, by decide, ⟨1, rfl⟩, trivial⟩

universe u

theorem lemmaS_order_unit_state_nonvacuous :
    ∃ (G : Type u) (_inst : CommGroup G)
      (_ : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
      (M : Submonoid G) (u : G) (_ : u ∈ M)
      (_ : ∀ (x : G), ∃ (N : ℕ), u ^ N * x ∈ M ∧ u ^ N * x⁻¹ ∈ M)
      (_ : ∀ (j : ℕ), 0 < j → u⁻¹ ^ j ∉ M), True := by
  let M : Submonoid (ULift.{u} (Multiplicative ℤ)) :=
    { carrier := {x | (0 : ℤ) ≤ Multiplicative.toAdd x.down}
      mul_mem' := fun {a b} ha hb => by
        change (0 : ℤ) ≤ Multiplicative.toAdd (a.down * b.down)
        rw [toAdd_mul]
        exact add_nonneg ha hb
      one_mem' := by change (0 : ℤ) ≤ 0; exact le_refl 0 }
  let u : ULift.{u} (Multiplicative ℤ) := ULift.up (Multiplicative.ofAdd (1 : ℤ))
  have hdown_pow : ∀ (a : ULift.{u} (Multiplicative ℤ)) (n : ℕ), (a ^ n).down = a.down ^ n := by
    intro a n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ]
      change (a ^ k).down * a.down = a.down ^ k * a.down
      rw [ih]
  refine ⟨ULift.{u} (Multiplicative ℤ), inferInstance, ?_, M, u, ?_, ?_, ?_, trivial⟩
  · intro g n hn hgn
    have h1 : Multiplicative.toAdd (g.down ^ n) = 0 := by
      have := congrArg (fun z : ULift.{u} (Multiplicative ℤ) => Multiplicative.toAdd z.down) hgn
      rw [hdown_pow] at this
      simpa using this
    rw [toAdd_pow, nsmul_eq_mul] at h1
    have h0 : Multiplicative.toAdd g.down = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (Int.natCast_eq_zero.mp h) (Nat.ne_of_gt hn)
      · exact h
    apply ULift.ext
    exact Multiplicative.toAdd.injective (by simpa using h0)
  · change (0 : ℤ) ≤ (1 : ℤ)
    norm_num
  · intro x
    refine ⟨(Multiplicative.toAdd x.down).natAbs, ?_, ?_⟩
    · change (0 : ℤ) ≤ Multiplicative.toAdd ((u ^ (Multiplicative.toAdd x.down).natAbs).down * x.down)
      rw [toAdd_mul, hdown_pow, toAdd_pow]
      change (0 : ℤ) ≤ ((Multiplicative.toAdd x.down).natAbs : ℤ) * 1 + Multiplicative.toAdd x.down
      omega
    · change (0 : ℤ) ≤ Multiplicative.toAdd ((u ^ (Multiplicative.toAdd x.down).natAbs).down * x.down⁻¹)
      rw [toAdd_mul, hdown_pow, toAdd_pow, toAdd_inv]
      change (0 : ℤ) ≤ ((Multiplicative.toAdd x.down).natAbs : ℤ) * 1 + -Multiplicative.toAdd x.down
      omega
  · intro j hj hmem
    change (0 : ℤ) ≤ Multiplicative.toAdd ((u⁻¹ ^ j).down) at hmem
    rw [hdown_pow, toAdd_pow] at hmem
    change (0 : ℤ) ≤ (j : ℤ) * Multiplicative.toAdd (u.down⁻¹) at hmem
    rw [toAdd_inv] at hmem
    change (0 : ℤ) ≤ (j : ℤ) * (-1 : ℤ) at hmem
    omega

theorem theorem1_step_sharp_nonvacuous :
    ∃ (q p : ℕ) (_ : q.Prime) (_ : Odd q) (_ : p.Prime) (_ : P_sharp q ≤ p), True :=
  ⟨3, 37253, by decide, ⟨1, rfl⟩, by norm_num,
    by rw [show P_sharp 3 = 37249 from CaraianiSemigroup.P_sharp_eq_3]; decide, trivial⟩

theorem theorem2_finite_reduction_sharp_nonvacuous :
    ∃ (q : ℕ) (_ : q.Prime) (_ : Odd q), True :=
  ⟨3, by decide, ⟨1, rfl⟩, trivial⟩

theorem theorem3_caraiani_large_Wq_sharp_nonvacuous :
    ∃ (q B : ℕ) (_ : q.Prime) (_ : Odd q) (_ : P_sharp q - 1 ≤ B), True :=
  ⟨3, 37248, by decide, ⟨1, rfl⟩,
    by rw [show P_sharp 3 = 37249 from CaraianiSemigroup.P_sharp_eq_3], trivial⟩

theorem theorem3_caraiani_adjoin_q_sharp_nonvacuous :
    ∃ (q B : ℕ) (_ : q.Prime) (_ : Odd q) (_ : P_sharp q - 1 ≤ B), True :=
  ⟨3, 37248, by decide, ⟨1, rfl⟩,
    by rw [show P_sharp 3 = 37249 from CaraianiSemigroup.P_sharp_eq_3], trivial⟩

theorem theorem4_pure_kernel_primes_nonvacuous :
    ∃ (q : ℕ) (_ : q ∈ ({3, 5, 7, 11, 13} : Finset ℕ)), True :=
  ⟨3, by decide, trivial⟩

theorem theorem5_further_primes_of_witnesses_nonvacuous :
    ∃ (q : ℕ) (_ : q ∈ ({17, 19, 23, 29, 31} : Finset ℕ)), True :=
  ⟨17, by decide, trivial⟩

theorem witnessRange_q3_sharp_nonvacuous :
    ∃ (p : ℕ) (_ : 31 < p) (_ : p < P_sharp 3) (_ : p.Prime) (_ : p ≠ 3), True :=
  ⟨37, by decide, by rw [show P_sharp 3 = 37249 from CaraianiSemigroup.P_sharp_eq_3]; decide,
    by decide, by decide, trivial⟩

theorem witnessRange_q5_sharp_nonvacuous :
    ∃ (p : ℕ) (_ : 29 < p) (_ : p < P_sharp 5) (_ : p.Prime) (_ : p ≠ 5), True :=
  ⟨31, by decide, by rw [show P_sharp 5 = 103041 from CaraianiSemigroup.P_sharp_eq_5]; decide,
    by decide, by decide, trivial⟩

theorem witnessRange_q7_sharp_nonvacuous :
    ∃ (p : ℕ) (_ : 61 < p) (_ : p < P_sharp 7) (_ : p.Prime) (_ : p ≠ 7), True :=
  ⟨67, by decide, by rw [show P_sharp 7 = 201601 from CaraianiSemigroup.P_sharp_eq_7]; decide,
    by decide, by decide, trivial⟩

theorem witnessRange_q11_sharp_nonvacuous :
    ∃ (p : ℕ) (_ : 43 < p) (_ : p < P_sharp 11) (_ : p.Prime) (_ : p ≠ 11), True :=
  ⟨47, by decide, by rw [show P_sharp 11 = 954529 from CaraianiSemigroup.P_sharp_eq_11]; decide,
    by decide, by decide, trivial⟩

theorem witnessRange_q13_sharp_nonvacuous :
    ∃ (p : ℕ) (_ : 71 < p) (_ : p < P_sharp 13) (_ : p.Prime) (_ : p ≠ 13), True :=
  ⟨73, by decide, by rw [show P_sharp 13 = 1774224 from CaraianiSemigroup.P_sharp_eq_13]; decide,
    by decide, by decide, trivial⟩

theorem table1_q3_nonvacuous :
    ∃ (p : ℕ) (_ : p < P_sharp 3) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 3), True :=
  ⟨5, by rw [show P_sharp 3 = 37249 from CaraianiSemigroup.P_sharp_eq_3]; decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q5_nonvacuous :
    ∃ (p : ℕ) (_ : p < P_sharp 5) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 5), True :=
  ⟨3, by rw [show P_sharp 5 = 103041 from CaraianiSemigroup.P_sharp_eq_5]; decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q7_nonvacuous :
    ∃ (p : ℕ) (_ : p < P_sharp 7) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 7), True :=
  ⟨3, by rw [show P_sharp 7 = 201601 from CaraianiSemigroup.P_sharp_eq_7]; decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q11_nonvacuous :
    ∃ (p : ℕ) (_ : p < P_sharp 11) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 11), True :=
  ⟨3, by rw [show P_sharp 11 = 954529 from CaraianiSemigroup.P_sharp_eq_11]; decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q13_nonvacuous :
    ∃ (p : ℕ) (_ : p < P_sharp 13) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 13), True :=
  ⟨3, by rw [show P_sharp 13 = 1774224 from CaraianiSemigroup.P_sharp_eq_13]; decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q17_nonvacuous :
    ∃ (p : ℕ) (_ : p < 90) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 17), True :=
  ⟨3, by decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q19_nonvacuous :
    ∃ (p : ℕ) (_ : p < 80) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 19), True :=
  ⟨3, by decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q23_nonvacuous :
    ∃ (p : ℕ) (_ : p < 230) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 23), True :=
  ⟨3, by decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q29_nonvacuous :
    ∃ (p : ℕ) (_ : p < 504) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 29), True :=
  ⟨3, by decide,
    by norm_num, by decide, by decide, trivial⟩

theorem table1_q31_nonvacuous :
    ∃ (p : ℕ) (_ : p < 600) (_ : p.Prime) (_ : p ≠ 2) (_ : p ≠ 31), True :=
  ⟨3, by decide,
    by norm_num, by decide, by decide, trivial⟩

theorem proposition9_group_generated_nonvacuous :
    ∃ (q : ℕ) (_ : q.Prime) (_ : Odd q), True :=
  ⟨3, by decide, ⟨1, rfl⟩, trivial⟩

theorem theorem10_duality_nonvacuous :
    ∃ (q : ℕ) (_ : q.Prime) (_ : Odd q), True :=
  ⟨3, by decide, ⟨1, rfl⟩, trivial⟩

/-! ### Affirmative and negative definition calibration tests for all 27 non-`Sort` `Challenge.lean` defs -/

-- 1. hGen
theorem sanity_hGen_val : hGen = 1 / 2 := rfl
theorem sanity_hGen_ne_one : hGen ≠ 1 := by unfold hGen; norm_num

-- 2. gGen
theorem sanity_gGen_q7_m1 : gGen 7 1 = 4 := by unfold gGen; norm_num
theorem sanity_gGen_q7_m1_ne_3 : gGen 7 1 ≠ 3 := by unfold gGen; norm_num

-- 3. WqGenSet
theorem sanity_WqGenSet_has_hGen : hGen ∈ WqGenSet 7 := Or.inl rfl
theorem sanity_WqGenSet_not_zero : (0 : ℚ) ∉ WqGenSet 7 := by
  rintro (h | ⟨m, ⟨k, rfl⟩, h⟩)
  · unfold hGen at h; norm_num at h
  · have hpos : (0 : ℚ) < gGen 7 (2 * k + 1) := by unfold gGen; positivity
    linarith

-- 4. Wq
theorem sanity_Wq_has_four : (4 : ℚ) ∈ Wq 7 := by
  have hg : gGen 7 1 ∈ Wq 7 := gGen_mem_Wq_spec ⟨0, rfl⟩
  rwa [sanity_gGen_q7_m1] at hg

theorem sanity_Wq_not_zero : (0 : ℚ) ∉ Wq 7 := fun h => lt_irrefl (0 : ℚ) (Wq_all_pos 7 h)

-- 5. Aset
theorem sanity_Aset_has_four : 4 ∈ Aset 7 := ⟨by decide, by simpa using sanity_Wq_has_four⟩
theorem sanity_Aset_not_zero : 0 ∉ Aset 7 := fun h => Nat.lt_irrefl 0 h.1

-- 6. Bset
theorem sanity_Bset_has_two : 2 ∈ Bset 7 := by
  refine ⟨by decide, ?_⟩
  have hh : hGen ∈ Wq 7 := hGen_mem_Wq_spec 7
  have heq : ((2 : ℕ) : ℚ)⁻¹ = hGen := by unfold hGen; norm_num
  rwa [heq]

theorem sanity_Bset_not_zero : 0 ∉ Bset 7 := fun h => Nat.lt_irrefl 0 h.1

-- 7. WeakQxPlusOneConj21
theorem sanity_WeakQxPlusOneConj21_of_target (h : (Wq 3 : Set ℚ) = WqTargetSet 3) :
    WeakQxPlusOneConj21 3 :=
  (CaraianiSemigroup.Wq_eq_target_implies_conj21_22 h).1

theorem sanity_WeakQxPlusOneConj21_neg : ¬ WeakQxPlusOneConj21 0 := by
  intro h
  have h1 : ((1 : ℕ) : ℚ)⁻¹ ∈ Wq 0 := h 1 (by decide)
  have hle := Wq_zero_le_half h1
  norm_num at hle

-- 8. WeakQxPlusOneConj22
theorem sanity_WeakQxPlusOneConj22_of_target (h : (Wq 3 : Set ℚ) = WqTargetSet 3) :
    WeakQxPlusOneConj22 3 :=
  (CaraianiSemigroup.Wq_eq_target_implies_conj21_22 h).2

theorem sanity_WeakQxPlusOneConj22_neg : ¬ WeakQxPlusOneConj22 0 := by
  intro h
  have h1 : ((1 : ℕ) : ℚ) ∈ Wq 0 := (h 1 (by decide)).mpr (by decide)
  have hle := Wq_zero_le_half h1
  norm_num at hle

-- 9. WqTargetSet
theorem sanity_WqTargetSet_one : (1 : ℚ) ∈ WqTargetSet 3 :=
  ⟨(CaraianiSemigroup.GPrime 3 (by decide)).one_mem.1,
    (CaraianiSemigroup.GPrime 3 (by decide)).one_mem.2.1⟩

theorem sanity_WqTargetSet_not_three : (3 : ℚ) ∉ WqTargetSet 3 := by
  intro h
  have h3 : (3 : ℚ) = ((3 : ℕ) : ℚ) := by norm_num
  have hnum : (3 : ℚ).num = (3 : ℤ) := by rw [h3, Rat.num_natCast]; rfl
  exact h.2 (hnum ▸ dvd_refl (3 : ℤ))

-- 10. IsPWitness
theorem sanity_IsPWitness_pos : IsPWitness 3 2 1 1 :=
  ⟨by decide, by decide, by decide, by decide, ⟨0, rfl⟩, ⟨0, rfl⟩,
    by decide, by decide, by decide, by decide⟩

theorem sanity_IsPWitness_neg : ¬ IsPWitness 7 11 1 1 := by
  intro h
  have hd : (2 * 11) ∣ (7 * 1 * 1 + 1) := h.2.2.2.2.2.2.2.2.1
  revert hd; decide

-- 11. HasPWitness
theorem sanity_HasPWitness_pos : HasPWitness 3 2 := ⟨1, 1, sanity_IsPWitness_pos⟩
theorem sanity_HasPWitness_neg : ¬ HasPWitness 3 5 := by
  rintro ⟨s1, s2, hs1_1, hs1_lt, hs2_1, hs2_lt, ⟨k1, hk1⟩, ⟨k2, hk2⟩, hq1, hq2, hdvd, _⟩
  have hs1 : s1 = 1 := by omega
  have hs2 : s2 = 1 := by omega
  subst hs1; subst hs2
  revert hdvd; decide

-- 12. IsIWitness
theorem sanity_IsIWitness_pos : IsIWitness 3 5 2 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem sanity_IsIWitness_neg : ¬ IsIWitness 3 5 1 1 := by
  intro h
  have hd : (5 * 3) ∣ (2 * 1 * 1 - 1) := h.2.2.2.2.1
  revert hd; decide

-- 13. HasIWitness
theorem sanity_HasIWitness_pos : HasIWitness 3 5 := ⟨2, 4, sanity_IsIWitness_pos⟩
theorem sanity_HasIWitness_neg : ¬ HasIWitness 7 3 := by
  rintro ⟨D, m, hD1, hDlt, hm1, hmlt, hdvd, _⟩
  have h2Dm : 2 * D * m ≤ 8 := by nlinarith
  have h2Dm1 : 2 ≤ 2 * D * m := by nlinarith
  have hle : 2 * D * m - 1 ≤ 7 := by omega
  have hpos : 0 < 2 * D * m - 1 := by omega
  have hge := Nat.le_of_dvd hpos hdvd
  omega

-- 13a. ExactExceptionsBelow
theorem sanity_ExactExceptionsBelow_pos : ExactExceptionsBelow 3 3 ∅ := by
  intro p hp hpr h2 _
  have := hpr.two_le
  omega

theorem sanity_ExactExceptionsBelow_neg : ¬ ExactExceptionsBelow 3 6 ∅ := by
  intro h
  have := (h 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
    (Or.inl sanity_HasPWitness_neg)
  simp at this

-- 14. eAdd
theorem sanity_eAdd_zero : eAdd 0 = 1 := by unfold eAdd; simp
theorem sanity_eAdd_half_ne_one : eAdd (1 / 2) ≠ 1 := by
  unfold eAdd
  have heq : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_pi_mul_I]
  norm_num

-- 15. fejerWeight
theorem sanity_fejerWeight_pos : fejerWeight 3 1 = 2 := by unfold fejerWeight; decide
theorem sanity_fejerWeight_out_ne_one : fejerWeight 3 3 ≠ 1 := by unfold fejerWeight; decide

-- 16. fejerDirichlet
theorem sanity_fejerDirichlet_zero : fejerDirichlet 2 0 = 2 := by
  unfold fejerDirichlet
  simp [sanity_eAdd_zero]

theorem sanity_fejerDirichlet_zero_ne_zero : fejerDirichlet 2 0 ≠ 0 := by
  rw [sanity_fejerDirichlet_zero]
  norm_num

-- 17. kloostermanSum
theorem sanity_kloostermanSum_zero_zero : kloostermanSum 3 0 0 = 2 := by
  have h : kloostermanSum 3 0 0 = ((3 - 1 : ℕ) : ℂ) :=
    CaraianiSemigroup.kloostermanSum_zero_zero (p := 3) (by decide)
  rw [h]
  norm_num

theorem sanity_kloostermanSum_ne_zero : kloostermanSum 3 0 0 ≠ 0 := by
  rw [sanity_kloostermanSum_zero_zero]
  norm_num

-- 18. hyperbolaErr
theorem sanity_hyperbolaErr_zero : hyperbolaErr 1 0 0 0 0 = 0 := by
  unfold hyperbolaErr
  norm_num

theorem sanity_hyperbolaErr_ne_zero : hyperbolaErr 1 1 1 0 0 ≠ 0 := by
  unfold hyperbolaErr
  norm_num

-- 19. R_I_sharp
theorem sanity_R_I_sharp_q3 : R_I_sharp 3 = 93 := by
  unfold R_I_sharp
  have h1 : Nat.sqrt (32 * 3 ^ 4) = 50 := by
    have hle : 50 ≤ Nat.sqrt (32 * 3 ^ 4) := Nat.le_sqrt.mpr (by norm_num)
    have hlt : Nat.sqrt (32 * 3 ^ 4) < 51 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  have h2 : Nat.sqrt (64 * 3 ^ 3) = 41 := by
    have hle : 41 ≤ Nat.sqrt (64 * 3 ^ 3) := Nat.le_sqrt.mpr (by norm_num)
    have hlt : Nat.sqrt (64 * 3 ^ 3) < 42 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  rw [h1, h2]

theorem sanity_R_I_sharp_q3_ne_zero : R_I_sharp 3 ≠ 0 := by
  rw [sanity_R_I_sharp_q3]
  decide

-- 20. P_sharp
theorem sanity_P_sharp_q11 : P_sharp 11 = 954529 :=
  CaraianiSemigroup.P_sharp_eq_11

theorem sanity_P_sharp_q11_ne_old : P_sharp 11 ≠ 3751969 := by
  rw [sanity_P_sharp_q11]
  decide

-- 21. WqAugGenSet
theorem sanity_WqAugGenSet_has_inv_q : ((3 : ℚ)⁻¹) ∈ WqAugGenSet 3 5 :=
  Or.inl (Or.inr rfl)

theorem sanity_WqAugGenSet_not_zero : (0 : ℚ) ∉ WqAugGenSet 3 5 := by
  rintro ((h | h) | ⟨r, _, hrp, _, hr | hr⟩)
  · rcases h with h | ⟨m, ⟨k, rfl⟩, h⟩
    · unfold hGen at h; norm_num at h
    · have hpos : (0 : ℚ) < gGen 3 (2 * k + 1) := by unfold gGen; positivity
      linarith
  · simp only [Set.mem_singleton_iff] at h
    norm_num at h
  · have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrp.pos
    linarith
  · have hrpos : (0 : ℚ) < ((r : ℚ)⁻¹) := inv_pos.mpr (by exact_mod_cast hrp.pos)
    linarith

-- 22. WqAug
theorem sanity_WqAug_has_inv_q : ((3 : ℚ)⁻¹) ∈ WqAug 3 5 :=
  Subsemigroup.subset_closure sanity_WqAugGenSet_has_inv_q

theorem sanity_WqAug_not_zero : (0 : ℚ) ∉ WqAug 3 5 := fun h =>
  lt_irrefl (0 : ℚ) (CaraianiSemigroup.WqAug_le_targetSubsemigroup (by decide : Nat.Prime 3) 5 h).1

-- 23. WqAugFull
theorem sanity_WqAugFull_has_q : (3 : ℚ) ∈ WqAugFull 3 5 :=
  Subsemigroup.subset_closure (Or.inr rfl)

theorem sanity_WqAugFull_not_zero : (0 : ℚ) ∉ WqAugFull 3 5 := by
  intro h
  have hpos : (0 : ℚ) < (0 : ℚ) := by
    refine Subsemigroup.closure_induction (s := WqAugGenSet 3 5 ∪ {(3 : ℚ)})
      (p := fun y _ => (0 : ℚ) < y) ?_ (fun _ _ _ _ ha hb => mul_pos ha hb) h
    intro y hy
    rcases hy with hyA | rfl
    · exact (CaraianiSemigroup.WqAug_le_targetSubsemigroup (by decide : Nat.Prime 3) 5
        (Subsemigroup.subset_closure hyA)).1
    · norm_num
  exact lt_irrefl _ hpos

-- 24. WitnessRangeHypSharp
theorem sanity_WitnessRangeHypSharp_pos : WitnessRangeHypSharp 3 31 :=
  witnessRange_q3_sharp

theorem sanity_WitnessRangeHypSharp_neg : ¬ WitnessRangeHypSharp 3 2 := by
  intro h
  have hlt : 5 < P_sharp 3 := by
    rw [show P_sharp 3 = 37249 from CaraianiSemigroup.P_sharp_eq_3]
    decide
  have h5 := h 5 (by decide) hlt (by decide) (by decide)
  exact sanity_HasPWitness_neg h5.1

-- 25. GPrimeSet
theorem sanity_GPrimeSet_one : (1 : ℚ) ∈ GPrimeSet 3 :=
  (CaraianiSemigroup.GPrime 3 (by decide)).one_mem

theorem sanity_GPrimeSet_not_three : (3 : ℚ) ∉ GPrimeSet 3 := fun h =>
  sanity_WqTargetSet_not_three ⟨h.1, h.2.1⟩

-- 26. IsStateFn
theorem sanity_IsStateFn_zero : IsStateFn 3 (fun _ => 0) :=
  ⟨fun _ _ _ _ => by norm_num, by norm_num, fun _ _ _ => by norm_num⟩

theorem sanity_IsStateFn_one_neg : ¬ IsStateFn 3 (fun _ => 1) := by
  intro h
  have h2 : (1 : ℝ) ≤ 0 := h.2.1
  linarith

end CaraianiSemigroupSanity
