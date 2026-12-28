/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.Defs
public import CaraianiSemigroup.FejerKloosterman
public import CaraianiSemigroup.StepBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Step Theorem for Every Odd Prime `q` (Theorem 1)

Combines Lemmas 1–2 (`FejerKloosterman.lean`) with the analytic positivity bounds
(`StepBounds.lean`) to prove **Theorem 1** (`report.md` §3.1) for every odd prime `q`
from `WeilKloostermanBound` alone (zero custom axioms):

* `ind_not_dvd_eq_sum_betaChar`: character expansion of `[q ∤ n]`.
* `G_P_ge_phiP`, `theorem1_P_step`: for every odd prime `q` and prime `p ≥ (64q + 1)²`,
  `HasPWitness q p`.
* `G_I_ge_phiI`, `theorem1_I_step`: for every odd prime `q` and prime `p ≥ (16q² + 1)²`,
  `HasIWitness q p`.
* `theorem1_step`: for every odd prime `q` and prime `p ≥ P_bound q`,
  `HasPWitness q p ∧ HasIWitness q p`.
-/

@[expose] public section

namespace CaraianiSemigroup

open Finset Complex
open scoped Real

/-! ### Character indicator modulo `q` and shifted Fejér sums -/

/-- Character expansion coefficients `β_0 = 1 - 1/q`, `β_j = -1/q` (`j ≠ 0`) for `[q ∤ n]`. -/
noncomputable def betaChar (q : ℕ) (j : ZMod q) : ℝ :=
  if j = 0 then 1 - 1 / (q : ℝ) else -(1 / (q : ℝ))

theorem betaChar_zero {q : ℕ} : betaChar q 0 = 1 - 1 / (q : ℝ) := by
  simp [betaChar]

theorem betaChar_ne_zero {q : ℕ} {j : ZMod q} (hj : j ≠ 0) :
    betaChar q j = -(1 / (q : ℝ)) := by
  simp [betaChar, hj]

theorem abs_betaChar_zero {q : ℕ} (hq : 2 ≤ q) :
    |betaChar q 0| = 1 - 1 / (q : ℝ) := by
  rw [betaChar_zero, abs_of_nonneg]
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hinv : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith only [hqR])).mpr (by linarith only [hqR])
  linarith only [hinv]

theorem abs_betaChar_ne_zero {q : ℕ} {j : ZMod q} (hj : j ≠ 0) :
    |betaChar q j| = 1 / (q : ℝ) := by
  rw [betaChar_ne_zero hj, abs_neg, abs_of_nonneg (by positivity)]

/-- Fourier expansion of the nondivisibility indicator `[q ∤ n]` modulo `q`. -/
theorem ind_not_dvd_eq_sum_betaChar {q : ℕ} [NeZero q] (n : ℤ) :
    ∑ j : ZMod q, (betaChar q j : ℂ) * eAdd ((((j.val : ℤ) * n : ℤ) : ℝ) / (q : ℝ)) =
      if ¬ (q : ℤ) ∣ n then (1 : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hterm : ∀ j : ZMod q,
      (betaChar q j : ℂ) * eAdd ((((j.val : ℤ) * n : ℤ) : ℝ) / (q : ℝ)) =
      (if j = 0 then (1 : ℂ) else 0) - ((q : ℂ)⁻¹) * ZMod.stdAddChar (j * (n : ZMod q)) := by
    intro j
    rw [eAdd_int_div_eq_stdAddChar]
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    unfold betaChar
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, zero_mul, AddChar.map_zero_eq_one, mul_one, one_div]
      push_cast
      ring
    · simp only [hj, ↓reduceIte, one_div]
      push_cast
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_stdAddChar_mul]
  have h1 : ∑ j : ZMod q, (if j = 0 then (1 : ℂ) else 0) = 1 := by simp
  rw [h1]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hd : (q : ℤ) ∣ n
  · simp [hd, hq0]
  · simp [hd]

/-- Shifted Fejér exponential sum has modulus equal to `|F_L(α)|²`. -/
theorem norm_sum_fejer_shift (L : ℕ) (τ : ℤ) (α : ℝ) :
    ‖∑ u ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)),
      (fejerWeight L (u - τ) : ℂ) * eAdd (α * (u : ℝ))‖ =
    ‖fejerDirichlet L α‖ ^ 2 := by
  have hshift :
      ∑ u ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)),
        (fejerWeight L (u - τ) : ℂ) * eAdd (α * (u : ℝ)) =
      eAdd (α * (τ : ℝ)) *
        ∑ s ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (fejerWeight L s : ℂ) * eAdd ((s : ℝ) * α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u - τ) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ _ u₂ _ heq; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      refine ⟨s + τ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro u _
      set s := u - τ
      have hu : u = s + τ := by omega
      have harg : α * (u : ℝ) = α * (τ : ℝ) + (s : ℝ) * α := by rw [hu]; push_cast; ring
      rw [harg, eAdd_add]; ring
  rw [hshift, lemma1_ii_fourier, norm_mul, norm_eAdd, one_mul,
    Complex.norm_of_nonneg (sq_nonneg _)]

/-- Shifted Fejér weight sum equals `L²` in `ℝ`. -/
theorem sum_fejer_shift_real (L : ℕ) (τ : ℤ) :
    ∑ u ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)), (fejerWeight L (u - τ) : ℝ) = (L : ℝ) ^ 2 := by
  have hshift :
      ∑ u ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)), fejerWeight L (u - τ) =
      ∑ s ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), fejerWeight L s := by
    refine Finset.sum_bij (fun u _ => u - τ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ _ u₂ _ heq; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      refine ⟨s + τ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  have hnat : ∑ u ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)), fejerWeight L (u - τ) = L ^ 2 :=
    hshift.trans (lemma1_i_sum L)
  exact_mod_cast hnat

/-! ### Part (a): P-step main-minus-error bound and `theorem1_P_step` -/

/-- Weighted P-step count lower bound `G_P ≥ (1 - 1/q)² Φ_P(q, p, L)` (`report.md` §3.1;
assuming `WeilKloostermanBound`). -/
theorem G_P_ge_phiP (hWeil : WeilKloostermanBound)
    {q p L : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime) (hp2 : p ≠ 2)
    (hL_le_p : L ≤ p) (hκ_lt_L2 : kappa q < (L : ℝ) ^ 2)
    {c : ZMod p} (hc_ne : c ≠ 0) (τ : ℤ) :
    let S : Finset ℤ := Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ))
    let G_P : ℝ := ∑ u₁ ∈ S, ∑ u₂ ∈ S,
      if (u₁ : ZMod p) * (u₂ : ZMod p) = c ∧
         ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧
         ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)
      then (fejerWeight L (u₁ - τ) : ℝ) * (fejerWeight L (u₂ - τ) : ℝ)
      else 0
    (1 - 1 / (q : ℝ)) ^ 2 * phiP q (p : ℝ) (L : ℝ) ≤ G_P := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rcases hqodd with ⟨r, rfl⟩
    omega
  dsimp only
  set S : Finset ℤ := Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ))
  set G_P : ℝ := ∑ u₁ ∈ S, ∑ u₂ ∈ S,
    if (u₁ : ZMod p) * (u₂ : ZMod p) = c ∧
       ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧
       ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)
    then (fejerWeight L (u₁ - τ) : ℝ) * (fejerWeight L (u₂ - τ) : ℝ)
    else 0
  set z : ZMod q → ℂ := fun j =>
    ∑ u ∈ S, (fejerWeight L (u - τ) : ℂ) * eAdd (((-(2 : ℝ) * (j.val : ℝ)) / (q : ℝ)) * (u : ℝ))
  set N : ZMod q → ZMod q → ℂ := fun j₁ j₂ =>
    ∑ u₁ ∈ S, ∑ u₂ ∈ S,
      if ((1 * u₁ + 0 : ℤ) : ZMod p) * ((1 * u₂ + 0 : ℤ) : ZMod p) = c then
        ((fejerWeight L (u₁ - τ) : ℂ) * eAdd (((-(2 : ℝ) * (j₁.val : ℝ)) / (q : ℝ)) * (u₁ : ℝ))) *
        ((fejerWeight L (u₂ - τ) : ℂ) * eAdd (((-(2 : ℝ) * (j₂.val : ℝ)) / (q : ℝ)) * (u₂ : ℝ)))
      else 0
  have hG_exp : (G_P : ℂ) =
      ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        ((betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
          eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ))) * N j₁ j₂ := by
    have hterm : ∀ u₁ u₂ : ℤ,
        (if (u₁ : ZMod p) * (u₂ : ZMod p) = c ∧
            ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧
            ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)
         then ((fejerWeight L (u₁ - τ) : ℝ) * (fejerWeight L (u₂ - τ) : ℝ) : ℂ) else 0) =
        ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
          ((betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
            eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
            (if ((1 * u₁ + 0 : ℤ) : ZMod p) * ((1 * u₂ + 0 : ℤ) : ZMod p) = c then
              ((fejerWeight L (u₁ - τ) : ℂ) *
                eAdd (((-(2 : ℝ) * (j₁.val : ℝ)) / (q : ℝ)) * (u₁ : ℝ))) *
              ((fejerWeight L (u₂ - τ) : ℂ) *
                eAdd (((-(2 : ℝ) * (j₂.val : ℝ)) / (q : ℝ)) * (u₂ : ℝ)))
             else 0) := by
      intro u₁ u₂
      by_cases hprod : (u₁ : ZMod p) * (u₂ : ZMod p) = c
      · have hprod' : ((1 * u₁ + 0 : ℤ) : ZMod p) * ((1 * u₂ + 0 : ℤ) : ZMod p) = c := by
          simpa using hprod
        simp only [hprod, hprod', true_and, ↓reduceIte]
        have hind1 := ind_not_dvd_eq_sum_betaChar (q := q) ((p : ℤ) - 2 * u₁)
        have hind2 := ind_not_dvd_eq_sum_betaChar (q := q) ((p : ℤ) - 2 * u₂)
        have hlhs :
            (if ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧ ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)
             then ((fejerWeight L (u₁ - τ) : ℝ) * (fejerWeight L (u₂ - τ) : ℝ) : ℂ) else 0) =
            (fejerWeight L (u₁ - τ) : ℂ) * (fejerWeight L (u₂ - τ) : ℂ) *
              (if ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) then (1 : ℂ) else 0) *
              (if ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂) then (1 : ℂ) else 0) := by
          by_cases h1 : ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) <;>
            by_cases h2 : ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂) <;>
            simp [h1, h2]
        rw [hlhs, ← hind1, ← hind2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        have he :
            eAdd ((((j₁.val : ℤ) * ((p : ℤ) - 2 * u₁) : ℤ) : ℝ) / (q : ℝ)) *
            eAdd ((((j₂.val : ℤ) * ((p : ℤ) - 2 * u₂) : ℤ) : ℝ) / (q : ℝ)) =
            eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
            eAdd (((-(2 : ℝ) * (j₁.val : ℝ)) / (q : ℝ)) * (u₁ : ℝ)) *
            eAdd (((-(2 : ℝ) * (j₂.val : ℝ)) / (q : ℝ)) * (u₂ : ℝ)) := by
          rw [← eAdd_add, ← eAdd_add, ← eAdd_add]
          congr 1; push_cast; ring
        calc
          (fejerWeight L (u₁ - τ) : ℂ) * (fejerWeight L (u₂ - τ) : ℂ) *
              (((betaChar q j₁ : ℂ) *
                eAdd ((((j₁.val : ℤ) * ((p : ℤ) - 2 * u₁) : ℤ) : ℝ) / (q : ℝ))) *
               ((betaChar q j₂ : ℂ) *
                eAdd ((((j₂.val : ℤ) * ((p : ℤ) - 2 * u₂) : ℤ) : ℝ) / (q : ℝ))))
            = (fejerWeight L (u₁ - τ) : ℂ) * (fejerWeight L (u₂ - τ) : ℂ) *
                (betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
                (eAdd ((((j₁.val : ℤ) * ((p : ℤ) - 2 * u₁) : ℤ) : ℝ) / (q : ℝ)) *
                 eAdd ((((j₂.val : ℤ) * ((p : ℤ) - 2 * u₂) : ℤ) : ℝ) / (q : ℝ))) := by ring
          _ = _ := by rw [he]; ring
      · have hprod' : ¬ (((1 * u₁ + 0 : ℤ) : ZMod p) * ((1 * u₂ + 0 : ℤ) : ZMod p) = c) := by
          simpa using hprod
        simp only [hprod, hprod', false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hcast : (G_P : ℂ) = ∑ u₁ ∈ S, ∑ u₂ ∈ S,
        if (u₁ : ZMod p) * (u₂ : ZMod p) = c ∧
           ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧
           ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)
        then ((fejerWeight L (u₁ - τ) : ℝ) * (fejerWeight L (u₂ - τ) : ℝ) : ℂ) else 0 := by
      dsimp only [G_P]; push_cast
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      split_ifs <;> simp
    rw [hcast]
    simp_rw [hterm]
    calc
      ∑ u₁ ∈ S, ∑ u₂ ∈ S, ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
          ((betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
            eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
          (if ((1 * u₁ + 0 : ℤ) : ZMod p) * ((1 * u₂ + 0 : ℤ) : ZMod p) = c then
            ((fejerWeight L (u₁ - τ) : ℂ) *
              eAdd (((-(2 : ℝ) * (j₁.val : ℝ)) / (q : ℝ)) * (u₁ : ℝ))) *
            ((fejerWeight L (u₂ - τ) : ℂ) *
              eAdd (((-(2 : ℝ) * (j₂.val : ℝ)) / (q : ℝ)) * (u₂ : ℝ)))
           else 0)
        = ∑ u₁ ∈ S, ∑ j₁ : ZMod q, ∑ j₂ : ZMod q, ∑ u₂ ∈ S, _ := by
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      _ = ∑ j₁ : ZMod q, ∑ j₂ : ZMod q, ∑ u₁ ∈ S, ∑ u₂ ∈ S, _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      _ = ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
            ((betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
              eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ))) * N j₁ j₂ := by
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
            dsimp only [N]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => (Finset.mul_sum ..).symm
  -- Main term `M`.
  set M : ℝ := ∑ u ∈ S, if ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u) then (fejerWeight L (u - τ) : ℝ) else 0
  have hM_eq : (M : ℂ) = ∑ j : ZMod q,
      (betaChar q j : ℂ) * eAdd ((((j.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) * z j := by
    have hcast : (M : ℂ) = ∑ u ∈ S,
        (fejerWeight L (u - τ) : ℂ) * (if ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u) then (1 : ℂ) else 0) := by
      dsimp only [M]; push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hcast]
    simp_rw [← ind_not_dvd_eq_sum_betaChar (q := q), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have he : eAdd ((((j.val : ℤ) * ((p : ℤ) - 2 * u) : ℤ) : ℝ) / (q : ℝ)) =
        eAdd ((((j.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
        eAdd (((-(2 : ℝ) * (j.val : ℝ)) / (q : ℝ)) * (u : ℝ)) := by
      rw [← eAdd_add]; congr 1; push_cast; ring
    rw [he]; ring
  have hmain_sum :
      ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        ((betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
          eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
          (((p - 1 : ℕ) : ℂ) * z j₁ * z j₂ / ((p : ℂ) ^ 2)) =
      (((p - 1 : ℕ) : ℝ) * M ^ 2 / (p : ℝ) ^ 2 : ℂ) := by
    have hM2 : ((M : ℂ) ^ 2) =
        ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
          (betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
            eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
            (z j₁ * z j₂) := by
      rw [sq, hM_eq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      have he : eAdd ((((j₁.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
          eAdd ((((j₂.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          eAdd (((((j₁.val : ℤ) + (j₂.val : ℤ)) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
        rw [← eAdd_add]; congr 1; push_cast; ring
      calc
        (betaChar q j₁ : ℂ) * eAdd ((((j₁.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) * z j₁ *
            ((betaChar q j₂ : ℂ) * eAdd ((((j₂.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) * z j₂)
          = (betaChar q j₁ : ℂ) * (betaChar q j₂ : ℂ) *
              (eAdd ((((j₁.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
               eAdd ((((j₂.val : ℤ) * (p : ℤ) : ℤ) : ℝ) / (q : ℝ))) * (z j₁ * z j₂) := by ring
        _ = _ := by rw [he]
    have hcast : (((p - 1 : ℕ) : ℝ) : ℂ) * (M : ℂ) ^ 2 / (((p : ℕ) : ℝ) : ℂ) ^ 2 =
        ((p - 1 : ℕ) : ℂ) / (p : ℂ) ^ 2 * ((M : ℂ) ^ 2) := by
      push_cast; ring
    rw [hcast, hM2]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => by ring
  -- Lower bound on `M`.
  have hM_ge : (1 - 1 / (q : ℝ)) * ((L : ℝ) ^ 2 - kappa q) ≤ M := by
    have h2u : IsUnit (2 : ZMod q) := by
      apply Ne.isUnit
      intro h0
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    set r₀ : ZMod q := ((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (p : ZMod q) - (τ : ZMod q)
    have hcompl :
        M + ∑ u ∈ S.filter (fun u : ℤ => (q : ℤ) ∣ ((p : ℤ) - 2 * u)), (fejerWeight L (u - τ) : ℝ) =
        (L : ℝ) ^ 2 := by
      have htot := sum_fejer_shift_real L τ
      have hsplit := Finset.sum_filter_add_sum_filter_not S
        (fun u : ℤ => (q : ℤ) ∣ ((p : ℤ) - 2 * u)) (fun u => (fejerWeight L (u - τ) : ℝ))
      have hM_f : M = ∑ u ∈ S.filter (fun u : ℤ => ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u)),
          (fejerWeight L (u - τ) : ℝ) := by
        dsimp only [M]; rw [Finset.sum_filter]
      linarith only [htot, hsplit, hM_f]
    have hdvd_le :
        ∑ u ∈ S.filter (fun u : ℤ => (q : ℤ) ∣ ((p : ℤ) - 2 * u)), (fejerWeight L (u - τ) : ℝ) ≤
        (L : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4 := by
      have hbij :
          ∑ u ∈ S.filter (fun u : ℤ => (q : ℤ) ∣ ((p : ℤ) - 2 * u)), (fejerWeight L (u - τ) : ℝ) =
          ∑ t ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun t : ℤ => (t : ZMod q) = r₀),
            (fejerWeight L t : ℝ) := by
        have h2inv : ((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 : ZMod q) = 1 := by
          calc
            ((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 : ZMod q)
              = ((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (h2u.unit : ZMod q) := by
                  rw [h2u.unit_spec]
            _ = 1 := by exact_mod_cast Units.inv_mul h2u.unit
        have h2mul : (2 : ZMod q) * ((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          rw [mul_comm]; exact h2inv
        refine Finset.sum_bij (fun u _ => u - τ) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hu.1; omega,
            by have := Finset.mem_Icc.mp hu.1; omega⟩, ?_⟩
          have h0 : (((p : ℤ) - 2 * u : ℤ) : ZMod q) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu.2
          have h2u_eq : (2 : ZMod q) * (u : ZMod q) = (p : ZMod q) := by
            push_cast at h0; linear_combination -h0
          have hu_eq : (u : ZMod q) = ((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (p : ZMod q) := by
            rw [← h2u_eq, ← mul_assoc, h2inv, one_mul]
          push_cast; rw [hu_eq]
        · intro u₁ _ u₂ _ heq; omega
        · intro t ht
          rw [Finset.mem_filter] at ht
          refine ⟨t + τ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨
            by have := Finset.mem_Icc.mp ht.1; omega,
            by have := Finset.mem_Icc.mp ht.1; omega⟩, ?_⟩, by ring⟩
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have htq : (t : ZMod q) = r₀ := ht.2
          push_cast; rw [htq]; dsimp only [r₀]
          calc
            (p : ZMod q) - 2 * ((((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (p : ZMod q) - (τ : ZMod q)) + (τ : ZMod q))
              = (p : ZMod q) - ((2 : ZMod q) * ((h2u.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) * (p : ZMod q) := by ring
            _ = (p : ZMod q) - 1 * (p : ZMod q) := by rw [h2mul]
            _ = 0 := by ring
      rw [hbij]
      exact lemma1_iv_congruence (by omega) r₀
    have halg : (1 - 1 / (q : ℝ)) * ((L : ℝ) ^ 2 - kappa q) =
        (L : ℝ) ^ 2 - ((L : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4) := by
      unfold kappa
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hq1 : (q : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith only [this]
      field_simp [hq0, hq1]; ring
    linarith only [hcompl, hdvd_le, halg]
  -- Bound the error sum via Lemma 2 and Lemma 1(iv).
  set f : ZMod q → ℝ := fun j => ‖z j‖
  have hf_eq : ∀ j : ZMod q, f j = ‖fejerDirichlet L ((((-2 : ℤ) * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 := by
    intro j; dsimp only [f, z]; rw [norm_sum_fejer_shift]; congr 2; push_cast; ring
  have hf_0 : f 0 = (L : ℝ) ^ 2 := by rw [hf_eq]; simp [fejerDirichlet_zero]
  have hf_le_pL : ∀ j : ZMod q, f j ≤ (p : ℝ) * (L : ℝ) := by
    intro j
    have hL_R : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hL_le_p
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hL2 : f j ≤ (L : ℝ) ^ 2 := by
      dsimp only [f, z]
      calc
        ‖∑ u ∈ S, (fejerWeight L (u - τ) : ℂ) * eAdd (((-(2 : ℝ) * (j.val : ℝ)) / (q : ℝ)) * (u : ℝ))‖
          ≤ ∑ u ∈ S, ‖(fejerWeight L (u - τ) : ℂ) *
              eAdd (((-(2 : ℝ) * (j.val : ℝ)) / (q : ℝ)) * (u : ℝ))‖ := norm_sum_le _ _
        _ = ∑ u ∈ S, (fejerWeight L (u - τ) : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [norm_mul, norm_eAdd, mul_one, Complex.norm_natCast]
        _ = (L : ℝ) ^ 2 := sum_fejer_shift_real L τ
    nlinarith only [hL_R, hL_nn, hL2]
  have hsum_f_ne : ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f j ≤ (q : ℝ) ^ 2 / 4 := by
    simp_rw [hf_eq]
    have hneg2 : IsUnit ((-2 : ℤ) : ZMod q) := by
      apply Ne.isUnit
      intro h0
      have h20 : (2 : ZMod q) = 0 := neg_eq_zero.mp (by simpa using h0)
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    exact lemma1_iv_gauss_sum hneg2
  have hdiff_le :
      |(G_P : ℝ) - ((p - 1 : ℕ) : ℝ) * M ^ 2 / (p : ℝ) ^ 2| ≤
      ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        |betaChar q j₁| * |betaChar q j₂| * hyperbolaErr p L L (f j₁) (f j₂) := by
    have hnorm :
        ‖(G_P : ℂ) - (((p - 1 : ℕ) : ℝ) * M ^ 2 / (p : ℝ) ^ 2 : ℂ)‖ ≤
        ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
          |betaChar q j₁| * |betaChar q j₂| * hyperbolaErr p L L (f j₁) (f j₂) := by
      rw [hG_exp, ← hmain_sum, ← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j₁ _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j₂ _ => ?_)
      rw [← mul_sub, norm_mul, norm_mul, norm_mul, norm_eAdd, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hL2 := lemma2_twisted_hyperbola hWeil hp hp2 hL_le_p hL_le_p hc_ne
        (a₁ := 1) (a₂ := 1) (b₁ := 0) (b₂ := 0) (τ₁ := τ) (τ₂ := τ)
        (by simp) (by simp)
        ((-(2 : ℝ) * (j₁.val : ℝ)) / (q : ℝ))
        ((-(2 : ℝ) * (j₂.val : ℝ)) / (q : ℝ))
      exact mul_le_mul_of_nonneg_left hL2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcast_eq : (G_P : ℂ) - (((p - 1 : ℕ) : ℝ) * M ^ 2 / (p : ℝ) ^ 2 : ℂ) =
        (((G_P : ℝ) - ((p - 1 : ℕ) : ℝ) * M ^ 2 / (p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  set lamL : ℝ := (L : ℝ) / (p : ℝ)
  have herr_sum :
      ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        |betaChar q j₁| * |betaChar q j₂| * hyperbolaErr p L L (f j₁) (f j₂) ≤
      (1 - 1 / (q : ℝ)) ^ 2 *
        (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (2 - lamL) ^ 2 +
         2 * (L : ℝ) ^ 3 * (2 - lamL) / (p : ℝ) +
         4 * kappa q * (L : ℝ) / (p : ℝ)) := by
    set E_term : ZMod q → ZMod q → ℝ :=
      fun j₁ j₂ => |betaChar q j₁| * |betaChar q j₂| * hyperbolaErr p L L (f j₁) (f j₂)
    have hsplit :
        (∑ j₁ : ZMod q, ∑ j₂ : ZMod q, E_term j₁ j₂) =
        E_term 0 0 +
          (∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term 0 j₂) +
          (∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term j₁ 0) +
          (∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term j₁ j₂) := by
      have hs1 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod q))
        (fun j₁ : ZMod q => ∑ j₂ : ZMod q, E_term j₁ j₂) (Finset.mem_univ (0 : ZMod q))).symm
      have hs2 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod q))
        (fun j₂ : ZMod q => E_term 0 j₂) (Finset.mem_univ (0 : ZMod q))).symm
      have hs3 : ∀ j₁ : ZMod q,
          (∑ j₂ : ZMod q, E_term j₁ j₂) =
          E_term j₁ 0 + ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term j₁ j₂ :=
        fun j₁ => (Finset.add_sum_erase (Finset.univ : Finset (ZMod q))
          (fun j₂ : ZMod q => E_term j₁ j₂) (Finset.mem_univ (0 : ZMod q))).symm
      rw [hs1, hs2]; simp_rw [hs3, Finset.sum_add_distrib]; ring
    have hcard_R : (((Finset.univ : Finset (ZMod q)).erase 0).card : ℝ) = (q : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h00 : E_term 0 0 =
        (1 - 1 / (q : ℝ)) ^ 2 *
          (2 * (L : ℝ) ^ 3 * (1 - lamL) / (p : ℝ) +
           2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL) ^ 2) := by
      dsimp only [E_term]
      rw [abs_betaChar_zero (by omega), hf_0, hyperbolaErr_LL_eq hp.pos]; ring
    have h1q_nn : 0 ≤ 1 - 1 / (q : ℝ) := by
      have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith only [hqR])).mpr (by linarith only [hqR])
      linarith only [this]
    have h0j :
        ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term 0 j₂ ≤
        (1 - 1 / (q : ℝ)) * (1 / (q : ℝ)) *
          (((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) +
           (q : ℝ) ^ 2 / 4 * ((L : ℝ) / (p : ℝ))) := by
      have h1 :
          ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term 0 j₂ ≤
          ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            (1 - 1 / (q : ℝ)) * (1 / (q : ℝ)) *
              ((L : ℝ) ^ 3 / (p : ℝ) + f j₂ * (L : ℝ) / (p : ℝ) +
               2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) := by
        refine Finset.sum_le_sum fun j₂ hj₂ => ?_
        have hj₂0 : j₂ ≠ 0 := (Finset.mem_erase.mp hj₂).1
        dsimp only [E_term]
        rw [abs_betaChar_zero (by omega), abs_betaChar_ne_zero hj₂0, hf_0]
        exact mul_le_mul_of_nonneg_left (hyperbolaErr_Lf_le hp.pos hL_le_p (norm_nonneg _))
          (mul_nonneg h1q_nn (by positivity))
      refine le_trans h1 ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h1q_nn (by positivity))
      have hsum_split :
          ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ((L : ℝ) ^ 3 / (p : ℝ) + f j₂ * (L : ℝ) / (p : ℝ) +
             2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) =
          ((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) +
          (∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, f j₂) * ((L : ℝ) / (p : ℝ)) := by
        have : ∀ j₂ : ZMod q,
            (L : ℝ) ^ 3 / (p : ℝ) + f j₂ * (L : ℝ) / (p : ℝ) +
              2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL) =
            ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) +
              f j₂ * ((L : ℝ) / (p : ℝ)) := fun _ => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_R, ← Finset.sum_mul]
      rw [hsum_split]
      have : (∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, f j₂) * ((L : ℝ) / (p : ℝ)) ≤
          (q : ℝ) ^ 2 / 4 * ((L : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_f_ne (by positivity)
      linarith only [this]
    have hj0 :
        ∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term j₁ 0 ≤
        (1 - 1 / (q : ℝ)) * (1 / (q : ℝ)) *
          (((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) +
           (q : ℝ) ^ 2 / 4 * ((L : ℝ) / (p : ℝ))) := by
      have hsymm :
          ∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term j₁ 0 =
          ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term 0 j₂ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [E_term, hyperbolaErr]; ring
      rw [hsymm]; exact h0j
    have hjj :
        ∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term j₁ j₂ ≤
        (1 / (q : ℝ)) ^ 2 *
          (2 * ((q : ℝ) - 1) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) +
           2 * ((q : ℝ) - 1) ^ 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
      have h1 :
          ∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, E_term j₁ j₂ ≤
          ∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              (1 / (q : ℝ)) ^ 2 *
                ((f j₁ + f j₂) * (L : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => ?_
        have hj₁0 : j₁ ≠ 0 := (Finset.mem_erase.mp hj₁).1
        have hj₂0 : j₂ ≠ 0 := (Finset.mem_erase.mp hj₂).1
        dsimp only [E_term]
        rw [abs_betaChar_ne_zero hj₁0, abs_betaChar_ne_zero hj₂0, ← sq]
        exact mul_le_mul_of_nonneg_left
          (hyperbolaErr_ff_le hp.pos (norm_nonneg _) (norm_nonneg _) (hf_le_pL j₁) (hf_le_pL j₂))
          (by positivity)
      refine le_trans h1 ?_
      simp_rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp :
          ∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ((f j₁ + f j₂) * (L : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) =
          2 * ((q : ℝ) - 1) * (∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f j) * ((L : ℝ) / (p : ℝ)) +
            2 * ((q : ℝ) - 1) ^ 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 := by
        have hinner : ∀ j₁ : ZMod q,
            ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ((f j₁ + f j₂) * (L : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) =
            ((q : ℝ) - 1) * (f j₁ * ((L : ℝ) / (p : ℝ)) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) +
              (∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).erase 0, f j₂) * ((L : ℝ) / (p : ℝ)) := by
          intro j₁
          have : ∀ j₂ : ZMod q,
              (f j₁ + f j₂) * (L : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 =
              (f j₁ * ((L : ℝ) / (p : ℝ)) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) +
                f j₂ * ((L : ℝ) / (p : ℝ)) := fun _ => by ring
          simp_rw [this]
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_R, ← Finset.sum_mul]
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          hcard_R]
        ring
      rw [hexp]
      have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith only [this]
      have hmul : 2 * ((q : ℝ) - 1) * (∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f j) * ((L : ℝ) / (p : ℝ)) ≤
          2 * ((q : ℝ) - 1) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_f_ne (by positivity : 0 ≤ 2 * ((q : ℝ) - 1)))
          (by positivity)
      linarith only [hmul]
    have htotal_eq :
        (1 - 1 / (q : ℝ)) ^ 2 *
          (2 * (L : ℝ) ^ 3 * (1 - lamL) / (p : ℝ) +
           2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL) ^ 2) +
        (1 - 1 / (q : ℝ)) * (1 / (q : ℝ)) *
          (((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) +
           (q : ℝ) ^ 2 / 4 * ((L : ℝ) / (p : ℝ))) +
        (1 - 1 / (q : ℝ)) * (1 / (q : ℝ)) *
          (((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lamL)) +
           (q : ℝ) ^ 2 / 4 * ((L : ℝ) / (p : ℝ))) +
        (1 / (q : ℝ)) ^ 2 *
          (2 * ((q : ℝ) - 1) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) +
           2 * ((q : ℝ) - 1) ^ 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) =
        (1 - 1 / (q : ℝ)) ^ 2 *
          (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (2 - lamL) ^ 2 +
           2 * (L : ℝ) ^ 3 * (2 - lamL) / (p : ℝ) +
           4 * kappa q * (L : ℝ) / (p : ℝ)) := by
      unfold kappa
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hq1 : (q : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith only [this]
      field_simp [hq0, hq1]; ring
    rw [hsplit]
    linarith only [h00, h0j, hj0, hjj, htotal_eq]
  -- Combine `hM_ge`, `hdiff_le`, `herr_sum`.
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith only [hqR])).mpr (by linarith only [hqR])
    linarith only [this]
  have hM2_ge : (1 - 1 / (q : ℝ)) ^ 2 * ((L : ℝ) ^ 2 - kappa q) ^ 2 ≤ M ^ 2 := by
    have hnn : 0 ≤ (1 - 1 / (q : ℝ)) * ((L : ℝ) ^ 2 - kappa q) :=
      mul_nonneg (le_of_lt h1q_pos) (by linarith only [hκ_lt_L2])
    have hsq : ((1 - 1 / (q : ℝ)) * ((L : ℝ) ^ 2 - kappa q)) ^ 2 ≤ M ^ 2 := by
      nlinarith only [hnn, hM_ge]
    linarith only [hsq, show ((1 - 1 / (q : ℝ)) * ((L : ℝ) ^ 2 - kappa q)) ^ 2 =
      (1 - 1 / (q : ℝ)) ^ 2 * ((L : ℝ) ^ 2 - kappa q) ^ 2 by ring]
  have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  have h1 := (abs_sub_le_iff.mp hdiff_le).2
  rw [hpm1] at h1
  have hmain_ge :
      ((p : ℝ) - 1) * ((1 - 1 / (q : ℝ)) ^ 2 * ((L : ℝ) ^ 2 - kappa q) ^ 2) / (p : ℝ) ^ 2 ≤
      ((p : ℝ) - 1) * M ^ 2 / (p : ℝ) ^ 2 := by
    have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
      linarith only [this]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM2_ge hp1_nn) (by positivity)
  have hphi_eq :
      (1 - 1 / (q : ℝ)) ^ 2 * phiP q (p : ℝ) (L : ℝ) =
      ((p : ℝ) - 1) * ((1 - 1 / (q : ℝ)) ^ 2 * ((L : ℝ) ^ 2 - kappa q) ^ 2) / (p : ℝ) ^ 2 -
      (1 - 1 / (q : ℝ)) ^ 2 *
        (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (2 - lamL) ^ 2 +
         2 * (L : ℝ) ^ 3 * (2 - lamL) / (p : ℝ) +
         4 * kappa q * (L : ℝ) / (p : ℝ)) := by
    unfold phiP; dsimp only [lamL]; ring
  linarith only [h1, herr_sum, hmain_ge, hphi_eq]

/-- **Theorem 1(a) (P-step)** (`report.md` §3.1): For every odd prime `q` and every prime
`p ≥ (64q + 1)²`, `p` has a P-witness (given Weil's Kloosterman bound). -/
theorem theorem1_P_step (hWeil : WeilKloostermanBound)
    {q p : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (hp_ge : (64 * q + 1) ^ 2 ≤ p) :
    HasPWitness q p := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le; rcases hqodd with ⟨r, rfl⟩; omega
  have hp_big : 37249 ≤ p := by
    have : 193 ^ 2 ≤ (64 * q + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hp2 : p ≠ 2 := by omega
  have hqp : q < p := by nlinarith only [hq3, hp_ge]
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set M₀ : ℕ := (2 * p * (p - 1) - 1) / q
  set X₀ : ℕ := Nat.sqrt M₀
  set X : ℕ := if X₀ % 2 = 1 then X₀ else X₀ - 1
  have hqX₀_le : q * X₀ ^ 2 ≤ 2 * p * (p - 1) - 1 := by
    have h1 : X₀ ^ 2 ≤ M₀ := by simpa [sq] using Nat.sqrt_le M₀
    exact le_trans (Nat.mul_le_mul_left q h1) (Nat.mul_div_le _ _)
  have hX₀_ge2 : 2 ≤ X₀ := by
    have h4q : 4 * q ≤ 2 * p * (p - 1) - 1 := by
      have h1 : p - 1 ≥ 100 := by omega
      have h2 : 4 * q < 2 * p := by nlinarith only [hq3, hp_ge]
      have h3 : 2 * p * 100 ≤ 2 * p * (p - 1) := Nat.mul_le_mul_left (2 * p) h1
      omega
    have hM4 : 4 ≤ M₀ := (Nat.le_div_iff_mul_le hq.pos).mpr h4q
    exact Nat.le_sqrt.mpr (by omega)
  have hX_le : X ≤ X₀ := by dsimp only [X]; split_ifs <;> omega
  have hX_odd : Odd X := by
    dsimp only [X]; split_ifs with h
    · exact Nat.odd_iff.mpr h
    · exact Nat.odd_iff.mpr (by omega)
  have hqX_bound : q * X ^ 2 + 1 ≤ 2 * p * (p - 1) := by
    have h1 : q * X ^ 2 ≤ q * X₀ ^ 2 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left hX_le 2)
    have h2 : 1 ≤ 2 * p * (p - 1) := by
      have : 1 ≤ p - 1 := by omega
      have : 2 * p * 1 ≤ 2 * p * (p - 1) := Nat.mul_le_mul_left (2 * p) this
      omega
    omega
  have hX_lt_p : X < p := by
    by_contra hge
    have hpX : p ≤ X := Nat.le_of_not_lt hge
    have hsq : p ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hpX 2
    have h1 : 3 * p ^ 2 ≤ q * X ^ 2 := Nat.mul_le_mul hq3 hsq
    have h2 : 2 * p * (p - 1) ≤ 2 * p ^ 2 := by
      have : p - 1 ≤ p := Nat.sub_le p 1
      calc 2 * p * (p - 1) ≤ 2 * p * p := Nat.mul_le_mul_left (2 * p) this
        _ = 2 * p ^ 2 := by ring
    omega
  set L : ℕ := (X + 3) / 4
  have h4L_ge : X + 1 ≤ 4 * L := by rcases hX_odd with ⟨k, hk⟩; omega
  have h4L_le : 4 * L ≤ X + 3 := by rcases hX_odd with ⟨k, hk⟩; omega
  have hL_pos : 1 ≤ L := by omega
  have hL_le_p : L ≤ p := by omega
  set d₀ : ℕ := (p - X) / 2
  have h2d₀ : 2 * d₀ = p - X := by
    rcases hpodd with ⟨kp, hkp⟩; rcases hX_odd with ⟨kX, hkX⟩; omega
  set τ : ℤ := (d₀ : ℤ) + (L : ℤ) - 1
  set S : Finset ℤ := Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ))
  -- Lower bound `L_-(p) < L`.
  set a : ℝ := Real.sqrt (2 / (q : ℝ))
  set Lm : ℝ := (a * ((p : ℝ) - 1) - 1) / 4
  have hLm_lt_L : Lm < (L : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hM₀_gt : (2 * (p : ℝ) * ((p : ℝ) - 1) - 1) / (q : ℝ) < ((M₀ + 1 : ℕ) : ℝ) := by
      have hlt : 2 * p * (p - 1) - 1 < q * (M₀ + 1) := by
        dsimp only [M₀]
        have := Nat.lt_div_mul_add (a := 2 * p * (p - 1) - 1) hq.pos
        nlinarith only [this]
      have hltR : ((2 * p * (p - 1) - 1 : ℕ) : ℝ) < (q : ℝ) * ((M₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlt
      have hcast : ((2 * p * (p - 1) - 1 : ℕ) : ℝ) = 2 * (p : ℝ) * ((p : ℝ) - 1) - 1 := by
        have h1 : 1 ≤ p := hp.pos
        have h2 : 1 ≤ 2 * p * (p - 1) := by
          have : 1 ≤ p - 1 := by omega
          have : 2 * p * 1 ≤ 2 * p * (p - 1) := Nat.mul_le_mul_left (2 * p) this
          omega
        rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
        push_cast; ring
      rw [← hcast, div_lt_iff₀ hq_pos]
      linarith only [hltR]
    have hX₀_sq_gt : ((M₀ + 1 : ℕ) : ℝ) ≤ ((X₀ + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : M₀ < (X₀ + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M₀
      exact_mod_cast Nat.succ_le_of_lt h1
    have hY_ge : a * ((p : ℝ) - 1) ≤ Real.sqrt ((2 * (p : ℝ) * ((p : ℝ) - 1) - 1) / (q : ℝ)) := by
      have hsq : (a * ((p : ℝ) - 1)) ^ 2 ≤ (2 * (p : ℝ) * ((p : ℝ) - 1) - 1) / (q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right hq_pos]
        nlinarith only [hp3]
      have hnn1 : 0 ≤ a * ((p : ℝ) - 1) := mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hp3])
      have hnn2 : 0 ≤ (2 * (p : ℝ) * ((p : ℝ) - 1) - 1) / (q : ℝ) :=
        div_nonneg (by nlinarith only [hp3]) (le_of_lt hq_pos)
      exact (Real.le_sqrt hnn1 hnn2).mpr hsq
    have hY_lt : Real.sqrt ((2 * (p : ℝ) * ((p : ℝ) - 1) - 1) / (q : ℝ)) < ((X₀ + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact lt_of_lt_of_le hM₀_gt hX₀_sq_gt
    have hX_gt : a * ((p : ℝ) - 1) - 2 < (X : ℝ) := by
      have h1 : ((X₀ + 1 : ℕ) : ℝ) = (X₀ : ℝ) + 1 := by push_cast; ring
      have h2 : (X₀ : ℝ) ≤ (X : ℝ) + 1 := by
        have hnat : X₀ ≤ X + 1 := by dsimp only [X]; split_ifs <;> omega
        exact_mod_cast hnat
      linarith only [hY_ge, hY_lt, h1, h2]
    have h4L_R : (X : ℝ) + 1 ≤ 4 * (L : ℝ) := by exact_mod_cast h4L_ge
    dsimp only [Lm]
    linarith only [hX_gt, h4L_R]
  -- Positivity of `Lm` and `κ < Lm^2`.
  have hp_R : ((64 * q + 1 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hLm0_ge : 1400 * (q : ℝ) * Real.sqrt (q : ℝ) ≤
      (a * (((64 * q + 1 : ℕ) : ℝ) ^ 2 - 1) - 1) / 4 := Lm0_ge_bound hq3
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hLm_ge : 1400 * (q : ℝ) * Real.sqrt (q : ℝ) ≤ Lm := by
    have : (a * (((64 * q + 1 : ℕ) : ℝ) ^ 2 - 1) - 1) / 4 ≤ Lm := by
      dsimp only [Lm]; nlinarith only [ha_nn, hp_R]
    linarith only [hLm0_ge, this]
  have hLm_pos : 0 < Lm := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hr_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    exact lt_of_lt_of_le (by positivity) hLm_ge
  have hκ_lt_Lm : kappa q < Lm ^ 2 := by
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hr_ge : (173 : ℝ) / 100 ≤ Real.sqrt (q : ℝ) :=
      le_trans sqrt_three_ge (Real.sqrt_le_sqrt hqR)
    have hLm_big : 1400 * (q : ℝ) ≤ Lm := by nlinarith only [hqR, hr_ge, hLm_ge]
    have hκ_le : kappa q ≤ 3 * (q : ℝ) / 8 := kappa_le hq3
    nlinarith only [hqR, hLm_big, hκ_le]
  have hκ_lt_L2 : kappa q < (L : ℝ) ^ 2 :=
    lt_of_lt_of_le hκ_lt_Lm (by nlinarith only [hLm_pos, hLm_lt_L])
  -- Define `c = -(4q)⁻¹` and show `G_P > 0`.
  have h4q_ne : (4 * (q : ZMod p)) ≠ 0 := by
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    have hqne : (q : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
      have := Nat.le_of_dvd hq.pos hdvd; omega
    exact mul_ne_zero h4ne hqne
  set c : ZMod p := -((4 * (q : ZMod p))⁻¹)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h4q_ne)
  have h4qc : (4 * (q : ZMod p)) * c = -1 := by
    dsimp only [c]; rw [mul_neg, mul_inv_cancel₀ h4q_ne]
  have hG_ge := G_P_ge_phiP hWeil hq hqodd hp hp2 hL_le_p hκ_lt_L2 hc_ne τ
  have hpsi_pos : 0 < psiP q (p : ℝ) (L : ℝ) := by
    have h1 : 0 < psiP q (p : ℝ) Lm := psiP_lower_pos hq3 hp_R
    have h2 : psiP q (p : ℝ) Lm ≤ psiP q (p : ℝ) (L : ℝ) :=
      psiP_mono_L hq3 (by exact_mod_cast hp.pos) hκ_lt_Lm hLm_pos (le_of_lt hLm_lt_L)
        (by
          have hLR : (L : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hL_le_p
          have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
          linarith only [hLR, hp0])
    exact lt_of_lt_of_le h1 h2
  have hphi_pos : 0 < phiP q (p : ℝ) (L : ℝ) := by
    rw [phiP_eq_mul_psiP (by positivity) (by positivity)]
    positivity
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith only [hqR])).mpr (by linarith only [hqR])
    linarith only [this]
  have hG_pos :
      0 < ∑ u₁ ∈ S, ∑ u₂ ∈ S,
        if (u₁ : ZMod p) * (u₂ : ZMod p) = c ∧
           ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧
           ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)
        then (fejerWeight L (u₁ - τ) : ℝ) * (fejerWeight L (u₂ - τ) : ℝ) else 0 :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos h1q_pos) hphi_pos) hG_ge
  -- Extract a witness pair `(u₁, u₂)` from `0 < G_P`.
  have hex : ∃ u₁ ∈ S, ∃ u₂ ∈ S,
      ((u₁ : ZMod p) * (u₂ : ZMod p) = c ∧
        ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧
        ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)) ∧
      0 < fejerWeight L (u₁ - τ) ∧ 0 < fejerWeight L (u₂ - τ) := by
    by_contra hall
    have hG0 :
        (∑ u₁ ∈ S, ∑ u₂ ∈ S,
          if (u₁ : ZMod p) * (u₂ : ZMod p) = c ∧
             ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₁) ∧
             ¬ (q : ℤ) ∣ ((p : ℤ) - 2 * u₂)
          then (fejerWeight L (u₁ - τ) : ℝ) * (fejerWeight L (u₂ - τ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u₁ hu₁ => Finset.sum_eq_zero fun u₂ hu₂ => ?_
      split_ifs with hcond
      · by_cases h1 : 0 < fejerWeight L (u₁ - τ)
        · have h2 : ¬ 0 < fejerWeight L (u₂ - τ) := fun h2 => hall ⟨u₁, hu₁, u₂, hu₂, hcond, h1, h2⟩
          simp [Nat.eq_zero_of_not_pos h2]
        · simp [Nat.eq_zero_of_not_pos h1]
      · rfl
    linarith only [hG_pos, hG0]
  rcases hex with ⟨u₁, _, u₂, _, ⟨hu_prod, hq1, hq2⟩, hw1, hw2⟩
  have hu_bounds : ∀ u : ℤ, 0 < fejerWeight L (u - τ) →
      (p : ℤ) - (X : ℤ) ≤ 2 * u ∧ 2 * u ≤ (p : ℤ) - 1 := by
    intro u hw
    have habs : (u - τ).natAbs < L := fejerWeight_pos_iff.mp hw
    omega
  have hb1 := hu_bounds u₁ hw1
  have hb2 := hu_bounds u₂ hw2
  set s₁ : ℕ := ((p : ℤ) - 2 * u₁).toNat
  set s₂ : ℕ := ((p : ℤ) - 2 * u₂).toNat
  have hs₁_eq : (s₁ : ℤ) = (p : ℤ) - 2 * u₁ := Int.toNat_of_nonneg (by omega)
  have hs₂_eq : (s₂ : ℤ) = (p : ℤ) - 2 * u₂ := Int.toNat_of_nonneg (by omega)
  have hs₁_range : 1 ≤ s₁ ∧ s₁ ≤ X := by omega
  have hs₂_range : 1 ≤ s₂ ∧ s₂ ≤ X := by omega
  have hs₁_odd : Odd s₁ := by
    rcases hpodd with ⟨kp, hkp⟩; exact Nat.odd_iff.mpr (by omega)
  have hs₂_odd : Odd s₂ := by
    rcases hpodd with ⟨kp, hkp⟩; exact Nat.odd_iff.mpr (by omega)
  have hs₁_q : ¬ q ∣ s₁ := fun hd => hq1 (by rw [← hs₁_eq]; exact_mod_cast hd)
  have hs₂_q : ¬ q ∣ s₂ := fun hd => hq2 (by rw [← hs₂_eq]; exact_mod_cast hd)
  have hp_dvd : p ∣ q * s₁ * s₂ + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hz1 : (s₁ : ZMod p) = -2 * (u₁ : ZMod p) := by
      have := congrArg (Int.cast (R := ZMod p)) hs₁_eq
      simpa [ZMod.natCast_self] using this
    have hz2 : (s₂ : ZMod p) = -2 * (u₂ : ZMod p) := by
      have := congrArg (Int.cast (R := ZMod p)) hs₂_eq
      simpa [ZMod.natCast_self] using this
    push_cast; rw [hz1, hz2]
    calc
      (q : ZMod p) * (-2 * (u₁ : ZMod p)) * (-2 * (u₂ : ZMod p)) + 1
        = (4 * (q : ZMod p)) * ((u₁ : ZMod p) * (u₂ : ZMod p)) + 1 := by ring
      _ = (4 * (q : ZMod p)) * c + 1 := by rw [hu_prod]
      _ = -1 + 1 := by rw [h4qc]
      _ = 0 := neg_add_cancel 1
  have h2_dvd : 2 ∣ q * s₁ * s₂ + 1 := by
    rcases ((hqodd.mul hs₁_odd).mul hs₂_odd).add_one with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have h2p_dvd : (2 * p) ∣ q * s₁ * s₂ + 1 :=
    (Nat.coprime_two_left.mpr hpodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hk_lt : (q * s₁ * s₂ + 1) / (2 * p) < p := by
    have hprod_le : q * s₁ * s₂ + 1 ≤ 2 * p * (p - 1) := by
      have h1 : s₁ * s₂ ≤ X ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hs₁_range.2 hs₂_range.2
      have h2 : q * (s₁ * s₂) ≤ q * X ^ 2 := Nat.mul_le_mul_left q h1
      have h3 : q * s₁ * s₂ = q * (s₁ * s₂) := by ring
      omega
    have hdiv_le : (q * s₁ * s₂ + 1) / (2 * p) ≤ p - 1 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    omega
  exact ⟨s₁, s₂, hs₁_range.1, lt_of_le_of_lt hs₁_range.2 hX_lt_p,
    hs₂_range.1, lt_of_le_of_lt hs₂_range.2 hX_lt_p,
    hs₁_odd, hs₂_odd, hs₁_q, hs₂_q, h2p_dvd, hk_lt⟩

/-! ### Part (b): I-step main-minus-error bound and `theorem1_I_step` -/

/-- Weighted I-step count lower bound `G_I ≥ (1 - 1/q) Φ_I(q, p, l)` (`report.md` §3.1;
assuming `WeilKloostermanBound`). -/
theorem G_I_ge_phiI (hWeil : WeilKloostermanBound)
    {q p l : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime) (hp2 : p ≠ 2)
    (hqne : ((q : ℤ) : ZMod p) ≠ 0) (hl_le_p : l ≤ p)
    {c : ZMod p} (hc_ne : c ≠ 0) (b₂ τ : ℤ) :
    let S : Finset ℤ := Finset.Icc (τ - (l : ℤ)) (τ + (l : ℤ))
    let G_I : ℝ := ∑ t ∈ S, ∑ v ∈ S,
      if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c ∧
         ¬ (q : ℤ) ∣ (1 + t + 2 * v)
      then (fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ)
      else 0
    (1 - 1 / (q : ℝ)) * phiI q (p : ℝ) (l : ℝ) ≤ G_I := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le; rcases hqodd with ⟨r, rfl⟩; omega
  dsimp only
  set S : Finset ℤ := Finset.Icc (τ - (l : ℤ)) (τ + (l : ℤ))
  set G_I : ℝ := ∑ t ∈ S, ∑ v ∈ S,
    if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c ∧
       ¬ (q : ℤ) ∣ (1 + t + 2 * v)
    then (fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ)
    else 0
  set z₁ : ZMod q → ℂ := fun j =>
    ∑ t ∈ S, (fejerWeight l (t - τ) : ℂ) * eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ))
  set z₂ : ZMod q → ℂ := fun j =>
    ∑ v ∈ S, (fejerWeight l (v - τ) : ℂ) * eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ))
  set N : ZMod q → ℂ := fun j =>
    ∑ t ∈ S, ∑ v ∈ S,
      if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c then
        ((fejerWeight l (t - τ) : ℂ) * eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ))) *
        ((fejerWeight l (v - τ) : ℂ) * eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ)))
      else 0
  have hG_exp : (G_I : ℂ) =
      ∑ j : ZMod q, ((betaChar q j : ℂ) * eAdd ((j.val : ℝ) / (q : ℝ))) * N j := by
    have hterm : ∀ t v : ℤ,
        (if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c ∧
            ¬ (q : ℤ) ∣ (1 + t + 2 * v)
         then ((fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) : ℂ) else 0) =
        ∑ j : ZMod q,
          ((betaChar q j : ℂ) * eAdd ((j.val : ℝ) / (q : ℝ))) *
            (if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c then
              ((fejerWeight l (t - τ) : ℂ) * eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ))) *
              ((fejerWeight l (v - τ) : ℂ) * eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ)))
             else 0) := by
      intro t v
      by_cases hprod : (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c
      · simp only [hprod, true_and, ↓reduceIte]
        have hind := ind_not_dvd_eq_sum_betaChar (q := q) (1 + t + 2 * v)
        have hlhs :
            (if ¬ (q : ℤ) ∣ (1 + t + 2 * v)
             then ((fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) : ℂ) else 0) =
            (fejerWeight l (t - τ) : ℂ) * (fejerWeight l (v - τ) : ℂ) *
              (if ¬ (q : ℤ) ∣ (1 + t + 2 * v) then (1 : ℂ) else 0) := by
          split_ifs <;> simp
        rw [hlhs, ← hind, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he :
            eAdd ((((j.val : ℤ) * (1 + t + 2 * v) : ℤ) : ℝ) / (q : ℝ)) =
            eAdd ((j.val : ℝ) / (q : ℝ)) *
            eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ)) *
            eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ)) := by
          rw [← eAdd_add, ← eAdd_add]; congr 1; push_cast; ring
        rw [he]; ring
      · simp only [hprod, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hcast : (G_I : ℂ) = ∑ t ∈ S, ∑ v ∈ S,
        if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c ∧
           ¬ (q : ℤ) ∣ (1 + t + 2 * v)
        then ((fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) : ℂ) else 0 := by
      dsimp only [G_I]; push_cast
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hcast]
    simp_rw [hterm]
    calc
      ∑ t ∈ S, ∑ v ∈ S, ∑ j : ZMod q,
          ((betaChar q j : ℂ) * eAdd ((j.val : ℝ) / (q : ℝ))) *
            (if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c then
              ((fejerWeight l (t - τ) : ℂ) * eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ))) *
              ((fejerWeight l (v - τ) : ℂ) * eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ)))
             else 0)
        = ∑ t ∈ S, ∑ j : ZMod q, ∑ v ∈ S, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : ZMod q, ∑ t ∈ S, ∑ v ∈ S, _ := Finset.sum_comm
      _ = ∑ j : ZMod q, ((betaChar q j : ℂ) * eAdd ((j.val : ℝ) / (q : ℝ))) * N j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [N]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum ..).symm
  -- Main term `M_I`.
  set M_I : ℝ := ∑ t ∈ S, ∑ v ∈ S,
    if ¬ (q : ℤ) ∣ (1 + t + 2 * v)
    then (fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) else 0
  have hM_I_eq : (M_I : ℂ) = ∑ j : ZMod q,
      (betaChar q j : ℂ) * eAdd ((j.val : ℝ) / (q : ℝ)) * (z₁ j * z₂ j) := by
    have hcast : (M_I : ℂ) = ∑ t ∈ S, ∑ v ∈ S,
        (fejerWeight l (t - τ) : ℂ) * (fejerWeight l (v - τ) : ℂ) *
          (if ¬ (q : ℤ) ∣ (1 + t + 2 * v) then (1 : ℂ) else 0) := by
      dsimp only [M_I]; push_cast
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hcast]
    simp_rw [← ind_not_dvd_eq_sum_betaChar (q := q), Finset.mul_sum]
    calc
      ∑ t ∈ S, ∑ v ∈ S, ∑ j : ZMod q,
          (fejerWeight l (t - τ) : ℂ) * (fejerWeight l (v - τ) : ℂ) *
            ((betaChar q j : ℂ) * eAdd ((((j.val : ℤ) * (1 + t + 2 * v) : ℤ) : ℝ) / (q : ℝ)))
        = ∑ t ∈ S, ∑ j : ZMod q, ∑ v ∈ S, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : ZMod q, ∑ t ∈ S, ∑ v ∈ S, _ := Finset.sum_comm
      _ = ∑ j : ZMod q, (betaChar q j : ℂ) * eAdd ((j.val : ℝ) / (q : ℝ)) * (z₁ j * z₂ j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [z₁, z₂]
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            have he :
                eAdd ((((j.val : ℤ) * (1 + t + 2 * v) : ℤ) : ℝ) / (q : ℝ)) =
                eAdd ((j.val : ℝ) / (q : ℝ)) *
                eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ)) *
                eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ)) := by
              rw [← eAdd_add, ← eAdd_add]; congr 1; push_cast; ring
            rw [he]; ring
  have hmain_sum :
      ∑ j : ZMod q, ((betaChar q j : ℂ) * eAdd ((j.val : ℝ) / (q : ℝ))) *
        (((p - 1 : ℕ) : ℂ) * z₁ j * z₂ j / ((p : ℂ) ^ 2)) =
      (((p - 1 : ℕ) : ℝ) * M_I / (p : ℝ) ^ 2 : ℂ) := by
    push_cast
    rw [hM_I_eq, mul_div_right_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Lower bound on `M_I`.
  have hM_I_ge : (1 - 1 / (q : ℝ)) * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - kappa q) ≤ M_I := by
    have hS_sum : ∑ u ∈ S, (fejerWeight l (u - τ) : ℝ) = (l : ℝ) ^ 2 := sum_fejer_shift_real l τ
    have hinner : ∀ v ∈ S,
        ((l : ℝ) ^ 2 - ((l : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4)) * (fejerWeight l (v - τ) : ℝ) ≤
        ∑ t ∈ S, if ¬ (q : ℤ) ∣ (1 + t + 2 * v)
          then (fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) else 0 := by
      intro v _
      have hfactor :
          (∑ t ∈ S, if ¬ (q : ℤ) ∣ (1 + t + 2 * v)
            then (fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) else 0) =
          (∑ t ∈ S.filter (fun t : ℤ => ¬ (q : ℤ) ∣ (1 + t + 2 * v)), (fejerWeight l (t - τ) : ℝ)) *
            (fejerWeight l (v - τ) : ℝ) := by
        rw [Finset.sum_mul, Finset.sum_filter]
      rw [hfactor]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsplit := Finset.sum_filter_add_sum_filter_not S
        (fun t : ℤ => (q : ℤ) ∣ (1 + t + 2 * v)) (fun t => (fejerWeight l (t - τ) : ℝ))
      set r₀ : ZMod q := -(1 : ZMod q) - 2 * (v : ZMod q) - (τ : ZMod q)
      have hdvd_le :
          ∑ t ∈ S.filter (fun t : ℤ => (q : ℤ) ∣ (1 + t + 2 * v)), (fejerWeight l (t - τ) : ℝ) ≤
          (l : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4 := by
        have hbij :
            ∑ t ∈ S.filter (fun t : ℤ => (q : ℤ) ∣ (1 + t + 2 * v)), (fejerWeight l (t - τ) : ℝ) =
            ∑ s ∈ (Finset.Icc (-(l : ℤ)) (l : ℤ)).filter (fun s : ℤ => (s : ZMod q) = r₀),
              (fejerWeight l s : ℝ) := by
          refine Finset.sum_bij (fun t _ => t - τ) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro t ht
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp ht.1; omega,
              by have := Finset.mem_Icc.mp ht.1; omega⟩, ?_⟩
            have h0 : ((1 + t + 2 * v : ℤ) : ZMod q) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht.2
            push_cast at h0 ⊢
            dsimp only [r₀]
            linear_combination h0
          · intro t₁ _ t₂ _ heq; omega
          · intro s hs
            rw [Finset.mem_filter] at hs
            refine ⟨s + τ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨
              by have := Finset.mem_Icc.mp hs.1; omega,
              by have := Finset.mem_Icc.mp hs.1; omega⟩, ?_⟩, by ring⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hsq : (s : ZMod q) = r₀ := hs.2
            push_cast; rw [hsq]; dsimp only [r₀]; ring
        rw [hbij]
        exact lemma1_iv_congruence (by omega) r₀
      linarith only [hS_sum, hsplit, hdvd_le]
    have hsum_v :
        ((l : ℝ) ^ 2 - ((l : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4)) * (l : ℝ) ^ 2 ≤ M_I := by
      dsimp only [M_I]; rw [Finset.sum_comm]
      calc
        ((l : ℝ) ^ 2 - ((l : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4)) * (l : ℝ) ^ 2
          = ∑ v ∈ S, ((l : ℝ) ^ 2 - ((l : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4)) *
              (fejerWeight l (v - τ) : ℝ) := by rw [← Finset.mul_sum, hS_sum]
        _ ≤ _ := Finset.sum_le_sum hinner
    have halg : (1 - 1 / (q : ℝ)) * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - kappa q) =
        ((l : ℝ) ^ 2 - ((l : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4)) * (l : ℝ) ^ 2 := by
      unfold kappa
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hq1 : (q : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith only [this]
      field_simp [hq0, hq1]
      ring
    linarith only [hsum_v, halg]
  -- Error bound via Lemma 2 and Lemma 1(iv).
  set f₁ : ZMod q → ℝ := fun j => ‖z₁ j‖
  set f₂ : ZMod q → ℝ := fun j => ‖z₂ j‖
  have hf₁_eq : ∀ j : ZMod q, f₁ j = ‖fejerDirichlet l (((1 * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 := by
    intro j; dsimp only [f₁, z₁]; rw [norm_sum_fejer_shift]; congr 3; push_cast; ring
  have hf₂_eq : ∀ j : ZMod q, f₂ j = ‖fejerDirichlet l (((2 * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 := by
    intro j; dsimp only [f₂, z₂]; rw [norm_sum_fejer_shift]; congr 3; push_cast; ring
  have hf₁_0 : f₁ 0 = (l : ℝ) ^ 2 := by rw [hf₁_eq]; simp [fejerDirichlet_zero]
  have hf₂_0 : f₂ 0 = (l : ℝ) ^ 2 := by rw [hf₂_eq]; simp [fejerDirichlet_zero]
  have hl_R : (l : ℝ) ≤ (p : ℝ) := by exact_mod_cast hl_le_p
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := by positivity
  have hf₁_le_pl : ∀ j : ZMod q, f₁ j ≤ (p : ℝ) * (l : ℝ) := by
    intro j
    have hnorm_le : f₁ j ≤ (l : ℝ) ^ 2 := by
      dsimp only [f₁, z₁]
      calc
        ‖∑ t ∈ S, (fejerWeight l (t - τ) : ℂ) * eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ))‖
          ≤ ∑ t ∈ S, ‖(fejerWeight l (t - τ) : ℂ) * eAdd (((j.val : ℝ) / (q : ℝ)) * (t : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ t ∈ S, (fejerWeight l (t - τ) : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [norm_mul, norm_eAdd, mul_one, Complex.norm_natCast]
        _ = (l : ℝ) ^ 2 := sum_fejer_shift_real l τ
    nlinarith only [hl_R, hl_nn, hnorm_le]
  have hf₂_le_pl : ∀ j : ZMod q, f₂ j ≤ (p : ℝ) * (l : ℝ) := by
    intro j
    have hnorm_le : f₂ j ≤ (l : ℝ) ^ 2 := by
      dsimp only [f₂, z₂]
      calc
        ‖∑ v ∈ S, (fejerWeight l (v - τ) : ℂ) * eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ))‖
          ≤ ∑ v ∈ S, ‖(fejerWeight l (v - τ) : ℂ) * eAdd (((2 * (j.val : ℝ)) / (q : ℝ)) * (v : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ v ∈ S, (fejerWeight l (v - τ) : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [norm_mul, norm_eAdd, mul_one, Complex.norm_natCast]
        _ = (l : ℝ) ^ 2 := sum_fejer_shift_real l τ
    nlinarith only [hl_R, hl_nn, hnorm_le]
  have hsum_f₁ : ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f₁ j ≤ (q : ℝ) ^ 2 / 4 := by
    simp_rw [hf₁_eq]; exact lemma1_iv_gauss_sum (by simp : IsUnit ((1 : ℤ) : ZMod q))
  have hsum_f₂ : ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f₂ j ≤ (q : ℝ) ^ 2 / 4 := by
    simp_rw [hf₂_eq]
    have h2u : IsUnit ((2 : ℤ) : ZMod q) := by
      apply Ne.isUnit
      intro h0
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    exact lemma1_iv_gauss_sum h2u
  have hdiff_le :
      |(G_I : ℝ) - ((p - 1 : ℕ) : ℝ) * M_I / (p : ℝ) ^ 2| ≤
      ∑ j : ZMod q, |betaChar q j| * hyperbolaErr p l l (f₁ j) (f₂ j) := by
    have hnorm :
        ‖(G_I : ℂ) - (((p - 1 : ℕ) : ℝ) * M_I / (p : ℝ) ^ 2 : ℂ)‖ ≤
        ∑ j : ZMod q, |betaChar q j| * hyperbolaErr p l l (f₁ j) (f₂ j) := by
      rw [hG_exp, ← hmain_sum, ← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, norm_mul, norm_mul, norm_eAdd, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have hL2 := lemma2_twisted_hyperbola hWeil hp hp2 hl_le_p hl_le_p hc_ne
        (a₁ := (q : ℤ)) (a₂ := (q : ℤ)) (b₁ := 1) (b₂ := b₂) (τ₁ := τ) (τ₂ := τ)
        hqne hqne ((j.val : ℝ) / (q : ℝ)) ((2 * (j.val : ℝ)) / (q : ℝ))
      exact mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)
    have hcast_eq : (G_I : ℂ) - (((p - 1 : ℕ) : ℝ) * M_I / (p : ℝ) ^ 2 : ℂ) =
        (((G_I : ℝ) - ((p - 1 : ℕ) : ℝ) * M_I / (p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  set laml : ℝ := (l : ℝ) / (p : ℝ)
  have herr_sum :
      ∑ j : ZMod q, |betaChar q j| * hyperbolaErr p l l (f₁ j) (f₂ j) ≤
      (1 - 1 / (q : ℝ)) *
        (2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 * ((1 - laml) ^ 2 + 1) +
         2 * (l : ℝ) ^ 3 * (1 - laml) / (p : ℝ) +
         2 * kappa q * (l : ℝ) / (p : ℝ)) := by
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (ZMod q))
      (fun j : ZMod q => |betaChar q j| * hyperbolaErr p l l (f₁ j) (f₂ j))
      (Finset.mem_univ (0 : ZMod q))).symm
    have hcard_R : (((Finset.univ : Finset (ZMod q)).erase 0).card : ℝ) = (q : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h0 : |betaChar q 0| * hyperbolaErr p l l (f₁ 0) (f₂ 0) =
        (1 - 1 / (q : ℝ)) *
          (2 * (l : ℝ) ^ 3 * (1 - laml) / (p : ℝ) +
           2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 * (1 - laml) ^ 2) := by
      rw [abs_betaChar_zero (by omega), hf₁_0, hf₂_0, hyperbolaErr_LL_eq hp.pos]
    have hne :
        ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          |betaChar q j| * hyperbolaErr p l l (f₁ j) (f₂ j) ≤
        (1 / (q : ℝ)) *
          ((q : ℝ) ^ 2 / 2 * ((l : ℝ) / (p : ℝ)) +
           2 * ((q : ℝ) - 1) * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2) := by
      have h1 :
          ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            |betaChar q j| * hyperbolaErr p l l (f₁ j) (f₂ j) ≤
          ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            (1 / (q : ℝ)) *
              ((f₁ j + f₂ j) * (l : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        rw [abs_betaChar_ne_zero hj0]
        exact mul_le_mul_of_nonneg_left
          (hyperbolaErr_ff_le hp.pos (norm_nonneg _) (norm_nonneg _) (hf₁_le_pl j) (hf₂_le_pl j))
          (by positivity)
      refine le_trans h1 ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp :
          ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ((f₁ j + f₂ j) * (l : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2) =
          (∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f₁ j +
           ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f₂ j) * ((l : ℝ) / (p : ℝ)) +
          2 * ((q : ℝ) - 1) * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 := by
        have : ∀ j : ZMod q,
            (f₁ j + f₂ j) * (l : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 =
            (f₁ j * ((l : ℝ) / (p : ℝ)) + f₂ j * ((l : ℝ) / (p : ℝ))) +
              2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 := fun _ => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_const, nsmul_eq_mul, hcard_R]
        ring
      rw [hexp]
      have hsum12 : (∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f₁ j +
          ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0, f₂ j) * ((l : ℝ) / (p : ℝ)) ≤
          (q : ℝ) ^ 2 / 2 * ((l : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsum_f₁, hsum_f₂]) (by positivity)
      linarith only [hsum12]
    have halg :
        (1 - 1 / (q : ℝ)) *
          (2 * (l : ℝ) ^ 3 * (1 - laml) / (p : ℝ) +
           2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 * (1 - laml) ^ 2) +
        (1 / (q : ℝ)) *
          ((q : ℝ) ^ 2 / 2 * ((l : ℝ) / (p : ℝ)) +
           2 * ((q : ℝ) - 1) * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2) =
        (1 - 1 / (q : ℝ)) *
          (2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 * ((1 - laml) ^ 2 + 1) +
           2 * (l : ℝ) ^ 3 * (1 - laml) / (p : ℝ) +
           2 * kappa q * (l : ℝ) / (p : ℝ)) := by
      unfold kappa
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hq1 : (q : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith only [this]
      field_simp [hq0, hq1]; ring
    linarith only [hsplit, h0, hne, halg]
  have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  have h1 := (abs_sub_le_iff.mp hdiff_le).2
  rw [hpm1] at h1
  have hmain_ge :
      ((p : ℝ) - 1) * ((1 - 1 / (q : ℝ)) * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - kappa q)) / (p : ℝ) ^ 2 ≤
      ((p : ℝ) - 1) * M_I / (p : ℝ) ^ 2 := by
    have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
      linarith only [this]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_I_ge hp1_nn) (by positivity)
  have hphi_eq :
      (1 - 1 / (q : ℝ)) * phiI q (p : ℝ) (l : ℝ) =
      ((p : ℝ) - 1) * ((1 - 1 / (q : ℝ)) * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - kappa q)) / (p : ℝ) ^ 2 -
      (1 - 1 / (q : ℝ)) *
        (2 * Real.sqrt (p : ℝ) * (l : ℝ) ^ 2 * ((1 - laml) ^ 2 + 1) +
         2 * (l : ℝ) ^ 3 * (1 - laml) / (p : ℝ) +
         2 * kappa q * (l : ℝ) / (p : ℝ)) := by
    unfold phiI; dsimp only [laml]; ring
  linarith only [h1, herr_sum, hmain_ge, hphi_eq]

/-- **Theorem 1(b) (I-step)** (`report.md` §3.1): For every odd prime `q` and every prime
`p ≥ (16q² + 1)²`, `p` has an I-witness (given Weil's Kloosterman bound). -/
theorem theorem1_I_step (hWeil : WeilKloostermanBound)
    {q p : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (hp_ge : (16 * q ^ 2 + 1) ^ 2 ≤ p) :
    HasIWitness q p := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le; rcases hqodd with ⟨r, rfl⟩; omega
  have h2q1 : 2 * ((q + 1) / 2) = q + 1 := by
    rcases hqodd with ⟨r, rfl⟩; omega
  have hq2_ge : 9 ≤ q ^ 2 := by nlinarith only [hq3]
  have hp_big : 21025 ≤ p := by
    have h1 : 145 ≤ 16 * q ^ 2 + 1 := by omega
    have h2 : 145 ^ 2 ≤ (16 * q ^ 2 + 1) ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hp2 : p ≠ 2 := by omega
  have hqp : q < p := by
    have h1 : q ≤ q ^ 2 := by nlinarith only [hq3]
    have h2 : q < 16 * q ^ 2 + 1 := by omega
    have h3 : 16 * q ^ 2 + 1 ≤ (16 * q ^ 2 + 1) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have hpq : p ≠ q := ne_of_gt hqp
  set top : ℕ := p - 1 - (q + 1) / 2
  set T : ℕ := top / q + 1
  set l : ℕ := (T + 1) / 2
  set τ : ℤ := (l : ℤ) - 1
  set S : Finset ℤ := Finset.Icc (τ - (l : ℤ)) (τ + (l : ℤ))
  have htop_big : q ≤ top := by
    have h1 : 16 * q ≤ 16 * q ^ 2 + 1 := by nlinarith only [hq3]
    have h2 : 16 * q ≤ p := le_trans h1 (le_trans (Nat.le_self_pow (by decide) _) hp_ge)
    dsimp only [top]; omega
  have hT_ge2 : 2 ≤ T := by
    dsimp only [T]
    have : 1 ≤ top / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
    omega
  have hl_pos : 1 ≤ l := by omega
  have h2l_le : 2 * l - 2 ≤ T - 1 := by omega
  have hl_le_p : l ≤ p := by
    have : top / q ≤ p := le_trans (Nat.div_le_self _ _) (by omega)
    omega
  -- Lower bound `l_-(p) < l`.
  set c₀ : ℝ := ((q : ℝ) + 3) / 2
  set lm : ℝ := ((p : ℝ) - c₀) / (2 * (q : ℝ))
  have hlm_lt_l : lm < (l : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have htop_R : (top : ℝ) = (p : ℝ) - c₀ := by
      have htop_eq : top = p - (1 + (q + 1) / 2) := by omega
      rw [htop_eq, Nat.cast_sub (by omega)]
      have hq1R : (((q + 1) / 2 : ℕ) : ℝ) = ((q : ℝ) + 1) / 2 := by
        have : (2 : ℝ) * (((q + 1) / 2 : ℕ) : ℝ) = (q : ℝ) + 1 := by exact_mod_cast h2q1
        linarith only [this]
      dsimp only [c₀]; push_cast; linarith only [hq1R]
    have hT_gt : ((p : ℝ) - c₀) / (q : ℝ) < (T : ℝ) := by
      have hlt : top < q * T := by
        dsimp only [T]
        have := Nat.lt_div_mul_add (a := top) hq.pos
        have heq : q * (top / q + 1) = top / q * q + q := by ring
        omega
      have hltR : (top : ℝ) < (q : ℝ) * (T : ℝ) := by exact_mod_cast hlt
      rw [← htop_R, div_lt_iff₀ hq_pos]; linarith only [hltR]
    have hl_ge_T2 : (T : ℝ) / 2 ≤ (l : ℝ) := by
      have : T ≤ 2 * l := by omega
      have hR : (T : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast this
      linarith only [hR]
    dsimp only [lm]
    have : ((p : ℝ) - c₀) / (2 * (q : ℝ)) = (((p : ℝ) - c₀) / (q : ℝ)) / 2 := by ring
    rw [this]; linarith only [hT_gt, hl_ge_T2]
  -- Positivity of `lm` and `G_I`.
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hqne : ((q : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp (by simpa using h0)
    have := Nat.le_of_dvd hq.pos hdvd; omega
  set c : ZMod p := (2 : ZMod p)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero h2ne
  have h2c : (2 : ZMod p) * c = 1 := mul_inv_cancel₀ h2ne
  set b₂ : ℤ := (((q + 1) / 2 : ℕ) : ℤ)
  have hG_ge := G_I_ge_phiI hWeil hq hqodd hp hp2 hqne hl_le_p hc_ne b₂ τ
  have hp_R : ((16 * q ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hlm_pos : 0 < lm := by
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hc₀_le : c₀ ≤ (q : ℝ) := by dsimp only [c₀]; linarith only [hqR]
    have hqpR : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    dsimp only [lm]
    have hnum : 0 < (p : ℝ) - c₀ := by linarith only [hc₀_le, hqpR]
    positivity
  have hpsi_pos : 0 < psiI q (p : ℝ) (l : ℝ) := by
    have h1 : 0 < psiI q (p : ℝ) lm := psiI_lower_pos hq3 hp_R
    have h2 : psiI q (p : ℝ) lm ≤ psiI q (p : ℝ) (l : ℝ) :=
      psiI_mono_l hq3 (by exact_mod_cast hp.pos) hlm_pos (le_of_lt hlm_lt_l)
        (by exact_mod_cast hl_le_p)
    exact lt_of_lt_of_le h1 h2
  have hphi_pos : 0 < phiI q (p : ℝ) (l : ℝ) := by
    rw [phiI_eq_mul_psiI (by positivity) (by positivity)]
    positivity
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith only [hqR])).mpr (by linarith only [hqR])
    linarith only [this]
  have hG_pos :
      0 < ∑ t ∈ S, ∑ v ∈ S,
        if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c ∧
           ¬ (q : ℤ) ∣ (1 + t + 2 * v)
        then (fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) else 0 :=
    lt_of_lt_of_le (mul_pos h1q_pos hphi_pos) hG_ge
  -- Extract a witness pair `(t, v)` from `0 < G_I`.
  have hex : ∃ t ∈ S, ∃ v ∈ S,
      ((((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c ∧
        ¬ (q : ℤ) ∣ (1 + t + 2 * v)) ∧
      0 < fejerWeight l (t - τ) ∧ 0 < fejerWeight l (v - τ) := by
    by_contra hall
    have hG0 :
        (∑ t ∈ S, ∑ v ∈ S,
          if (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) = c ∧
             ¬ (q : ℤ) ∣ (1 + t + 2 * v)
          then (fejerWeight l (t - τ) : ℝ) * (fejerWeight l (v - τ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun v hv => ?_
      split_ifs with hcond
      · by_cases h1 : 0 < fejerWeight l (t - τ)
        · have h2 : ¬ 0 < fejerWeight l (v - τ) := fun h2 => hall ⟨t, ht, v, hv, hcond, h1, h2⟩
          simp [Nat.eq_zero_of_not_pos h2]
        · simp [Nat.eq_zero_of_not_pos h1]
      · rfl
    linarith only [hG_pos, hG0]
  rcases hex with ⟨t, _, v, _, ⟨hprod, hq_ndvd⟩, hwt, hwv⟩
  have htv_bounds : ∀ u : ℤ, 0 < fejerWeight l (u - τ) → 0 ≤ u ∧ u ≤ (T : ℤ) - 1 := by
    intro u hw
    have habs : (u - τ).natAbs < l := fejerWeight_pos_iff.mp hw
    omega
  have hbt := htv_bounds t hwt
  have hbv := htv_bounds v hwv
  set tN : ℕ := t.toNat
  set vN : ℕ := v.toNat
  have ht_eq : (tN : ℤ) = t := Int.toNat_of_nonneg hbt.1
  have hv_eq : (vN : ℤ) = v := Int.toNat_of_nonneg hbv.1
  have htN_le : tN ≤ top / q := by omega
  have hvN_le : vN ≤ top / q := by omega
  set D : ℕ := 1 + q * tN
  set m : ℕ := (q + 1) / 2 + q * vN
  have hq_mul_top : q * (top / q) ≤ top := Nat.mul_div_le top q
  have hD_range : 1 ≤ D ∧ D < p := by
    have : q * tN ≤ top := le_trans (Nat.mul_le_mul_left q htN_le) hq_mul_top
    dsimp only [D, top] at this ⊢; omega
  have hm_range : 1 ≤ m ∧ m < p := by
    have : q * vN ≤ top := le_trans (Nat.mul_le_mul_left q hvN_le) hq_mul_top
    dsimp only [m, top] at this ⊢; omega
  have h2Dm_ident : 2 * D * m - 1 = q * (1 + tN + 2 * vN) + q ^ 2 * (tN * (1 + 2 * vN)) := by
    have hmul : 2 * D * m = (1 + q * tN) * (q + 1 + 2 * q * vN) := by
      dsimp only [D, m]
      have h2m : 2 * ((q + 1) / 2 + q * vN) = q + 1 + 2 * q * vN := by
        rw [mul_add, h2q1]; ring
      calc
        2 * (1 + q * tN) * ((q + 1) / 2 + q * vN)
          = (1 + q * tN) * (2 * ((q + 1) / 2 + q * vN)) := by ring
        _ = (1 + q * tN) * (q + 1 + 2 * q * vN) := by rw [h2m]
    have hexp : (1 + q * tN) * (q + 1 + 2 * q * vN) =
        1 + (q * (1 + tN + 2 * vN) + q ^ 2 * (tN * (1 + 2 * vN))) := by ring
    omega
  have hq_dvd : q ∣ 2 * D * m - 1 := by
    rw [h2Dm_ident]
    exact dvd_add (dvd_mul_right q _) (dvd_mul_of_dvd_left (dvd_pow_self q (by decide)) _)
  have hp_dvd : p ∣ 2 * D * m - 1 := by
    have h2Dm_ge : 1 ≤ 2 * D * m := by
      have h1 : 1 ≤ D * m := Nat.mul_pos hD_range.1 hm_range.1
      have h2 : 2 * D * m = 2 * (D * m) := by ring
      omega
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2Dm_ge, Nat.cast_one]
    have hD_z : (D : ZMod p) = (((q : ℤ) * t + 1 : ℤ) : ZMod p) := by
      dsimp only [D]; rw [← ht_eq]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, Int.cast_one]; ring
    have hm_z : (m : ZMod p) = (((q : ℤ) * v + b₂ : ℤ) : ZMod p) := by
      dsimp only [m, b₂]; rw [← hv_eq]
      simp only [Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hD_z, hm_z]
    calc
      (2 : ZMod p) * (((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p) - 1
        = (2 : ZMod p) * ((((q : ℤ) * t + 1 : ℤ) : ZMod p) * (((q : ℤ) * v + b₂ : ℤ) : ZMod p)) - 1 := by ring
      _ = (2 : ZMod p) * c - 1 := by rw [hprod]
      _ = 1 - 1 := by rw [h2c]
      _ = 0 := sub_self 1
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpq_dvd : (p * q) ∣ (2 * D * m - 1) := hpq_cop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hkq_ndvd : ¬ q ∣ ((2 * D * m - 1) / (p * q)) := by
    intro hd
    have hq2_dvd : q ^ 2 ∣ 2 * D * m - 1 := by
      have h1 : (p * q) * ((2 * D * m - 1) / (p * q)) = 2 * D * m - 1 :=
        Nat.mul_div_cancel' hpq_dvd
      rcases hd with ⟨r, hr⟩
      refine ⟨p * r, ?_⟩
      rw [← h1, hr]; ring
    rw [h2Dm_ident] at hq2_dvd
    have hq2_first : q ^ 2 ∣ q * (1 + tN + 2 * vN) :=
      (Nat.dvd_add_left (dvd_mul_right (q ^ 2) _)).mp hq2_dvd
    have hq_sum : q ∣ (1 + tN + 2 * vN) := by
      rw [sq] at hq2_first
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2_first
    apply hq_ndvd
    rw [← ht_eq, ← hv_eq]
    exact_mod_cast hq_sum
  exact ⟨D, m, hD_range.1, hD_range.2, hm_range.1, hm_range.2, hpq_dvd, hkq_ndvd⟩

/-! ### Combined Step Theorem (Theorem 1) -/

/-- **Theorem 1 (The Step Theorem)** (`report.md` §3.1): For every odd prime `q` and every prime
`p ≥ P_bound q = max((64q + 1)², (16q² + 1)²)`, `p` admits both a P-witness and an I-witness
(modulo Weil's bound for Kloosterman sums alone). -/
theorem theorem1_step (hWeil : WeilKloostermanBound)
    {q p : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (hp_ge : P_bound q ≤ p) :
    HasPWitness q p ∧ HasIWitness q p := by
  unfold P_bound at hp_ge
  exact ⟨theorem1_P_step hWeil hq hqodd hp (le_trans (le_max_left _ _) hp_ge),
    theorem1_I_step hWeil hq hqodd hp (le_trans (le_max_right _ _) hp_ge)⟩

end CaraianiSemigroup
