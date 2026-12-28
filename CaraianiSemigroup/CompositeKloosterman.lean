/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.FejerKloosterman

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composite-Modulus Kloosterman Bounds Modulo `q` and `q²`

Provides the completely elementary (Weil-free at `q` and `q²`) Fourier and Kloosterman bounds
driving the sharpened Step Theorem (`P_sharp`, whose leading `q⁴` coefficient is `8×` smaller
asymptotically: `32 q⁴` vs `256 q⁴`, while both thresholds equal `37,249` at `q = 3`):

* `R_I_sharp q = Nat.sqrt (32 * q^4) + Nat.sqrt (64 * q^3) + 2` (equals `⌈4√2 q²⌉ + ⌈8 q^{3/2}⌉`
  for every prime `q ≥ 3`) and `P_sharp q = max ((64 * q + 1)^2) ((R_I_sharp q)^2)`.
* `kloostermanSum_indicator_mod`: exact Fourier expansion of `[M ∣ 2uv - 1]` for odd `M ≥ 3`
  using `kloostermanSum M (-a) (-b * 2⁻¹)`.
* `kloostermanSum_sq_mul_q`: for odd prime `q`, `K(q a', q b'; q²) = q · K(a', b'; q)`.
* `kloostermanSum_sq_eq_zero_of_dvd_left`, `_right`: for odd prime `q`, if `q ∣ a` and `q ∤ b`
  (or vice versa), `K(a, b; q²) = 0`.
* `kloostermanSum_sq_eq_zero_of_not_square`: for odd prime `q` and units `a, b mod q²`,
  `K(a, b; q²) = 0` unless `a * b` is a square modulo `q`.
* `kloostermanSum_l2_sum_right`: exact Parseval identity
  `∑_{b : ZMod M} ‖K(a, b; M)‖² = M · φ(M)`.
* `kloostermanSum_prime_l1_bound`: for odd prime `q` and `a ≠ 0`,
  `∑_{b ≠ 0} ‖K(a, b; q)‖ ≤ (q - 1) √q` (no Weil bound at `q`).
* `kloostermanSum_sq_l1_bound`: for odd prime `q` and `q ∤ a`,
  `∑_{b ∈ (ZMod q²)ˣ} ‖K(a, b; q²)‖ ≤ q² (q - 1) / √2`.
-/

@[expose] public section

namespace CaraianiSemigroup

open Finset Complex
open scoped Real

/-! ### Sharpened Threshold `R_I_sharp` and `P_sharp` -/

/-- Exact integer root `R_I^*(q) = ⌊√(32 q⁴)⌋ + ⌊√(64 q³)⌋ + 2`, equal to
`⌈4√2 q²⌉ + ⌈8 q^{3/2}⌉` for every prime `q ≥ 3`. -/
def _root_.CaraianiSemigroupChallenge.R_I_sharp (q : ℕ) : ℕ :=
  Nat.sqrt (32 * q ^ 4) + Nat.sqrt (64 * q ^ 3) + 2

export CaraianiSemigroupChallenge (R_I_sharp)

/-- The sharpened Step Theorem threshold
`P^*(q) = max((64q + 1)², (R_I^*(q))²) = 32 q⁴ + O(q^{7/2})`. -/
def _root_.CaraianiSemigroupChallenge.P_sharp (q : ℕ) : ℕ :=
  max ((64 * q + 1) ^ 2) ((R_I_sharp q) ^ 2)

export CaraianiSemigroupChallenge (P_sharp)

private lemma nat_sqrt_eq_of_bounds {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
  have hlt : Nat.sqrt n < k + 1 := Nat.sqrt_lt.mpr h2
  omega

theorem R_I_sharp_gt_real {q : ℕ} (hq : 3 ≤ q) :
    4 * Real.sqrt 2 * (q : ℝ) ^ 2 + 8 * (q : ℝ) * Real.sqrt (q : ℝ) < (R_I_sharp q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h1nat : 32 * q ^ 4 < (Nat.sqrt (32 * q ^ 4) + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (32 * q ^ 4)
  have h2nat : 64 * q ^ 3 < (Nat.sqrt (64 * q ^ 3) + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (64 * q ^ 3)
  have h1R : (32 : ℝ) * (q : ℝ) ^ 4 < ((Nat.sqrt (32 * q ^ 4) : ℝ) + 1) ^ 2 := by
    exact_mod_cast h1nat
  have h2R : (64 : ℝ) * (q : ℝ) ^ 3 < ((Nat.sqrt (64 * q ^ 3) : ℝ) + 1) ^ 2 := by
    exact_mod_cast h2nat
  have ha_sq : (4 * Real.sqrt 2 * (q : ℝ) ^ 2) ^ 2 = 32 * (q : ℝ) ^ 4 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hb_sq : (8 * (q : ℝ) * Real.sqrt (q : ℝ)) ^ 2 = 64 * (q : ℝ) ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hq_pos)]; ring
  have ha_lt : 4 * Real.sqrt 2 * (q : ℝ) ^ 2 < (Nat.sqrt (32 * q ^ 4) : ℝ) + 1 := by
    have hnn : 0 ≤ (Nat.sqrt (32 * q ^ 4) : ℝ) + 1 := by positivity
    nlinarith [ha_sq, h1R, hnn, Real.sqrt_nonneg 2]
  have hb_lt : 8 * (q : ℝ) * Real.sqrt (q : ℝ) < (Nat.sqrt (64 * q ^ 3) : ℝ) + 1 := by
    have hnn : 0 ≤ (Nat.sqrt (64 * q ^ 3) : ℝ) + 1 := by positivity
    nlinarith [hb_sq, h2R, hnn, Real.sqrt_nonneg (q : ℝ)]
  unfold R_I_sharp
  push_cast
  linarith

theorem P_sharp_eq_3 : P_sharp 3 = 37249 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 50) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 41) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_5 : P_sharp 5 = 103041 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 141) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 89) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_7 : P_sharp 7 = 201601 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 277) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 148) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_11 : P_sharp 11 = 954529 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 684) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 291) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_13 : P_sharp 13 = 1774224 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 956) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 374) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_17 : P_sharp 17 = 4822416 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 1634) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 560) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_19 : P_sharp 19 = 7322436 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 2042) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 662) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_23 : P_sharp 23 = 15023376 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 2992) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 882) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_29 : P_sharp 29 = 36096064 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 4757) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 1249) (by norm_num) (by norm_num)]
  norm_num

theorem P_sharp_eq_31 : P_sharp 31 = 46485124 := by
  unfold P_sharp R_I_sharp
  rw [nat_sqrt_eq_of_bounds (k := 5436) (by norm_num) (by norm_num),
      nat_sqrt_eq_of_bounds (k := 1380) (by norm_num) (by norm_num)]
  norm_num

/-! ### Exact Fourier Expansion of `[2 u v ≡ 1 (mod M)]` -/

/-- Exact Fourier expansion of the hyperbola congruence indicator `[(2 u v : ZMod M) = 1]`
for any odd modulus `M ≥ 3`. -/
theorem kloostermanSum_indicator_mod {M : ℕ} [NeZero M] (hModd : Odd M) (u v : ℤ) :
    let h2u : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr
      (Nat.coprime_two_left.mpr hModd)
    let inv2 : ZMod M := ((h2u.unit⁻¹ : (ZMod M)ˣ) : ZMod M)
    ((M : ℂ) ^ 2)⁻¹ *
      ∑ a : ZMod M, ∑ b : ZMod M,
        kloostermanSum M (-a) (-(b * inv2)) *
          eAdd ((((a.val : ℤ) * u + (b.val : ℤ) * v : ℤ) : ℝ) / (M : ℝ)) =
      if (2 : ZMod M) * (u : ZMod M) * (v : ZMod M) = 1 then (1 : ℂ) else 0 := by
  dsimp only
  set h2u : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr
    (Nat.coprime_two_left.mpr hModd)
  set inv2 : ZMod M := ((h2u.unit⁻¹ : (ZMod M)ˣ) : ZMod M)
  have h2inv : (2 : ZMod M) * inv2 = 1 := by
    have : (2 : ZMod M) = (h2u.unit : ZMod M) := h2u.unit_spec.symm
    rw [this]; exact_mod_cast Units.mul_inv h2u.unit
  have hinv2 : inv2 * (2 : ZMod M) = 1 := by rw [mul_comm]; exact h2inv
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsum :
      ∑ a : ZMod M, ∑ b : ZMod M,
        kloostermanSum M (-a) (-(b * inv2)) *
          eAdd ((((a.val : ℤ) * u + (b.val : ℤ) * v : ℤ) : ℝ) / (M : ℝ)) =
      ∑ x : (ZMod M)ˣ,
        (∑ a : ZMod M, ZMod.stdAddChar (a * ((u : ZMod M) - (x : ZMod M)))) *
        (∑ b : ZMod M, ZMod.stdAddChar (b * ((v : ZMod M) - inv2 * ((x⁻¹ : (ZMod M)ˣ) : ZMod M)))) := by
    have hterm : ∀ a b : ZMod M,
        kloostermanSum M (-a) (-(b * inv2)) *
          eAdd ((((a.val : ℤ) * u + (b.val : ℤ) * v : ℤ) : ℝ) / (M : ℝ)) =
        ∑ x : (ZMod M)ˣ,
          ZMod.stdAddChar (a * ((u : ZMod M) - (x : ZMod M))) *
          ZMod.stdAddChar (b * ((v : ZMod M) - inv2 * ((x⁻¹ : (ZMod M)ˣ) : ZMod M))) := by
      intro a b
      rw [kloostermanSum_eq_stdAddChar, eAdd_int_div_eq_stdAddChar, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    simp_rw [hterm]
    calc
      ∑ a : ZMod M, ∑ b : ZMod M, ∑ x : (ZMod M)ˣ,
          ZMod.stdAddChar (a * ((u : ZMod M) - (x : ZMod M))) *
          ZMod.stdAddChar (b * ((v : ZMod M) - inv2 * ((x⁻¹ : (ZMod M)ˣ) : ZMod M)))
        = ∑ a : ZMod M, ∑ x : (ZMod M)ˣ, ∑ b : ZMod M, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : (ZMod M)ˣ, ∑ a : ZMod M, ∑ b : ZMod M, _ := Finset.sum_comm
      _ = ∑ x : (ZMod M)ˣ,
            (∑ a : ZMod M, ZMod.stdAddChar (a * ((u : ZMod M) - (x : ZMod M)))) *
            (∑ b : ZMod M, ZMod.stdAddChar (b * ((v : ZMod M) - inv2 * ((x⁻¹ : (ZMod M)ˣ) : ZMod M)))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul_sum]
  rw [hsum]
  simp_rw [sum_stdAddChar_mul, sub_eq_zero]
  by_cases hcond : (2 : ZMod M) * (u : ZMod M) * (v : ZMod M) = 1
  · simp only [hcond, ↓reduceIte]
    have hu_unit : IsUnit (u : ZMod M) :=
      isUnit_iff_exists_inv.mpr ⟨(2 : ZMod M) * (v : ZMod M), by linear_combination hcond⟩
    set x₀ : (ZMod M)ˣ := hu_unit.unit
    have hx₀_val : (x₀ : ZMod M) = (u : ZMod M) := hu_unit.unit_spec
    have hv_eq : (v : ZMod M) = inv2 * ((x₀⁻¹ : (ZMod M)ˣ) : ZMod M) := by
      have h1 : (2 : ZMod M) * (x₀ : ZMod M) * (v : ZMod M) = 1 := by rwa [hx₀_val]
      have hxinv : ((x₀⁻¹ : (ZMod M)ˣ) : ZMod M) * (x₀ : ZMod M) = 1 := by
        exact_mod_cast Units.inv_mul x₀
      calc (v : ZMod M)
          = (inv2 * (2 : ZMod M)) * (((x₀⁻¹ : (ZMod M)ˣ) : ZMod M) * (x₀ : ZMod M)) * (v : ZMod M) := by
              rw [hinv2, hxinv, one_mul, one_mul]
        _ = (inv2 * ((x₀⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((2 : ZMod M) * (x₀ : ZMod M) * (v : ZMod M)) := by ring
        _ = inv2 * ((x₀⁻¹ : (ZMod M)ˣ) : ZMod M) := by rw [h1, mul_one]
    have hsingle :
        ∑ x : (ZMod M)ˣ,
          (if (u : ZMod M) = (x : ZMod M) then (M : ℂ) else 0) *
          (if (v : ZMod M) = inv2 * ((x⁻¹ : (ZMod M)ˣ) : ZMod M) then (M : ℂ) else 0) =
        (M : ℂ) ^ 2 := by
      rw [Finset.sum_eq_single x₀]
      · simp [hx₀_val, hv_eq, sq]
      · intro x _ hne
        have : (u : ZMod M) ≠ (x : ZMod M) := by
          intro heq; apply hne; exact Units.ext (heq.symm.trans hx₀_val.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    rw [hsingle, inv_mul_cancel₀ (pow_ne_zero 2 hM0)]
  · simp only [hcond, ↓reduceIte]
    have hzero :
        ∑ x : (ZMod M)ˣ,
          (if (u : ZMod M) = (x : ZMod M) then (M : ℂ) else 0) *
          (if (v : ZMod M) = inv2 * ((x⁻¹ : (ZMod M)ˣ) : ZMod M) then (M : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hcond
        rw [h1, h2]
        have hxinv : (x : ZMod M) * ((x⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
          exact_mod_cast Units.mul_inv x
        calc (2 : ZMod M) * (x : ZMod M) * (inv2 * ((x⁻¹ : (ZMod M)ˣ) : ZMod M))
            = ((2 : ZMod M) * inv2) * ((x : ZMod M) * ((x⁻¹ : (ZMod M)ˣ) : ZMod M)) := by ring
          _ = 1 := by rw [h2inv, hxinv, mul_one]
      · simp
      · simp
      · simp
    rw [hzero, mul_zero]

/-! ### Exact Parseval Identity for Kloosterman Sums Modulo Any `M` -/

/-- Exact Parseval identity: for any modulus `M ≥ 1` and any `a : ZMod M`,
`∑_{b : ZMod M} ‖K(a, b; M)‖² = M · φ(M)`. -/
theorem kloostermanSum_l2_sum_right {M : ℕ} [NeZero M] (a : ZMod M) :
    ∑ b : ZMod M, ‖kloostermanSum M a b‖ ^ 2 = (M : ℝ) * (Nat.totient M : ℝ) := by
  have hC :
      ((∑ b : ZMod M, ‖kloostermanSum M a b‖ ^ 2 : ℝ) : ℂ) =
      ((M : ℝ) * (Nat.totient M : ℝ) : ℂ) := by
    push_cast
    have hexp : ∀ b : ZMod M,
        ((‖kloostermanSum M a b‖ : ℂ) ^ 2) =
        ∑ x : (ZMod M)ˣ, ∑ y : (ZMod M)ˣ,
          ZMod.stdAddChar (a * ((x : ZMod M) - (y : ZMod M))) *
          ZMod.stdAddChar (b * (((x⁻¹ : (ZMod M)ˣ) : ZMod M) - ((y⁻¹ : (ZMod M)ˣ) : ZMod M))) := by
      intro b
      have hnsq : ((‖kloostermanSum M a b‖ : ℂ) ^ 2) =
          kloostermanSum M a b * starRingEnd ℂ (kloostermanSum M a b) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hnsq, kloostermanSum_eq_stdAddChar, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hstar : ∀ z : ZMod M, starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
        intro z
        rw [← eAdd_zmod_val_div_eq_stdAddChar, star_eAdd]
        have h1 : -((z.val : ℝ) / (M : ℝ)) = ((-(z.val : ℤ) : ℤ) : ℝ) / (M : ℝ) := by
          push_cast; ring
        rw [h1, eAdd_int_div_eq_stdAddChar]
        simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hstar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hexp]
    calc
      ∑ b : ZMod M, ∑ x : (ZMod M)ˣ, ∑ y : (ZMod M)ˣ,
          ZMod.stdAddChar (a * ((x : ZMod M) - (y : ZMod M))) *
          ZMod.stdAddChar (b * (((x⁻¹ : (ZMod M)ˣ) : ZMod M) - ((y⁻¹ : (ZMod M)ˣ) : ZMod M)))
        = ∑ x : (ZMod M)ˣ, ∑ b : ZMod M, ∑ y : (ZMod M)ˣ, _ := Finset.sum_comm
      _ = ∑ x : (ZMod M)ˣ, ∑ y : (ZMod M)ˣ, ∑ b : ZMod M, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : (ZMod M)ˣ, ∑ y : (ZMod M)ˣ,
            ZMod.stdAddChar (a * ((x : ZMod M) - (y : ZMod M))) *
            (∑ b : ZMod M,
              ZMod.stdAddChar (b * (((x⁻¹ : (ZMod M)ˣ) : ZMod M) - ((y⁻¹ : (ZMod M)ˣ) : ZMod M)))) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ x : (ZMod M)ˣ, (M : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [sum_stdAddChar_mul, sub_eq_zero]
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne
              have : ((x⁻¹ : (ZMod M)ˣ) : ZMod M) ≠ ((y⁻¹ : (ZMod M)ˣ) : ZMod M) := by
                intro heq; apply hne
                exact inv_injective (Units.ext heq).symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ x) h
      _ = (M : ℂ) * (Nat.totient M : ℂ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_comm]
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hC)

/-- Symmetry `K(a, b; M) = K(b, a; M)` via `x ↦ x⁻¹`. -/
theorem kloostermanSum_comm {M : ℕ} [NeZero M] (a b : ZMod M) :
    kloostermanSum M a b = kloostermanSum M b a := by
  rw [kloostermanSum_eq_stdAddChar, kloostermanSum_eq_stdAddChar]
  refine Fintype.sum_equiv (Equiv.inv (ZMod M)ˣ) _ _ fun x => ?_
  simp [add_comm]

/-- Elementary Cauchy–Schwarz `L¹` bound for prime modulus `q` (NO Weil bound at `q`):
for prime `q ≥ 3` and `a : ZMod q`, `∑_{b ≠ 0} ‖K(a, b; q)‖ ≤ (q - 1) √q`. -/
theorem kloostermanSum_prime_l1_bound {q : ℕ} [NeZero q] (hq : q.Prime) (a : ZMod q) :
    ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖kloostermanSum q a b‖ ≤
      ((q : ℝ) - 1) * Real.sqrt (q : ℝ) := by
  have hq1 : 1 ≤ q := hq.pos
  have hcard : (((Finset.univ : Finset (ZMod q)).erase 0).card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
      Nat.cast_sub hq1, Nat.cast_one]
  have hl2 : ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖kloostermanSum q a b‖ ^ 2 ≤
      (q : ℝ) * ((q : ℝ) - 1) := by
    have htot := kloostermanSum_l2_sum_right (M := q) a
    rw [Nat.totient_prime hq, Nat.cast_sub hq1, Nat.cast_one] at htot
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod q))
      (fun b => ‖kloostermanSum q a b‖ ^ 2) (Finset.mem_univ 0)
    have hnn : 0 ≤ ‖kloostermanSum q a 0‖ ^ 2 := sq_nonneg _
    linarith
  have hcs :
      (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖kloostermanSum q a b‖) ^ 2 ≤
      (((Finset.univ : Finset (ZMod q)).erase 0).card : ℝ) *
        ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖kloostermanSum q a b‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (ZMod q)).erase 0)
        (fun _ => (1 : ℝ)) (fun b => ‖kloostermanSum q a b‖)
  rw [hcard] at hcs
  have hsq : (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖kloostermanSum q a b‖) ^ 2 ≤
      (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hl2 hq1_nn
    linarith [hcs, hmul, show ((q : ℝ) - 1) * ((q : ℝ) * ((q : ℝ) - 1)) =
      ((q : ℝ) - 1) ^ 2 * (q : ℝ) by ring]
  have hrhs_nn : 0 ≤ ((q : ℝ) - 1) * Real.sqrt (q : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  nlinarith [hsq, hrhs_nn,
    Finset.sum_nonneg (s := (Finset.univ : Finset (ZMod q)).erase 0)
      (fun b _ => norm_nonneg (kloostermanSum q a b))]

/-! ### Prime-Square Kloosterman Decomposition `K(a, b; q²)` via Hensel Shift `x = x₀(1 + q t)` -/

/-- Helper: in `ZMod (q^2)`, `(q : ZMod (q^2)) * (q : ZMod (q^2)) = 0`. -/
private lemma zmod_sq_q_mul_q (q : ℕ) : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
  have : ((q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) = ((q ^ 2 : ℕ) : ZMod (q ^ 2)) := by
    push_cast; ring
  rw [this, ZMod.natCast_self]

/-- Helper: `1 + q * t` is a unit in `ZMod (q^2)` with inverse `1 - q * t`. -/
private def henselUnit (q : ℕ) (t : ZMod q) : (ZMod (q ^ 2))ˣ where
  val := 1 + (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2))
  inv := 1 - (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2))
  val_inv := by
    have hqq := zmod_sq_q_mul_q q
    calc (1 + (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2))) *
          (1 - (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2)))
        = 1 - ((q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) * ((t.val : ZMod (q ^ 2)) ^ 2) := by ring
      _ = 1 := by rw [hqq, zero_mul, sub_zero]
  inv_val := by
    have hqq := zmod_sq_q_mul_q q
    calc (1 - (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2))) *
          (1 + (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2)))
        = 1 - ((q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) * ((t.val : ZMod (q ^ 2)) ^ 2) := by ring
      _ = 1 := by rw [hqq, zero_mul, sub_zero]

/-- Helper: lifting a unit `u : (ZMod q)ˣ` to a unit in `(ZMod (q^2))ˣ` via its representative `u.val.val`. -/
private noncomputable def liftUnitSq {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (ZMod (q ^ 2))ˣ :=
  ((ZMod.isUnit_iff_coprime (u : ZMod q).val (q ^ 2)).mpr
    (((ZMod.isUnit_iff_coprime (u : ZMod q).val q).mp
      (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)).pow_right 2)).unit

private lemma liftUnitSq_val {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ((liftUnitSq u : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) = ((u : ZMod q).val : ZMod (q ^ 2)) :=
  IsUnit.unit_spec _

/-- Bijection `(ZMod q)ˣ × ZMod q ≃ (ZMod (q^2))ˣ` sending `(u, t) ↦ liftUnitSq(u) * henselUnit(t)`. -/
private lemma sum_units_sq_eq_double {α : Type*} [AddCommMonoid α] {q : ℕ}
    [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime) (f : (ZMod (q ^ 2))ˣ → α) :
    ∑ x : (ZMod (q ^ 2))ˣ, f x =
      ∑ u : (ZMod q)ˣ, ∑ t : ZMod q, f (liftUnitSq u * henselUnit q t) := by
  rw [← Finset.sum_product']
  symm
  have hinj : Function.Injective
      (fun p : (ZMod q)ˣ × ZMod q => liftUnitSq p.1 * henselUnit q p.2) := by
    rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ heq
    have hval := congrArg Units.val heq
    let proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
    have hproj := congrArg proj hval
    simp only [Units.val_mul, map_mul, liftUnitSq_val, henselUnit, map_add, map_one, map_natCast,
      ZMod.natCast_self, zero_mul, add_zero, mul_one, ZMod.natCast_zmod_val] at hproj
    have hu : u₁ = u₂ := Units.ext hproj
    subst hu
    have hhen := mul_left_cancel heq
    have hhen_val : (1 : ZMod (q ^ 2)) + (q : ZMod (q ^ 2)) * (t₁.val : ZMod (q ^ 2)) =
        (1 : ZMod (q ^ 2)) + (q : ZMod (q ^ 2)) * (t₂.val : ZMod (q ^ 2)) :=
      congrArg Units.val hhen
    have hqmul : ((q * t₁.val : ℕ) : ZMod (q ^ 2)) = ((q * t₂.val : ℕ) : ZMod (q ^ 2)) := by
      push_cast; exact add_left_cancel hhen_val
    have hmod : (q * t₁.val) % (q ^ 2) = (q * t₂.val) % (q ^ 2) := by
      rw [← ZMod.val_natCast (n := q ^ 2), ← ZMod.val_natCast (n := q ^ 2)]
      exact congrArg ZMod.val hqmul
    have h1lt : q * t₁.val < q ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t₁) hq.pos
    have h2lt : q * t₂.val < q ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t₂) hq.pos
    rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
    have ht : t₁ = t₂ := ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left hq.pos hmod)
    subst ht; rfl
  have hcard : Fintype.card ((ZMod q)ˣ × ZMod q) = Fintype.card (ZMod (q ^ 2))ˣ := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card,
      Nat.totient_prime hq, Nat.totient_prime_pow hq (by decide : 0 < 2)]
    simp [mul_comm]
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  refine Finset.sum_bij (fun (p : (ZMod q)ˣ × ZMod q) _ => liftUnitSq p.1 * henselUnit q p.2)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => hinj h)
    (fun x _ => let ⟨p, hp⟩ := hbij.2 x; ⟨p, Finset.mem_univ _, hp⟩) (fun _ _ => rfl)

/-- Helper: `stdAddChar ((q : ZMod (q^2)) * z)` equals `stdAddChar (z mod q)` in `ZMod q`. -/
private lemma stdAddChar_sq_mul_q {q : ℕ} [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime)
    (z : ZMod (q ^ 2)) :
    ZMod.stdAddChar ((q : ZMod (q ^ 2)) * z) =
      ZMod.stdAddChar (ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) z) := by
  have hz : z = (z.val : ZMod (q ^ 2)) := (ZMod.natCast_zmod_val z).symm
  rw [hz]
  have h1 : (q : ZMod (q ^ 2)) * (z.val : ZMod (q ^ 2)) = (((q * z.val : ℕ) : ℤ) : ZMod (q ^ 2)) := by
    push_cast; rfl
  rw [h1, ← eAdd_int_div_eq_stdAddChar (N := q ^ 2)]
  have h2 : ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) (z.val : ZMod (q ^ 2)) =
      ((z.val : ℤ) : ZMod q) := by simp
  rw [h2, ← eAdd_int_div_eq_stdAddChar (N := q)]
  congr 1
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  push_cast
  field_simp [hq0]

/-- Key Hensel evaluation of `K(a, b; q²)` as a sum over `u : (ZMod q)ˣ` detecting the
stationary-phase condition `a u ≡ b u⁻¹ (mod q)`. -/
private theorem kloostermanSum_sq_hensel {q : ℕ} [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime)
    (a b : ZMod (q ^ 2)) :
    let proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
    kloostermanSum (q ^ 2) a b =
      ∑ u : (ZMod q)ˣ,
        ZMod.stdAddChar (a * (liftUnitSq u : ZMod (q ^ 2)) +
          b * (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) *
        (if proj a * (u : ZMod q) - proj b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 0 then (q : ℂ) else 0) := by
  dsimp only
  set proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
  rw [kloostermanSum_eq_stdAddChar, sum_units_sq_eq_double hq]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hinner :
      ∑ t : ZMod q,
        ZMod.stdAddChar (a * ((liftUnitSq u * henselUnit q t : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) +
          b * (((liftUnitSq u * henselUnit q t)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) =
      ZMod.stdAddChar (a * (liftUnitSq u : ZMod (q ^ 2)) +
        b * (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) *
      ∑ t : ZMod q, ZMod.stdAddChar (t * (proj a * (u : ZMod q) - proj b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmul_val : ((liftUnitSq u * henselUnit q t : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) =
        (liftUnitSq u : ZMod (q ^ 2)) * (1 + (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2))) := rfl
    have hinv_val : (((liftUnitSq u * henselUnit q t)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) =
        (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) *
          (1 - (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2))) := by
      rw [mul_inv_rev, Units.val_mul, mul_comm]; rfl
    rw [hmul_val, hinv_val]
    have hlin :
        a * ((liftUnitSq u : ZMod (q ^ 2)) * (1 + (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2)))) +
        b * ((((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) *
          (1 - (q : ZMod (q ^ 2)) * (t.val : ZMod (q ^ 2)))) =
        (a * (liftUnitSq u : ZMod (q ^ 2)) +
          b * (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) +
        (q : ZMod (q ^ 2)) * ((t.val : ZMod (q ^ 2)) *
          (a * (liftUnitSq u : ZMod (q ^ 2)) -
            b * (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)))) := by
      ring
    rw [hlin, AddChar.map_add_eq_mul, stdAddChar_sq_mul_q hq]
    have hpu : proj (liftUnitSq u : ZMod (q ^ 2)) = (u : ZMod q) := by
      rw [liftUnitSq_val]; simp [proj]
    have hpuinv : proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) =
        ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      have h1 : proj (liftUnitSq u : ZMod (q ^ 2)) *
          proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [hpu] at h1
      have h2 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := by exact_mod_cast Units.inv_mul u
      calc proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))
          = (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q)) *
              proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) := by
              rw [h2, one_mul]
        _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) *
              proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) := by ring
        _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h1, mul_one]
    have harg :
        proj ((t.val : ZMod (q ^ 2)) *
          (a * (liftUnitSq u : ZMod (q ^ 2)) -
            b * (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)))) =
        t * (proj a * (u : ZMod q) - proj b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
      simp only [map_mul, map_sub, map_natCast, ZMod.natCast_zmod_val, hpu, hpuinv]
    rw [harg]
  rw [hinner, sum_stdAddChar_mul]

/-- Scaling identity: for prime `q` and `a', b' : ZMod q`,
`K(q a', q b'; q²) = q · K(a', b'; q)`. -/
theorem kloostermanSum_sq_mul_q {q : ℕ} [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime)
    (a' b' : ZMod q) :
    kloostermanSum (q ^ 2)
        ((q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2)))
        ((q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2))) =
      (q : ℂ) * kloostermanSum q a' b' := by
  rw [kloostermanSum_sq_hensel hq, kloostermanSum_eq_stdAddChar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  set proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
  have hp0 : ∀ z : ZMod (q ^ 2), proj ((q : ZMod (q ^ 2)) * z) = 0 := by
    intro z; simp [proj]
  rw [hp0, hp0]
  simp only [zero_mul, sub_self, ↓reduceIte]
  rw [mul_comm (q : ℂ)]
  congr 1
  have hfactor :
      (q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2)) * (liftUnitSq u : ZMod (q ^ 2)) +
      (q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2)) *
        (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) =
      (q : ZMod (q ^ 2)) *
        ((a'.val : ZMod (q ^ 2)) * (liftUnitSq u : ZMod (q ^ 2)) +
         (b'.val : ZMod (q ^ 2)) * (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) := by ring
  rw [hfactor, stdAddChar_sq_mul_q hq]
  have hpu : proj (liftUnitSq u : ZMod (q ^ 2)) = (u : ZMod q) := by
    rw [liftUnitSq_val]; simp [proj]
  have hpuinv : proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) =
      ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    have h1 : proj (liftUnitSq u : ZMod (q ^ 2)) *
        proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [hpu] at h1
    have h2 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := by exact_mod_cast Units.inv_mul u
    calc proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))
        = (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q)) *
            proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)) := by
            rw [h2, one_mul]
      _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) *
            proj (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) := by ring
      _ = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h1, mul_one]
  have harg :
      proj ((a'.val : ZMod (q ^ 2)) * (liftUnitSq u : ZMod (q ^ 2)) +
        (b'.val : ZMod (q ^ 2)) * (((liftUnitSq u)⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))) =
      a' * (u : ZMod q) + b' * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, hpu, hpuinv]
  rw [harg]

/-- Vanishing: if `q ∣ a` and `q ∤ b` in `ZMod (q^2)`, then `K(a, b; q²) = 0`. -/
theorem kloostermanSum_sq_eq_zero_of_dvd_left {q : ℕ} [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime)
    {a b : ZMod (q ^ 2)}
    (ha : ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a = 0)
    (hb : ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b ≠ 0) :
    kloostermanSum (q ^ 2) a b = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [kloostermanSum_sq_hensel hq]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [ha, zero_mul, zero_sub]
  have hne : -(ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b *
      ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hb (Units.ne_zero u⁻¹))
  simp only [hne, ↓reduceIte, mul_zero]

/-- Vanishing: if `q ∤ a` and `q ∣ b` in `ZMod (q^2)`, then `K(a, b; q²) = 0`. -/
theorem kloostermanSum_sq_eq_zero_of_dvd_right {q : ℕ} [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime)
    {a b : ZMod (q ^ 2)}
    (ha : ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0)
    (hb : ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b = 0) :
    kloostermanSum (q ^ 2) a b = 0 := by
  rw [kloostermanSum_comm]
  exact kloostermanSum_sq_eq_zero_of_dvd_left hq hb ha

/-- Vanishing on non-squares: for prime `q` and `a, b : ZMod (q^2)` with `q ∤ a`,
if `proj(a) * proj(b)` is NOT a square in `ZMod q`, then `K(a, b; q²) = 0`. -/
theorem kloostermanSum_sq_eq_zero_of_not_square {q : ℕ} [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime)
    {a b : ZMod (q ^ 2)}
    (ha : ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0)
    (hnsq : ¬ ∃ w : (ZMod q)ˣ,
      (w : ZMod q) ^ 2 =
        ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a *
        ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b) :
    kloostermanSum (q ^ 2) a b = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [kloostermanSum_sq_hensel hq]
  set proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
  refine Finset.sum_eq_zero fun u _ => ?_
  have hne : proj a * (u : ZMod q) - proj b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ 0 := by
    intro h0
    apply hnsq
    have heq : proj a * (u : ZMod q) = proj b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := sub_eq_zero.mp h0
    have ha_u : IsUnit (proj a) := ha.isUnit
    refine ⟨ha_u.unit * u, ?_⟩
    have hmul : (proj a * (u : ZMod q)) * (proj a * (u : ZMod q)) =
        (proj a * (u : ZMod q)) * (proj b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by rw [heq]
    have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by exact_mod_cast Units.mul_inv u
    calc ((ha_u.unit * u : (ZMod q)ˣ) : ZMod q) ^ 2
        = (proj a * (u : ZMod q)) * (proj a * (u : ZMod q)) := by simp [sq]
      _ = (proj a * (u : ZMod q)) * (proj b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := hmul
      _ = (proj a * proj b) * ((u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by ring
      _ = proj a * proj b := by rw [huinv, mul_one]
  simp only [hne, ↓reduceIte, mul_zero]

/-- Elementary Cauchy–Schwarz `L¹` bound for `K(a, b; q²)`:
for odd prime `q` and `a : ZMod (q^2)` with `q ∤ a`,
`∑_{b : ZMod (q^2), q ∤ b} ‖K(a, b; q²)‖ ≤ q² (q - 1) / √2`. -/
theorem kloostermanSum_sq_l1_bound {q : ℕ} [NeZero q] [NeZero (q ^ 2)] (hq : q.Prime) (hqodd : Odd q)
    {a : ZMod (q ^ 2)}
    (ha : ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0) :
    ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter
        (fun b => ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b ≠ 0),
      ‖kloostermanSum (q ^ 2) a b‖ ≤
      (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2 := by
  have : Fact q.Prime := ⟨hq⟩
  set proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
  set U : Finset (ZMod (q ^ 2)) := Finset.univ.filter (fun b => proj b ≠ 0)
  set S : Finset (ZMod (q ^ 2)) :=
    U.filter (fun b => ∃ w : (ZMod q)ˣ, (w : ZMod q) ^ 2 = proj a * proj b)
  -- Step 1: Sum over U equals sum over S (non-square terms vanish).
  have hsum_eq : ∑ b ∈ U, ‖kloostermanSum (q ^ 2) a b‖ = ∑ b ∈ S, ‖kloostermanSum (q ^ 2) a b‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ U) fun b hbU hbS => ?_
    have hnsq : ¬ ∃ w : (ZMod q)ˣ, (w : ZMod q) ^ 2 = proj a * proj b := by
      intro h; exact hbS (Finset.mem_filter.mpr ⟨hbU, h⟩)
    rw [kloostermanSum_sq_eq_zero_of_not_square hq ha hnsq, norm_zero]
  -- Step 2: `2 * S.card ≤ q * (q - 1)`.
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    rcases hqodd with ⟨r, rfl⟩; have := hq.two_le; omega
  have hS_card : 2 * S.card ≤ q * (q - 1) := by
    have hneg_ne : ∀ w : (ZMod q)ˣ, (-w : (ZMod q)ˣ) ≠ w := by
      intro w h
      have hv : -(w : ZMod q) = (w : ZMod q) := congrArg Units.val h
      have h2w : (2 : ZMod q) * (w : ZMod q) = 0 := by linear_combination -hv
      exact Units.ne_zero w ((mul_eq_zero.mp h2w).resolve_left h2_ne0)
    set SqQ : Finset (ZMod q) := Finset.univ.image (fun w : (ZMod q)ˣ => (w : ZMod q) ^ 2)
    have h2SqQ : 2 * SqQ.card ≤ q - 1 := by
      have hfib : ∑ s ∈ SqQ,
          ((Finset.univ : Finset (ZMod q)ˣ).filter (fun w : (ZMod q)ˣ => (w : ZMod q) ^ 2 = s)).card =
          (Finset.univ : Finset (ZMod q)ˣ).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun w : (ZMod q)ˣ => (w : ZMod q) ^ 2)]
        intro w _; exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
      have hge2 : ∀ s ∈ SqQ,
          2 ≤ ((Finset.univ : Finset (ZMod q)ˣ).filter (fun w : (ZMod q)ˣ => (w : ZMod q) ^ 2 = s)).card := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩
        have hsub : ({w, -w} : Finset (ZMod q)ˣ) ⊆
            (Finset.univ : Finset (ZMod q)ˣ).filter (fun z : (ZMod q)ˣ => (z : ZMod q) ^ 2 = (w : ZMod q) ^ 2) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_filter]
          rcases hz with rfl | rfl
          · exact ⟨Finset.mem_univ _, rfl⟩
          · exact ⟨Finset.mem_univ _, by simp [sq]⟩
        calc 2 = ({w, -w} : Finset (ZMod q)ˣ).card := (Finset.card_pair (hneg_ne w).symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hsum_ge : 2 * SqQ.card ≤ (Finset.univ : Finset (ZMod q)ˣ).card := by
        calc 2 * SqQ.card = ∑ _s ∈ SqQ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ s ∈ SqQ, ((Finset.univ : Finset (ZMod q)ˣ).filter
                (fun w : (ZMod q)ˣ => (w : ZMod q) ^ 2 = s)).card := Finset.sum_le_sum hge2
          _ = (Finset.univ : Finset (ZMod q)ˣ).card := hfib
      rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hsum_ge
      exact hsum_ge
    have hfib_le : ∀ r : ZMod q,
        ((Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b = r)).card ≤ q := by
      intro r
      have hinj : ∀ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b = r),
          b.val / q ∈ Finset.range q := by
        intro b _
        rw [Finset.mem_range]
        have hlt : b.val < q * q := by simpa only [sq] using ZMod.val_lt b
        exact Nat.div_lt_of_lt_mul hlt
      calc ((Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b = r)).card
          ≤ (Finset.range q).card := by
            refine Finset.card_le_card_of_injOn (fun b => b.val / q) hinj ?_
            intro b₁ hb₁ b₂ hb₂ hdiv
            have hcast : ∀ b : ZMod (q ^ 2), (proj b).val = b.val % q := by
              intro b
              have h1 : proj b = ((b.val : ℕ) : ZMod q) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val b]
                exact map_natCast proj b.val
              rw [h1, ZMod.val_natCast]
            have hr1 : b₁.val % q = r.val := by
              rw [← hcast b₁]; exact congrArg ZMod.val (Finset.mem_filter.mp hb₁).2
            have hr2 : b₂.val % q = r.val := by
              rw [← hcast b₂]; exact congrArg ZMod.val (Finset.mem_filter.mp hb₂).2
            exact ZMod.val_injective (q ^ 2) (by
              dsimp only at hdiv
              have h1 := Nat.div_add_mod b₁.val q
              have h2 := Nat.div_add_mod b₂.val q
              rw [← h1, ← h2, hdiv, hr1, hr2])
        _ = q := Finset.card_range q
    have hmaps : ∀ b ∈ S, proj a * proj b ∈ SqQ := by
      intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨w, hw⟩
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩
    have hS_le : S.card ≤ SqQ.card * q := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ s ∈ SqQ, (S.filter (fun b => proj a * proj b = s)).card
          ≤ ∑ _s ∈ SqQ, q := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hsub : S.filter (fun b => proj a * proj b = s) ⊆
                (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b = (proj a)⁻¹ * s) := by
              intro b hb
              rw [Finset.mem_filter] at hb ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [← hb.2, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
            exact le_trans (Finset.card_le_card hsub) (hfib_le _)
        _ = SqQ.card * q := by rw [Finset.sum_const, smul_eq_mul]
    nlinarith
  -- Step 3: L² bound on S from exact Parseval `kloostermanSum_l2_sum_right`.
  have hl2 : ∑ b ∈ S, ‖kloostermanSum (q ^ 2) a b‖ ^ 2 ≤ (q : ℝ) ^ 3 * ((q : ℝ) - 1) := by
    have htot := kloostermanSum_l2_sum_right (M := q ^ 2) a
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2)] at htot
    have hcast : ((q ^ 2 : ℕ) : ℝ) * ((q ^ (2 - 1) * (q - 1) : ℕ) : ℝ) =
        (q : ℝ) ^ 3 * ((q : ℝ) - 1) := by
      have h1 : 1 ≤ q := hq.pos
      simp only [Nat.reduceSub, pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_one]
      ring
    rw [hcast] at htot
    rw [← htot]
    exact Finset.sum_le_univ_sum_of_nonneg (fun b => sq_nonneg _)
  -- Step 4: Cauchy–Schwarz on `S`.
  have hcs :
      (∑ b ∈ S, ‖kloostermanSum (q ^ 2) a b‖) ^ 2 ≤
      (S.card : ℝ) * ∑ b ∈ S, ‖kloostermanSum (q ^ 2) a b‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun b => ‖kloostermanSum (q ^ 2) a b‖)
  have hS_R : (S.card : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    have h1 : 1 ≤ q := hq.pos
    have hR : (2 : ℝ) * (S.card : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) := by
      have : ((2 * S.card : ℕ) : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hS_card
      simpa [Nat.cast_sub h1] using this
    linarith
  have hsq : (∑ b ∈ S, ‖kloostermanSum (q ^ 2) a b‖) ^ 2 ≤
      ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hl2_nn : 0 ≤ ∑ b ∈ S, ‖kloostermanSum (q ^ 2) a b‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hS_nn : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.pos
      nlinarith
    have hmul : (S.card : ℝ) * ∑ b ∈ S, ‖kloostermanSum (q ^ 2) a b‖ ^ 2 ≤
        ((q : ℝ) * ((q : ℝ) - 1) / 2) * ((q : ℝ) ^ 3 * ((q : ℝ) - 1)) :=
      mul_le_mul hS_R hl2 hl2_nn hS_nn
    linarith [hcs, hmul, show ((q : ℝ) * ((q : ℝ) - 1) / 2) * ((q : ℝ) ^ 3 * ((q : ℝ) - 1)) =
      ((q : ℝ) ^ 2 * ((q : ℝ) - 1)) ^ 2 / 2 by ring]
  rw [hsum_eq]
  have hrhs_nn : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.pos
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.sqrt_nonneg _)
  nlinarith [hsq, hrhs_nn,
    Finset.sum_nonneg (s := S) (fun b _ => norm_nonneg (kloostermanSum (q ^ 2) a b))]

/-- Bundled composite-modulus Kloosterman lemma (Lemma 13 of the paper) for an odd prime `q`:
1. Prime-modulus `L¹` bound: `∑_{b ≠ 0} ‖K(a, b; q)‖ ≤ (q - 1) √q`.
2. Prime-square scaling: `K(q a', q b'; q²) = q K(a', b'; q)`.
3. Prime-square vanishing: `K(a, b; q²) = 0` whenever `q ∣ a, q ∤ b` or `q ∤ a, q ∣ b`.
4. Prime-square `L¹` bound: for `q ∤ a`, `∑_{q ∤ b} ‖K(a, b; q²)‖ ≤ q² (q - 1) / √2`. -/
theorem lemma_composite_kloosterman_l1 {q : ℕ} [NeZero q] [NeZero (q ^ 2)]
    (hq : q.Prime) (hqodd : Odd q) :
    (∀ a : ZMod q,
      ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖kloostermanSum q a b‖ ≤
        ((q : ℝ) - 1) * Real.sqrt (q : ℝ)) ∧
    (∀ a' b' : ZMod q,
      kloostermanSum (q ^ 2)
          ((q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2)))
          ((q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2))) =
        (q : ℂ) * kloostermanSum q a' b') ∧
    (∀ a b : ZMod (q ^ 2),
      ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a = 0 →
      ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b ≠ 0 →
      kloostermanSum (q ^ 2) a b = 0) ∧
    (∀ a b : ZMod (q ^ 2),
      ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0 →
      ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b = 0 →
      kloostermanSum (q ^ 2) a b = 0) ∧
    (∀ a : ZMod (q ^ 2),
      ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0 →
      ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter
          (fun b => ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) b ≠ 0),
        ‖kloostermanSum (q ^ 2) a b‖ ≤
        (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) :=
  ⟨fun a => kloostermanSum_prime_l1_bound hq a,
   fun a' b' => kloostermanSum_sq_mul_q hq a' b',
   fun _ _ ha hb => kloostermanSum_sq_eq_zero_of_dvd_left hq ha hb,
   fun _ _ ha hb => kloostermanSum_sq_eq_zero_of_dvd_right hq ha hb,
   fun _ ha => kloostermanSum_sq_l1_bound hq hqodd ha⟩

end CaraianiSemigroup
