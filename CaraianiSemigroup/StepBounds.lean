/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Positivity Bounds for the Step Theorem (`P_bound`, `Φ_P`, `Φ_I`)

Pure real-algebraic core of Theorem 1 (`report.md` §3.1):

* `P_bound q = max ((64 * q + 1)^2) ((16 * q^2 + 1)^2)`.
* `kappa q = q^2 / (4 * (q - 1))`.
* `psiP`, `phiP`, `psiP_mono_L`, `psiP_lower_mono`, `psiP_at_p0_pos`, `psiP_lower_pos`:
  proves `ψ_P(q, p, L_-(p)) > 0` for every `q ≥ 3` and every `p ≥ (64 q + 1)^2` without
  calculus, using `cube_div_quad_sq_anti`.
* `psiI`, `phiI`, `psiI_mono_l`, `psiI_lower_mono`, `psiI_at_p0_pos`, `psiI_lower_pos`:
  proves `ψ_I(q, p, l_-(p)) > 0` for every `q ≥ 3` and every `p ≥ (16 q^2 + 1)^2`.
-/

@[expose] public section

namespace CaraianiSemigroup

/-- The Step Theorem threshold `P(q) = max((64q + 1)², (16q² + 1)²)`. -/
def P_bound (q : ℕ) : ℕ :=
  max ((64 * q + 1) ^ 2) ((16 * q ^ 2 + 1) ^ 2)

/-- The constant `κ(q) = q² / (4(q - 1))`. -/
noncomputable def kappa (q : ℕ) : ℝ :=
  (q : ℝ) ^ 2 / (4 * ((q : ℝ) - 1))

theorem P_bound_eq_P_three : P_bound 3 = 37249 := by decide
theorem P_bound_eq_P_five : P_bound 5 = 160801 := by decide
theorem P_bound_eq_P_seven : P_bound 7 = 616225 := by decide

theorem P_bound_eq_I_of_ge_five {q : ℕ} (hq : 5 ≤ q) :
    P_bound q = (16 * q ^ 2 + 1) ^ 2 := by
  unfold P_bound
  exact max_eq_right (Nat.pow_le_pow_left (by nlinarith) 2)

/-- Elementary inequality `(1 - x)⁻² ≤ 1 + 3 x` for `0 ≤ x ≤ 1 / 5`. -/
theorem inv_one_sub_sq_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    ((1 - x) ^ 2)⁻¹ ≤ 1 + 3 * x := by
  have hpos : 0 < (1 - x) ^ 2 := by nlinarith only [hx1]
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith only [hx0, hx1, sq_nonneg x]

/-- Elementary bound `κ(q) ≤ 3 q / 8` for `q ≥ 3`. -/
theorem kappa_le {q : ℕ} (hq : 3 ≤ q) : kappa q ≤ 3 * (q : ℝ) / 8 := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  unfold kappa
  rw [div_le_div_iff₀ (by linarith only [hqR]) (by norm_num)]
  nlinarith only [hqR]

/-- Elementary positivity of `κ(q)` for `q ≥ 3`. -/
theorem kappa_pos {q : ℕ} (hq : 3 ≤ q) : 0 < kappa q := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hqR]
  unfold kappa
  positivity

/-- Lower bound `141 / 100 ≤ √2`. -/
theorem sqrt_two_ge : (141 : ℝ) / 100 ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- Upper bound `√2 ≤ 142 / 100`. -/
theorem sqrt_two_le : Real.sqrt 2 ≤ (142 : ℝ) / 100 := by
  rw [Real.sqrt_le_iff]
  norm_num

/-- Lower bound `173 / 100 ≤ √3`. -/
theorem sqrt_three_ge : (173 : ℝ) / 100 ≤ Real.sqrt 3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- Monotonicity helper without calculus: for `0 < a`, `0 ≤ b`, `0 < x₀ ≤ x`,
if `0 < a * x₀² - b`, then `x³ / (a * x² - b)² ≤ x₀³ / (a * x₀² - b)²`. -/
theorem cube_div_quad_sq_anti {a b x₀ x : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hpos₀ : 0 < a * x₀ ^ 2 - b) :
    x ^ 3 / (a * x ^ 2 - b) ^ 2 ≤ x₀ ^ 3 / (a * x₀ ^ 2 - b) ^ 2 := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hx_sq_le : x₀ ^ 2 ≤ x ^ 2 := by nlinarith only [hx₀, hx]
  have hpos : 0 < a * x ^ 2 - b := by nlinarith only [ha, hpos₀, hx_sq_le]
  have hsr_le : Real.sqrt x₀ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hsr₀_pos : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀
  have hsr_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hx_sr_le : x₀ * Real.sqrt x₀ ≤ x * Real.sqrt x := by
    nlinarith only [hx₀, hx, hsr₀_pos, hsr_le]
  have hdiv_le : b / (x * Real.sqrt x) ≤ b / (x₀ * Real.sqrt x₀) :=
    div_le_div_of_nonneg_left hb (by positivity) hx_sr_le
  have hf_le : a * Real.sqrt x₀ - b / (x₀ * Real.sqrt x₀) ≤
      a * Real.sqrt x - b / (x * Real.sqrt x) := by
    nlinarith only [ha, hsr_le, hdiv_le]
  have hf₀_eq : (a * x₀ ^ 2 - b) / (x₀ * Real.sqrt x₀) =
      a * Real.sqrt x₀ - b / (x₀ * Real.sqrt x₀) := by
    have hsq : Real.sqrt x₀ ^ 2 = x₀ := Real.sq_sqrt (le_of_lt hx₀)
    rw [sub_div]
    congr 1
    field_simp [ne_of_gt hx₀, ne_of_gt hsr₀_pos]
    nlinarith only [hsq]
  have hf_eq : (a * x ^ 2 - b) / (x * Real.sqrt x) =
      a * Real.sqrt x - b / (x * Real.sqrt x) := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
    rw [sub_div]
    congr 1
    field_simp [ne_of_gt hxpos, ne_of_gt hsr_pos]
    nlinarith only [hsq]
  have hratio : (a * x₀ ^ 2 - b) / (x₀ * Real.sqrt x₀) ≤ (a * x ^ 2 - b) / (x * Real.sqrt x) := by
    rw [hf₀_eq, hf_eq]
    exact hf_le
  have hratio_pos : 0 < (a * x₀ ^ 2 - b) / (x₀ * Real.sqrt x₀) := by positivity
  have hsq_le : ((a * x₀ ^ 2 - b) / (x₀ * Real.sqrt x₀)) ^ 2 ≤
      ((a * x ^ 2 - b) / (x * Real.sqrt x)) ^ 2 := by
    nlinarith only [hratio_pos, hratio]
  have hsq₀ : ((a * x₀ ^ 2 - b) / (x₀ * Real.sqrt x₀)) ^ 2 = (a * x₀ ^ 2 - b) ^ 2 / x₀ ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hx₀)]
    ring
  have hsq₁ : ((a * x ^ 2 - b) / (x * Real.sqrt x)) ^ 2 = (a * x ^ 2 - b) ^ 2 / x ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hxpos)]
    ring
  rw [hsq₀, hsq₁] at hsq_le
  have hinv := inv_anti₀ (by positivity : 0 < (a * x₀ ^ 2 - b) ^ 2 / x₀ ^ 3) hsq_le
  simpa only [inv_div] using hinv

/-! ### P-step functional `ψ_P`, `Φ_P`, monotonicity, and positivity -/

/-- The normalized P-step main-minus-error functional `ψ_P(p, L)` (`report.md` §3.1). -/
noncomputable def psiP (q : ℕ) (p L : ℝ) : ℝ :=
  (1 - 1 / p) * (1 - kappa q / L ^ 2) ^ 2 -
    2 * p * Real.sqrt p * (2 - L / p) ^ 2 / L ^ 2 -
    2 * (2 - L / p) / L -
    4 * kappa q / L ^ 3

/-- The P-step lower bound `Φ_P(q, p, L)` (`report.md` §3.1). -/
noncomputable def phiP (q : ℕ) (p L : ℝ) : ℝ :=
  (p - 1) * (L ^ 2 - kappa q) ^ 2 / p ^ 2 -
    2 * Real.sqrt p * L ^ 2 * (2 - L / p) ^ 2 -
    2 * L ^ 3 * (2 - L / p) / p -
    4 * kappa q * L / p

theorem phiP_eq_mul_psiP {q : ℕ} {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    phiP q p L = (L ^ 4 / p) * psiP q p L := by
  unfold phiP psiP
  field_simp [ne_of_gt hp, ne_of_gt hL]

theorem psiP_mono_L {q : ℕ} (hq : 3 ≤ q) {p L₁ L₂ : ℝ}
    (hp : 1 ≤ p) (hκ : kappa q < L₁ ^ 2) (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) (hL₂ : L₂ ≤ 2 * p) :
    psiP q p L₁ ≤ psiP q p L₂ := by
  have hp_pos : 0 < p := by linarith only [hp]
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le hL₁ hL
  have hκ_pos : 0 < kappa q := kappa_pos hq
  have hL_sq : L₁ ^ 2 ≤ L₂ ^ 2 := by nlinarith only [hL₁, hL]
  have h1 : 1 - kappa q / L₁ ^ 2 ≤ 1 - kappa q / L₂ ^ 2 := by
    have : kappa q / L₂ ^ 2 ≤ kappa q / L₁ ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt hκ_pos) (by positivity) hL_sq
    linarith only [this]
  have h1_nn : 0 ≤ 1 - kappa q / L₁ ^ 2 := by
    have : kappa q / L₁ ^ 2 < 1 := (div_lt_one (by positivity)).mpr hκ
    linarith only [this]
  have hterm1 : (1 - 1 / p) * (1 - kappa q / L₁ ^ 2) ^ 2 ≤
      (1 - 1 / p) * (1 - kappa q / L₂ ^ 2) ^ 2 := by
    have hp1 : 0 ≤ 1 - 1 / p := by
      have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp
      linarith only [this]
    have hsq : (1 - kappa q / L₁ ^ 2) ^ 2 ≤ (1 - kappa q / L₂ ^ 2) ^ 2 := by
      nlinarith only [h1_nn, h1]
    exact mul_le_mul_of_nonneg_left hsq hp1
  have h2_le : 2 - L₂ / p ≤ 2 - L₁ / p := by
    have : L₁ / p ≤ L₂ / p := div_le_div_of_nonneg_right hL (le_of_lt hp_pos)
    linarith only [this]
  have h2_nn : 0 ≤ 2 - L₂ / p := by
    have : L₂ / p ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith only [hL₂])
    linarith only [this]
  have hterm2 : 2 * p * Real.sqrt p * (2 - L₂ / p) ^ 2 / L₂ ^ 2 ≤
      2 * p * Real.sqrt p * (2 - L₁ / p) ^ 2 / L₁ ^ 2 := by
    have hsq : (2 - L₂ / p) ^ 2 ≤ (2 - L₁ / p) ^ 2 := by nlinarith only [h2_nn, h2_le]
    have hnum : 2 * p * Real.sqrt p * (2 - L₂ / p) ^ 2 ≤
        2 * p * Real.sqrt p * (2 - L₁ / p) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact div_le_div₀ (by positivity) hnum (by positivity) hL_sq
  have hterm3 : 2 * (2 - L₂ / p) / L₂ ≤ 2 * (2 - L₁ / p) / L₁ :=
    div_le_div₀ (by linarith only [h2_nn, h2_le]) (by linarith only [h2_le]) hL₁ hL
  have hterm4 : 4 * kappa q / L₂ ^ 3 ≤ 4 * kappa q / L₁ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (le_of_lt hL₁) hL 3)
  unfold psiP
  linarith only [hterm1, hterm2, hterm3, hterm4]

/-- Helper lower bound `1400 * q * √q ≤ L_-(p₀)` at `p₀ = (64q + 1)²`. -/
theorem Lm0_ge_bound {q : ℕ} (hq : 3 ≤ q) :
    let a : ℝ := Real.sqrt (2 / (q : ℝ))
    let p₀ : ℝ := ((64 * q + 1 : ℕ) : ℝ) ^ 2
    1400 * (q : ℝ) * Real.sqrt (q : ℝ) ≤ (a * (p₀ - 1) - 1) / 4 := by
  dsimp only
  set qR : ℝ := (q : ℝ)
  set r : ℝ := Real.sqrt qR
  have hqR : (3 : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast hq
  have hq_pos : 0 < qR := by linarith only [hqR]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_sq : r ^ 2 = qR := Real.sq_sqrt (le_of_lt hq_pos)
  have hr_ge : 1 ≤ r := by
    have := le_trans sqrt_three_ge (Real.sqrt_le_sqrt hqR)
    linarith only [this]
  have hp₀_sub : ((64 * q + 1 : ℕ) : ℝ) ^ 2 - 1 = 128 * qR * (32 * qR + 1) := by
    dsimp only [qR]; push_cast; ring
  have ha_eq : Real.sqrt (2 / qR) = Real.sqrt 2 / r := by
    dsimp only [r]; rw [Real.sqrt_div (by norm_num)]
  have ha_p0 : Real.sqrt (2 / qR) * (((64 * q + 1 : ℕ) : ℝ) ^ 2 - 1) =
      128 * Real.sqrt 2 * r * (32 * qR + 1) := by
    rw [ha_eq, hp₀_sub]
    have hqr : qR = r * r := by rw [← sq, hr_sq]
    rw [hqr]; field_simp [ne_of_gt hr_pos]
  rw [ha_p0]
  have h1 : (180 : ℝ) ≤ 128 * Real.sqrt 2 := by
    have := sqrt_two_ge
    linarith only [this]
  have h2 : 180 * r ≤ 128 * Real.sqrt 2 * r := mul_le_mul_of_nonneg_right h1 (le_of_lt hr_pos)
  have h3 : 180 * r * (32 * qR + 1) ≤ 128 * Real.sqrt 2 * r * (32 * qR + 1) :=
    mul_le_mul_of_nonneg_right h2 (by linarith only [hqR])
  have h4 : 5600 * qR * r + 1 ≤ 180 * r * (32 * qR + 1) := by
    have hqr_ge : 3 ≤ qR * r := by nlinarith only [hqR, hr_ge]
    nlinarith only [hqR, hr_ge, hqr_ge]
  linarith only [h3, h4]

/-- `Ψ_P(p₀) ≤ Ψ_P(p)` for `q ≥ 3`, `p₀ = (64q + 1)²` and `p ≥ p₀`, where
`Ψ_P(p) = ψ_P(p, L_-(p))`. -/
theorem psiP_lower_mono {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : ((64 * q + 1 : ℕ) : ℝ) ^ 2 ≤ p) :
    let a : ℝ := Real.sqrt (2 / (q : ℝ))
    let p₀ : ℝ := ((64 * q + 1 : ℕ) : ℝ) ^ 2
    psiP q p₀ ((a * (p₀ - 1) - 1) / 4) ≤ psiP q p ((a * (p - 1) - 1) / 4) := by
  dsimp only
  set a : ℝ := Real.sqrt (2 / (q : ℝ))
  set x₀ : ℝ := ((64 * q + 1 : ℕ) : ℝ)
  set p₀ : ℝ := x₀ ^ 2
  set Lm₀ : ℝ := (a * (p₀ - 1) - 1) / 4
  set Lm : ℝ := (a * (p - 1) - 1) / 4
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  set r : ℝ := Real.sqrt (q : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_ge : (173 : ℝ) / 100 ≤ r := le_trans sqrt_three_ge (Real.sqrt_le_sqrt hqR)
  have ha_eq : a = Real.sqrt 2 / r := by dsimp only [a, r]; rw [Real.sqrt_div (by norm_num)]
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have ha_le1 : a ≤ 1 := by
    rw [ha_eq, div_le_one hr_pos]
    linarith only [sqrt_two_le, hr_ge]
  have hx₀_eq : x₀ = 64 * (q : ℝ) + 1 := by dsimp only [x₀]; push_cast; ring
  have hx₀_pos : 0 < x₀ := by rw [hx₀_eq]; positivity
  have hp₀_pos : 0 < p₀ := sq_pos_of_pos hx₀_pos
  have hp₀_ge1 : 1 ≤ p₀ := by
    have : 1 ≤ x₀ := by rw [hx₀_eq]; linarith only [hqR]
    nlinarith only [this]
  have hp_pos : 0 < p := lt_of_lt_of_le hp₀_pos hp
  have hLm₀_ge : 1400 * (q : ℝ) * r ≤ Lm₀ := Lm0_ge_bound hq
  have hLm₀_pos : 0 < Lm₀ := lt_of_lt_of_le (by positivity) hLm₀_ge
  have hLm_le : Lm₀ ≤ Lm := by
    dsimp only [Lm₀, Lm]
    nlinarith only [ha_pos, hp]
  have hLm_pos : 0 < Lm := lt_of_lt_of_le hLm₀_pos hLm_le
  have hLm_sq_le : Lm₀ ^ 2 ≤ Lm ^ 2 := by nlinarith only [hLm₀_pos, hLm_le]
  have hκ_pos : 0 < kappa q := kappa_pos hq
  have hκ_le : kappa q ≤ 3 * (q : ℝ) / 8 := kappa_le hq
  have hκ_lt : kappa q < Lm₀ ^ 2 := by
    have hq_le_Lm0 : 1400 * (q : ℝ) ≤ Lm₀ := by nlinarith only [hqR, hr_ge, hLm₀_ge]
    nlinarith only [hqR, hκ_le, hq_le_Lm0]
  have h1a : 1 - 1 / p₀ ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 / p₀ := one_div_le_one_div_of_le hp₀_pos hp
    linarith only [this]
  have h1a_nn : 0 ≤ 1 - 1 / p₀ := by
    have : 1 / p₀ ≤ 1 := (div_le_one hp₀_pos).mpr hp₀_ge1
    linarith only [this]
  have h1b : 1 - kappa q / Lm₀ ^ 2 ≤ 1 - kappa q / Lm ^ 2 := by
    have : kappa q / Lm ^ 2 ≤ kappa q / Lm₀ ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt hκ_pos) (by positivity) hLm_sq_le
    linarith only [this]
  have h1b_nn : 0 ≤ 1 - kappa q / Lm₀ ^ 2 := by
    have : kappa q / Lm₀ ^ 2 < 1 := (div_lt_one (by positivity)).mpr hκ_lt
    linarith only [this]
  have hterm1 : (1 - 1 / p₀) * (1 - kappa q / Lm₀ ^ 2) ^ 2 ≤
      (1 - 1 / p) * (1 - kappa q / Lm ^ 2) ^ 2 := by
    have hsq : (1 - kappa q / Lm₀ ^ 2) ^ 2 ≤ (1 - kappa q / Lm ^ 2) ^ 2 := by
      nlinarith only [h1b_nn, h1b]
    nlinarith only [h1a_nn, h1a, hsq, sq_nonneg (1 - kappa q / Lm₀ ^ 2)]
  have hlam_eq₀ : Lm₀ / p₀ = a / 4 - (a + 1) / (4 * p₀) := by
    dsimp only [Lm₀]; field_simp [ne_of_gt hp₀_pos]; ring
  have hlam_eq : Lm / p = a / 4 - (a + 1) / (4 * p) := by
    dsimp only [Lm]; field_simp [ne_of_gt hp_pos]; ring
  have hlam_mono : Lm₀ / p₀ ≤ Lm / p := by
    rw [hlam_eq₀, hlam_eq]
    have : (a + 1) / (4 * p) ≤ (a + 1) / (4 * p₀) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hp])
    linarith only [this]
  have hlam_lt2 : Lm / p ≤ 2 := by
    rw [hlam_eq]
    have : 0 ≤ (a + 1) / (4 * p) := by positivity
    linarith only [ha_le1, this]
  have h2sub : 2 - Lm / p ≤ 2 - Lm₀ / p₀ := by linarith only [hlam_mono]
  have h2nn : 0 ≤ 2 - Lm / p := by linarith only [hlam_lt2]
  have hweil_ratio : p * Real.sqrt p / Lm ^ 2 ≤ p₀ * Real.sqrt p₀ / Lm₀ ^ 2 := by
    set x := Real.sqrt p
    have hx_ge : x₀ ≤ x := by
      rw [← Real.sqrt_sq (le_of_lt hx₀_pos)]
      exact Real.sqrt_le_sqrt hp
    have hx_sq : x ^ 2 = p := Real.sq_sqrt (le_of_lt hp_pos)
    have hx₀_sq : Real.sqrt p₀ = x₀ := Real.sqrt_sq (le_of_lt hx₀_pos)
    have hL₀_rw : Lm₀ = (a * x₀ ^ 2 - (a + 1)) / 4 := by dsimp only [Lm₀, p₀]; ring
    have hL_rw : Lm = (a * x ^ 2 - (a + 1)) / 4 := by dsimp only [Lm]; rw [hx_sq]; ring
    have hpos_ax0 : 0 < a * x₀ ^ 2 - (a + 1) := by linarith only [hLm₀_pos, hL₀_rw]
    have hpos_ax : 0 < a * x ^ 2 - (a + 1) := by linarith only [hLm_pos, hL_rw]
    have hanti := cube_div_quad_sq_anti ha_pos (by positivity : 0 ≤ a + 1) hx₀_pos hx_ge hpos_ax0
    have hp_cube : p * Real.sqrt p = x ^ 3 := by
      calc p * Real.sqrt p = x ^ 2 * x := by rw [hx_sq]
        _ = x ^ 3 := by ring
    have hp₀_cube : p₀ * Real.sqrt p₀ = x₀ ^ 3 := by
      rw [hx₀_sq]; dsimp only [p₀]; ring
    have hLHS : p * Real.sqrt p / Lm ^ 2 = 16 * (x ^ 3 / (a * x ^ 2 - (a + 1)) ^ 2) := by
      rw [hp_cube, hL_rw]
      field_simp [ne_of_gt hpos_ax]
      ring
    have hRHS : p₀ * Real.sqrt p₀ / Lm₀ ^ 2 = 16 * (x₀ ^ 3 / (a * x₀ ^ 2 - (a + 1)) ^ 2) := by
      rw [hp₀_cube, hL₀_rw]
      field_simp [ne_of_gt hpos_ax0]
      ring
    rw [hLHS, hRHS]
    linarith only [hanti]
  have hterm2 : 2 * p * Real.sqrt p * (2 - Lm / p) ^ 2 / Lm ^ 2 ≤
      2 * p₀ * Real.sqrt p₀ * (2 - Lm₀ / p₀) ^ 2 / Lm₀ ^ 2 := by
    have hsq : (2 - Lm / p) ^ 2 ≤ (2 - Lm₀ / p₀) ^ 2 := by nlinarith only [h2nn, h2sub]
    have heq1 : 2 * p * Real.sqrt p * (2 - Lm / p) ^ 2 / Lm ^ 2 =
        2 * (p * Real.sqrt p / Lm ^ 2) * (2 - Lm / p) ^ 2 := by ring
    have heq2 : 2 * p₀ * Real.sqrt p₀ * (2 - Lm₀ / p₀) ^ 2 / Lm₀ ^ 2 =
        2 * (p₀ * Real.sqrt p₀ / Lm₀ ^ 2) * (2 - Lm₀ / p₀) ^ 2 := by ring
    rw [heq1, heq2]
    have hnn1 : 0 ≤ p * Real.sqrt p / Lm ^ 2 := by positivity
    have hnn2 : 0 ≤ (2 - Lm / p) ^ 2 := sq_nonneg _
    nlinarith only [hweil_ratio, hsq, hnn1, hnn2]
  have hterm3 : 2 * (2 - Lm / p) / Lm ≤ 2 * (2 - Lm₀ / p₀) / Lm₀ :=
    div_le_div₀ (by linarith only [h2nn, h2sub]) (by linarith only [h2sub]) hLm₀_pos hLm_le
  have hterm4 : 4 * kappa q / Lm ^ 3 ≤ 4 * kappa q / Lm₀ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (le_of_lt hLm₀_pos) hLm_le 3)
  unfold psiP
  linarith only [hterm1, hterm2, hterm3, hterm4]

/-- Positivity of `Ψ_P(p₀)` at `p₀ = (64q + 1)²` for every `q ≥ 3`. -/
theorem psiP_at_p0_pos {q : ℕ} (hq : 3 ≤ q) :
    let a : ℝ := Real.sqrt (2 / (q : ℝ))
    let p₀ : ℝ := ((64 * q + 1 : ℕ) : ℝ) ^ 2
    0 < psiP q p₀ ((a * (p₀ - 1) - 1) / 4) := by
  dsimp only
  set a : ℝ := Real.sqrt (2 / (q : ℝ))
  set x₀ : ℝ := ((64 * q + 1 : ℕ) : ℝ)
  set p₀ : ℝ := x₀ ^ 2
  set Lm₀ : ℝ := (a * (p₀ - 1) - 1) / 4
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  set r : ℝ := Real.sqrt (q : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_sq : r ^ 2 = (q : ℝ) := Real.sq_sqrt (le_of_lt hq_pos)
  have hr_ge : (173 : ℝ) / 100 ≤ r := le_trans sqrt_three_ge (Real.sqrt_le_sqrt hqR)
  have hr_le_q : r ≤ (q : ℝ) := by nlinarith only [hqR, hr_sq, hr_pos]
  have ha_eq : a = Real.sqrt 2 / r := by dsimp only [a, r]; rw [Real.sqrt_div (by norm_num)]
  have ha_sq : a ^ 2 = 2 / (q : ℝ) := Real.sq_sqrt (by positivity)
  have ha_ge : (141 : ℝ) / (100 * r) ≤ a := by
    rw [ha_eq, div_le_div_iff₀ (by positivity) hr_pos]
    have := sqrt_two_ge
    nlinarith only [hr_pos, this]
  have ha_le : a ≤ (142 : ℝ) / (100 * r) := by
    rw [ha_eq, div_le_div_iff₀ hr_pos (by positivity)]
    have := sqrt_two_le
    nlinarith only [hr_pos, this]
  have ha_le1 : a ≤ 1 := by
    rw [ha_eq, div_le_one hr_pos]
    linarith only [sqrt_two_le, hr_ge]
  have hx₀_eq : x₀ = 64 * (q : ℝ) + 1 := by dsimp only [x₀]; push_cast; ring
  have hx₀_pos : 0 < x₀ := by rw [hx₀_eq]; positivity
  have hp₀_pos : 0 < p₀ := sq_pos_of_pos hx₀_pos
  have hp₀_ge : 4096 * (q : ℝ) ^ 2 ≤ p₀ := by
    have : 64 * (q : ℝ) ≤ x₀ := by linarith only [hx₀_eq]
    have : (64 * (q : ℝ)) ^ 2 ≤ x₀ ^ 2 := by nlinarith only [hq_pos, this]
    linarith only [this]
  have hp₀_sub : p₀ - 1 = 128 * (q : ℝ) * (32 * (q : ℝ) + 1) := by
    rw [show p₀ = x₀ ^ 2 from rfl, hx₀_eq]; ring
  have ha_p0 : a * (p₀ - 1) = 128 * Real.sqrt 2 * r * (32 * (q : ℝ) + 1) := by
    rw [ha_eq, hp₀_sub]
    have : (q : ℝ) = r * r := by rw [← sq, hr_sq]
    rw [this]; field_simp [ne_of_gt hr_pos]
  have hLm₀_ge : 1400 * (q : ℝ) * r ≤ Lm₀ := Lm0_ge_bound hq
  have hLm₀_pos : 0 < Lm₀ := lt_of_lt_of_le (by positivity) hLm₀_ge
  set lam : ℝ := Lm₀ / p₀
  set η : ℝ := 1 / (a * (p₀ - 1))
  have hap0_pos : 0 < a * (p₀ - 1) := by rw [ha_p0]; positivity
  have hLm₀_eta : Lm₀ = (a * (p₀ - 1) / 4) * (1 - η) := by
    have hmul : (a * (p₀ - 1)) * η = 1 := mul_one_div_cancel (ne_of_gt hap0_pos)
    dsimp only [Lm₀]
    linear_combination hmul / 4
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / (5000 * (q : ℝ) * r) := by
    dsimp only [η]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h4 : 5600 * (q : ℝ) * r + 1 ≤ a * (p₀ - 1) := by
      have : Lm₀ = (a * (p₀ - 1) - 1) / 4 := rfl
      linarith only [hLm₀_ge, this]
    have hqr_pos : 0 < (q : ℝ) * r := by positivity
    linarith only [h4, hqr_pos]
  have hη_small : η ≤ 1 / 5 := by
    refine le_trans hη_le ?_
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    nlinarith only [hqR, hr_ge]
  have hlam_eq : lam = a / 4 - (a + 1) / (4 * p₀) := by
    dsimp only [lam, Lm₀]; field_simp [ne_of_gt hp₀_pos]; ring
  have hlam_le : lam ≤ 21 / 100 := by
    rw [hlam_eq]
    have h1 : a / 4 ≤ 21 / 100 := by
      have : (142 : ℝ) / (100 * r) / 4 ≤ 21 / 100 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hr_ge]
      linarith only [ha_le, this]
    have h2 : 0 ≤ (a + 1) / (4 * p₀) := by positivity
    linarith only [h1, h2]
  have hlam_ge : 34 / (100 * r) ≤ lam := by
    rw [hlam_eq]
    have h1 : 141 / (400 * r) ≤ a / 4 := by
      have : 141 / (400 * r) = (141 / (100 * r)) / 4 := by ring
      rw [this]; linarith only [ha_ge]
    have h2 : (a + 1) / (4 * p₀) ≤ 1 / (400 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1000 : 1000 * r ≤ p₀ := by nlinarith only [hqR, hr_le_q, hp₀_ge]
      nlinarith only [ha_le1, hr_pos, h1000]
    have h3 : 34 / (100 * r) ≤ 141 / (400 * r) - 1 / (400 * r) := by
      have : 141 / (400 * r) - 1 / (400 * r) = 35 / (100 * r) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, h2, h3]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hsqrt_p0 : Real.sqrt p₀ = x₀ := Real.sqrt_sq (le_of_lt hx₀_pos)
  have hLm₀_sq : Lm₀ ^ 2 = 2048 * (q : ℝ) * (32 * (q : ℝ) + 1) ^ 2 * (1 - η) ^ 2 := by
    rw [hLm₀_eta, mul_pow, div_pow, mul_pow, ha_sq, hp₀_sub]
    field_simp [ne_of_gt hq_pos]; ring
  have hratio_p0 : 2 * p₀ * Real.sqrt p₀ * (2 - lam) ^ 2 / Lm₀ ^ 2 ≤
      (1 + 1 / (64 * (q : ℝ))) * (1 - lam / 2) ^ 2 * (1 + 3 * η) := by
    have h1 : 2 * p₀ * Real.sqrt p₀ * (2 - lam) ^ 2 / Lm₀ ^ 2 =
        (x₀ ^ 3 / (256 * (q : ℝ) * (32 * (q : ℝ) + 1) ^ 2)) *
          (1 - lam / 2) ^ 2 * ((1 - η) ^ 2)⁻¹ := by
      rw [hsqrt_p0, hLm₀_sq]
      change 2 * x₀ ^ 2 * x₀ * (2 - lam) ^ 2 /
          (2048 * (q : ℝ) * (32 * (q : ℝ) + 1) ^ 2 * (1 - η) ^ 2) = _
      have h1sub : 1 - η ≠ 0 := by linarith only [hη_small]
      field_simp [ne_of_gt hq_pos, h1sub]; ring
    rw [h1]
    have hfac1 : x₀ ^ 3 / (256 * (q : ℝ) * (32 * (q : ℝ) + 1) ^ 2) ≤ 1 + 1 / (64 * (q : ℝ)) := by
      rw [hx₀_eq]
      have h1plus : 1 + 1 / (64 * (q : ℝ)) = (64 * (q : ℝ) + 1) / (64 * (q : ℝ)) := by
        field_simp [ne_of_gt hq_pos]
      rw [h1plus, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (64 * (q : ℝ) + 1) ^ 2 ≤ 4 * (32 * (q : ℝ) + 1) ^ 2 := by
        nlinarith only [hqR]
      have hmul : (64 * (q : ℝ) + 1) * (64 * (q : ℝ) + 1) ^ 2 ≤
          (64 * (q : ℝ) + 1) * (4 * (32 * (q : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by linarith only [hqR])
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by linarith only [hqR] : 0 ≤ 64 * (q : ℝ))
      linarith only [hmul2]
    have hfac2 : ((1 - η) ^ 2)⁻¹ ≤ 1 + 3 * η := inv_one_sub_sq_le (le_of_lt hη_pos) hη_small
    calc
      (x₀ ^ 3 / (256 * (q : ℝ) * (32 * (q : ℝ) + 1) ^ 2)) * (1 - lam / 2) ^ 2 * ((1 - η) ^ 2)⁻¹
        ≤ (1 + 1 / (64 * (q : ℝ))) * (1 - lam / 2) ^ 2 * ((1 - η) ^ 2)⁻¹ := by gcongr
      _ ≤ (1 + 1 / (64 * (q : ℝ))) * (1 - lam / 2) ^ 2 * (1 + 3 * η) := by gcongr
  have h1lam_le1 : (1 - lam / 2) ^ 2 ≤ 1 := by nlinarith only [hlam_pos, hlam_le]
  have h1lam_nn : 0 ≤ (1 - lam / 2) ^ 2 := sq_nonneg _
  have hweil_bound : 2 * p₀ * Real.sqrt p₀ * (2 - lam) ^ 2 / Lm₀ ^ 2 ≤
      (1 - lam / 2) ^ 2 + 1 / (64 * (q : ℝ)) + 4 * η := by
    have hqinv : 1 / (64 * (q : ℝ)) ≤ 1 / 3 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [hqR]
    have hqinv_nn : 0 ≤ 1 / (64 * (q : ℝ)) := by positivity
    have hstep1 : (1 + 1 / (64 * (q : ℝ))) * (1 - lam / 2) ^ 2 ≤
        (1 - lam / 2) ^ 2 + 1 / (64 * (q : ℝ)) := by
      nlinarith only [h1lam_le1, hqinv_nn]
    have hstep2 : (1 + 1 / (64 * (q : ℝ))) * (1 - lam / 2) ^ 2 ≤ 4 / 3 := by
      nlinarith only [hstep1, h1lam_le1, hqinv]
    have hstep3 : (1 + 1 / (64 * (q : ℝ))) * (1 - lam / 2) ^ 2 * (1 + 3 * η) ≤
        (1 - lam / 2) ^ 2 + 1 / (64 * (q : ℝ)) + 4 * η := by
      nlinarith only [hstep1, hstep2, hη_pos]
    exact le_trans hratio_p0 hstep3
  have hκ_pos : 0 < kappa q := kappa_pos hq
  have hκ_le : kappa q ≤ 3 * (q : ℝ) / 8 := kappa_le hq
  have hmain_ge : 1 - 1 / p₀ - 2 * kappa q / Lm₀ ^ 2 ≤
      (1 - 1 / p₀) * (1 - kappa q / Lm₀ ^ 2) ^ 2 := by
    have hsq : 1 - 2 * kappa q / Lm₀ ^ 2 ≤ (1 - kappa q / Lm₀ ^ 2) ^ 2 := by
      have hid : (1 - kappa q / Lm₀ ^ 2) ^ 2 =
          1 - 2 * kappa q / Lm₀ ^ 2 + (kappa q / Lm₀ ^ 2) ^ 2 := by ring
      linarith only [hid, sq_nonneg (kappa q / Lm₀ ^ 2)]
    have hp1_nn : 0 ≤ 1 - 1 / p₀ := by
      have : 1 ≤ p₀ := by nlinarith only [hqR, hp₀_ge]
      have : 1 / p₀ ≤ 1 := (div_le_one hp₀_pos).mpr this
      linarith only [this]
    have hmul : (1 - 1 / p₀) * (1 - 2 * kappa q / Lm₀ ^ 2) ≤
        (1 - 1 / p₀) * (1 - kappa q / Lm₀ ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hp1_nn
    have hpos_prod : 0 ≤ (1 / p₀) * (2 * kappa q / Lm₀ ^ 2) := by positivity
    linarith only [hmul, hpos_prod]
  have herr_q : 1 / (64 * (q : ℝ)) ≤ 1 / (100 * r) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith only [hr_ge, hr_sq]
  have herr_η : 4 * η ≤ 1 / (100 * r) := by
    have : 4 * (1 / (5000 * (q : ℝ) * r)) ≤ 1 / (100 * r) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hqR, hr_pos]
    linarith only [hη_le, this]
  have herr_p0 : 1 / p₀ ≤ 1 / (100 * r) := by
    rw [one_div_le_one_div hp₀_pos (by positivity)]
    nlinarith only [hqR, hr_le_q, hp₀_ge]
  have hLm₀_sq_ge : 1960000 * (q : ℝ) ^ 2 * (q : ℝ) ≤ Lm₀ ^ 2 := by
    have h1 : (1400 * (q : ℝ) * r) ^ 2 ≤ Lm₀ ^ 2 := by
      have hpos : 0 ≤ 1400 * (q : ℝ) * r := by positivity
      nlinarith only [hpos, hLm₀_ge]
    have h2 : (1400 * (q : ℝ) * r) ^ 2 = 1960000 * (q : ℝ) ^ 2 * (q : ℝ) := by
      rw [mul_pow, mul_pow, hr_sq]; ring
    linarith only [h1, h2]
  have herr_k2 : 2 * kappa q / Lm₀ ^ 2 ≤ 1 / (100 * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 * kappa q * (100 * r) ≤ 75 * (q : ℝ) * r := by
      nlinarith only [hκ_le, hr_pos]
    have h2 : 75 * (q : ℝ) * r ≤ 75 * (q : ℝ) ^ 2 := by
      nlinarith only [hq_pos, hr_le_q]
    have h3 : 75 * (q : ℝ) ^ 2 ≤ 1960000 * (q : ℝ) ^ 2 * (q : ℝ) := by
      nlinarith only [hqR, sq_nonneg (q : ℝ)]
    linarith only [h1, h2, h3, hLm₀_sq_ge]
  have herr_L : 2 * (2 - lam) / Lm₀ ≤ 1 / (100 * r) := by
    have h1 : 2 * (2 - lam) / Lm₀ ≤ 4 / Lm₀ :=
      div_le_div_of_nonneg_right (by linarith only [hlam_pos]) (le_of_lt hLm₀_pos)
    have h2 : 4 / Lm₀ ≤ 1 / (100 * r) := by
      rw [div_le_div_iff₀ hLm₀_pos (by positivity)]
      nlinarith only [hqR, hr_pos, hLm₀_ge]
    exact le_trans h1 h2
  have herr_k3 : 4 * kappa q / Lm₀ ^ 3 ≤ 1 / (100 * r) := by
    have hLm1 : 2 ≤ Lm₀ := by nlinarith only [hqR, hr_ge, hLm₀_ge]
    have hdiv : 4 * kappa q / Lm₀ ^ 3 ≤ 2 * kappa q / Lm₀ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcube : Lm₀ ^ 3 = Lm₀ * Lm₀ ^ 2 := by ring
      have h2L : 2 * Lm₀ ^ 2 ≤ Lm₀ * Lm₀ ^ 2 := by nlinarith only [hLm1, sq_nonneg Lm₀]
      rw [hcube]
      nlinarith only [hκ_pos, h2L]
    exact le_trans hdiv herr_k2
  have hgain : 30 / (100 * r) ≤ lam - lam ^ 2 / 4 := by
    have h1 : (34 / (100 * r)) * (1 - 21 / 400) ≤ lam * (1 - lam / 4) := by
      have hlam_fac : 1 - 21 / 400 ≤ 1 - lam / 4 := by linarith only [hlam_le]
      nlinarith only [hlam_ge, hlam_fac, hlam_pos]
    have hnum : (34 / (100 * r)) * (1 - 21 / 400) = (34 * 379 / 400) / (100 * r) := by ring
    have h30 : (30 : ℝ) / (100 * r) ≤ (34 * 379 / 400) / (100 * r) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hident : lam - lam ^ 2 / 4 = lam * (1 - lam / 4) := by ring
    linarith only [h1, hnum, h30, hident]
  have hsub_sq : 1 - (1 - lam / 2) ^ 2 = lam - lam ^ 2 / 4 := by ring
  unfold psiP
  change 0 < (1 - 1 / p₀) * (1 - kappa q / Lm₀ ^ 2) ^ 2 -
    2 * p₀ * Real.sqrt p₀ * (2 - lam) ^ 2 / Lm₀ ^ 2 -
    2 * (2 - lam) / Lm₀ - 4 * kappa q / Lm₀ ^ 3
  have hpos_margin : (0 : ℝ) < 24 / (100 * r) := by positivity
  have h24 : (30 : ℝ) / (100 * r) - 6 * (1 / (100 * r)) = 24 / (100 * r) := by ring
  linarith only [hmain_ge, hweil_bound, herr_q, herr_η, herr_p0, herr_k2, herr_L, herr_k3,
    hgain, hsub_sq, hpos_margin, h24]

/-- Combined positivity of `ψ_P(p, L_-(p))` for all `q ≥ 3` and `p ≥ (64q + 1)²`. -/
theorem psiP_lower_pos {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : ((64 * q + 1 : ℕ) : ℝ) ^ 2 ≤ p) :
    let a : ℝ := Real.sqrt (2 / (q : ℝ))
    0 < psiP q p ((a * (p - 1) - 1) / 4) :=
  lt_of_lt_of_le (psiP_at_p0_pos hq) (psiP_lower_mono hq hp)

/-! ### I-step functional `ψ_I`, `Φ_I`, monotonicity, and positivity -/

/-- The normalized I-step main-minus-error functional `ψ_I(p, l)` (`report.md` §3.1). -/
noncomputable def psiI (q : ℕ) (p l : ℝ) : ℝ :=
  (1 - 1 / p) * (1 - kappa q / l ^ 2) -
    2 * p * Real.sqrt p * ((1 - l / p) ^ 2 + 1) / l ^ 2 -
    2 * (1 - l / p) / l -
    2 * kappa q / l ^ 3

/-- The I-step lower bound `Φ_I(q, p, l)` (`report.md` §3.1). -/
noncomputable def phiI (q : ℕ) (p l : ℝ) : ℝ :=
  (p - 1) * l ^ 2 * (l ^ 2 - kappa q) / p ^ 2 -
    2 * Real.sqrt p * l ^ 2 * ((1 - l / p) ^ 2 + 1) -
    2 * l ^ 3 * (1 - l / p) / p -
    2 * kappa q * l / p

theorem phiI_eq_mul_psiI {q : ℕ} {p l : ℝ} (hp : 0 < p) (hl : 0 < l) :
    phiI q p l = (l ^ 4 / p) * psiI q p l := by
  unfold phiI psiI
  field_simp [ne_of_gt hp, ne_of_gt hl]

theorem psiI_mono_l {q : ℕ} (hq : 3 ≤ q) {p l₁ l₂ : ℝ}
    (hp : 1 ≤ p) (hl₁ : 0 < l₁) (hl : l₁ ≤ l₂) (hl₂ : l₂ ≤ p) :
    psiI q p l₁ ≤ psiI q p l₂ := by
  have hp_pos : 0 < p := by linarith only [hp]
  have hl₂_pos : 0 < l₂ := lt_of_lt_of_le hl₁ hl
  have hκ_pos : 0 < kappa q := kappa_pos hq
  have hl_sq : l₁ ^ 2 ≤ l₂ ^ 2 := by nlinarith only [hl₁, hl]
  have hp1 : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp
    linarith only [this]
  have h1 : 1 - kappa q / l₁ ^ 2 ≤ 1 - kappa q / l₂ ^ 2 := by
    have : kappa q / l₂ ^ 2 ≤ kappa q / l₁ ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt hκ_pos) (by positivity) hl_sq
    linarith only [this]
  have hterm1 : (1 - 1 / p) * (1 - kappa q / l₁ ^ 2) ≤ (1 - 1 / p) * (1 - kappa q / l₂ ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hp1
  have hsub_le : 1 - l₂ / p ≤ 1 - l₁ / p := by
    have : l₁ / p ≤ l₂ / p := div_le_div_of_nonneg_right hl (le_of_lt hp_pos)
    linarith only [this]
  have hsub_nn : 0 ≤ 1 - l₂ / p := by
    have : l₂ / p ≤ 1 := (div_le_one hp_pos).mpr hl₂
    linarith only [this]
  have hterm2 : 2 * p * Real.sqrt p * ((1 - l₂ / p) ^ 2 + 1) / l₂ ^ 2 ≤
      2 * p * Real.sqrt p * ((1 - l₁ / p) ^ 2 + 1) / l₁ ^ 2 := by
    have hsq : (1 - l₂ / p) ^ 2 + 1 ≤ (1 - l₁ / p) ^ 2 + 1 := by nlinarith only [hsub_nn, hsub_le]
    have hnum : 2 * p * Real.sqrt p * ((1 - l₂ / p) ^ 2 + 1) ≤
        2 * p * Real.sqrt p * ((1 - l₁ / p) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact div_le_div₀ (by positivity) hnum (by positivity) hl_sq
  have hterm3 : 2 * (1 - l₂ / p) / l₂ ≤ 2 * (1 - l₁ / p) / l₁ :=
    div_le_div₀ (by linarith only [hsub_nn, hsub_le]) (by linarith only [hsub_le]) hl₁ hl
  have hterm4 : 2 * kappa q / l₂ ^ 3 ≤ 2 * kappa q / l₁ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (le_of_lt hl₁) hl 3)
  unfold psiI
  linarith only [hterm1, hterm2, hterm3, hterm4]

/-- Helper power bounds for `q ≥ 3` in `ℝ`. -/
theorem q_pow_bounds {q : ℕ} (hq : 3 ≤ q) :
    (q : ℝ) ≤ (q : ℝ) ^ 2 ∧ (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 ∧ (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
  have h2 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
    have : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
    nlinarith only [hqR, h1, this]
  have h3 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by
    have : (q : ℝ) ^ 4 = (q : ℝ) * (q : ℝ) ^ 3 := by ring
    nlinarith only [hqR, h1, h2, this]
  exact ⟨h1, h2, h3⟩

/-- `Ψ_I(p₀) ≤ Ψ_I(p)` for `q ≥ 3`, `p₀ = (16q² + 1)²` and `p ≥ p₀`, where
`Ψ_I(p) = ψ_I(p, l_-(p))`. -/
theorem psiI_lower_mono {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : ((16 * q ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ p) :
    let c₀ : ℝ := ((q : ℝ) + 3) / 2
    let p₀ : ℝ := ((16 * q ^ 2 + 1 : ℕ) : ℝ) ^ 2
    psiI q p₀ ((p₀ - c₀) / (2 * (q : ℝ))) ≤ psiI q p ((p - c₀) / (2 * (q : ℝ))) := by
  dsimp only
  set c₀ : ℝ := ((q : ℝ) + 3) / 2
  set x₀ : ℝ := ((16 * q ^ 2 + 1 : ℕ) : ℝ)
  set p₀ : ℝ := x₀ ^ 2
  set lm₀ : ℝ := (p₀ - c₀) / (2 * (q : ℝ))
  set lm : ℝ := (p - c₀) / (2 * (q : ℝ))
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  obtain ⟨hq12, hq23, hq34⟩ := q_pow_bounds hq
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith only [hqR]
  have hc₀_le : c₀ ≤ (q : ℝ) := by dsimp only [c₀]; linarith only [hqR]
  have hx₀_eq : x₀ = 16 * (q : ℝ) ^ 2 + 1 := by dsimp only [x₀]; push_cast; ring
  have hx₀_pos : 0 < x₀ := by rw [hx₀_eq]; positivity
  have hp₀_pos : 0 < p₀ := sq_pos_of_pos hx₀_pos
  have hp₀_ge : 256 * (q : ℝ) ^ 4 ≤ p₀ := by
    have h1 : 16 * (q : ℝ) ^ 2 ≤ x₀ := by linarith only [hx₀_eq]
    have h2 : (16 * (q : ℝ) ^ 2) ^ 2 ≤ x₀ ^ 2 := by nlinarith only [h1, hq12, hq_pos]
    have h3 : (16 * (q : ℝ) ^ 2) ^ 2 = 256 * (q : ℝ) ^ 4 := by ring
    linarith only [h2, h3]
  have hp_pos : 0 < p := lt_of_lt_of_le hp₀_pos hp
  have hlm₀_ge : 127 * (q : ℝ) ^ 3 ≤ lm₀ := by
    dsimp only [lm₀]; rw [le_div_iff₀ (by positivity)]
    have h1 : 127 * (q : ℝ) ^ 3 * (2 * (q : ℝ)) = 254 * (q : ℝ) ^ 4 := by ring
    linarith only [h1, hp₀_ge, hc₀_le, hq12, hq23, hq34]
  have hlm₀_pos : 0 < lm₀ := lt_of_lt_of_le (by positivity) hlm₀_ge
  have hlm_le : lm₀ ≤ lm := div_le_div_of_nonneg_right (by linarith only [hp]) (by positivity)
  have hlm_pos : 0 < lm := lt_of_lt_of_le hlm₀_pos hlm_le
  have hlm_sq_le : lm₀ ^ 2 ≤ lm ^ 2 := by nlinarith only [hlm₀_pos, hlm_le]
  have hκ_pos : 0 < kappa q := kappa_pos hq
  have hκ_le : kappa q ≤ 3 * (q : ℝ) / 8 := kappa_le hq
  have hκ_lt : kappa q < lm₀ ^ 2 := by
    have : 127 * (q : ℝ) ≤ lm₀ := by linarith only [hlm₀_ge, hq12, hq23]
    nlinarith only [hqR, hκ_le, this]
  have h1a : 1 - 1 / p₀ ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 / p₀ := one_div_le_one_div_of_le hp₀_pos hp
    linarith only [this]
  have h1a_nn : 0 ≤ 1 - 1 / p₀ := by
    have : 1 ≤ p₀ := by linarith only [hp₀_ge, hqR, hq12, hq23, hq34]
    have : 1 / p₀ ≤ 1 := (div_le_one hp₀_pos).mpr this
    linarith only [this]
  have h1b : 1 - kappa q / lm₀ ^ 2 ≤ 1 - kappa q / lm ^ 2 := by
    have : kappa q / lm ^ 2 ≤ kappa q / lm₀ ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt hκ_pos) (by positivity) hlm_sq_le
    linarith only [this]
  have h1b_nn : 0 ≤ 1 - kappa q / lm₀ ^ 2 := by
    have : kappa q / lm₀ ^ 2 < 1 := (div_lt_one (by positivity)).mpr hκ_lt
    linarith only [this]
  have hterm1 : (1 - 1 / p₀) * (1 - kappa q / lm₀ ^ 2) ≤
      (1 - 1 / p) * (1 - kappa q / lm ^ 2) := by
    nlinarith only [h1a_nn, h1a, h1b_nn, h1b]
  have hlam_eq₀ : lm₀ / p₀ = (1 - c₀ / p₀) / (2 * (q : ℝ)) := by
    dsimp only [lm₀]; field_simp [ne_of_gt hp₀_pos, ne_of_gt hq_pos]
  have hlam_eq : lm / p = (1 - c₀ / p) / (2 * (q : ℝ)) := by
    dsimp only [lm]; field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
  have hlam_mono : lm₀ / p₀ ≤ lm / p := by
    rw [hlam_eq₀, hlam_eq]
    have : c₀ / p ≤ c₀ / p₀ := div_le_div_of_nonneg_left (le_of_lt hc₀_pos) hp₀_pos hp
    exact div_le_div_of_nonneg_right (by linarith only [this]) (by positivity)
  have hlam_le1 : lm / p ≤ 1 := by
    rw [hlam_eq, div_le_one (by positivity)]
    have : 0 ≤ c₀ / p := by positivity
    linarith only [hqR, this]
  have hsub_le : 1 - lm / p ≤ 1 - lm₀ / p₀ := by linarith only [hlam_mono]
  have hsub_nn : 0 ≤ 1 - lm / p := by linarith only [hlam_le1]
  have hweil_ratio : p * Real.sqrt p / lm ^ 2 ≤ p₀ * Real.sqrt p₀ / lm₀ ^ 2 := by
    set x := Real.sqrt p
    have hx_ge : x₀ ≤ x := by
      rw [← Real.sqrt_sq (le_of_lt hx₀_pos)]
      exact Real.sqrt_le_sqrt hp
    have hx_sq : x ^ 2 = p := Real.sq_sqrt (le_of_lt hp_pos)
    have hx₀_sq : Real.sqrt p₀ = x₀ := Real.sqrt_sq (le_of_lt hx₀_pos)
    have hpos_x0 : 0 < 1 * x₀ ^ 2 - c₀ := by
      have : c₀ < p₀ := by linarith only [hc₀_le, hp₀_ge, hqR, hq12, hq23, hq34]
      simpa [p₀] using sub_pos.mpr this
    have hpos_x : 0 < 1 * x ^ 2 - c₀ := by
      have : c₀ < p := lt_of_lt_of_le (by linarith only [hc₀_le, hp₀_ge, hqR, hq12, hq23, hq34]) hp
      rw [hx_sq]; linarith only [this]
    have hanti := cube_div_quad_sq_anti zero_lt_one (le_of_lt hc₀_pos) hx₀_pos hx_ge hpos_x0
    have hp_cube : p * Real.sqrt p = x ^ 3 := by
      calc p * Real.sqrt p = x ^ 2 * x := by rw [hx_sq]
        _ = x ^ 3 := by ring
    have hp₀_cube : p₀ * Real.sqrt p₀ = x₀ ^ 3 := by
      rw [hx₀_sq]; dsimp only [p₀]; ring
    have hLHS : p * Real.sqrt p / lm ^ 2 =
        4 * (q : ℝ) ^ 2 * (x ^ 3 / (1 * x ^ 2 - c₀) ^ 2) := by
      rw [hp_cube]
      have hlm_rw : lm = (1 * x ^ 2 - c₀) / (2 * (q : ℝ)) := by
        dsimp only [lm]; rw [hx_sq]; ring
      rw [hlm_rw]
      field_simp [ne_of_gt hq_pos, ne_of_gt hpos_x]
      ring
    have hRHS : p₀ * Real.sqrt p₀ / lm₀ ^ 2 =
        4 * (q : ℝ) ^ 2 * (x₀ ^ 3 / (1 * x₀ ^ 2 - c₀) ^ 2) := by
      rw [hp₀_cube]
      have hlm₀_rw : lm₀ = (1 * x₀ ^ 2 - c₀) / (2 * (q : ℝ)) := by
        dsimp only [lm₀, p₀]; ring
      rw [hlm₀_rw]
      field_simp [ne_of_gt hq_pos, ne_of_gt hpos_x0]
      ring
    rw [hLHS, hRHS]
    exact mul_le_mul_of_nonneg_left hanti (by positivity)
  have hterm2 : 2 * p * Real.sqrt p * ((1 - lm / p) ^ 2 + 1) / lm ^ 2 ≤
      2 * p₀ * Real.sqrt p₀ * ((1 - lm₀ / p₀) ^ 2 + 1) / lm₀ ^ 2 := by
    have hsq : (1 - lm / p) ^ 2 + 1 ≤ (1 - lm₀ / p₀) ^ 2 + 1 := by
      nlinarith only [hsub_nn, hsub_le]
    have heq1 : 2 * p * Real.sqrt p * ((1 - lm / p) ^ 2 + 1) / lm ^ 2 =
        2 * (p * Real.sqrt p / lm ^ 2) * ((1 - lm / p) ^ 2 + 1) := by ring
    have heq2 : 2 * p₀ * Real.sqrt p₀ * ((1 - lm₀ / p₀) ^ 2 + 1) / lm₀ ^ 2 =
        2 * (p₀ * Real.sqrt p₀ / lm₀ ^ 2) * ((1 - lm₀ / p₀) ^ 2 + 1) := by ring
    rw [heq1, heq2]
    have hnn1 : 0 ≤ p * Real.sqrt p / lm ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 - lm / p) ^ 2 + 1 := by positivity
    nlinarith only [hweil_ratio, hsq, hnn1, hnn2]
  have hterm3 : 2 * (1 - lm / p) / lm ≤ 2 * (1 - lm₀ / p₀) / lm₀ :=
    div_le_div₀ (by linarith only [hsub_nn, hsub_le]) (by linarith only [hsub_le]) hlm₀_pos hlm_le
  have hterm4 : 2 * kappa q / lm ^ 3 ≤ 2 * kappa q / lm₀ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (le_of_lt hlm₀_pos) hlm_le 3)
  unfold psiI
  linarith only [hterm1, hterm2, hterm3, hterm4]

/-- Positivity of `Ψ_I(p₀)` at `p₀ = (16q² + 1)²` for every `q ≥ 3`. -/
theorem psiI_at_p0_pos {q : ℕ} (hq : 3 ≤ q) :
    let c₀ : ℝ := ((q : ℝ) + 3) / 2
    let p₀ : ℝ := ((16 * q ^ 2 + 1 : ℕ) : ℝ) ^ 2
    0 < psiI q p₀ ((p₀ - c₀) / (2 * (q : ℝ))) := by
  dsimp only
  set c₀ : ℝ := ((q : ℝ) + 3) / 2
  set x₀ : ℝ := ((16 * q ^ 2 + 1 : ℕ) : ℝ)
  set p₀ : ℝ := x₀ ^ 2
  set lm₀ : ℝ := (p₀ - c₀) / (2 * (q : ℝ))
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  obtain ⟨hq12, hq23, hq34⟩ := q_pow_bounds hq
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith only [hqR]
  have hc₀_le : c₀ ≤ (q : ℝ) := by dsimp only [c₀]; linarith only [hqR]
  have hx₀_eq : x₀ = 16 * (q : ℝ) ^ 2 + 1 := by dsimp only [x₀]; push_cast; ring
  have hx₀_pos : 0 < x₀ := by rw [hx₀_eq]; positivity
  have hp₀_pos : 0 < p₀ := sq_pos_of_pos hx₀_pos
  have hp₀_ge : 256 * (q : ℝ) ^ 4 ≤ p₀ := by
    have h1 : 16 * (q : ℝ) ^ 2 ≤ x₀ := by linarith only [hx₀_eq]
    have h2 : (16 * (q : ℝ) ^ 2) ^ 2 ≤ x₀ ^ 2 := by nlinarith only [h1, hq12, hq_pos]
    have h3 : (16 * (q : ℝ) ^ 2) ^ 2 = 256 * (q : ℝ) ^ 4 := by ring
    linarith only [h2, h3]
  have hlm₀_ge : 127 * (q : ℝ) ^ 3 ≤ lm₀ := by
    dsimp only [lm₀]; rw [le_div_iff₀ (by positivity)]
    have h1 : 127 * (q : ℝ) ^ 3 * (2 * (q : ℝ)) = 254 * (q : ℝ) ^ 4 := by ring
    linarith only [h1, hp₀_ge, hc₀_le, hq12, hq23, hq34]
  have hlm₀_pos : 0 < lm₀ := lt_of_lt_of_le (by positivity) hlm₀_ge
  set lam : ℝ := lm₀ / p₀
  set δ : ℝ := c₀ / p₀
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / (256 * (q : ℝ) ^ 3) := by
    dsimp only [δ]; rw [div_le_div_iff₀ hp₀_pos (by positivity)]
    have h1 : c₀ * (256 * (q : ℝ) ^ 3) ≤ (q : ℝ) * (256 * (q : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hc₀_le (by positivity)
    have h2 : (q : ℝ) * (256 * (q : ℝ) ^ 3) = 256 * (q : ℝ) ^ 4 := by ring
    linarith only [h1, h2, hp₀_ge]
  have hq3_ge : (27 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have : (3 : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hqR 3
    linarith only [this]
  have hδ_small : δ ≤ 1 / 5 := by
    refine le_trans hδ_le ?_
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith only [hq3_ge]
  have hlam_eq : lam = (1 - δ) / (2 * (q : ℝ)) := by
    dsimp only [lam, lm₀, δ]; field_simp [ne_of_gt hp₀_pos, ne_of_gt hq_pos]
  have hlam_le : lam ≤ 1 / (2 * (q : ℝ)) := by
    rw [hlam_eq]; exact div_le_div_of_nonneg_right (by linarith only [hδ_pos]) (by positivity)
  have hlam_le16 : lam ≤ 1 / 6 := by
    refine le_trans hlam_le ?_
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [hqR]
  have hlam_ge : 49 / (100 * (q : ℝ)) ≤ lam := by
    rw [hlam_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hδ50 : δ ≤ 1 / 50 := by
      refine le_trans hδ_le ?_
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [hq3_ge]
    nlinarith only [hq_pos, hδ50]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hsqrt_p0 : Real.sqrt p₀ = x₀ := Real.sqrt_sq (le_of_lt hx₀_pos)
  have hweil_eq : 2 * p₀ * Real.sqrt p₀ * ((1 - lam) ^ 2 + 1) / lm₀ ^ 2 =
      (16 * (q : ℝ) ^ 2 / x₀) * (1 - lam + lam ^ 2 / 2) * ((1 - δ) ^ 2)⁻¹ := by
    have hlm_δ : lm₀ = p₀ * (1 - δ) / (2 * (q : ℝ)) := by
      dsimp only [lm₀, δ]; field_simp [ne_of_gt hp₀_pos, ne_of_gt hq_pos]
    have h1δ : 1 - δ ≠ 0 := by linarith only [hδ_small]
    rw [hlm_δ, hsqrt_p0]
    change 2 * x₀ ^ 2 * x₀ * ((1 - lam) ^ 2 + 1) /
        (x₀ ^ 2 * (1 - δ) / (2 * (q : ℝ))) ^ 2 = _
    field_simp [ne_of_gt hx₀_pos, ne_of_gt hq_pos, h1δ]; ring
  have hweil_le : 2 * p₀ * Real.sqrt p₀ * ((1 - lam) ^ 2 + 1) / lm₀ ^ 2 ≤
      (1 - lam + lam ^ 2 / 2) + 3 * δ := by
    rw [hweil_eq]
    have hf1 : 16 * (q : ℝ) ^ 2 / x₀ ≤ 1 := by
      rw [div_le_one hx₀_pos, hx₀_eq]; linarith only
    have hf2 : ((1 - δ) ^ 2)⁻¹ ≤ 1 + 3 * δ := inv_one_sub_sq_le (le_of_lt hδ_pos) hδ_small
    have hmid_nn : 0 ≤ 1 - lam + lam ^ 2 / 2 := by nlinarith only [hlam_pos, hlam_le16]
    have hmid_le1 : 1 - lam + lam ^ 2 / 2 ≤ 1 := by nlinarith only [hlam_pos, hlam_le16]
    have hinv_nn : 0 ≤ ((1 - δ) ^ 2)⁻¹ := by positivity
    calc
      (16 * (q : ℝ) ^ 2 / x₀) * (1 - lam + lam ^ 2 / 2) * ((1 - δ) ^ 2)⁻¹
        ≤ 1 * (1 - lam + lam ^ 2 / 2) * ((1 - δ) ^ 2)⁻¹ := by gcongr
      _ ≤ (1 - lam + lam ^ 2 / 2) * (1 + 3 * δ) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hf2 hmid_nn
      _ ≤ (1 - lam + lam ^ 2 / 2) + 3 * δ := by nlinarith only [hmid_le1, hδ_pos]
  have hκ_pos : 0 < kappa q := kappa_pos hq
  have hκ_le : kappa q ≤ 3 * (q : ℝ) / 8 := kappa_le hq
  have hmain_ge : 1 - 1 / p₀ - kappa q / lm₀ ^ 2 ≤ (1 - 1 / p₀) * (1 - kappa q / lm₀ ^ 2) := by
    have : 0 ≤ (1 / p₀) * (kappa q / lm₀ ^ 2) := by positivity
    linarith only [this]
  have herr_δ : 3 * δ ≤ 1 / (100 * (q : ℝ)) := by
    have : 3 * (1 / (256 * (q : ℝ) ^ 3)) ≤ 1 / (100 * (q : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (q : ℝ) * 300 ≤ 256 * (q : ℝ) ^ 3 := by
        have hq2_ge : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
        have : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
        nlinarith only [hq_pos, hq2_ge, this]
      linarith only [this]
    linarith only [hδ_le, this]
  have herr_p0 : 1 / p₀ ≤ 1 / (100 * (q : ℝ)) := by
    rw [one_div_le_one_div hp₀_pos (by positivity)]
    linarith only [hp₀_ge, hq12, hq23, hq34]
  have hlm₀_sq_ge : 127 * (q : ℝ) ^ 2 ≤ lm₀ ^ 2 := by
    have h1 : 127 * (q : ℝ) ≤ lm₀ := by linarith only [hlm₀_ge, hq12, hq23]
    have h2 : (127 * (q : ℝ)) ^ 2 ≤ lm₀ ^ 2 := by nlinarith only [hq_pos, h1]
    nlinarith only [h2, sq_nonneg (q : ℝ)]
  have herr_k2 : kappa q / lm₀ ^ 2 ≤ 1 / (100 * (q : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : kappa q * (100 * (q : ℝ)) ≤ 38 * (q : ℝ) ^ 2 := by
      nlinarith only [hκ_le, hq_pos]
    linarith only [h1, hlm₀_sq_ge, sq_nonneg (q : ℝ)]
  have herr_l : 2 * (1 - lam) / lm₀ ≤ 1 / (100 * (q : ℝ)) := by
    have h1 : 2 * (1 - lam) / lm₀ ≤ 2 / lm₀ :=
      div_le_div_of_nonneg_right (by linarith only [hlam_pos]) (le_of_lt hlm₀_pos)
    have h2 : 2 / lm₀ ≤ 1 / (100 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hlm₀_pos (by positivity)]
      have hq2_ge : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
      have hq3_mul : 9 * (q : ℝ) ≤ (q : ℝ) ^ 3 := by
        have : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
        nlinarith only [hq_pos, hq2_ge, this]
      linarith only [hlm₀_ge, hq3_mul]
    exact le_trans h1 h2
  have herr_k3 : 2 * kappa q / lm₀ ^ 3 ≤ 1 / (100 * (q : ℝ)) := by
    have hlm2 : 2 ≤ lm₀ := by linarith only [hlm₀_ge, hq3_ge]
    have hdiv : 2 * kappa q / lm₀ ^ 3 ≤ kappa q / lm₀ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcube : lm₀ ^ 3 = lm₀ * lm₀ ^ 2 := by ring
      have h2l : 2 * lm₀ ^ 2 ≤ lm₀ * lm₀ ^ 2 := by nlinarith only [hlm2, sq_nonneg lm₀]
      rw [hcube]
      nlinarith only [hκ_pos, h2l]
    exact le_trans hdiv herr_k2
  have hgain : 40 / (100 * (q : ℝ)) ≤ lam - lam ^ 2 / 2 := by
    have hfac : 11 / 12 ≤ 1 - lam / 2 := by linarith only [hlam_le16]
    have h1 : (49 / (100 * (q : ℝ))) * (11 / 12) ≤ lam * (1 - lam / 2) := by
      nlinarith only [hlam_ge, hfac, hlam_pos]
    have h2 : (40 : ℝ) / (100 * (q : ℝ)) ≤ (49 / (100 * (q : ℝ))) * (11 / 12) := by
      have : (49 / (100 * (q : ℝ))) * (11 / 12) = (49 * 11 / 12) / (100 * (q : ℝ)) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hident : lam - lam ^ 2 / 2 = lam * (1 - lam / 2) := by ring
    linarith only [h1, h2, hident]
  unfold psiI
  change 0 < (1 - 1 / p₀) * (1 - kappa q / lm₀ ^ 2) -
    2 * p₀ * Real.sqrt p₀ * ((1 - lam) ^ 2 + 1) / lm₀ ^ 2 -
    2 * (1 - lam) / lm₀ - 2 * kappa q / lm₀ ^ 3
  have hpos_margin : (0 : ℝ) < 35 / (100 * (q : ℝ)) := by positivity
  have h35 : (40 : ℝ) / (100 * (q : ℝ)) - 5 * (1 / (100 * (q : ℝ))) = 35 / (100 * (q : ℝ)) := by ring
  linarith only [hmain_ge, hweil_le, herr_δ, herr_p0, herr_k2, herr_l, herr_k3,
    hgain, hpos_margin, h35]

/-- Combined positivity of `ψ_I(p, l_-(p))` for all `q ≥ 3` and `p ≥ (16q² + 1)²`. -/
theorem psiI_lower_pos {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : ((16 * q ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ p) :
    let c₀ : ℝ := ((q : ℝ) + 3) / 2
    0 < psiI q p ((p - c₀) / (2 * (q : ℝ))) :=
  lt_of_lt_of_le (psiI_at_p0_pos hq) (psiI_lower_mono hq hp)

end CaraianiSemigroup
