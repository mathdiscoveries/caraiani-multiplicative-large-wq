/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fejér Weights, Kloosterman Sums, and the Twisted Hyperbola Bound (Lemmas 1 and 2)

Formalizes the harmonic-analysis core (Fejér weights, Kloosterman sums, and the twisted hyperbola
bound):

* `eAdd`, `fejerWeight`, `fejerDirichlet`: `e(x) = exp(2πix)`, `Λ_L(t) = max(0, L - |t|)`,
  and `F_L(θ) = ∑_{a < L} e(a θ)`.
* **Lemma 1 (all four parts, 100% unconditional):**
  - (i) `lemma1_i_count`, `lemma1_i_sum`: difference-pair count and `∑_t Λ_L(t) = L²`.
  - (ii) `lemma1_ii_fourier`: `∑_t Λ_L(t) e(t θ) = |F_L(θ)|²`.
  - (iii) `lemma1_iii_parseval`, `lemma1_iii_parseval_zmod`: for `p > 0` and `L ≤ p`,
    `∑_{h mod p} |F_L(α + h/p)|² = p L`.
  - (iv) `lemma1_iv_congruence`, `lemma1_iv_gauss_sum`, `lemma1_iv_gauss_sum_Ico`:
    for `q ≥ 2`, `∑_{t ≡ r (mod q)} Λ_L(t) ≤ L²/q + q/4`, and for every `c` that is a unit
    modulo `q` (`IsUnit (c : ZMod q)`), `∑_{j=1}^{q-1} |F_L(cj/q)|² ≤ q²/4`.
* **Kloosterman sums** (`kloostermanSum`): unconditional evaluations
  for prime `p`, namely `K(0, 0; p) = p - 1` and `K(u, 0; p) = K(0, v; p) = -1` for `u, v ≠ 0`
  modulo `p`, and the explicit
  minimal literature hypothesis `WeilKloostermanBound` (zero custom axioms).
* **Lemma 2** (`lemma2_twisted_hyperbola`), an evaluation of its error term `hyperbolaErr`
  (`hyperbolaErr_LL_eq`) and three upper bounds for that term (`hyperbolaErr_fL_le`,
  `hyperbolaErr_Lf_le`, `hyperbolaErr_ff_le`).
-/

@[expose] public section

namespace CaraianiSemigroup

open Finset Complex
open scoped Real

/-! ### Additive exponential `e(x) = exp(2π i x)` and orthogonality on `ZMod N` -/

/-- The standard additive character `e(x) = exp(2π i x)` on `ℝ`. -/
noncomputable def _root_.CaraianiSemigroupChallenge.eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

export CaraianiSemigroupChallenge (eAdd)

theorem eAdd_zero : eAdd 0 = 1 := by
  simp [eAdd]

theorem eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  unfold eAdd
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eAdd_sub (x y : ℝ) : eAdd (x - y) = eAdd x * eAdd (-y) := by
  rw [sub_eq_add_neg, eAdd_add]

theorem eAdd_neg (x : ℝ) : eAdd (-x) = (eAdd x)⁻¹ := by
  unfold eAdd
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem eAdd_int (n : ℤ) : eAdd (n : ℝ) = 1 := by
  unfold eAdd
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    ring
  rw [show ((n : ℝ) : ℂ) = (n : ℂ) by norm_cast, h]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem eAdd_add_int (x : ℝ) (n : ℤ) : eAdd (x + n) = eAdd x := by
  rw [eAdd_add, eAdd_int, mul_one]

theorem norm_eAdd (x : ℝ) : ‖eAdd x‖ = 1 := by
  unfold eAdd
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

theorem star_eAdd (x : ℝ) : starRingEnd ℂ (eAdd x) = eAdd (-x) := by
  unfold eAdd
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem eAdd_int_div_eq_stdAddChar {N : ℕ} [NeZero N] (j : ℤ) :
    eAdd ((j : ℝ) / (N : ℝ)) = ZMod.stdAddChar (j : ZMod N) := by
  rw [ZMod.stdAddChar_coe]
  unfold eAdd
  congr 1
  push_cast
  ring

theorem eAdd_zmod_val_div_eq_stdAddChar {N : ℕ} [NeZero N] (j : ZMod N) :
    eAdd ((j.val : ℝ) / (N : ℝ)) = ZMod.stdAddChar j := by
  have h := eAdd_int_div_eq_stdAddChar (N := N) (j.val : ℤ)
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h

theorem norm_stdAddChar {N : ℕ} [NeZero N] (j : ZMod N) :
    ‖ZMod.stdAddChar j‖ = 1 := by
  rw [← eAdd_zmod_val_div_eq_stdAddChar]
  exact norm_eAdd _

theorem sum_zmod_eq_sum_range {α : Type*} [AddCommMonoid α] {N : ℕ} [NeZero N] (f : ℕ → α) :
    ∑ h : ZMod N, f h.val = ∑ k ∈ Finset.range N, f k := by
  refine Finset.sum_bij (fun (h : ZMod N) _ => h.val) ?_ ?_ ?_ ?_
  · intro h _
    exact Finset.mem_range.mpr (ZMod.val_lt h)
  · intro h₁ _ h₂ _ heq
    exact ZMod.val_injective N heq
  · intro k hk
    refine ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  · intro _ _
    rfl

theorem sum_stdAddChar_mul {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ h : ZMod N, ZMod.stdAddChar (h * x) = if x = 0 then (N : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [ZMod.card]
  · have hne : ZMod.stdAddChar x ≠ 1 := by
      intro h1
      exact hx (ZMod.injective_stdAddChar (by rw [h1, AddChar.map_zero_eq_one]))
    have hshift : ZMod.stdAddChar x * ∑ h : ZMod N, ZMod.stdAddChar (h * x) =
        ∑ h : ZMod N, ZMod.stdAddChar (h * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (h : ZMod N) _ => h + 1)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => add_right_cancel heq)
        (fun y _ => ⟨y - 1, Finset.mem_univ _, sub_add_cancel y 1⟩)
        (fun h _ => ?_)
      rw [add_mul, one_mul, AddChar.map_add_eq_mul, mul_comm]
    have hmul : (ZMod.stdAddChar x - 1) * ∑ h : ZMod N, ZMod.stdAddChar (h * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

theorem sum_eAdd_range_div {N : ℕ} [NeZero N] (d : ℤ) :
    ∑ h ∈ Finset.range N, eAdd ((h : ℝ) * (d : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  rw [← sum_zmod_eq_sum_range (N := N) (fun h => eAdd ((h : ℝ) * (d : ℝ) / (N : ℝ)))]
  have hterm : ∀ h : ZMod N,
      eAdd ((h.val : ℝ) * (d : ℝ) / (N : ℝ)) = ZMod.stdAddChar (h * (d : ZMod N)) := by
    intro h
    have h1 : (h.val : ℝ) * (d : ℝ) / (N : ℝ) = (((h.val : ℤ) * d : ℤ) : ℝ) / (N : ℝ) := by
      push_cast
      ring
    rw [h1, eAdd_int_div_eq_stdAddChar]
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [hterm]
  rw [sum_stdAddChar_mul]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

/-! ### Fejér weights and Dirichlet kernel (Lemma 1) -/

/-- The Fejér tent weight `Λ_L(t) = max(0, L - |t|)` for `L : ℕ` and `t : ℤ`. -/
def _root_.CaraianiSemigroupChallenge.fejerWeight (L : ℕ) (t : ℤ) : ℕ :=
  if t.natAbs < L then L - t.natAbs else 0

export CaraianiSemigroupChallenge (fejerWeight)

/-- The Dirichlet exponential sum `F_L(θ) = ∑_{a=0}^{L-1} e(a θ)`. -/
noncomputable def _root_.CaraianiSemigroupChallenge.fejerDirichlet (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ Finset.range L, eAdd ((a : ℝ) * θ)

export CaraianiSemigroupChallenge (fejerDirichlet)

theorem fejerDirichlet_zero (L : ℕ) : fejerDirichlet L 0 = (L : ℂ) := by
  simp [fejerDirichlet, eAdd_zero]

theorem fejerDirichlet_add_int (L : ℕ) (θ : ℝ) (k : ℤ) :
    fejerDirichlet L (θ + k) = fejerDirichlet L θ := by
  unfold fejerDirichlet
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (a : ℝ) * (θ + k) = (a : ℝ) * θ + ((a * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, eAdd_add_int]

theorem fejerDirichlet_zmod_eq {N : ℕ} [NeZero N] (L : ℕ) (α : ℝ) (x : ℤ) :
    fejerDirichlet L (α + (x : ℝ) / (N : ℝ)) =
      fejerDirichlet L (α + (((x : ZMod N).val : ℝ) / (N : ℝ))) := by
  unfold fejerDirichlet
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (a : ℝ) * (α + (x : ℝ) / (N : ℝ)) =
      (a : ℝ) * α + (((a : ℤ) * x : ℤ) : ℝ) / (N : ℝ) := by
    push_cast
    ring
  have h2 : (a : ℝ) * (α + (((x : ZMod N).val : ℝ) / (N : ℝ))) =
      (a : ℝ) * α + (((a : ℤ) * ((x : ZMod N).val : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
    push_cast
    ring
  rw [h1, h2, eAdd_add, eAdd_add, eAdd_int_div_eq_stdAddChar, eAdd_int_div_eq_stdAddChar]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem fejerWeight_eq_zero_of_ge {L : ℕ} {t : ℤ} (h : L ≤ t.natAbs) :
    fejerWeight L t = 0 := by
  unfold fejerWeight
  simp [not_lt.mpr h]

theorem fejerWeight_pos_iff {L : ℕ} {t : ℤ} :
    0 < fejerWeight L t ↔ t.natAbs < L := by
  unfold fejerWeight
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; omega
  · simp [h]

/-- **Lemma 1(i)** (difference count): `Λ_L(t) = #{(a, b) ∈ [0, L-1]^2 : a - b = t}`. -/
theorem lemma1_i_count (L : ℕ) (t : ℤ) :
    fejerWeight L t =
      ((Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t)).card := by
  unfold fejerWeight
  split_ifs with h
  · by_cases ht : 0 ≤ t
    · set d : ℕ := t.toNat
      have hd_eq : (d : ℤ) = t := Int.toNat_of_nonneg ht
      have hd_abs : t.natAbs = d := by omega
      rw [hd_abs]
      have hcard :
          ((Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t)).card =
          (Finset.range (L - d)).card := by
        refine Finset.card_bij (fun ab _ => ab.2) ?_ ?_ ?_
        · intro ab hab
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
          omega
        · intro ab₁ hab₁ ab₂ hab₂ heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab₁ hab₂
          ext
          · omega
          · exact heq
        · intro b hb
          simp only [Finset.mem_range] at hb
          refine ⟨(b + d, b), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
      rw [hcard, Finset.card_range]
    · set d : ℕ := (-t).toNat
      have hd_eq : (d : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      have hd_abs : t.natAbs = d := by omega
      rw [hd_abs]
      have hcard :
          ((Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t)).card =
          (Finset.range (L - d)).card := by
        refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
        · intro ab hab
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
          omega
        · intro ab₁ hab₁ ab₂ hab₂ heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab₁ hab₂
          ext
          · exact heq
          · omega
        · intro a ha
          simp only [Finset.mem_range] at ha
          refine ⟨(a, a + d), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
      rw [hcard, Finset.card_range]
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ab hab
    simp only [Finset.mem_product, Finset.mem_range] at hab
    omega

/-- **Lemma 1(i)** (total weight): `∑_{t=-L}^{L} Λ_L(t) = L^2`. -/
theorem lemma1_i_sum (L : ℕ) :
    ∑ t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), fejerWeight L t = L ^ 2 := by
  have hmaps : ∀ ab ∈ Finset.range L ×ˢ Finset.range L,
      (ab.1 : ℤ) - (ab.2 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
    intro ab hab
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hab ⊢
    omega
  have hsum :
      ∑ t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ((Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t)).card =
      (Finset.range L ×ˢ Finset.range L).card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ))
        (f := fun _ => (1 : ℕ)) hmaps
  calc
    ∑ t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), fejerWeight L t
      = ∑ t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ((Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t)).card := by
        refine Finset.sum_congr rfl fun t _ => lemma1_i_count L t
    _ = (Finset.range L ×ˢ Finset.range L).card := hsum
    _ = L ^ 2 := by simp [sq]

/-- **Lemma 1(ii)**: For every real `θ`, `∑_{t=-L}^{L} Λ_L(t) e(t θ) = |F_L(θ)|^2`. -/
theorem lemma1_ii_fourier (L : ℕ) (θ : ℝ) :
    ∑ t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (fejerWeight L t : ℂ) * eAdd ((t : ℝ) * θ) =
      ((‖fejerDirichlet L θ‖ ^ 2 : ℝ) : ℂ) := by
  have hmaps : ∀ ab ∈ Finset.range L ×ˢ Finset.range L,
      (ab.1 : ℤ) - (ab.2 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
    intro ab hab
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hab ⊢
    omega
  have hnorm : ((‖fejerDirichlet L θ‖ ^ 2 : ℝ) : ℂ) =
      fejerDirichlet L θ * starRingEnd ℂ (fejerDirichlet L θ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  unfold fejerDirichlet
  rw [map_sum, Finset.sum_mul_sum]
  have hprod :
      ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
        eAdd ((a : ℝ) * θ) * starRingEnd ℂ (eAdd ((b : ℝ) * θ)) =
      ∑ ab ∈ Finset.range L ×ˢ Finset.range L,
        eAdd ((((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℝ) * θ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_eAdd, ← eAdd_add]
    congr 1
    push_cast
    ring
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lemma1_i_count L t]
  have hconst :
      ∑ ab ∈ (Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t),
        eAdd ((((ab.1 : ℤ) - (ab.2 : ℤ) : ℤ) : ℝ) * θ) =
      ∑ _ab ∈ (Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t),
        eAdd ((t : ℝ) * θ) := by
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [(Finset.mem_filter.mp hab).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 1(iii)** (Parseval identity): If `L ≤ p` and `0 < p`, then for every real `α`,
`∑_{h=0}^{p-1} |F_L(α + h/p)|^2 = p * L`. -/
theorem lemma1_iii_parseval {L p : ℕ} (hp : 0 < p) (hLp : L ≤ p) (α : ℝ) :
    ∑ h ∈ Finset.range p, ‖fejerDirichlet L (α + (h : ℝ) / (p : ℝ))‖ ^ 2 = (p : ℝ) * (L : ℝ) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hC :
      ((∑ h ∈ Finset.range p, ‖fejerDirichlet L (α + (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((p : ℝ) * (L : ℝ) : ℂ) := by
    push_cast
    have hexp : ∀ h : ℕ,
        ((‖fejerDirichlet L (α + (h : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          eAdd ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * α) *
            eAdd ((h : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
      intro h
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold fejerDirichlet
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [star_eAdd, ← eAdd_add, ← eAdd_add]
      congr 1
      push_cast
      ring
    have hsum_cast :
        ∑ h ∈ Finset.range p, ((‖fejerDirichlet L (α + (h : ℝ) / (p : ℝ))‖ : ℂ) ^ 2) =
        ∑ h ∈ Finset.range p, ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          eAdd ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * α) *
            eAdd ((h : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      simpa only [Complex.ofReal_pow] using hexp h
    rw [hsum_cast, Finset.sum_comm]
    have hswap :
        ∑ a ∈ Finset.range L, ∑ h ∈ Finset.range p, ∑ b ∈ Finset.range L,
          eAdd ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * α) *
            eAdd ((h : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
        ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          eAdd ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * α) *
            ∑ h ∈ Finset.range p,
              eAdd ((h : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    have heval :
        ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          eAdd ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * α) *
            ∑ h ∈ Finset.range p,
              eAdd ((h : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
        ∑ _a ∈ Finset.range L, (p : ℂ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single a]
      · rw [sum_eAdd_range_div]
        simp [eAdd_zero]
      · intro b hb hba
        rw [sum_eAdd_range_div]
        have hnotdvd : ¬ (p : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
          intro hdvd
          have haL : a < L := Finset.mem_range.mp ha
          have hbL : b < L := Finset.mem_range.mp hb
          have habs_lt : ((a : ℤ) - (b : ℤ)).natAbs < p := by omega
          have habs_ne : ((a : ℤ) - (b : ℤ)).natAbs ≠ 0 := by omega
          have hdvd_nat : p ∣ ((a : ℤ) - (b : ℤ)).natAbs := by
            simpa using Int.natAbs_dvd_natAbs.mpr hdvd
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero habs_ne) habs_lt hdvd_nat
        simp [hnotdvd]
      · intro ha'
        exact absurd ha ha'
    rw [heval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_mul] using hC)

/-- **Lemma 1(iii)** reindexed by an invertible multiplier `a` on `ZMod p`. -/
theorem lemma1_iii_parseval_zmod {L p : ℕ} [NeZero p] (hLp : L ≤ p)
    (α : ℝ) {a : ℤ} (ha : IsUnit (a : ZMod p)) :
    ∑ h : ZMod p, ‖fejerDirichlet L (α + ((a * (h.val : ℤ) : ℤ) : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) * (L : ℝ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h1 :
      ∑ h : ZMod p, ‖fejerDirichlet L (α + ((a * (h.val : ℤ) : ℤ) : ℝ) / (p : ℝ))‖ ^ 2 =
      ∑ h : ZMod p, ‖fejerDirichlet L (α + ((((a : ZMod p) * h).val : ℝ) / (p : ℝ)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [fejerDirichlet_zmod_eq (N := p)]
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h1]
  have hbij :
      ∑ h : ZMod p, ‖fejerDirichlet L (α + ((((a : ZMod p) * h).val : ℝ) / (p : ℝ)))‖ ^ 2 =
      ∑ h : ZMod p, ‖fejerDirichlet L (α + ((h.val : ℝ) / (p : ℝ)))‖ ^ 2 := by
    set u : (ZMod p)ˣ := ha.unit
    have hu_val : (u : ZMod p) = (a : ZMod p) := ha.unit_spec
    have hu_inv_mul : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 1 := by
      exact_mod_cast Units.inv_mul u
    have hu_mul_inv : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      exact_mod_cast Units.mul_inv u
    refine Finset.sum_bij (fun h _ => (u : ZMod p) * h) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro h₁ _ h₂ _ heq
      have hmul := congrArg (fun x => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) heq
      simpa only [← mul_assoc, hu_inv_mul, one_mul] using hmul
    · intro k _
      refine ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p) * k, Finset.mem_univ _, ?_⟩
      rw [← mul_assoc, hu_mul_inv, one_mul]
    · intro h _
      rw [hu_val]
  rw [hbij, sum_zmod_eq_sum_range (α := ℝ) (N := p)
    (fun k => ‖fejerDirichlet L (α + (k : ℝ) / (p : ℝ))‖ ^ 2)]
  exact lemma1_iii_parseval hp hLp α

/-! ### Lemma 1(iv): Residue-class count and mean-square bound -/

/-- Number of integers `a ∈ [0, L-1]` in residue class `k : ZMod q`. -/
def resCount (q L : ℕ) (k : ZMod q) : ℕ :=
  ((Finset.range L).filter (fun a : ℕ => (a : ZMod q) = k)).card

theorem resCount_eq {q L : ℕ} [NeZero q] (k : ZMod q) :
    resCount q L k = if k.val < L % q then L / q + 1 else L / q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdiv : L = q * (L / q) + L % q := (Nat.div_add_mod L q).symm
  have hklt : k.val < q := ZMod.val_lt k
  set m := if k.val < L % q then L / q + 1 else L / q
  unfold resCount
  rw [← Finset.card_range m]
  refine Finset.card_bij (fun (a : ℕ) _ => a / q) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    have hmod : a % q = k.val := by
      have := congrArg ZMod.val ha.2
      simpa [ZMod.val_natCast] using this
    have hadiv : a = q * (a / q) + a % q := (Nat.div_add_mod a q).symm
    dsimp only [m]
    split_ifs with hR
    · by_contra hge
      have h1 : L / q + 1 ≤ a / q := by omega
      have h2 : q * (L / q + 1) ≤ q * (a / q) := Nat.mul_le_mul_left q h1
      have h3 : L % q < q := Nat.mod_lt L hq
      nlinarith
    · by_contra hge
      have h1 : L / q ≤ a / q := by omega
      have h2 : q * (L / q) ≤ q * (a / q) := Nat.mul_le_mul_left q h1
      omega
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter] at ha₁ ha₂
    have hm1 : a₁ % q = k.val := by
      have := congrArg ZMod.val ha₁.2
      simpa [ZMod.val_natCast] using this
    have hm2 : a₂ % q = k.val := by
      have := congrArg ZMod.val ha₂.2
      simpa [ZMod.val_natCast] using this
    have hd1 : a₁ = q * (a₁ / q) + a₁ % q := (Nat.div_add_mod a₁ q).symm
    have hd2 : a₂ = q * (a₂ / q) + a₂ % q := (Nat.div_add_mod a₂ q).symm
    rw [hd1, hd2, hm1, hm2, heq]
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨q * j + k.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · dsimp only [m] at hj
        split_ifs at hj with hR
        · have h1 : j ≤ L / q := by omega
          have h2 : q * j ≤ q * (L / q) := Nat.mul_le_mul_left q h1
          omega
        · have h1 : j + 1 ≤ L / q := by omega
          have h2 : q * (j + 1) ≤ q * (L / q) := Nat.mul_le_mul_left q h1
          have h3 : q * (j + 1) = q * j + q := by ring
          omega
      · simp
    · have h1 : (q * j + k.val) / q = j + k.val / q := by
        rw [Nat.mul_add_div hq]
      rw [h1, Nat.div_eq_of_lt hklt, add_zero]

theorem sum_resCount_sq {q L : ℕ} [NeZero q] :
    (q : ℝ) * ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 =
      (L : ℝ) ^ 2 + ((L % q : ℕ) : ℝ) * ((q : ℝ) - ((L % q : ℕ) : ℝ)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set Q : ℕ := L / q
  set R : ℕ := L % q
  have hRlt : R < q := Nat.mod_lt L hq
  have hL : (L : ℝ) = (q : ℝ) * (Q : ℝ) + (R : ℝ) := by
    exact_mod_cast (Nat.div_add_mod L q).symm
  have hsum :
      ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 =
      (R : ℝ) * ((Q : ℝ) + 1) ^ 2 + ((q : ℝ) - (R : ℝ)) * (Q : ℝ) ^ 2 := by
    have hsplit :
        ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 =
        ∑ _k ∈ (Finset.univ : Finset (ZMod q)).filter (fun k => k.val < R),
          ((Q : ℝ) + 1) ^ 2 +
        ∑ _k ∈ (Finset.univ : Finset (ZMod q)).filter (fun k => ¬ k.val < R),
          (Q : ℝ) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ZMod q => k.val < R)]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkR : k.val < R := (Finset.mem_filter.mp hk).2
        rw [resCount_eq]
        simp [hkR, Q, R]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkR : ¬ k.val < R := (Finset.mem_filter.mp hk).2
        rw [resCount_eq]
        simp [hkR, Q, R]
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_lt : ((Finset.univ : Finset (ZMod q)).filter (fun k => k.val < R)).card = R := by
      calc
        ((Finset.univ : Finset (ZMod q)).filter (fun k => k.val < R)).card
          = (Finset.range R).card := by
            refine Finset.card_bij (fun (k : ZMod q) _ => k.val) ?_ ?_ ?_
            · intro k hk
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro k₁ _ k₂ _ heq
              exact ZMod.val_injective q heq
            · intro a ha
              have haR : a < R := Finset.mem_range.mp ha
              have haq : a < q := lt_trans haR hRlt
              refine ⟨(a : ZMod q), ?_, ZMod.val_natCast_of_lt haq⟩
              simp [ZMod.val_natCast_of_lt haq, haR]
        _ = R := Finset.card_range R
    have hcard_ge : ((Finset.univ : Finset (ZMod q)).filter (fun k => ¬ k.val < R)).card = q - R := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod q)))
        (p := fun k : ZMod q => k.val < R)
      rw [hcard_lt, Finset.card_univ, ZMod.card] at htot
      omega
    rw [hcard_lt, hcard_ge, Nat.cast_sub (le_of_lt hRlt)]
  rw [hsum, hL]
  ring

theorem sum_resCount_sq_le {q L : ℕ} [NeZero q] :
    ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have hR_bound : ((L % q : ℕ) : ℝ) * ((q : ℝ) - ((L % q : ℕ) : ℝ)) ≤ (q : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * ((L % q : ℕ) : ℝ) - (q : ℝ))]
  have hmul : (q : ℝ) * ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 + (q : ℝ) ^ 2 / 4 := by
    rw [sum_resCount_sq]
    linarith
  have hdiv : ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 ≤
      ((L : ℝ) ^ 2 + (q : ℝ) ^ 2 / 4) / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    linarith
  calc
    ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 ≤ ((L : ℝ) ^ 2 + (q : ℝ) ^ 2 / 4) / (q : ℝ) := hdiv
    _ = (L : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4 := by field_simp

/-- **Lemma 1(iv), first bound**: For every modulus `q ≥ 2` and residue `r : ZMod q`,
`∑_{t ≡ r (mod q)} Λ_L(t) ≤ L^2 / q + q / 4`. -/
theorem lemma1_iv_congruence {q L : ℕ} (hq : 2 ≤ q) (r : ZMod q) :
    ∑ t ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun t : ℤ => (t : ZMod q) = r),
      (fejerWeight L t : ℝ) ≤ (L : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4 := by
  have : NeZero q := ⟨by omega⟩
  have hmaps : ∀ ab ∈ (Finset.range L ×ˢ Finset.range L).filter
        (fun ab : ℕ × ℕ => (ab.1 : ZMod q) - (ab.2 : ZMod q) = r),
      (ab.1 : ℤ) - (ab.2 : ℤ) ∈
        (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun t : ℤ => (t : ZMod q) = r) := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hab ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa only [Int.cast_sub, Int.cast_natCast] using hab.2
  have hlhs_nat :
      ∑ t ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun t : ℤ => (t : ZMod q) = r),
        fejerWeight L t =
      ((Finset.range L ×ˢ Finset.range L).filter
        (fun ab : ℕ × ℕ => (ab.1 : ZMod q) - (ab.2 : ZMod q) = r)).card := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ)) (f := fun _ => (1 : ℕ)) hmaps
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [lemma1_i_count L t]
    congr 1
    ext ab
    simp only [Finset.mem_filter]
    constructor
    · intro h
      refine ⟨⟨h.1, ?_⟩, h.2⟩
      have hcast : ((ab.1 : ZMod q) - (ab.2 : ZMod q)) = (t : ZMod q) := by
        simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast (R := ZMod q)) h.2
      rw [hcast, (Finset.mem_filter.mp ht).2]
    · intro h
      exact ⟨h.1.1, h.2⟩
  have hpair_nat :
      ((Finset.range L ×ˢ Finset.range L).filter
        (fun ab : ℕ × ℕ => (ab.1 : ZMod q) - (ab.2 : ZMod q) = r)).card =
      ∑ k : ZMod q, resCount q L k * resCount q L (k - r) := by
    have hmaps2 : ∀ ab ∈ (Finset.range L ×ˢ Finset.range L).filter
          (fun ab : ℕ × ℕ => (ab.1 : ZMod q) - (ab.2 : ZMod q) = r),
        (ab.1 : ZMod q) ∈ (Finset.univ : Finset (ZMod q)) := fun _ _ => Finset.mem_univ _
    have hfib2 := Finset.sum_fiberwise_of_maps_to
      (g := fun ab : ℕ × ℕ => (ab.1 : ZMod q)) (f := fun _ => (1 : ℕ)) hmaps2
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib2
    rw [← hfib2]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold resCount
    rw [← Finset.card_product]
    congr 1
    ext ab
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hsub⟩, hak⟩
      refine ⟨⟨ha, hak⟩, ⟨hb, ?_⟩⟩
      rw [← hak, ← hsub]
      ring
    · rintro ⟨⟨ha, hak⟩, ⟨hb, hbk⟩⟩
      refine ⟨⟨⟨ha, hb⟩, ?_⟩, hak⟩
      rw [hak, hbk]
      ring
  have hlhs :
      ∑ t ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun t : ℤ => (t : ZMod q) = r),
        (fejerWeight L t : ℝ) =
      ∑ k : ZMod q, (resCount q L k : ℝ) * (resCount q L (k - r) : ℝ) := by
    have hnat :
        ∑ t ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun t : ℤ => (t : ZMod q) = r),
          fejerWeight L t =
        ∑ k : ZMod q, resCount q L k * resCount q L (k - r) :=
      hlhs_nat.trans hpair_nat
    exact_mod_cast hnat
  rw [hlhs]
  have hcs :
      ∑ k : ZMod q, (resCount q L k : ℝ) * (resCount q L (k - r) : ℝ) ≤
      ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 := by
    have hshift :
        ∑ k : ZMod q, (resCount q L (k - r) : ℝ) ^ 2 =
        ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight r) _ _ (fun _ => rfl)
    have h2 :
        ∑ k : ZMod q, (2 * ((resCount q L k : ℝ) * (resCount q L (k - r) : ℝ))) ≤
        ∑ k : ZMod q, ((resCount q L k : ℝ) ^ 2 + (resCount q L (k - r) : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      nlinarith [sq_nonneg ((resCount q L k : ℝ) - (resCount q L (k - r) : ℝ))]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift] at h2
    linarith
  exact le_trans hcs sum_resCount_sq_le

/-- **Lemma 1(iv), second bound**: For every modulus `q ≥ 1` and `c : ℤ` invertible mod `q`,
`∑_{j ∈ (ZMod q) \ {0}} |F_L(c j / q)|^2 ≤ q^2 / 4`. -/
theorem lemma1_iv_gauss_sum {q L : ℕ} [NeZero q]
    {c : ℤ} (hc : IsUnit (c : ZMod q)) :
    ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
      ‖fejerDirichlet L (((c * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 ≤ (q : ℝ) ^ 2 / 4 := by
  have htotC :
      ((∑ j : ZMod q, ‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((q : ℝ) * ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 : ℂ) := by
    push_cast
    have hexp : ∀ j : ZMod q,
        ((‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          ZMod.stdAddChar (j * ((a : ZMod q) - (b : ZMod q))) := by
      intro j
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold fejerDirichlet
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [star_eAdd, ← eAdd_add]
      have harg : (a : ℝ) * ((j.val : ℝ) / (q : ℝ)) + -((b : ℝ) * ((j.val : ℝ) / (q : ℝ))) =
          (((j.val : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℝ) / (q : ℝ) := by
        push_cast
        ring
      rw [harg, eAdd_int_div_eq_stdAddChar]
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hsum_cast :
        ∑ j : ZMod q, ((‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ : ℂ) ^ 2) =
        ∑ j : ZMod q, ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          ZMod.stdAddChar (j * ((a : ZMod q) - (b : ZMod q))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa only [Complex.ofReal_pow] using hexp j
    rw [hsum_cast, Finset.sum_comm]
    have hswap :
        ∑ a ∈ Finset.range L, ∑ j : ZMod q, ∑ b ∈ Finset.range L,
          ZMod.stdAddChar (j * ((a : ZMod q) - (b : ZMod q))) =
        ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          ∑ j : ZMod q, ZMod.stdAddChar (j * ((a : ZMod q) - (b : ZMod q))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hdiag :
        ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
          ∑ j : ZMod q, ZMod.stdAddChar (j * ((a : ZMod q) - (b : ZMod q))) =
        (q : ℂ) * ∑ k : ZMod q, ((resCount q L k : ℂ) ^ 2) := by
      simp_rw [sum_stdAddChar_mul, sub_eq_zero]
      rw [Finset.mul_sum]
      have hpart : ∀ k : ZMod q,
          (q : ℂ) * ((resCount q L k : ℂ) ^ 2) =
          ∑ a ∈ (Finset.range L).filter (fun a : ℕ => (a : ZMod q) = k),
            ∑ b ∈ Finset.range L, if (a : ZMod q) = (b : ZMod q) then (q : ℂ) else 0 := by
        intro k
        have hinner : ∀ a ∈ (Finset.range L).filter (fun a : ℕ => (a : ZMod q) = k),
            ∑ b ∈ Finset.range L, (if (a : ZMod q) = (b : ZMod q) then (q : ℂ) else 0) =
            (resCount q L k : ℂ) * (q : ℂ) := by
          intro a ha
          rw [(Finset.mem_filter.mp ha).2]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          unfold resCount
          congr 1
          ext b
          simp [eq_comm]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        unfold resCount
        ring
      simp_rw [hpart]
      rw [Finset.sum_fiberwise_of_maps_to (g := fun a : ℕ => (a : ZMod q))
        (fun _ _ => Finset.mem_univ _)]
    rw [hdiag]
  have htot :
      ∑ j : ZMod q, ‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ ^ 2 =
      (q : ℝ) * ∑ k : ZMod q, (resCount q L k : ℝ) ^ 2 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_sum] using htotC)
  set u : (ZMod q)ˣ := hc.unit
  have hu_val : (u : ZMod q) = (c : ZMod q) := hc.unit_spec
  have hreindex :
      ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖fejerDirichlet L (((c * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 =
      ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ ^ 2 := by
    have h1 :
        ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ‖fejerDirichlet L (((c * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 =
        ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ‖fejerDirichlet L ((((u : ZMod q) * j).val : ℝ) / (q : ℝ))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 := fejerDirichlet_zmod_eq (N := q) L 0 (c * (j.val : ℤ))
      simp only [zero_add] at h0
      rw [h0, hu_val]
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h1]
    refine Finset.sum_bij (fun j _ => (u : ZMod q) * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      apply hj.1
      have hmul := congrArg (fun x => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x) h0
      have huinv : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := by
        exact_mod_cast Units.inv_mul u
      rw [← mul_assoc, huinv, one_mul, mul_zero] at hmul
      exact hmul
    · intro j₁ _ j₂ _ heq
      have hmul := congrArg (fun x => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x) heq
      have huinv : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := by
        exact_mod_cast Units.inv_mul u
      rw [← mul_assoc, ← mul_assoc, huinv, one_mul, one_mul] at hmul
      exact hmul
    · intro k hk
      rw [Finset.mem_erase] at hk
      have huinv : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        exact_mod_cast Units.mul_inv u
      refine ⟨((u⁻¹ : (ZMod q)ˣ) : ZMod q) * k, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        apply hk.1
        have hmul := congrArg (fun x => (u : ZMod q) * x) h0
        rw [← mul_assoc, huinv, one_mul, mul_zero] at hmul
        exact hmul
      · rw [← mul_assoc, huinv, one_mul]
    · intro _ _
      rfl
  rw [hreindex]
  have hsplit :
      ‖fejerDirichlet L (((0 : ZMod q).val : ℝ) / (q : ℝ))‖ ^ 2 +
        ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ ^ 2 =
      ∑ j : ZMod q, ‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ ^ 2 :=
    Finset.add_sum_erase (Finset.univ : Finset (ZMod q))
      (fun j : ZMod q => ‖fejerDirichlet L ((j.val : ℝ) / (q : ℝ))‖ ^ 2)
      (Finset.mem_univ (0 : ZMod q))
  have hzero : ‖fejerDirichlet L (((0 : ZMod q).val : ℝ) / (q : ℝ))‖ ^ 2 = (L : ℝ) ^ 2 := by
    simp [fejerDirichlet_zero]
  rw [hzero, htot, sum_resCount_sq] at hsplit
  have hR_bound : ((L % q : ℕ) : ℝ) * ((q : ℝ) - ((L % q : ℕ) : ℝ)) ≤ (q : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * ((L % q : ℕ) : ℝ) - (q : ℝ))]
  linarith

/-- **Lemma 1(iv), `Ico 1 q` version**:
`∑_{j=1}^{q-1} |F_L(c j / q)|^2 ≤ q^2 / 4`. -/
theorem lemma1_iv_gauss_sum_Ico {q L : ℕ} (hq : 2 ≤ q) {c : ℤ} (hc : IsUnit (c : ZMod q)) :
    ∑ j ∈ Finset.Ico 1 q,
      ‖fejerDirichlet L (((c * (j : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 ≤ (q : ℝ) ^ 2 / 4 := by
  have : NeZero q := ⟨by omega⟩
  have heq :
      ∑ j ∈ Finset.Ico 1 q, ‖fejerDirichlet L (((c * (j : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 =
      ∑ j ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖fejerDirichlet L (((c * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 := by
    refine Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod q)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hj.2, ZMod.val_zero] at this
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Ico] at hj₁ hj₂
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at this
    · intro k hk
      rw [Finset.mem_erase] at hk
      refine ⟨k.val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt k⟩, ZMod.natCast_zmod_val k⟩
      by_contra h0
      have hv0 : k.val = 0 := by omega
      apply hk.1
      exact ZMod.val_injective q (by simpa using hv0)
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [ZMod.val_natCast_of_lt hj.2]
  rw [heq]
  exact lemma1_iv_gauss_sum hc

/-! ### Kloosterman sums and Weil's bound -/

/-- The classical Kloosterman sum
`K(u, v; p) = ∑_{x ∈ (ZMod p)ˣ} e((u x + v x⁻¹) / p)`. -/
noncomputable def _root_.CaraianiSemigroupChallenge.kloostermanSum (p : ℕ) [NeZero p] (u v : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ,
    eAdd (((u * (x : ZMod p) + v * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)).val : ℝ) / (p : ℝ))

export CaraianiSemigroupChallenge (kloostermanSum)

theorem kloostermanSum_eq_stdAddChar {p : ℕ} [NeZero p] (u v : ZMod p) :
    kloostermanSum p u v =
      ∑ x : (ZMod p)ˣ,
        ZMod.stdAddChar (u * (x : ZMod p) + v * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
  unfold kloostermanSum
  refine Finset.sum_congr rfl fun x _ => eAdd_zmod_val_div_eq_stdAddChar _

theorem kloostermanSum_zero_zero {p : ℕ} [NeZero p] (hp : p.Prime) :
    kloostermanSum p 0 0 = ((p - 1 : ℕ) : ℂ) := by
  rw [kloostermanSum_eq_stdAddChar]
  simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]

theorem kloostermanSum_zero_right {p : ℕ} [NeZero p] (hp : p.Prime) {u : ZMod p} (hu : u ≠ 0) :
    kloostermanSum p u 0 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [kloostermanSum_eq_stdAddChar]
  have h1 :
      ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (u * (x : ZMod p) + 0 * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, ZMod.stdAddChar (u * x) := by
    simp only [zero_mul, add_zero]
    refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p)) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ heq
      exact Units.ext heq
    · intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [h1]
  have htot := Finset.add_sum_erase Finset.univ (fun x : ZMod p => ZMod.stdAddChar (u * x))
    (Finset.mem_univ 0)
  have hsum0 : ∑ x : ZMod p, ZMod.stdAddChar (u * x) = 0 := by
    have := sum_stdAddChar_mul u
    simp only [hu, ↓reduceIte] at this
    simpa only [mul_comm] using this
  rw [hsum0, mul_zero, AddChar.map_zero_eq_one] at htot
  linear_combination htot

theorem kloostermanSum_zero_left {p : ℕ} [NeZero p] (hp : p.Prime) {v : ZMod p} (hv : v ≠ 0) :
    kloostermanSum p 0 v = -1 := by
  rw [kloostermanSum_eq_stdAddChar]
  have hswap :
      ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (0 * (x : ZMod p) + v * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (v * (x : ZMod p) + 0 * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    refine Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ fun x => ?_
    simp
  rw [hswap, ← kloostermanSum_eq_stdAddChar]
  exact kloostermanSum_zero_right hp hv

/-- **Weil's bound for Kloosterman sums** (A. Weil, *PNAS* 34 (1948), 204–207), stated as an
explicit `Prop` hypothesis with zero custom axioms. -/
def _root_.CaraianiSemigroupChallenge.WeilKloostermanBound : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 2 →
    ∀ (u v : ZMod p), u ≠ 0 → v ≠ 0 →
      ‖kloostermanSum p u v‖ ≤ 2 * Real.sqrt (p : ℝ)

export CaraianiSemigroupChallenge (WeilKloostermanBound)

/-! ### Lemma 2: Twisted hyperbola count -/

/-- The error bound `E(f₁, f₂)` appearing in Lemma 2 (`report.md` §3.1). -/
noncomputable def _root_.CaraianiSemigroupChallenge.hyperbolaErr (p L₁ L₂ : ℕ) (f₁ f₂ : ℝ) : ℝ :=
  (f₁ * ((p : ℝ) * (L₂ : ℝ) - f₂) + f₂ * ((p : ℝ) * (L₁ : ℝ) - f₁) +
    2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L₁ : ℝ) - f₁) * ((p : ℝ) * (L₂ : ℝ) - f₂)) /
    (p : ℝ) ^ 2

export CaraianiSemigroupChallenge (hyperbolaErr)

/-- Fourier inversion on `ZMod p`. -/
theorem zmod_fourier_inversion {p : ℕ} [NeZero p] (W : ZMod p → ℂ) (x : ZMod p) :
    W x = ((p : ℂ)⁻¹) * ∑ h : ZMod p,
      (∑ y : ZMod p, W y * ZMod.stdAddChar (h * y)) * ZMod.stdAddChar (-(h * x)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h1 :
      ∑ h : ZMod p, (∑ y : ZMod p, W y * ZMod.stdAddChar (h * y)) * ZMod.stdAddChar (-(h * x)) =
      ∑ y : ZMod p, W y * ∑ h : ZMod p, ZMod.stdAddChar (h * (y - x)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [h1]
  simp_rw [sum_stdAddChar_mul, sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    field_simp [hp0]
  · intro y _ hyx
    simp [hyx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- **Lemma 2 (Twisted hyperbola count)** (`report.md` §3.1):
Given Weil's bound for Kloosterman sums, let `p` be an odd prime, let `L₁, L₂ ≤ p`, let `c` be
nonzero modulo `p`, and let `φᵢ(t) = aᵢ t + bᵢ` with integers `aᵢ, bᵢ` and `a₁, a₂` nonzero
modulo `p`. Then the Fejér-weighted twisted count `N` on the hyperbola
`φ₁(t₁) φ₂(t₂) ≡ c (mod p)` satisfies
`‖N - (p-1) z₁ z₂ / p²‖ ≤ E(f₁, f₂)`, where `fᵢ = ‖zᵢ‖`. -/
theorem lemma2_twisted_hyperbola (hWeil : WeilKloostermanBound)
    {p L₁ L₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hL₁ : L₁ ≤ p) (hL₂ : L₂ ≤ p)
    {c : ZMod p} (hc : c ≠ 0)
    {a₁ a₂ b₁ b₂ τ₁ τ₂ : ℤ} (ha₁ : (a₁ : ZMod p) ≠ 0) (ha₂ : (a₂ : ZMod p) ≠ 0)
    (α₁ α₂ : ℝ) :
    let S₁ := Finset.Icc (τ₁ - (L₁ : ℤ)) (τ₁ + (L₁ : ℤ))
    let S₂ := Finset.Icc (τ₂ - (L₂ : ℤ)) (τ₂ + (L₂ : ℤ))
    let w₁ : ℤ → ℂ := fun t => (fejerWeight L₁ (t - τ₁) : ℂ) * eAdd (α₁ * (t : ℝ))
    let w₂ : ℤ → ℂ := fun t => (fejerWeight L₂ (t - τ₂) : ℂ) * eAdd (α₂ * (t : ℝ))
    let z₁ := ∑ t ∈ S₁, w₁ t
    let z₂ := ∑ t ∈ S₂, w₂ t
    let N := ∑ t₁ ∈ S₁, ∑ t₂ ∈ S₂,
      if ((a₁ * t₁ + b₁ : ℤ) : ZMod p) * ((a₂ * t₂ + b₂ : ℤ) : ZMod p) = c
      then w₁ t₁ * w₂ t₂ else 0
    ‖N - ((p - 1 : ℕ) : ℂ) * z₁ * z₂ / ((p : ℂ) ^ 2)‖ ≤
      hyperbolaErr p L₁ L₂ ‖z₁‖ ‖z₂‖ := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  set S₁ := Finset.Icc (τ₁ - (L₁ : ℤ)) (τ₁ + (L₁ : ℤ))
  set S₂ := Finset.Icc (τ₂ - (L₂ : ℤ)) (τ₂ + (L₂ : ℤ))
  set w₁ : ℤ → ℂ := fun t => (fejerWeight L₁ (t - τ₁) : ℂ) * eAdd (α₁ * (t : ℝ))
  set w₂ : ℤ → ℂ := fun t => (fejerWeight L₂ (t - τ₂) : ℂ) * eAdd (α₂ * (t : ℝ))
  set z₁ := ∑ t ∈ S₁, w₁ t
  set z₂ := ∑ t ∈ S₂, w₂ t
  set W₁ : ZMod p → ℂ := fun x =>
    ∑ t ∈ S₁, if ((a₁ * t + b₁ : ℤ) : ZMod p) = x then w₁ t else 0
  set W₂ : ZMod p → ℂ := fun x =>
    ∑ t ∈ S₂, if ((a₂ * t + b₂ : ℤ) : ZMod p) = x then w₂ t else 0
  set What₁ : ZMod p → ℂ := fun h => ∑ x : ZMod p, W₁ x * ZMod.stdAddChar (h * x)
  set What₂ : ZMod p → ℂ := fun h => ∑ x : ZMod p, W₂ x * ZMod.stdAddChar (h * x)
  have hWhat_eq : ∀ (L : ℕ) (a b τ : ℤ) (α : ℝ) (h : ZMod p),
      (∑ x : ZMod p,
        (∑ t ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)),
          if ((a * t + b : ℤ) : ZMod p) = x then
            (fejerWeight L (t - τ) : ℂ) * eAdd (α * (t : ℝ)) else 0) *
          ZMod.stdAddChar (h * x)) =
      ∑ t ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)),
        ((fejerWeight L (t - τ) : ℂ) * eAdd (α * (t : ℝ))) *
          ZMod.stdAddChar (h * ((a * t + b : ℤ) : ZMod p)) := by
    intro L a b τ α h
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hWhat₁_0 : What₁ 0 = z₁ := by
    dsimp only [What₁, W₁]
    rw [hWhat_eq]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    rfl
  have hWhat₂_0 : What₂ 0 = z₂ := by
    dsimp only [What₂, W₂]
    rw [hWhat_eq]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    rfl
  -- Norm of `What_i h` via shift `s = t - τ` and Lemma 1(ii).
  have hWhat_norm : ∀ (L : ℕ) (a b τ : ℤ) (α : ℝ) (h : ZMod p),
      ‖∑ t ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)),
        ((fejerWeight L (t - τ) : ℂ) * eAdd (α * (t : ℝ))) *
          ZMod.stdAddChar (h * ((a * t + b : ℤ) : ZMod p))‖ =
      ‖fejerDirichlet L (α + ((a * (h.val : ℤ) : ℤ) : ℝ) / (p : ℝ))‖ ^ 2 := by
    intro L a b τ α h
    have hshift :
        ∑ t ∈ Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ)),
          ((fejerWeight L (t - τ) : ℂ) * eAdd (α * (t : ℝ))) *
            ZMod.stdAddChar (h * ((a * t + b : ℤ) : ZMod p)) =
        (eAdd (α * (τ : ℝ)) * ZMod.stdAddChar (h * ((a * τ + b : ℤ) : ZMod p))) *
          ∑ s ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (fejerWeight L s : ℂ) * eAdd ((s : ℝ) * (α + ((a * (h.val : ℤ) : ℤ) : ℝ) / (p : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t - τ) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Icc] at ht ⊢
        omega
      · intro t₁ _ t₂ _ heq
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        refine ⟨s + τ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · intro t _
        set s := t - τ
        have ht : t = s + τ := by omega
        have hmul_e : eAdd (α * (t : ℝ)) = eAdd (α * (τ : ℝ)) * eAdd ((s : ℝ) * α) := by
          rw [ht, ← eAdd_add]
          congr 1
          push_cast
          ring
        have hmul_std : ZMod.stdAddChar (h * ((a * t + b : ℤ) : ZMod p)) =
            ZMod.stdAddChar (h * ((a * τ + b : ℤ) : ZMod p)) *
              eAdd ((s : ℝ) * (((a * (h.val : ℤ) : ℤ) : ℝ) / (p : ℝ))) := by
          have hz : h * ((a * t + b : ℤ) : ZMod p) =
              h * ((a * τ + b : ℤ) : ZMod p) + ((s * (a * (h.val : ℤ)) : ℤ) : ZMod p) := by
            rw [ht]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            ring
          rw [hz, AddChar.map_add_eq_mul, ← eAdd_int_div_eq_stdAddChar]
          congr 2
          push_cast
          ring
        rw [hmul_e, hmul_std, mul_add, eAdd_add]
        ring
    rw [hshift, lemma1_ii_fourier, norm_mul, norm_mul, norm_eAdd, norm_stdAddChar, one_mul,
      one_mul, Complex.norm_of_nonneg (sq_nonneg _)]
  have hsum_norm₁ : ∑ h : ZMod p, ‖What₁ h‖ = (p : ℝ) * (L₁ : ℝ) := by
    have hterm : ∀ h : ZMod p,
        ‖What₁ h‖ = ‖fejerDirichlet L₁ (α₁ + ((a₁ * (h.val : ℤ) : ℤ) : ℝ) / (p : ℝ))‖ ^ 2 := by
      intro h
      dsimp only [What₁, W₁]
      rw [hWhat_eq]
      exact hWhat_norm L₁ a₁ b₁ τ₁ α₁ h
    simp_rw [hterm]
    exact lemma1_iii_parseval_zmod hL₁ α₁ (Ne.isUnit ha₁)
  have hsum_norm₂ : ∑ h : ZMod p, ‖What₂ h‖ = (p : ℝ) * (L₂ : ℝ) := by
    have hterm : ∀ h : ZMod p,
        ‖What₂ h‖ = ‖fejerDirichlet L₂ (α₂ + ((a₂ * (h.val : ℤ) : ℤ) : ℝ) / (p : ℝ))‖ ^ 2 := by
      intro h
      dsimp only [What₂, W₂]
      rw [hWhat_eq]
      exact hWhat_norm L₂ a₂ b₂ τ₂ α₂ h
    simp_rw [hterm]
    exact lemma1_iii_parseval_zmod hL₂ α₂ (Ne.isUnit ha₂)
  have herase₁ : ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖What₁ h‖ =
      (p : ℝ) * (L₁ : ℝ) - ‖z₁‖ := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun h : ZMod p => ‖What₁ h‖) (Finset.mem_univ 0)
    rw [hWhat₁_0, hsum_norm₁] at hsplit
    linarith
  have herase₂ : ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖What₂ h‖ =
      (p : ℝ) * (L₂ : ℝ) - ‖z₂‖ := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun h : ZMod p => ‖What₂ h‖) (Finset.mem_univ 0)
    rw [hWhat₂_0, hsum_norm₂] at hsplit
    linarith
  -- Express `N` via `W₁`, `W₂` and Kloosterman sums.
  have hN_W :
      (∑ t₁ ∈ S₁, ∑ t₂ ∈ S₂,
        if ((a₁ * t₁ + b₁ : ℤ) : ZMod p) * ((a₂ * t₂ + b₂ : ℤ) : ZMod p) = c
        then w₁ t₁ * w₂ t₂ else 0) =
      ∑ x : (ZMod p)ˣ, W₁ (x : ZMod p) * W₂ (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    have h1 :
        ∑ x : (ZMod p)ˣ, W₁ (x : ZMod p) * W₂ (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
        ∑ t₁ ∈ S₁, ∑ t₂ ∈ S₂,
          ∑ x : (ZMod p)ˣ,
            if ((a₁ * t₁ + b₁ : ℤ) : ZMod p) = (x : ZMod p) ∧
               ((a₂ * t₂ + b₂ : ℤ) : ZMod p) = c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)
            then w₁ t₁ * w₂ t₂ else 0 := by
      have hmulW : ∀ x : (ZMod p)ˣ,
          W₁ (x : ZMod p) * W₂ (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
          ∑ t₁ ∈ S₁, ∑ t₂ ∈ S₂,
            if ((a₁ * t₁ + b₁ : ℤ) : ZMod p) = (x : ZMod p) ∧
               ((a₂ * t₂ + b₂ : ℤ) : ZMod p) = c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)
            then w₁ t₁ * w₂ t₂ else 0 := by
        intro x
        dsimp only [W₁, W₂]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
        by_cases h1 : ((a₁ * t₁ + b₁ : ℤ) : ZMod p) = (x : ZMod p) <;>
          by_cases h2 : ((a₂ * t₂ + b₂ : ℤ) : ZMod p) = c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
      simp_rw [hmulW]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    set y₁ : ZMod p := ((a₁ * t₁ + b₁ : ℤ) : ZMod p)
    set y₂ : ZMod p := ((a₂ * t₂ + b₂ : ℤ) : ZMod p)
    by_cases hprod : y₁ * y₂ = c
    · simp only [hprod, ↓reduceIte]
      have hy₁0 : y₁ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hprod
        exact hc hprod.symm
      set u : (ZMod p)ˣ := Units.mk0 y₁ hy₁0
      rw [Finset.sum_eq_single u]
      · have hy₂ : y₂ = c * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
          rw [← hprod]
          have hu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
            exact_mod_cast Units.mul_inv u
          calc
            y₂ = y₂ * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by rw [hu, mul_one]
            _ = (y₁ * y₂) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
              change y₂ * (y₁ * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) = _
              ring
        have hu1 : y₁ = (u : ZMod p) := rfl
        simp only [hu1, hy₂, and_self, ↓reduceIte]
      · intro x _ hxu
        have hnot : ¬ (y₁ = (x : ZMod p) ∧ y₂ = c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
          rintro ⟨hx1, _⟩
          exact hxu (Units.ext hx1.symm)
        simp only [hnot, ↓reduceIte]
      · intro hu'
        exact absurd (Finset.mem_univ u) hu'
    · simp only [hprod, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ (y₁ = (x : ZMod p) ∧ y₂ = c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
        rintro ⟨hx1, hx2⟩
        apply hprod
        rw [hx1, hx2]
        have hxinv : (x : ZMod p) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          exact_mod_cast Units.mul_inv x
        calc
          (x : ZMod p) * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))
            = c * ((x : ZMod p) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
          _ = c := by rw [hxinv, mul_one]
      simp only [hnot, ↓reduceIte]
  -- Substitute Fourier inversion for `W₁` and `W₂`.
  have hN_K :
      (∑ x : (ZMod p)ˣ, W₁ (x : ZMod p) * W₂ (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      ((p : ℂ) ^ 2)⁻¹ *
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          What₁ h₁ * What₂ h₂ * kloostermanSum p (-h₁) (-(c * h₂)) := by
    have hinv_prod : ∀ x : (ZMod p)ˣ,
        W₁ (x : ZMod p) * W₂ (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
        ((p : ℂ) ^ 2)⁻¹ *
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            What₁ h₁ * What₂ h₂ *
              ZMod.stdAddChar ((-h₁) * (x : ZMod p) + (-(c * h₂)) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      intro x
      conv_lhs =>
        rw [zmod_fourier_inversion W₁ (x : ZMod p),
          zmod_fourier_inversion W₂ (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))]
      change ((p : ℂ)⁻¹ * ∑ h₁ : ZMod p, What₁ h₁ * ZMod.stdAddChar (-(h₁ * (x : ZMod p)))) *
        ((p : ℂ)⁻¹ * ∑ h₂ : ZMod p, What₂ h₂ *
          ZMod.stdAddChar (-(h₂ * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))))) = _
      have hsq : ((p : ℂ)⁻¹) * ((p : ℂ)⁻¹) = ((p : ℂ) ^ 2)⁻¹ := by
        rw [sq, mul_inv]
      calc
        ((p : ℂ)⁻¹ * ∑ h₁ : ZMod p, What₁ h₁ * ZMod.stdAddChar (-(h₁ * (x : ZMod p)))) *
          ((p : ℂ)⁻¹ * ∑ h₂ : ZMod p, What₂ h₂ *
            ZMod.stdAddChar (-(h₂ * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)))))
          = ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) *
              ((∑ h₁ : ZMod p, What₁ h₁ * ZMod.stdAddChar (-(h₁ * (x : ZMod p)))) *
               (∑ h₂ : ZMod p, What₂ h₂ *
                ZMod.stdAddChar (-(h₂ * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)))))) := by ring
        _ = ((p : ℂ) ^ 2)⁻¹ *
              ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
                What₁ h₁ * What₂ h₂ *
                  ZMod.stdAddChar ((-h₁) * (x : ZMod p) +
                    (-(c * h₂)) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
            rw [hsq, Finset.sum_mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
            rw [AddChar.map_add_eq_mul]
            have ha1 : (-h₁) * (x : ZMod p) = -(h₁ * (x : ZMod p)) := by ring
            have ha2 : (-(c * h₂)) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) =
                -(h₂ * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) := by ring
            rw [ha1, ha2]
            ring
    simp_rw [hinv_prod]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [← Finset.mul_sum, kloostermanSum_eq_stdAddChar]
  -- Split off `(h₁, h₂) = (0, 0)` and bound the three error blocks.
  set T : ZMod p → ZMod p → ℂ :=
    fun h₁ h₂ => What₁ h₁ * What₂ h₂ * kloostermanSum p (-h₁) (-(c * h₂))
  have hsplit_all :
      (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, T h₁ h₂) =
      T 0 0 +
        (∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂) +
        (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0) +
        (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂) := by
    have hs1 := (Finset.add_sum_erase Finset.univ (fun h₁ : ZMod p => ∑ h₂ : ZMod p, T h₁ h₂)
      (Finset.mem_univ 0)).symm
    have hs2 := (Finset.add_sum_erase Finset.univ (fun h₂ : ZMod p => T 0 h₂)
      (Finset.mem_univ 0)).symm
    have hs3 : ∀ h₁ : ZMod p,
        (∑ h₂ : ZMod p, T h₁ h₂) =
        T h₁ 0 + ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂ :=
      fun h₁ => (Finset.add_sum_erase Finset.univ (fun h₂ : ZMod p => T h₁ h₂)
        (Finset.mem_univ 0)).symm
    rw [hs1, hs2]
    simp_rw [hs3, Finset.sum_add_distrib]
    ring
  have hT00 : T 0 0 = ((p - 1 : ℕ) : ℂ) * z₁ * z₂ := by
    dsimp only [T]
    rw [hWhat₁_0, hWhat₂_0, neg_zero, mul_zero, neg_zero, kloostermanSum_zero_zero hp]
    ring
  rw [hN_W, hN_K, hsplit_all, hT00]
  have hdiff :
      ((p : ℂ) ^ 2)⁻¹ *
        (((p - 1 : ℕ) : ℂ) * z₁ * z₂ +
          (∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂) +
          (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0) +
          (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂)) -
        ((p - 1 : ℕ) : ℂ) * z₁ * z₂ / ((p : ℂ) ^ 2) =
      ((p : ℂ) ^ 2)⁻¹ *
        ((∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂) +
         (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0) +
         (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
           ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂)) := by
    rw [div_eq_inv_mul]
    ring
  rw [hdiff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hb1 : ‖∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂‖ ≤
      ‖z₁‖ * ((p : ℝ) * (L₂ : ℝ) - ‖z₂‖) := by
    calc
      ‖∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂‖
        ≤ ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖T 0 h₂‖ := norm_sum_le _ _
      _ = ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖z₁‖ * ‖What₂ h₂‖ := by
          refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
          have hh₂0 : h₂ ≠ 0 := (Finset.mem_erase.mp hh₂).1
          have hch₂ : -(c * h₂) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc hh₂0)
          dsimp only [T]
          rw [hWhat₁_0, neg_zero, kloostermanSum_zero_left hp hch₂, norm_mul, norm_mul,
            norm_neg, norm_one, mul_one]
      _ = ‖z₁‖ * ((p : ℝ) * (L₂ : ℝ) - ‖z₂‖) := by
          rw [← Finset.mul_sum, herase₂]
  have hb2 : ‖∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0‖ ≤
      ‖z₂‖ * ((p : ℝ) * (L₁ : ℝ) - ‖z₁‖) := by
    calc
      ‖∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0‖
        ≤ ∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖T h₁ 0‖ := norm_sum_le _ _
      _ = ∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖z₂‖ * ‖What₁ h₁‖ := by
          refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
          have hh₁0 : h₁ ≠ 0 := (Finset.mem_erase.mp hh₁).1
          have hneg : -h₁ ≠ 0 := neg_ne_zero.mpr hh₁0
          dsimp only [T]
          rw [hWhat₂_0, mul_zero, neg_zero, kloostermanSum_zero_right hp hneg, norm_mul,
            norm_mul, norm_neg, norm_one, mul_one, mul_comm]
      _ = ‖z₂‖ * ((p : ℝ) * (L₁ : ℝ) - ‖z₁‖) := by
          rw [← Finset.mul_sum, herase₁]
  have hb3 :
      ‖∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂‖ ≤
      2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L₁ : ℝ) - ‖z₁‖) * ((p : ℝ) * (L₂ : ℝ) - ‖z₂‖) := by
    calc
      ‖∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂‖
        ≤ ∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂‖ := norm_sum_le _ _
      _ ≤ ∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖T h₁ h₂‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
              ‖What₁ h₁‖ * ‖What₂ h₂‖ * (2 * Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => ?_
          have hh₁0 : h₁ ≠ 0 := (Finset.mem_erase.mp hh₁).1
          have hh₂0 : h₂ ≠ 0 := (Finset.mem_erase.mp hh₂).1
          dsimp only [T]
          rw [norm_mul, norm_mul]
          have hK := hWeil p hp hp2 (-h₁) (-(c * h₂))
            (neg_ne_zero.mpr hh₁0) (neg_ne_zero.mpr (mul_ne_zero hc hh₂0))
          exact mul_le_mul_of_nonneg_left hK (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            (‖What₁ h₁‖ * (2 * Real.sqrt (p : ℝ))) *
              ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖What₂ h₂‖ := by
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₂ _ => by ring
      _ = 2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L₁ : ℝ) - ‖z₁‖) * ((p : ℝ) * (L₂ : ℝ) - ‖z₂‖) := by
          rw [herase₂, ← Finset.sum_mul, ← Finset.sum_mul, herase₁]
          ring
  have htri :
      ‖(∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂) +
       (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0) +
       (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
         ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂)‖ ≤
      ‖z₁‖ * ((p : ℝ) * (L₂ : ℝ) - ‖z₂‖) + ‖z₂‖ * ((p : ℝ) * (L₁ : ℝ) - ‖z₁‖) +
        2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L₁ : ℝ) - ‖z₁‖) * ((p : ℝ) * (L₂ : ℝ) - ‖z₂‖) := by
    have h1 := norm_add_le
      ((∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂) +
       (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0))
      (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ h₂)
    have h2 := norm_add_le
      (∑ h₂ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T 0 h₂)
      (∑ h₁ ∈ (Finset.univ : Finset (ZMod p)).erase 0, T h₁ 0)
    linarith
  unfold hyperbolaErr
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left htri (by positivity)

/-! ### An evaluation of `hyperbolaErr` and three upper bounds for it (`report.md` §3.1) -/

theorem hyperbolaErr_LL_eq {p L : ℕ} (hp : 0 < p) :
    hyperbolaErr p L L ((L : ℝ) ^ 2) ((L : ℝ) ^ 2) =
      2 * (L : ℝ) ^ 3 * (1 - (L : ℝ) / (p : ℝ)) / (p : ℝ) +
      2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - (L : ℝ) / (p : ℝ)) ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  unfold hyperbolaErr
  field_simp [hp0]
  ring

theorem hyperbolaErr_fL_le {p L : ℕ} (hp : 0 < p) (hLp : L ≤ p)
    {f : ℝ} (hf0 : 0 ≤ f) :
    hyperbolaErr p L L f ((L : ℝ) ^ 2) ≤
      (L : ℝ) ^ 3 / (p : ℝ) + f * (L : ℝ) / (p : ℝ) +
      2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - (L : ℝ) / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hLpR : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLp
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
  have h1 : (p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2 = (L : ℝ) * ((p : ℝ) - (L : ℝ)) := by ring
  have hsub : 0 ≤ (p : ℝ) - (L : ℝ) := by linarith
  have hsqrt : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hnum :
      f * ((p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2) + (L : ℝ) ^ 2 * ((p : ℝ) * (L : ℝ) - f) +
        2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ) - f) * ((p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2) ≤
      (p : ℝ) * (L : ℝ) ^ 3 + f * (p : ℝ) * (L : ℝ) +
        2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ)) * ((p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2) := by
    have hnonneg1 : 0 ≤ f * (L : ℝ) ^ 2 := by positivity
    have hnonneg2 : 0 ≤ 2 * Real.sqrt (p : ℝ) * f * ((p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2) := by
      rw [h1]
      positivity
    nlinarith
  unfold hyperbolaErr
  calc
    (f * ((p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2) + (L : ℝ) ^ 2 * ((p : ℝ) * (L : ℝ) - f) +
      2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ) - f) * ((p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2)) /
        (p : ℝ) ^ 2
      ≤ ((p : ℝ) * (L : ℝ) ^ 3 + f * (p : ℝ) * (L : ℝ) +
          2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ)) * ((p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2)) /
          (p : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = (L : ℝ) ^ 3 / (p : ℝ) + f * (L : ℝ) / (p : ℝ) +
        2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - (L : ℝ) / (p : ℝ)) := by
        field_simp [hp0]

theorem hyperbolaErr_Lf_le {p L : ℕ} (hp : 0 < p) (hLp : L ≤ p)
    {f : ℝ} (hf0 : 0 ≤ f) :
    hyperbolaErr p L L ((L : ℝ) ^ 2) f ≤
      (L : ℝ) ^ 3 / (p : ℝ) + f * (L : ℝ) / (p : ℝ) +
      2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - (L : ℝ) / (p : ℝ)) := by
  have hsymm : hyperbolaErr p L L ((L : ℝ) ^ 2) f = hyperbolaErr p L L f ((L : ℝ) ^ 2) := by
    unfold hyperbolaErr
    ring
  rw [hsymm]
  exact hyperbolaErr_fL_le hp hLp hf0

theorem hyperbolaErr_ff_le {p L : ℕ} (hp : 0 < p)
    {f₁ f₂ : ℝ} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₁L : f₁ ≤ (p : ℝ) * (L : ℝ))
    (hf₂L : f₂ ≤ (p : ℝ) * (L : ℝ)) :
    hyperbolaErr p L L f₁ f₂ ≤
      (f₁ + f₂) * (L : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hsqrt : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hsub1 : 0 ≤ (p : ℝ) * (L : ℝ) - f₁ := by linarith
  have hsub2 : 0 ≤ (p : ℝ) * (L : ℝ) - f₂ := by linarith
  have hprod_le : ((p : ℝ) * (L : ℝ) - f₁) * ((p : ℝ) * (L : ℝ) - f₂) ≤
      ((p : ℝ) * (L : ℝ)) * ((p : ℝ) * (L : ℝ)) := by
    nlinarith
  have hnum :
      f₁ * ((p : ℝ) * (L : ℝ) - f₂) + f₂ * ((p : ℝ) * (L : ℝ) - f₁) +
        2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ) - f₁) * ((p : ℝ) * (L : ℝ) - f₂) ≤
      (f₁ + f₂) * ((p : ℝ) * (L : ℝ)) +
        2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ)) ^ 2 := by
    have h12 : 0 ≤ f₁ * f₂ := mul_nonneg hf₁ hf₂
    have h3 : 2 * Real.sqrt (p : ℝ) * (((p : ℝ) * (L : ℝ) - f₁) * ((p : ℝ) * (L : ℝ) - f₂)) ≤
        2 * Real.sqrt (p : ℝ) * (((p : ℝ) * (L : ℝ)) * ((p : ℝ) * (L : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    linarith [show 2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ) - f₁) * ((p : ℝ) * (L : ℝ) - f₂) =
        2 * Real.sqrt (p : ℝ) * (((p : ℝ) * (L : ℝ) - f₁) * ((p : ℝ) * (L : ℝ) - f₂)) by ring,
      show 2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ)) ^ 2 =
        2 * Real.sqrt (p : ℝ) * (((p : ℝ) * (L : ℝ)) * ((p : ℝ) * (L : ℝ))) by ring]
  unfold hyperbolaErr
  calc
    (f₁ * ((p : ℝ) * (L : ℝ) - f₂) + f₂ * ((p : ℝ) * (L : ℝ) - f₁) +
      2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ) - f₁) * ((p : ℝ) * (L : ℝ) - f₂)) / (p : ℝ) ^ 2
      ≤ ((f₁ + f₂) * ((p : ℝ) * (L : ℝ)) + 2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L : ℝ)) ^ 2) /
          (p : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (f₁ + f₂) * (L : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 := by
        field_simp [hp0]

/-- **Lemma 1 (Fejér weights, all four parts bundled)** (paper Lemma 11 `lem:fejer`):
for every `L : ℕ`, (i) `Λ_L(t)` counts difference pairs `(a, b) ∈ [0, L-1]^2` with `a - b = t`
and sums to `L²`; (ii) `∑_t Λ_L(t) e(t θ) = |F_L(θ)|²`; (iii) for every `p ≥ 1` with `L ≤ p`
and every `α : ℝ`, `∑_{h=0}^{p-1} |F_L(α + h/p)|² = p L`; and (iv) for every modulus `q ≥ 2`,
every residue `r : ZMod q`, and every `c : ℤ` invertible mod `q`,
`∑_{t ≡ r (mod q)} Λ_L(t) ≤ L²/q + q/4` and `∑_{j=1}^{q-1} |F_L(c j / q)|² ≤ q²/4`. -/
theorem lemma1_fejer_all (L : ℕ) :
    (∀ t : ℤ, fejerWeight L t =
      ((Finset.range L ×ˢ Finset.range L).filter (fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = t)).card) ∧
    (∑ t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), fejerWeight L t = L ^ 2) ∧
    (∀ θ : ℝ, ∑ t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (fejerWeight L t : ℂ) * eAdd ((t : ℝ) * θ) =
      ((‖fejerDirichlet L θ‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ (p : ℕ) (_ : 0 < p), L ≤ p → ∀ α : ℝ,
      ∑ h ∈ Finset.range p, ‖fejerDirichlet L (α + (h : ℝ) / (p : ℝ))‖ ^ 2 = (p : ℝ) * (L : ℝ)) ∧
    (∀ (q : ℕ) (_ : 2 ≤ q),
      (∀ r : ZMod q, ∑ t ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun t : ℤ => (t : ZMod q) = r),
        (fejerWeight L t : ℝ) ≤ (L : ℝ) ^ 2 / (q : ℝ) + (q : ℝ) / 4) ∧
      (∀ (c : ℤ), IsUnit (c : ZMod q) →
        ∑ j ∈ Finset.Ico 1 q,
          ‖fejerDirichlet L (((c * (j : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 ≤ (q : ℝ) ^ 2 / 4)) :=
  ⟨fun t => lemma1_i_count L t,
   lemma1_i_sum L,
   fun θ => lemma1_ii_fourier L θ,
   fun _ hp hLp α => lemma1_iii_parseval hp hLp α,
   fun _ hq => ⟨fun r => lemma1_iv_congruence hq r, fun _ hc => lemma1_iv_gauss_sum_Ico hq hc⟩⟩

end CaraianiSemigroup
