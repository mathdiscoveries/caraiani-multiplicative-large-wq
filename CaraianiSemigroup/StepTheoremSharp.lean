/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.Defs
public import CaraianiSemigroup.FejerKloosterman
public import CaraianiSemigroup.CompositeKloosterman
public import CaraianiSemigroup.StepBounds
public import CaraianiSemigroup.StepTheorem

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpened Composite-Modulus Step Theorem (`8×` Smaller Leading Coefficient)

Replaces the single-residue I-step threshold `(16 q² + 1)² = 256 q⁴ + O(q²)` with the sharpened
composite-modulus I-step threshold `(R_I^*(q))²`, where
`R_I^*(q) = ⌊√(32 q⁴)⌋ + ⌊√(64 q³)⌋ + 2`. The combined threshold is then
`P^*(q) = max((64q + 1)², (R_I^*(q))²) = 32 q⁴ + O(q^{7/2})`, so its leading coefficient falls
from `256` to `32`. At `q = 3` both combined thresholds are `(64 · 3 + 1)² = 37,249`, because
the P-step term is the larger one.

The sharpened I-step sums simultaneously over all residue classes modulo `q` via the difference
`G_I^* = N_{pq} - N_{pq²}` and applies `CompositeKloosterman.lean` together with
`lemma2_twisted_hyperbola`. It assumes `WeilKloostermanBound` and applies it only at the prime `p`.
The estimates at `q` and `q²` are elementary, and positivity is proved directly.
-/

@[expose] public section

namespace CaraianiSemigroup

open Finset Complex
open scoped Real

/-! ### Exact Indicator Identity for `q ∣ (2uv - 1)` and `q² ∤ (2uv - 1)` -/

/-- Exact Fourier expansion of `[q ∣ 2uv - 1 ∧ ¬ q² ∣ 2uv - 1]` combining the `q ∣ a, q ∣ b`
sub-sum of modulus `q²` directly with the modulus-`q` sum (producing the factor `1 - 1/q`),
while the cross terms (`q ∣ a, q ∤ b` and `q ∤ a, q ∣ b`) vanish identically. -/
theorem indicator_q_not_q2_fourier {q : ℕ} (hq : q.Prime) (hqodd : Odd q) (u v : ℤ) :
    have : NeZero q := ⟨hq.ne_zero⟩
    have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
    let h2q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr
      (Nat.coprime_two_left.mpr hqodd)
    let inv2q : ZMod q := ((h2q.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
    let h2q2 : IsUnit (2 : ZMod (q ^ 2)) := (ZMod.isUnit_iff_coprime 2 (q ^ 2)).mpr
      (Nat.coprime_two_left.mpr (hqodd.pow))
    let inv2q2 : ZMod (q ^ 2) := ((h2q2.unit⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))
    let proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
    ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
      (∑ a : ZMod q, ∑ b : ZMod q,
        kloostermanSum q (-a) (-(b * inv2q)) *
          eAdd ((((a.val : ℤ) * u + (b.val : ℤ) * v : ℤ) : ℝ) / (q : ℝ))) -
    ((q : ℂ) ^ 4)⁻¹ *
      (∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun a => proj a ≠ 0),
        ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b ≠ 0),
          kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
            eAdd ((((a.val : ℤ) * u + (b.val : ℤ) * v : ℤ) : ℝ) / ((q ^ 2 : ℕ) : ℝ))) =
    if (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
       (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
    then (1 : ℂ) else 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  dsimp only
  set h2q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr
    (Nat.coprime_two_left.mpr hqodd)
  set inv2q : ZMod q := ((h2q.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
  set h2q2 : IsUnit (2 : ZMod (q ^ 2)) := (ZMod.isUnit_iff_coprime 2 (q ^ 2)).mpr
    (Nat.coprime_two_left.mpr (hqodd.pow))
  set inv2q2 : ZMod (q ^ 2) := ((h2q2.unit⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))
  have : Fact q.Prime := ⟨hq⟩
  set proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
  have h1 := kloostermanSum_indicator_mod (M := q) hqodd u v
  have h2 := kloostermanSum_indicator_mod (M := q ^ 2) hqodd.pow u v
  dsimp only at h1 h2
  -- First check the RHS equals `(if cond_q then 1 else 0) - (if cond_q2 then 1 else 0)`.
  have hrhs_diff :
      (if (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
          (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
       then (1 : ℂ) else 0) =
      (if (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 then (1 : ℂ) else 0) -
      (if (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) = 1 then (1 : ℂ) else 0) := by
    by_cases hq2 : (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) = 1
    · have hq1 : (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 := by
        have := congrArg proj hq2
        simp only [map_mul, map_ofNat, map_intCast, map_one] at this
        exact this
      simp [hq1, hq2]
    · by_cases hq1 : (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 <;> simp [hq1, hq2]
  rw [hrhs_diff, ← h1, ← h2]
  -- Split the `ZMod (q^2)` double sum into `proj a = 0 ∧ proj b = 0` and `proj a ≠ 0 ∧ proj b ≠ 0`
  -- (the two cross blocks vanish by `kloostermanSum_sq_eq_zero_of_dvd_left/right`).
  set F : ZMod (q ^ 2) → ZMod (q ^ 2) → ℂ := fun a b =>
    kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
      eAdd ((((a.val : ℤ) * u + (b.val : ℤ) * v : ℤ) : ℝ) / ((q ^ 2 : ℕ) : ℝ))
  have hproj_inv2 : proj inv2q2 = inv2q := by
    have h2m : (2 : ZMod q) * proj inv2q2 = 1 := by
      have h2m2 : (2 : ZMod (q ^ 2)) * inv2q2 = 1 := by
        have : (2 : ZMod (q ^ 2)) = (h2q2.unit : ZMod (q ^ 2)) := h2q2.unit_spec.symm
        rw [this]; exact_mod_cast Units.mul_inv h2q2.unit
      have := congrArg proj h2m2
      simp only [map_mul, map_ofNat, map_one] at this
      exact this
    have hinv2q_mul : inv2q * (2 : ZMod q) = 1 := by
      have : (2 : ZMod q) = (h2q.unit : ZMod q) := h2q.unit_spec.symm
      rw [this]; exact_mod_cast Units.inv_mul h2q.unit
    calc proj inv2q2 = (inv2q * (2 : ZMod q)) * proj inv2q2 := by rw [hinv2q_mul, one_mul]
      _ = inv2q * ((2 : ZMod q) * proj inv2q2) := by ring
      _ = inv2q := by rw [h2m, mul_one]
  have hproj_inv2_ne : proj inv2q2 ≠ 0 := by
    rw [hproj_inv2]; exact Units.ne_zero h2q.unit⁻¹
  have hcross1 : ∀ a b : ZMod (q ^ 2), proj a = 0 → proj b ≠ 0 → F a b = 0 := by
    intro a b ha hb
    dsimp only [F]
    have hK0 : kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) = 0 :=
      kloostermanSum_sq_eq_zero_of_dvd_left hq
        (by simp only [map_neg, neg_eq_zero]; exact ha)
        (by
          simp only [map_neg, map_mul, neg_ne_zero]
          exact mul_ne_zero hb hproj_inv2_ne)
    rw [hK0, zero_mul]
  have hcross2 : ∀ a b : ZMod (q ^ 2), proj a ≠ 0 → proj b = 0 → F a b = 0 := by
    intro a b ha hb
    dsimp only [F]
    have hK0 : kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) = 0 :=
      kloostermanSum_sq_eq_zero_of_dvd_right hq
        (by simp only [map_neg, neg_ne_zero]; exact ha)
        (by simp only [map_neg, map_mul, neg_eq_zero, mul_eq_zero]; exact Or.inl hb)
    rw [hK0, zero_mul]
  have hsplit_q2 :
      ∑ a : ZMod (q ^ 2), ∑ b : ZMod (q ^ 2), F a b =
      (∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun a => proj a = 0),
        ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b = 0), F a b) +
      (∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun a => proj a ≠ 0),
        ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b ≠ 0), F a b) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (q ^ 2)))
      (fun a => proj a = 0)]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (q ^ 2)))
        (fun b => proj b = 0)]
      have h0 : ∑ b ∈ Finset.univ.filter (fun b => ¬ proj b = 0), F a b = 0 :=
        Finset.sum_eq_zero fun b hb => hcross1 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      rw [h0, add_zero]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (q ^ 2)))
        (fun b => proj b = 0)]
      have h0 : ∑ b ∈ Finset.univ.filter (fun b => proj b = 0), F a b = 0 :=
        Finset.sum_eq_zero fun b hb => hcross2 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      rw [h0, zero_add]
  -- Evaluate the `proj a = 0, proj b = 0` block via `a = q a'`, `b = q b'`.
  have hzero_block :
      ∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun a => proj a = 0),
        ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b = 0), F a b =
      (q : ℂ) * ∑ a' : ZMod q, ∑ b' : ZMod q,
        kloostermanSum q (-a') (-(b' * inv2q)) *
          eAdd ((((a'.val : ℤ) * u + (b'.val : ℤ) * v : ℤ) : ℝ) / (q : ℝ)) := by
    have hbij_q : ∀ (g : ZMod (q ^ 2) → ℂ),
        ∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun a => proj a = 0), g a =
        ∑ a' : ZMod q, g ((q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2))) := by
      intro g
      symm
      refine Finset.sum_bij (fun (a' : ZMod q) _ => (q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2)))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a' _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [proj]⟩
      · intro a₁ _ a₂ _ heq
        have h1lt : q * a₁.val < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a₁) hq.pos
        have h2lt : q * a₂.val < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a₂) hq.pos
        have hnat : ((q * a₁.val : ℕ) : ZMod (q ^ 2)) = ((q * a₂.val : ℕ) : ZMod (q ^ 2)) := by
          push_cast; exact heq
        have hmod : (q * a₁.val) % (q ^ 2) = (q * a₂.val) % (q ^ 2) := by
          rw [← ZMod.val_natCast (n := q ^ 2), ← ZMod.val_natCast (n := q ^ 2)]
          exact congrArg ZMod.val hnat
        rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
        exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left hq.pos hmod)
      · intro a ha
        have ha0 : a.val % q = 0 := by
          have hcast : (proj a).val = a.val % q := by
            have h1 : proj a = ((a.val : ℕ) : ZMod q) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val a]
              exact map_natCast proj a.val
            rw [h1, ZMod.val_natCast]
          rw [← hcast, (Finset.mem_filter.mp ha).2, ZMod.val_zero]
        have hdiv_lt : a.val / q < q := by
          have hlt : a.val < q * q := by simpa only [sq] using ZMod.val_lt a
          exact Nat.div_lt_of_lt_mul hlt
        refine ⟨((a.val / q : ℕ) : ZMod q), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hdiv_lt]
        have hmul : q * (a.val / q) = a.val := by
          have := Nat.div_add_mod a.val q; omega
        calc (q : ZMod (q ^ 2)) * ((a.val / q : ℕ) : ZMod (q ^ 2))
            = ((q * (a.val / q) : ℕ) : ZMod (q ^ 2)) := by push_cast; rfl
          _ = (a.val : ZMod (q ^ 2)) := by rw [hmul]
          _ = a := ZMod.natCast_zmod_val a
    rw [hbij_q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hbij_q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    dsimp only [F]
    have ha_val : ((q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2))).val = q * a'.val := by
      have hlt : q * a'.val < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a') hq.pos
      have : (q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2)) = ((q * a'.val : ℕ) : ZMod (q ^ 2)) := by
        push_cast; rfl
      rw [this, ZMod.val_natCast_of_lt hlt]
    have hb_val : ((q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2))).val = q * b'.val := by
      have hlt : q * b'.val < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b') hq.pos
      have : (q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2)) = ((q * b'.val : ℕ) : ZMod (q ^ 2)) := by
        push_cast; rfl
      rw [this, ZMod.val_natCast_of_lt hlt]
    have he_eq :
        eAdd ((((((q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2))).val : ℤ) * u +
          (((q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2))).val : ℤ) * v : ℤ) : ℝ) / ((q ^ 2 : ℕ) : ℝ)) =
        eAdd ((((a'.val : ℤ) * u + (b'.val : ℤ) * v : ℤ) : ℝ) / (q : ℝ)) := by
      rw [ha_val, hb_val]
      congr 1
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      push_cast; field_simp [hq0]
    have hK_eq :
        kloostermanSum (q ^ 2) (-((q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2))))
          (-(((q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2))) * inv2q2)) =
        (q : ℂ) * kloostermanSum q (-a') (-(b' * inv2q)) := by
      have ha_neg : -((q : ZMod (q ^ 2)) * (a'.val : ZMod (q ^ 2))) =
          (q : ZMod (q ^ 2)) * ((-a').val : ZMod (q ^ 2)) := by
        have h1 : (a'.val : ZMod (q ^ 2)) + ((-a').val : ZMod (q ^ 2)) =
            (((a'.val + (-a').val : ℕ) : ZMod (q ^ 2))) := by push_cast; rfl
        have hd : q ∣ a'.val + (-a').val := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast; simp
        rcases hd with ⟨c, hc⟩
        have hsum0 : (q : ZMod (q ^ 2)) * ((a'.val : ZMod (q ^ 2)) + ((-a').val : ZMod (q ^ 2))) = 0 := by
          rw [h1, hc]; push_cast
          have hqq : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
            have : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = ((q ^ 2 : ℕ) : ZMod (q ^ 2)) := by push_cast; ring
            rw [this, ZMod.natCast_self]
          calc (q : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * (c : ZMod (q ^ 2)))
              = ((q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) * (c : ZMod (q ^ 2)) := by ring
            _ = 0 := by rw [hqq, zero_mul]
        linear_combination -hsum0
      have hb_neg : -(((q : ZMod (q ^ 2)) * (b'.val : ZMod (q ^ 2))) * inv2q2) =
          (q : ZMod (q ^ 2)) * ((-(b' * inv2q)).val : ZMod (q ^ 2)) := by
        set z : ZMod (q ^ 2) := (b'.val : ZMod (q ^ 2)) * inv2q2 + ((-(b' * inv2q)).val : ZMod (q ^ 2))
        have hproj_diff : proj z = 0 := by
          dsimp only [z]
          simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, hproj_inv2]
          ring
        have hd : q ∣ z.val := by
          have hcast : (proj z).val = z.val % q := by
            have h1 : proj z = ((z.val : ℕ) : ZMod q) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val z]
              exact map_natCast proj z.val
            rw [h1, ZMod.val_natCast]
          exact Nat.dvd_of_mod_eq_zero (by rw [← hcast, hproj_diff, ZMod.val_zero])
        rcases hd with ⟨c, hc⟩
        have hsum0 : (q : ZMod (q ^ 2)) * z = 0 := by
          have hval := (ZMod.natCast_zmod_val z).symm
          rw [hval, hc]; push_cast
          have hqq : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
            have : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = ((q ^ 2 : ℕ) : ZMod (q ^ 2)) := by push_cast; ring
            rw [this, ZMod.natCast_self]
          calc (q : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * (c : ZMod (q ^ 2)))
              = ((q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) * (c : ZMod (q ^ 2)) := by ring
            _ = 0 := by rw [hqq, zero_mul]
        dsimp only [z] at hsum0
        linear_combination -hsum0
      rw [ha_neg, hb_neg, kloostermanSum_sq_mul_q hq]
    rw [he_eq, hK_eq]; ring
  rw [hsplit_q2, hzero_block]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq2_cast : (((q ^ 2 : ℕ) : ℂ) ^ 2)⁻¹ = ((q : ℂ) ^ 4)⁻¹ := by push_cast; ring
  rw [hq2_cast]
  set Sq : ℂ := ∑ a : ZMod q, ∑ b : ZMod q,
    kloostermanSum q (-a) (-(b * inv2q)) *
      eAdd ((((a.val : ℤ) * u + (b.val : ℤ) * v : ℤ) : ℝ) / (q : ℝ))
  set Sq2 : ℂ := ∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun a => proj a ≠ 0),
    ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter (fun b => proj b ≠ 0), F a b
  change ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ * Sq - ((q : ℂ) ^ 4)⁻¹ * Sq2 =
    ((q : ℂ) ^ 2)⁻¹ * Sq - ((q : ℂ) ^ 4)⁻¹ * ((q : ℂ) * Sq + Sq2)
  field_simp [hq0]
  ring

/-! ### Sharpened Composite-Modulus I-Step Lower Bound `G_I^*` -/

/-- The normalized sharpened I-step main-minus-error lower bound `Φ_I^*(q, p, L)` for real `p`
and `L` (after factoring out `(1 - 1/q)²`). The I-step theorem uses it at `L = (p-1)/2`. -/
noncomputable def phiISharp (q : ℕ) (p L : ℝ) : ℝ :=
  let lam := L / p
  (p - 1) * L ^ 4 / (p ^ 2 * q) -
  ((q / (2 * (q - 1))) * ((p - 1) / p ^ 2) * L ^ 2 +
   (q ^ 3 / 16) * ((p - 1) / p ^ 2) +
   (q ^ 7 / (16 * (q - 1))) * ((p - 1) / p ^ 2) +
   (1 / q) * (2 * L ^ 3 * (1 - lam) / p + 2 * Real.sqrt p * L ^ 2 * (1 - lam) ^ 2) +
   (2 / q) * (L ^ 3 / p) + (4 / q) * Real.sqrt p * L ^ 2 * (1 - lam) +
   (q / (2 * (q - 1))) * (L / p) +
   (q * Real.sqrt q / 2) * (L / p) +
   2 * (1 - 1 / q) * Real.sqrt q * Real.sqrt p * L ^ 2 +
   (q ^ 4 / (2 * Real.sqrt 2 * (q - 1))) * (L / p) +
   Real.sqrt 2 * q * Real.sqrt p * L ^ 2)

/-- Pure algebraic regrouping identifying the main term minus the assembled errors with
`(1 - 1/q)² * phiISharp`. -/
private lemma phiISharp_algebra {q : ℕ} {p L : ℝ}
    (hq_pos : (0 : ℝ) < (q : ℝ)) (hq1_pos : (0 : ℝ) < (q : ℝ) - 1) :
    let lam := L / p
    (1 - 1 / (q : ℝ)) ^ 2 * ((p - 1) * L ^ 4 / (p ^ 2 * (q : ℝ))) -
      (((1 - 1 / (q : ℝ)) / (q : ℝ) ^ 2) *
        (((q : ℝ) - 1) * (2 * L ^ 3 * (1 - lam) / p + 2 * Real.sqrt p * L ^ 2 * (1 - lam) ^ 2) +
         2 * (((p - 1) / p ^ 2) * L ^ 2 * ((q : ℝ) ^ 2 / 4)) +
         ((q : ℝ) - 1) * ((p - 1) / p ^ 2) * ((q : ℝ) ^ 2 / 4) ^ 2 +
         2 * (((q : ℝ) - 1) * (L ^ 3 / p + 2 * Real.sqrt p * L ^ 2 * (1 - lam)) +
            ((q : ℝ) ^ 2 / 4) * (L / p)) +
         2 * (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) * (L / p) +
         ((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) * (2 * Real.sqrt p * L ^ 2)) +
      (1 / (q : ℝ) ^ 4) *
        ((q : ℝ) * ((q : ℝ) - 1) * ((p - 1) / p ^ 2) * ((q : ℝ) ^ 4 / 4) ^ 2 +
         2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) * (L / p) +
         ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * (2 * Real.sqrt p * L ^ 2))) =
      (1 - 1 / (q : ℝ)) ^ 2 * phiISharp q p L := by
  dsimp only
  unfold phiISharp
  dsimp only
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hq1 : (q : ℝ) - 1 ≠ 0 := ne_of_gt hq1_pos
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hf1 : (1 - 1 / (q : ℝ)) / (q : ℝ) ^ 2 =
      (1 - 1 / (q : ℝ)) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1)) := by field_simp [hq0, hq1]
  have hf2 : 1 / (q : ℝ) ^ 4 =
      (1 - 1 / (q : ℝ)) ^ 2 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2) := by field_simp [hq0, hq1]
  have h2div : 2 / Real.sqrt 2 = Real.sqrt 2 := by rw [div_eq_iff hs2]; nlinarith [hs2_sq]
  rw [hf1, hf2]
  have hq_1 : ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) - 1)) = 1 / (q : ℝ) := by field_simp [hq0, hq1]
  have hq_2 : 2 * ((q : ℝ) ^ 2 / 4) / ((q : ℝ) * ((q : ℝ) - 1)) = (q : ℝ) / (2 * ((q : ℝ) - 1)) := by
    field_simp [hq0, hq1]; norm_num
  have hq_3 : ((q : ℝ) - 1) * ((q : ℝ) ^ 2 / 4) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1)) = (q : ℝ) ^ 3 / 16 := by
    field_simp [hq0, hq1]; ring
  have hq_4 : 2 * (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) / ((q : ℝ) * ((q : ℝ) - 1)) =
      (q : ℝ) * Real.sqrt (q : ℝ) / 2 := by field_simp [hq0, hq1]; ring
  have hq_5 : ((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
      (1 - 1 / (q : ℝ)) * Real.sqrt (q : ℝ) := by field_simp [hq0, hq1]
  have hq2_1 : (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) ^ 4 / 4) ^ 2 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2) =
      (q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1)) := by field_simp [hq0, hq1]; ring
  have hq2_2 : 2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) /
      ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2) = (q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1)) := by
    field_simp [hq0, hq1, hs2]; norm_num
  have hq2_3 : ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * 2 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2) =
      Real.sqrt 2 * (q : ℝ) := by
    calc ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * 2 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2)
        = (2 / Real.sqrt 2) * (q : ℝ) := by field_simp [hq0, hq1, hs2]
      _ = Real.sqrt 2 * (q : ℝ) := by rw [h2div]
  calc (1 - 1 / (q : ℝ)) ^ 2 * ((p - 1) * L ^ 4 / (p ^ 2 * (q : ℝ))) -
        ((1 - 1 / (q : ℝ)) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1)) * _ +
         (1 - 1 / (q : ℝ)) ^ 2 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2) * _)
      = (1 - 1 / (q : ℝ)) ^ 2 *
        (((p - 1) * L ^ 4 / (p ^ 2 * (q : ℝ))) -
         (((2 * ((q : ℝ) ^ 2 / 4) / ((q : ℝ) * ((q : ℝ) - 1))) * ((p - 1) / p ^ 2) * L ^ 2 +
           (((q : ℝ) - 1) * ((q : ℝ) ^ 2 / 4) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1))) * ((p - 1) / p ^ 2) +
           ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) ^ 4 / 4) ^ 2 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2)) * ((p - 1) / p ^ 2) +
           (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) - 1))) * (2 * L ^ 3 * (1 - L / p) / p +
             2 * Real.sqrt p * L ^ 2 * (1 - L / p) ^ 2) +
           2 * (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) - 1))) * (L ^ 3 / p) +
           4 * (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) - 1))) * Real.sqrt p * L ^ 2 * (1 - L / p) +
           (2 * ((q : ℝ) ^ 2 / 4) / ((q : ℝ) * ((q : ℝ) - 1))) * (L / p) +
           (2 * (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) / ((q : ℝ) * ((q : ℝ) - 1))) * (L / p) +
           2 * (((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) * Real.sqrt p * L ^ 2 +
           (2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2)) * (L / p) +
           (((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * 2 / ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2)) * Real.sqrt p * L ^ 2))) := by
        ring
    _ = _ := by
        rw [hq_1, hq_2, hq_3, hq_4, hq_5, hq2_1, hq2_2, hq2_3]; ring

/-- Bound on the modulus-`q` off-diagonal + hyperbola-error block of `G_I^*`. -/
private lemma G_I_sharp_q_err_bound {q p L : ℕ} [NeZero q] [Fact q.Prime]
    (hq : q.Prime) (hp : p.Prime) (hL_le_p : L ≤ p)
    (inv2q : ZMod q) (h2inv : (2 : ZMod q) * inv2q = 1)
    (Z : ℝ → ℂ) (MainT ErrT : ℝ → ℝ → ℂ)
    (hZ0_norm : ‖Z 0‖ = (L : ℝ) ^ 2)
    (hZ_le_pL : ∀ α : ℝ, ‖Z α‖ ≤ (p : ℝ) * (L : ℝ))
    (hsum_Zq : ∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖Z ((a.val : ℝ) / (q : ℝ))‖ ≤ (q : ℝ) ^ 2 / 4)
    (hMainT_norm : ∀ α β : ℝ, ‖MainT α β‖ = (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ‖Z α‖ * ‖Z β‖)
    (hT_err : ∀ α β : ℝ, ‖ErrT α β‖ ≤ hyperbolaErr p L L ‖Z α‖ ‖Z β‖) :
    let Rq : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).erase 0
    let lam : ℝ := (L : ℝ) / (p : ℝ)
    ‖kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0 +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))) +
     (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0) +
     (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) *
        MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))) +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * ErrT 0 ((b.val : ℝ) / (q : ℝ))) +
     (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * ErrT ((a.val : ℝ) / (q : ℝ)) 0) +
     (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) *
        ErrT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ)))‖ ≤
    ((q : ℝ) - 1) * (2 * (L : ℝ) ^ 3 * (1 - lam) / (p : ℝ) +
        2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam) ^ 2) +
    2 * ((((p : ℝ) - 1) / (p : ℝ) ^ 2) * (L : ℝ) ^ 2 * ((q : ℝ) ^ 2 / 4)) +
    ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((q : ℝ) ^ 2 / 4) ^ 2 +
    2 * (((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
        ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ))) +
    2 * (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) +
    ((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
  dsimp only
  set Rq : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).erase 0
  set lam : ℝ := (L : ℝ) / (p : ℝ)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    linarith
  have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    linarith
  have hinv2_ne : inv2q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2inv; exact zero_ne_one h2inv
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2inv; exact zero_ne_one h2inv
  have hinv2_mul : inv2q * (2 : ZMod q) = 1 := by rw [mul_comm]; exact h2inv
  have hcard_Rq : (Rq.card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
      Nat.cast_sub hq.pos, Nat.cast_one]
  have hK_q_triv : ∀ a b : ZMod q, ‖kloostermanSum q a b‖ ≤ (q : ℝ) - 1 := by
    intro a b
    rw [kloostermanSum_eq_stdAddChar]
    calc ‖∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))‖
        ≤ ∑ x : (ZMod q)ˣ, ‖ZMod.stdAddChar (a * (x : ZMod q) + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))‖ :=
          norm_sum_le _ _
      _ = ((q - 1 : ℕ) : ℝ) := by
          simp_rw [norm_stdAddChar, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
            Nat.totient_prime hq, nsmul_eq_mul, mul_one]
      _ = (q : ℝ) - 1 := by rw [Nat.cast_sub hq.pos, Nat.cast_one]
  have hK_q_0b : ∀ b ∈ Rq, ‖kloostermanSum q (-0) (-(b * inv2q))‖ = 1 := by
    intro b hb
    have hne : -(b * inv2q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Finset.mem_erase.mp hb).1 hinv2_ne)
    rw [neg_zero, kloostermanSum_zero_left hq hne, norm_neg, norm_one]
  have hK_q_a0 : ∀ a ∈ Rq, ‖kloostermanSum q (-a) (-(0 * inv2q))‖ = 1 := by
    intro a ha
    rw [zero_mul, neg_zero, kloostermanSum_zero_right hq (neg_ne_zero.mpr (Finset.mem_erase.mp ha).1),
      norm_neg, norm_one]
  have hK_q_l1_b : ∀ a ∈ Rq,
      ∑ b ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖ ≤ ((q : ℝ) - 1) * Real.sqrt (q : ℝ) := by
    intro a _
    have hbij : ∑ b ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖ =
        ∑ c ∈ Rq, ‖kloostermanSum q (-a) c‖ := by
      refine Finset.sum_bij (fun b _ => -(b * inv2q)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b hb; rw [Finset.mem_erase] at hb ⊢
        exact ⟨neg_ne_zero.mpr (mul_ne_zero hb.1 hinv2_ne), Finset.mem_univ _⟩
      · intro b₁ _ b₂ _ heq
        have h1 : b₁ * inv2q = b₂ * inv2q := neg_injective heq
        simpa [mul_assoc, hinv2_mul] using congrArg (fun x => x * (2 : ZMod q)) h1
      · intro c hc; rw [Finset.mem_erase] at hc
        refine ⟨-(c * (2 : ZMod q)), Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (mul_ne_zero hc.1 h2_ne), Finset.mem_univ _⟩, ?_⟩
        calc -(-(c * (2 : ZMod q)) * inv2q) = c * ((2 : ZMod q) * inv2q) := by ring
          _ = c := by rw [h2inv, mul_one]
    rw [hbij]; exact kloostermanSum_prime_l1_bound hq (-a)
  have hK_q_l1_a : ∀ b ∈ Rq,
      ∑ a ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖ ≤ ((q : ℝ) - 1) * Real.sqrt (q : ℝ) := by
    intro b _
    have hbij : ∑ a ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖ =
        ∑ c ∈ Rq, ‖kloostermanSum q (-(b * inv2q)) c‖ := by
      refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ (fun a _ => by rw [kloostermanSum_comm])
      · intro a ha; rw [Finset.mem_erase] at ha ⊢; exact ⟨neg_ne_zero.mpr ha.1, Finset.mem_univ _⟩
      · intro _ _ _ _ heq; exact neg_injective heq
      · intro c hc; rw [Finset.mem_erase] at hc
        exact ⟨-c, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hc.1, Finset.mem_univ _⟩, neg_neg c⟩
    rw [hbij]; exact kloostermanSum_prime_l1_bound hq (-(b * inv2q))
  have hb_err00 : ‖kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0‖ ≤
      ((q : ℝ) - 1) * (2 * (L : ℝ) ^ 3 * (1 - lam) / (p : ℝ) +
        2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam) ^ 2) := by
    rw [norm_mul, neg_zero, zero_mul, neg_zero, kloostermanSum_zero_zero hq, Complex.norm_natCast,
      Nat.cast_sub hq.pos, Nat.cast_one]
    have hE := hT_err 0 0
    rw [hZ0_norm, hyperbolaErr_LL_eq hp.pos] at hE
    exact mul_le_mul_of_nonneg_left hE (le_of_lt hq1_pos)
  have hb_main0b : ‖∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))‖ ≤
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (L : ℝ) ^ 2 * ((q : ℝ) ^ 2 / 4) := by
    calc _ ≤ ∑ b ∈ Rq, ‖kloostermanSum q (-0) (-(b * inv2q))‖ * ‖MainT 0 ((b.val : ℝ) / (q : ℝ))‖ :=
          le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ = (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (L : ℝ) ^ 2 * ∑ b ∈ Rq, ‖Z ((b.val : ℝ) / (q : ℝ))‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => by rw [hK_q_0b b hb, one_mul, hMainT_norm, hZ0_norm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_Zq (by positivity)
  have hb_maina0 : ‖∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0‖ ≤
      (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (L : ℝ) ^ 2 * ((q : ℝ) ^ 2 / 4) := by
    calc _ ≤ ∑ a ∈ Rq, ‖kloostermanSum q (-a) (-(0 * inv2q))‖ * ‖MainT ((a.val : ℝ) / (q : ℝ)) 0‖ :=
          le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ = (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (L : ℝ) ^ 2 * ∑ a ∈ Rq, ‖Z ((a.val : ℝ) / (q : ℝ))‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => by rw [hK_q_a0 a ha, one_mul, hMainT_norm, hZ0_norm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_Zq (by positivity)
  have hb_mainab : ‖∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) *
        MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))‖ ≤
      ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((q : ℝ) ^ 2 / 4) ^ 2 := by
    calc _ ≤ ∑ a ∈ Rq, ∑ b ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖ *
            ‖MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          exact le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ ≤ ∑ a ∈ Rq, ∑ b ∈ Rq, ((q : ℝ) - 1) * ((((p : ℝ) - 1) / (p : ℝ) ^ 2) *
            ‖Z ((a.val : ℝ) / (q : ℝ))‖ * ‖Z ((b.val : ℝ) / (q : ℝ))‖) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [hMainT_norm]; exact mul_le_mul_of_nonneg_right (hK_q_triv _ _) (by positivity)
      _ = ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) *
            ((∑ a ∈ Rq, ‖Z ((a.val : ℝ) / (q : ℝ))‖) * (∑ b ∈ Rq, ‖Z ((b.val : ℝ) / (q : ℝ))‖)) := by
          have : ∀ a b : ZMod q, ((q : ℝ) - 1) * ((((p : ℝ) - 1) / (p : ℝ) ^ 2) *
              ‖Z ((a.val : ℝ) / (q : ℝ))‖ * ‖Z ((b.val : ℝ) / (q : ℝ))‖) =
              ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) *
              (‖Z ((a.val : ℝ) / (q : ℝ))‖ * ‖Z ((b.val : ℝ) / (q : ℝ))‖) := fun _ _ => by ring
          simp_rw [this, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ ≤ _ := by
          have h1 : (∑ a ∈ Rq, ‖Z ((a.val : ℝ) / (q : ℝ))‖) * (∑ b ∈ Rq, ‖Z ((b.val : ℝ) / (q : ℝ))‖) ≤
              ((q : ℝ) ^ 2 / 4) ^ 2 := by
            have := mul_le_mul hsum_Zq hsum_Zq (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
            linarith [show ((q : ℝ) ^ 2 / 4) * ((q : ℝ) ^ 2 / 4) = ((q : ℝ) ^ 2 / 4) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hb_err0b : ‖∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * ErrT 0 ((b.val : ℝ) / (q : ℝ))‖ ≤
      ((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
      ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) := by
    calc _ ≤ ∑ b ∈ Rq, ‖kloostermanSum q (-0) (-(b * inv2q))‖ * ‖ErrT 0 ((b.val : ℝ) / (q : ℝ))‖ :=
          le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ ≤ ∑ b ∈ Rq, (((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
            ‖Z ((b.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [hK_q_0b b hb, one_mul]
          have hE0 := hT_err 0 ((b.val : ℝ) / (q : ℝ)); rw [hZ0_norm] at hE0
          have hE := le_trans hE0 (hyperbolaErr_Lf_le hp.pos hL_le_p (norm_nonneg _))
          dsimp only [lam]
          linarith [show ‖Z ((b.val : ℝ) / (q : ℝ))‖ * (L : ℝ) / (p : ℝ) =
            ‖Z ((b.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ)) by ring]
      _ = ((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
            (∑ b ∈ Rq, ‖Z ((b.val : ℝ) / (q : ℝ))‖) * ((L : ℝ) / (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Rq, ← Finset.sum_mul]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hsum_Zq (by positivity : 0 ≤ (L : ℝ) / (p : ℝ)); linarith
  have hb_erra0 : ‖∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * ErrT ((a.val : ℝ) / (q : ℝ)) 0‖ ≤
      ((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
      ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) := by
    calc _ ≤ ∑ a ∈ Rq, ‖kloostermanSum q (-a) (-(0 * inv2q))‖ * ‖ErrT ((a.val : ℝ) / (q : ℝ)) 0‖ :=
          le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ ≤ ∑ a ∈ Rq, (((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
            ‖Z ((a.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [hK_q_a0 a ha, one_mul]
          have hE0 := hT_err ((a.val : ℝ) / (q : ℝ)) 0; rw [hZ0_norm] at hE0
          have hE := le_trans hE0 (hyperbolaErr_fL_le hp.pos hL_le_p (norm_nonneg _))
          dsimp only [lam]
          linarith [show ‖Z ((a.val : ℝ) / (q : ℝ))‖ * (L : ℝ) / (p : ℝ) =
            ‖Z ((a.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ)) by ring]
      _ = ((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
            (∑ a ∈ Rq, ‖Z ((a.val : ℝ) / (q : ℝ))‖) * ((L : ℝ) / (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Rq, ← Finset.sum_mul]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hsum_Zq (by positivity : 0 ≤ (L : ℝ) / (p : ℝ)); linarith
  have hb_errab : ‖∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) *
        ErrT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))‖ ≤
      2 * (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) +
      ((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
    calc _ ≤ ∑ a ∈ Rq, ∑ b ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖ *
            ‖ErrT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          exact le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ ≤ ∑ a ∈ Rq, ∑ b ∈ Rq,
            (‖kloostermanSum q (-a) (-(b * inv2q))‖ * (‖Z ((a.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
             ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (‖Z ((b.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
             ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hE := le_trans (hT_err ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ)))
            (hyperbolaErr_ff_le hp.pos (norm_nonneg _) (norm_nonneg _) (hZ_le_pL _) (hZ_le_pL _))
          have hmul := mul_le_mul_of_nonneg_left hE (norm_nonneg (kloostermanSum q (-a) (-(b * inv2q))))
          linarith [show ‖kloostermanSum q (-a) (-(b * inv2q))‖ *
            ((‖Z ((a.val : ℝ) / (q : ℝ))‖ + ‖Z ((b.val : ℝ) / (q : ℝ))‖) * (L : ℝ) / (p : ℝ) +
              2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) =
            ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (‖Z ((a.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
            ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (‖Z ((b.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
            ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) by ring]
      _ ≤ _ := by
          simp_rw [Finset.sum_add_distrib]
          have hP1 : ∑ a ∈ Rq, ∑ b ∈ Rq,
              ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (‖Z ((a.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) ≤
              (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) := by
            calc _ = ∑ a ∈ Rq, (∑ b ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖) *
                    (‖Z ((a.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_congr rfl fun a _ => (Finset.sum_mul ..).symm
              _ ≤ ∑ a ∈ Rq, (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) *
                    (‖Z ((a.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hK_q_l1_b a ha) (by positivity)
              _ = (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * (∑ a ∈ Rq, ‖Z ((a.val : ℝ) / (q : ℝ))‖) * ((L : ℝ) / (p : ℝ)) := by
                  rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Zq (by positivity)) (by positivity)
          have hP2 : ∑ a ∈ Rq, ∑ b ∈ Rq,
              ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (‖Z ((b.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) ≤
              (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) := by
            rw [Finset.sum_comm]
            calc _ = ∑ b ∈ Rq, (∑ a ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖) *
                    (‖Z ((b.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
              _ ≤ ∑ b ∈ Rq, (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) *
                    (‖Z ((b.val : ℝ) / (q : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hK_q_l1_a b hb) (by positivity)
              _ = (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * (∑ b ∈ Rq, ‖Z ((b.val : ℝ) / (q : ℝ))‖) * ((L : ℝ) / (p : ℝ)) := by
                  rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Zq (by positivity)) (by positivity)
          have hP3 : ∑ a ∈ Rq, ∑ b ∈ Rq,
              ‖kloostermanSum q (-a) (-(b * inv2q))‖ * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) ≤
              ((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
            calc _ = (∑ a ∈ Rq, ∑ b ∈ Rq, ‖kloostermanSum q (-a) (-(b * inv2q))‖) *
                    (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by simp_rw [← Finset.sum_mul]
              _ ≤ (∑ _a ∈ Rq, ((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right (Finset.sum_le_sum hK_q_l1_b) (by positivity)
              _ = ((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcard_Rq]; ring
          linarith only [hP1, hP2, hP3]
  have t1 := norm_add_le
    (kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0 +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))) +
     (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0) +
     (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))) +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * ErrT 0 ((b.val : ℝ) / (q : ℝ))) +
     (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * ErrT ((a.val : ℝ) / (q : ℝ)) 0))
    (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) * ErrT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ)))
  have t2 := norm_add_le
    (kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0 +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))) +
     (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0) +
     (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))) +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * ErrT 0 ((b.val : ℝ) / (q : ℝ))))
    (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * ErrT ((a.val : ℝ) / (q : ℝ)) 0)
  have t3 := norm_add_le
    (kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0 +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))) +
     (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0) +
     (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))))
    (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * ErrT 0 ((b.val : ℝ) / (q : ℝ)))
  have t4 := norm_add_le
    (kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0 +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))) +
     (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0))
    (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ)))
  have t5 := norm_add_le
    (kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0 +
     (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))))
    (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0)
  have t6 := norm_add_le
    (kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0)
    (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ)))
  linarith only [t1, t2, t3, t4, t5, t6, hb_err00, hb_main0b, hb_maina0, hb_mainab, hb_err0b, hb_erra0, hb_errab]

/-- Bound on the modulus-`q²` (`proj a ≠ 0, proj b ≠ 0`) block of `G_I^*`. -/
private lemma G_I_sharp_q2_err_bound {q p L : ℕ} [NeZero q] [NeZero (q ^ 2)] [Fact q.Prime]
    (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (inv2q2 : ZMod (q ^ 2)) (h2inv : (2 : ZMod (q ^ 2)) * inv2q2 = 1)
    (Z : ℝ → ℂ) (MainT ErrT : ℝ → ℝ → ℂ)
    (hZ_le_pL : ∀ α : ℝ, ‖Z α‖ ≤ (p : ℝ) * (L : ℝ))
    (hsum_Zq2 : ∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter
        (fun a => ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0),
        ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ ≤ (q : ℝ) ^ 4 / 4)
    (hMainT_norm : ∀ α β : ℝ, ‖MainT α β‖ = (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ‖Z α‖ * ‖Z β‖)
    (hT_err : ∀ α β : ℝ, ‖ErrT α β‖ ≤ hyperbolaErr p L L ‖Z α‖ ‖Z β‖) :
    let proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
    let Uq2 : Finset (ZMod (q ^ 2)) := Finset.univ.filter (fun a => proj a ≠ 0)
    ‖(∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
        MainT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))) +
     (∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
        ErrT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)))‖ ≤
    (q : ℝ) * ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((q : ℝ) ^ 4 / 4) ^ 2 +
    2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) * ((L : ℝ) / (p : ℝ)) +
    ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
  dsimp only
  set proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
  set Uq2 : Finset (ZMod (q ^ 2)) := Finset.univ.filter (fun a => proj a ≠ 0)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    linarith
  have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    linarith
  have hinv2_mul : inv2q2 * (2 : ZMod (q ^ 2)) = 1 := by rw [mul_comm]; exact h2inv
  have hproj_inv2q2 : proj inv2q2 ≠ 0 := by
    intro h0; have := congrArg proj h2inv; simp only [map_mul, h0, mul_zero, map_one] at this; exact zero_ne_one this
  have hπ2 : proj (2 : ZMod (q ^ 2)) ≠ 0 := by
    intro h0; have := congrArg proj h2inv; simp only [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
  have hK_q2_triv : ∀ a b : ZMod (q ^ 2), ‖kloostermanSum (q ^ 2) a b‖ ≤ (q : ℝ) * ((q : ℝ) - 1) := by
    intro a b
    rw [kloostermanSum_eq_stdAddChar]
    calc _ ≤ ∑ x : (ZMod (q ^ 2))ˣ,
            ‖ZMod.stdAddChar (a * (x : ZMod (q ^ 2)) + b * ((x⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)))‖ := norm_sum_le _ _
      _ = ((Nat.totient (q ^ 2) : ℕ) : ℝ) := by
          simp_rw [norm_stdAddChar, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
      _ = (q : ℝ) * ((q : ℝ) - 1) := by
          rw [Nat.totient_prime_pow hq (by decide : 0 < 2)]
          simp only [Nat.reduceSub, pow_one, Nat.cast_mul, Nat.cast_sub hq.pos, Nat.cast_one]
  have hK_q2_l1_b : ∀ a ∈ Uq2,
      ∑ b ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2 := by
    intro a ha
    have ha0 : proj (-a) ≠ 0 := by simp [(Finset.mem_filter.mp ha).2]
    have hbij : ∑ b ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ =
        ∑ c ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) c‖ := by
      refine Finset.sum_bij (fun b _ => -(b * inv2q2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b hb; rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ _, by simp [mul_ne_zero hb.2 hproj_inv2q2]⟩
      · intro b₁ _ b₂ _ heq
        simpa [mul_assoc, hinv2_mul] using congrArg (fun x => x * (2 : ZMod (q ^ 2))) (neg_injective heq)
      · intro c hc; rw [Finset.mem_filter] at hc
        refine ⟨-(c * (2 : ZMod (q ^ 2))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mul_ne_zero hc.2 hπ2]⟩, ?_⟩
        calc -(-(c * (2 : ZMod (q ^ 2))) * inv2q2) = c * ((2 : ZMod (q ^ 2)) * inv2q2) := by ring
          _ = c := by rw [h2inv, mul_one]
    rw [hbij]; exact kloostermanSum_sq_l1_bound hq hqodd ha0
  have hK_q2_l1_a : ∀ b ∈ Uq2,
      ∑ a ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2 := by
    intro b hb
    have hb0 : proj (-(b * inv2q2)) ≠ 0 := by simp [mul_ne_zero (Finset.mem_filter.mp hb).2 hproj_inv2q2]
    have hbij : ∑ a ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ =
        ∑ c ∈ Uq2, ‖kloostermanSum (q ^ 2) (-(b * inv2q2)) c‖ := by
      refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ (fun a _ => by rw [kloostermanSum_comm])
      · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, by simp [ha.2]⟩
      · intro _ _ _ _ heq; exact neg_injective heq
      · intro c hc; rw [Finset.mem_filter] at hc
        exact ⟨-c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc.2]⟩, neg_neg c⟩
    rw [hbij]; exact kloostermanSum_sq_l1_bound hq hqodd hb0
  have hcard_Uq2 : (Uq2.card : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    have hnat : Uq2.card = q * (q - 1) := by
      have hbij : Uq2.card = (Finset.univ : Finset (ZMod (q ^ 2))ˣ).card := by
        refine Finset.card_bij (fun a ha =>
          ((ZMod.isUnit_iff_coprime a.val (q ^ 2)).mpr ?_).unit) ?_ ?_ ?_
        · have hne : proj a ≠ 0 := (Finset.mem_filter.mp ha).2
          have hnd : ¬ q ∣ a.val := by
            intro hd; apply hne
            have h1 : (a.val : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff a.val q).mpr hd
            simpa [proj] using h1
          exact (hq.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ heq
          have hv := congrArg Units.val heq
          simp only [IsUnit.unit_spec, ZMod.natCast_zmod_val] at hv; exact hv
        · intro u _
          refine ⟨(u : ZMod (q ^ 2)), ?_, by apply Units.ext; simp⟩
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          intro h0; have h1 := congrArg proj (Units.mul_inv u)
          simp only [map_mul, h0, zero_mul, map_one] at h1; exact zero_ne_one h1
      rw [hbij, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime_pow hq (by decide : 0 < 2)]; simp
    rw [hnat, Nat.cast_mul, Nat.cast_sub hq.pos, Nat.cast_one]
  have hb_mainq2 : ‖∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
        MainT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((q : ℝ) ^ 4 / 4) ^ 2 := by
    calc _ ≤ ∑ a ∈ Uq2, ∑ b ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ *
            ‖MainT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          exact le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ ≤ ∑ a ∈ Uq2, ∑ b ∈ Uq2, ((q : ℝ) * ((q : ℝ) - 1)) * ((((p : ℝ) - 1) / (p : ℝ) ^ 2) *
            ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [hMainT_norm]; exact mul_le_mul_of_nonneg_right (hK_q2_triv _ _) (by positivity)
      _ = (q : ℝ) * ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) *
            ((∑ a ∈ Uq2, ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) *
             (∑ b ∈ Uq2, ‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖)) := by
          have : ∀ a b : ZMod (q ^ 2), ((q : ℝ) * ((q : ℝ) - 1)) * ((((p : ℝ) - 1) / (p : ℝ) ^ 2) *
              ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) =
              (q : ℝ) * ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) *
              (‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) := fun _ _ => by ring
          simp_rw [this, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ ≤ _ := by
          have h1 : (∑ a ∈ Uq2, ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) *
              (∑ b ∈ Uq2, ‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) ≤ ((q : ℝ) ^ 4 / 4) ^ 2 := by
            have := mul_le_mul hsum_Zq2 hsum_Zq2 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
            linarith [show ((q : ℝ) ^ 4 / 4) * ((q : ℝ) ^ 4 / 4) = ((q : ℝ) ^ 4 / 4) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hb_errq2 : ‖∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
        ErrT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ ≤
      2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) * ((L : ℝ) / (p : ℝ)) +
      ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
    calc _ ≤ ∑ a ∈ Uq2, ∑ b ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ *
            ‖ErrT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          exact le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
      _ ≤ ∑ a ∈ Uq2, ∑ b ∈ Uq2,
            (‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
             ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
             ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hE := le_trans (hT_err ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)))
            (hyperbolaErr_ff_le hp.pos (norm_nonneg _) (norm_nonneg _) (hZ_le_pL _) (hZ_le_pL _))
          have hmul := mul_le_mul_of_nonneg_left hE (norm_nonneg (kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))))
          linarith [show ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ *
            ((‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ + ‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) *
              (L : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) =
            ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
            ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) +
            ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) by ring]
      _ ≤ _ := by
          simp_rw [Finset.sum_add_distrib]
          have hP1 : ∑ a ∈ Uq2, ∑ b ∈ Uq2,
              ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) ≤
              ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) * ((L : ℝ) / (p : ℝ)) := by
            calc _ = ∑ a ∈ Uq2, (∑ b ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖) *
                    (‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_congr rfl fun a _ => (Finset.sum_mul ..).symm
              _ ≤ ∑ a ∈ Uq2, ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) *
                    (‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hK_q2_l1_b a ha) (by positivity)
              _ = ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) *
                    (∑ a ∈ Uq2, ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) * ((L : ℝ) / (p : ℝ)) := by
                  rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Zq2 (by positivity)) (by positivity)
          have hP2 : ∑ a ∈ Uq2, ∑ b ∈ Uq2,
              ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) ≤
              ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) * ((L : ℝ) / (p : ℝ)) := by
            rw [Finset.sum_comm]
            calc _ = ∑ b ∈ Uq2, (∑ a ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖) *
                    (‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
              _ ≤ ∑ b ∈ Uq2, ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) *
                    (‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ * ((L : ℝ) / (p : ℝ))) :=
                  Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hK_q2_l1_a b hb) (by positivity)
              _ = ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) *
                    (∑ b ∈ Uq2, ‖Z ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖) * ((L : ℝ) / (p : ℝ)) := by
                  rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Zq2 (by positivity)) (by positivity)
          have hP3 : ∑ a ∈ Uq2, ∑ b ∈ Uq2,
              ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖ * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) ≤
              ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
            calc _ = (∑ a ∈ Uq2, ∑ b ∈ Uq2, ‖kloostermanSum (q ^ 2) (-a) (-(b * inv2q2))‖) *
                    (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by simp_rw [← Finset.sum_mul]
              _ ≤ (∑ _a ∈ Uq2, (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right (Finset.sum_le_sum hK_q2_l1_b) (by positivity)
              _ = ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcard_Uq2]; ring
          linarith only [hP1, hP2, hP3]
  have t1 := norm_add_le
    (∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
        MainT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)))
    (∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
        ErrT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)))
  linarith only [t1, hb_mainq2, hb_errq2]

/-- Weighted sharpened I-step count lower bound `G_I^* ≥ (1 - 1/q)² Φ_I^*(q, p, L)`
(assuming `WeilKloostermanBound`). -/
theorem G_I_sharp_ge (hWeil : WeilKloostermanBound)
    {q p L : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime) (hp2 : p ≠ 2)
    (hL_le_p : L ≤ p) (τ : ℤ) :
    let S : Finset ℤ := Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ))
    let G_I_star : ℝ := ∑ u ∈ S, ∑ v ∈ S,
      if (2 : ZMod p) * (u : ZMod p) * (v : ZMod p) = 1 ∧
         (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
         (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
      then (fejerWeight L (u - τ) : ℝ) * (fejerWeight L (v - τ) : ℝ)
      else 0
    (1 - 1 / (q : ℝ)) ^ 2 * phiISharp q (p : ℝ) (L : ℝ) ≤ G_I_star := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le; rcases hqodd with ⟨r, rfl⟩; omega
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  dsimp only
  set S : Finset ℤ := Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ))
  set G_I_star : ℝ := ∑ u ∈ S, ∑ v ∈ S,
    if (2 : ZMod p) * (u : ZMod p) * (v : ZMod p) = 1 ∧
       (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
       (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
    then (fejerWeight L (u - τ) : ℝ) * (fejerWeight L (v - τ) : ℝ)
    else 0
  set h2p : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))
  set cp : ZMod p := ((h2p.unit⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hcp_ne : cp ≠ 0 := Units.ne_zero h2p.unit⁻¹
  have h2p_cond : ∀ u v : ℤ,
      ((2 : ZMod p) * (u : ZMod p) * (v : ZMod p) = 1) ↔
      (((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp) := by
    intro u v
    have h2inv : (2 : ZMod p) * cp = 1 := by
      have : (2 : ZMod p) = (h2p.unit : ZMod p) := h2p.unit_spec.symm
      rw [this]; exact_mod_cast Units.mul_inv h2p.unit
    have hinv2 : cp * (2 : ZMod p) = 1 := by rw [mul_comm]; exact h2inv
    simp only [one_mul, add_zero]
    constructor
    · intro h
      calc (u : ZMod p) * (v : ZMod p)
          = (cp * (2 : ZMod p)) * ((u : ZMod p) * (v : ZMod p)) := by rw [hinv2, one_mul]
        _ = cp * ((2 : ZMod p) * (u : ZMod p) * (v : ZMod p)) := by ring
        _ = cp := by rw [h, mul_one]
    · intro h
      calc (2 : ZMod p) * (u : ZMod p) * (v : ZMod p)
          = (2 : ZMod p) * ((u : ZMod p) * (v : ZMod p)) := by ring
        _ = (2 : ZMod p) * cp := by rw [h]
        _ = 1 := h2inv
  set Z : ℝ → ℂ := fun α =>
    ∑ u ∈ S, (fejerWeight L (u - τ) : ℂ) * eAdd (α * (u : ℝ))
  set T : ℝ → ℝ → ℂ := fun α β =>
    ∑ u ∈ S, ∑ v ∈ S,
      if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
        ((fejerWeight L (u - τ) : ℂ) * eAdd (α * (u : ℝ))) *
        ((fejerWeight L (v - τ) : ℂ) * eAdd (β * (v : ℝ)))
      else 0
  have hZ_norm : ∀ α : ℝ, ‖Z α‖ = ‖fejerDirichlet L α‖ ^ 2 :=
    fun α => norm_sum_fejer_shift L τ α
  have hZ_0 : Z 0 = ((L : ℝ) ^ 2 : ℂ) := by
    dsimp only [Z]
    have hnat : ∑ u ∈ S, (fejerWeight L (u - τ) : ℝ) = (L : ℝ) ^ 2 := sum_fejer_shift_real L τ
    have hcast : ∑ u ∈ S, (fejerWeight L (u - τ) : ℂ) * eAdd (0 * (u : ℝ)) =
        ((∑ u ∈ S, (fejerWeight L (u - τ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun u _ => by simp [eAdd_zero]
    rw [hcast, hnat]; push_cast; rfl
  have hZ_le_pL : ∀ α : ℝ, ‖Z α‖ ≤ (p : ℝ) * (L : ℝ) := by
    intro α
    have hL_R : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hL_le_p
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hL2 : ‖Z α‖ ≤ (L : ℝ) ^ 2 := by
      dsimp only [Z]
      calc ‖∑ u ∈ S, (fejerWeight L (u - τ) : ℂ) * eAdd (α * (u : ℝ))‖
          ≤ ∑ u ∈ S, ‖(fejerWeight L (u - τ) : ℂ) * eAdd (α * (u : ℝ))‖ := norm_sum_le _ _
        _ = ∑ u ∈ S, (fejerWeight L (u - τ) : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => by rw [norm_mul, norm_eAdd, mul_one, Complex.norm_natCast]
        _ = (L : ℝ) ^ 2 := sum_fejer_shift_real L τ
    nlinarith
  have hT_err : ∀ α β : ℝ,
      ‖T α β - ((p - 1 : ℕ) : ℂ) * Z α * Z β / ((p : ℂ) ^ 2)‖ ≤
      hyperbolaErr p L L ‖Z α‖ ‖Z β‖ := fun α β =>
    lemma2_twisted_hyperbola hWeil hp hp2 hL_le_p hL_le_p hcp_ne
      (a₁ := 1) (a₂ := 1) (b₁ := 0) (b₂ := 0) (τ₁ := τ) (τ₂ := τ)
      (by simp) (by simp) α β
  set h2q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr
    (Nat.coprime_two_left.mpr hqodd)
  set inv2q : ZMod q := ((h2q.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
  set h2q2 : IsUnit (2 : ZMod (q ^ 2)) := (ZMod.isUnit_iff_coprime 2 (q ^ 2)).mpr
    (Nat.coprime_two_left.mpr hqodd.pow)
  set inv2q2 : ZMod (q ^ 2) := ((h2q2.unit⁻¹ : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2))
  set proj := ZMod.castHom (⟨q, by ring⟩ : q ∣ q ^ 2) (ZMod q)
  set Uq2 : Finset (ZMod (q ^ 2)) := Finset.univ.filter (fun a => proj a ≠ 0)
  -- Express `G_I_star` via `indicator_q_not_q2_fourier` in terms of `T`.
  have hG_exp : (G_I_star : ℂ) =
      ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
        (∑ a : ZMod q, ∑ b : ZMod q,
          kloostermanSum q (-a) (-(b * inv2q)) * T ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))) -
      ((q : ℂ) ^ 4)⁻¹ *
        (∑ a ∈ Uq2, ∑ b ∈ Uq2,
          kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
            T ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))) := by
    have hcast : (G_I_star : ℂ) = ∑ u ∈ S, ∑ v ∈ S,
        (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
          ((fejerWeight L (u - τ) : ℂ) * (fejerWeight L (v - τ) : ℂ)) *
          (if (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
              (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
           then (1 : ℂ) else 0)
         else 0) := by
      dsimp only [G_I_star]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [h2p_cond u v, one_mul, add_zero]
      by_cases h1 : (u : ZMod p) * (v : ZMod p) = cp <;>
        by_cases h2 : (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
          (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1 <;>
        simp [h1, h2]
    rw [hcast]
    have hind : ∀ u v : ℤ,
        (if (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
            (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
         then (1 : ℂ) else 0) =
        ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
          (∑ a : ZMod q, ∑ b : ZMod q,
            kloostermanSum q (-a) (-(b * inv2q)) *
              (eAdd (((a.val : ℝ) / (q : ℝ)) * (u : ℝ)) * eAdd (((b.val : ℝ) / (q : ℝ)) * (v : ℝ)))) -
        ((q : ℂ) ^ 4)⁻¹ *
          (∑ a ∈ Uq2, ∑ b ∈ Uq2,
            kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
              (eAdd (((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (u : ℝ)) *
               eAdd (((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (v : ℝ)))) := by
      intro u v
      rw [← indicator_q_not_q2_fourier hq hqodd u v]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; rw [← eAdd_add]; congr 1; push_cast; ring
      · congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; rw [← eAdd_add]; congr 1; push_cast; ring
    simp_rw [hind]
    -- Expand and interchange finite sums.
    have hsplit_uv :
        ∑ u ∈ S, ∑ v ∈ S,
          (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
            (fejerWeight L (u - τ) : ℂ) * (fejerWeight L (v - τ) : ℂ) *
              (((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
                (∑ a : ZMod q, ∑ b : ZMod q,
                  kloostermanSum q (-a) (-(b * inv2q)) *
                    (eAdd (((a.val : ℝ) / (q : ℝ)) * (u : ℝ)) * eAdd (((b.val : ℝ) / (q : ℝ)) * (v : ℝ)))) -
               ((q : ℂ) ^ 4)⁻¹ *
                (∑ a ∈ Uq2, ∑ b ∈ Uq2,
                  kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
                    (eAdd (((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (u : ℝ)) *
                     eAdd (((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (v : ℝ)))))
           else 0) =
        ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
          (∑ u ∈ S, ∑ v ∈ S, ∑ a : ZMod q, ∑ b : ZMod q,
            kloostermanSum q (-a) (-(b * inv2q)) *
              (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
                ((fejerWeight L (u - τ) : ℂ) * eAdd (((a.val : ℝ) / (q : ℝ)) * (u : ℝ))) *
                ((fejerWeight L (v - τ) : ℂ) * eAdd (((b.val : ℝ) / (q : ℝ)) * (v : ℝ)))
               else 0)) -
        ((q : ℂ) ^ 4)⁻¹ *
          (∑ u ∈ S, ∑ v ∈ S, ∑ a ∈ Uq2, ∑ b ∈ Uq2,
            kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
              (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
                ((fejerWeight L (u - τ) : ℂ) * eAdd (((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (u : ℝ))) *
                ((fejerWeight L (v - τ) : ℂ) * eAdd (((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (v : ℝ)))
               else 0)) := by
      have hterm : ∀ u v : ℤ,
          (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
            (fejerWeight L (u - τ) : ℂ) * (fejerWeight L (v - τ) : ℂ) *
              (((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
                (∑ a : ZMod q, ∑ b : ZMod q,
                  kloostermanSum q (-a) (-(b * inv2q)) *
                    (eAdd (((a.val : ℝ) / (q : ℝ)) * (u : ℝ)) * eAdd (((b.val : ℝ) / (q : ℝ)) * (v : ℝ)))) -
               ((q : ℂ) ^ 4)⁻¹ *
                (∑ a ∈ Uq2, ∑ b ∈ Uq2,
                  kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
                    (eAdd (((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (u : ℝ)) *
                     eAdd (((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (v : ℝ)))))
           else 0) =
          ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
            (∑ a : ZMod q, ∑ b : ZMod q,
              kloostermanSum q (-a) (-(b * inv2q)) *
                (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
                  ((fejerWeight L (u - τ) : ℂ) * eAdd (((a.val : ℝ) / (q : ℝ)) * (u : ℝ))) *
                  ((fejerWeight L (v - τ) : ℂ) * eAdd (((b.val : ℝ) / (q : ℝ)) * (v : ℝ)))
                 else 0)) -
          ((q : ℂ) ^ 4)⁻¹ *
            (∑ a ∈ Uq2, ∑ b ∈ Uq2,
              kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
                (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
                  ((fejerWeight L (u - τ) : ℂ) * eAdd (((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (u : ℝ))) *
                  ((fejerWeight L (v - τ) : ℂ) * eAdd (((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (v : ℝ)))
                 else 0)) := by
        intro u v
        by_cases hc : ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp
        · simp only [hc, ↓reduceIte, mul_sub]
          congr 1
          · rw [← mul_assoc, mul_comm ((fejerWeight L (u - τ) : ℂ) * (fejerWeight L (v - τ) : ℂ)),
              mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          · rw [← mul_assoc, mul_comm ((fejerWeight L (u - τ) : ℂ) * (fejerWeight L (v - τ) : ℂ)),
              mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit_uv]
    congr 1
    · congr 1
      calc ∑ u ∈ S, ∑ v ∈ S, ∑ a : ZMod q, ∑ b : ZMod q,
              kloostermanSum q (-a) (-(b * inv2q)) *
                (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
                  ((fejerWeight L (u - τ) : ℂ) * eAdd (((a.val : ℝ) / (q : ℝ)) * (u : ℝ))) *
                  ((fejerWeight L (v - τ) : ℂ) * eAdd (((b.val : ℝ) / (q : ℝ)) * (v : ℝ)))
                 else 0)
          = ∑ u ∈ S, ∑ a : ZMod q, ∑ b : ZMod q, ∑ v ∈ S, _ := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ u ∈ S, ∑ v ∈ S, _ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              dsimp only [T]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    · congr 1
      calc ∑ u ∈ S, ∑ v ∈ S, ∑ a ∈ Uq2, ∑ b ∈ Uq2,
              kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
                (if ((1 * u + 0 : ℤ) : ZMod p) * ((1 * v + 0 : ℤ) : ZMod p) = cp then
                  ((fejerWeight L (u - τ) : ℂ) * eAdd (((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (u : ℝ))) *
                  ((fejerWeight L (v - τ) : ℂ) * eAdd (((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (v : ℝ)))
                 else 0)
          = ∑ u ∈ S, ∑ a ∈ Uq2, ∑ b ∈ Uq2, ∑ v ∈ S, _ := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a ∈ Uq2, ∑ b ∈ Uq2, ∑ u ∈ S, ∑ v ∈ S, _ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              dsimp only [T]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  -- Identify the `(0, 0)` main term.
  set Main : ℝ := (1 - 1 / (q : ℝ)) ^ 2 * (((p : ℝ) - 1) * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (q : ℝ)))
  have hMain_eq : (Main : ℂ) =
      ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
        (kloostermanSum q (-0) (-(0 * inv2q)) *
          (((p - 1 : ℕ) : ℂ) * Z (((0 : ZMod q).val : ℝ) / (q : ℝ)) *
            Z (((0 : ZMod q).val : ℝ) / (q : ℝ)) / ((p : ℂ) ^ 2))) := by
    simp only [neg_zero, zero_mul, ZMod.val_zero, Nat.cast_zero, zero_div, hZ_0,
      kloostermanSum_zero_zero hq]
    have hpm1 : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp.pos, Nat.cast_one]
    have hqm1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by rw [Nat.cast_sub hq.pos, Nat.cast_one]
    rw [hpm1, hqm1]
    dsimp only [Main]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast; field_simp [hq0, hp0]
  -- Now separate `(G_I_star : ℂ) - (Main : ℂ)` into:
  --   (A) off-diagonal main-term pieces for `M = q` and `M = q²`, and
  --   (B) `T - main(T)` hyperbolaErr pieces for `M = q` and `M = q²`.
  set ErrT : ℝ → ℝ → ℂ := fun α β => T α β - ((p - 1 : ℕ) : ℂ) * Z α * Z β / ((p : ℂ) ^ 2)
  set MainT : ℝ → ℝ → ℂ := fun α β => ((p - 1 : ℕ) : ℂ) * Z α * Z β / ((p : ℂ) ^ 2)
  have hT_decomp : ∀ α β : ℝ, T α β = MainT α β + ErrT α β := fun α β => by
    dsimp only [MainT, ErrT]; ring
  set Rq : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).erase 0
  have hdiff_eq : (G_I_star : ℂ) - (Main : ℂ) =
      ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ *
        (kloostermanSum q (-0) (-(0 * inv2q)) * ErrT 0 0 +
         (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * MainT 0 ((b.val : ℝ) / (q : ℝ))) +
         (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * MainT ((a.val : ℝ) / (q : ℝ)) 0) +
         (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) *
            MainT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ))) +
         (∑ b ∈ Rq, kloostermanSum q (-0) (-(b * inv2q)) * ErrT 0 ((b.val : ℝ) / (q : ℝ))) +
         (∑ a ∈ Rq, kloostermanSum q (-a) (-(0 * inv2q)) * ErrT ((a.val : ℝ) / (q : ℝ)) 0) +
         (∑ a ∈ Rq, ∑ b ∈ Rq, kloostermanSum q (-a) (-(b * inv2q)) *
            ErrT ((a.val : ℝ) / (q : ℝ)) ((b.val : ℝ) / (q : ℝ)))) -
      ((q : ℂ) ^ 4)⁻¹ *
        ((∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
            MainT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))) +
         (∑ a ∈ Uq2, ∑ b ∈ Uq2, kloostermanSum (q ^ 2) (-a) (-(b * inv2q2)) *
            ErrT ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)) ((b.val : ℝ) / ((q ^ 2 : ℕ) : ℝ)))) := by
    rw [hG_exp, hMain_eq]
    have hq_split : ∀ (f : ZMod q → ZMod q → ℂ),
        ∑ a : ZMod q, ∑ b : ZMod q, f a b =
        f 0 0 + (∑ b ∈ Rq, f 0 b) + (∑ a ∈ Rq, f a 0) + (∑ a ∈ Rq, ∑ b ∈ Rq, f a b) := by
      intro f
      have h1 := (Finset.add_sum_erase Finset.univ (fun a : ZMod q => ∑ b : ZMod q, f a b)
        (Finset.mem_univ 0)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun b : ZMod q => f 0 b)
        (Finset.mem_univ 0)).symm
      have h3 : ∀ a : ZMod q, ∑ b : ZMod q, f a b = f a 0 + ∑ b ∈ Rq, f a b :=
        fun a => (Finset.add_sum_erase Finset.univ (fun b : ZMod q => f a b)
          (Finset.mem_univ 0)).symm
      rw [h1, h2]; simp_rw [h3, Finset.sum_add_distrib]; ring
    rw [hq_split]
    have h00 : (((0 : ZMod q).val : ℝ) / (q : ℝ)) = 0 := by simp
    simp_rw [h00, hT_decomp, mul_add, Finset.sum_add_distrib]
    ring
  -- Auxiliary Fejér `L¹` bounds on `Rq` and `Uq2`.
  have hsum_Zq : ∑ a ∈ Rq, ‖Z ((a.val : ℝ) / (q : ℝ))‖ ≤ (q : ℝ) ^ 2 / 4 := by
    have h1 := lemma1_iv_gauss_sum (q := q) (L := L) (c := 1) (by simp)
    simpa [Rq, hZ_norm] using h1
  have hsum_Zq2 : ∑ a ∈ Uq2, ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ ≤ (q : ℝ) ^ 4 / 4 := by
    have h1 := lemma1_iv_gauss_sum (q := q ^ 2) (L := L) (c := 1) (by simp)
    have hsub : Uq2 ⊆ (Finset.univ : Finset (ZMod (q ^ 2))).erase 0 := by
      intro a ha
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0; subst h0
      exact (Finset.mem_filter.mp ha).2 (by simp [proj])
    calc ∑ a ∈ Uq2, ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖
        ≤ ∑ a ∈ (Finset.univ : Finset (ZMod (q ^ 2))).erase 0,
            ‖Z ((a.val : ℝ) / ((q ^ 2 : ℕ) : ℝ))‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ ≤ ((q ^ 2 : ℕ) : ℝ) ^ 2 / 4 := by simpa [hZ_norm] using h1
      _ = (q : ℝ) ^ 4 / 4 := by push_cast; ring
  -- Bound `‖MainT α β‖`.
  have hMainT_norm : ∀ α β : ℝ,
      ‖MainT α β‖ = (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ‖Z α‖ * ‖Z β‖ := by
    intro α β
    dsimp only [MainT]
    have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
      linarith
    have hpm1 : ((p - 1 : ℕ) : ℂ) = (((p : ℝ) - 1 : ℝ) : ℂ) := by
      rw [Nat.cast_sub hp.pos]; push_cast; rfl
    rw [hpm1, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1_nn,
      norm_pow, Complex.norm_natCast]
    ring
  -- Combine the modulus-`q` and modulus-`q²` error blocks via the extracted private lemmas.
  set lam : ℝ := (L : ℝ) / (p : ℝ)
  have hZ0_norm : ‖Z 0‖ = (L : ℝ) ^ 2 := by
    rw [hZ_0, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg L)]
  have h2q_inv : (2 : ZMod q) * inv2q = 1 := by
    have : (2 : ZMod q) = (h2q.unit : ZMod q) := h2q.unit_spec.symm
    rw [this]; exact_mod_cast Units.mul_inv h2q.unit
  have h2q2_inv : (2 : ZMod (q ^ 2)) * inv2q2 = 1 := by
    have : (2 : ZMod (q ^ 2)) = (h2q2.unit : ZMod (q ^ 2)) := h2q2.unit_spec.symm
    rw [this]; exact_mod_cast Units.mul_inv h2q2.unit
  have hsum1 := G_I_sharp_q_err_bound hq hp hL_le_p inv2q h2q_inv Z MainT ErrT
    hZ0_norm hZ_le_pL hsum_Zq hMainT_norm hT_err
  have hsum2 := G_I_sharp_q2_err_bound hq hqodd hp inv2q2 h2q2_inv Z MainT ErrT
    hZ_le_pL hsum_Zq2 hMainT_norm hT_err
  dsimp only at hsum1 hsum2
  have hpref1 : ‖((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹‖ = (1 - 1 / (q : ℝ)) / (q : ℝ) ^ 2 := by
    have h1 : ((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹ =
        (((1 - 1 / (q : ℝ)) / (q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg]
    have : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hpref2 : ‖((q : ℂ) ^ 4)⁻¹‖ = 1 / (q : ℝ) ^ 4 := by
    have h1 : ((q : ℂ) ^ 4)⁻¹ = ((1 / (q : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdiff_norm : |G_I_star - Main| ≤
      ((1 - 1 / (q : ℝ)) / (q : ℝ) ^ 2) *
        (((q : ℝ) - 1) * (2 * (L : ℝ) ^ 3 * (1 - lam) / (p : ℝ) +
            2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam) ^ 2) +
         2 * ((((p : ℝ) - 1) / (p : ℝ) ^ 2) * (L : ℝ) ^ 2 * ((q : ℝ) ^ 2 / 4)) +
         ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((q : ℝ) ^ 2 / 4) ^ 2 +
         2 * (((q : ℝ) - 1) * ((L : ℝ) ^ 3 / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2 * (1 - lam)) +
            ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ))) +
         2 * (((q : ℝ) - 1) * Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / 4) * ((L : ℝ) / (p : ℝ)) +
         ((q : ℝ) - 1) ^ 2 * Real.sqrt (q : ℝ) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2)) +
      (1 / (q : ℝ) ^ 4) *
        ((q : ℝ) * ((q : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * ((q : ℝ) ^ 4 / 4) ^ 2 +
         2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) * ((q : ℝ) ^ 4 / 4) * ((L : ℝ) / (p : ℝ)) +
         ((q : ℝ) ^ 3 * ((q : ℝ) - 1) ^ 2 / Real.sqrt 2) * (2 * Real.sqrt (p : ℝ) * (L : ℝ) ^ 2)) := by
    have hC : ‖(G_I_star : ℂ) - (Main : ℂ)‖ = |G_I_star - Main| := by
      have : (G_I_star : ℂ) - (Main : ℂ) = ((G_I_star - Main : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [← hC, hdiff_eq]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul (((1 : ℂ) - (q : ℂ)⁻¹) * ((q : ℂ) ^ 2)⁻¹), norm_mul ((q : ℂ) ^ 4)⁻¹, hpref1, hpref2]
    have hA_nn : 0 ≤ (1 - 1 / (q : ℝ)) / (q : ℝ) ^ 2 := by
      have : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
      exact div_nonneg (by linarith) (sq_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left hsum1 hA_nn) (mul_le_mul_of_nonneg_left hsum2 (by positivity))
  -- Exact algebraic identity matching `(1 - 1/q)^2 * phiISharp q p L`.
  have hphi_eq := phiISharp_algebra (q := q) (p := (p : ℝ)) (L := (L : ℝ)) hq_pos hq1_pos
  have hlow := (abs_sub_le_iff.mp hdiff_norm).2
  dsimp only [Main, lam] at hlow
  dsimp only at hphi_eq
  linarith only [hlow, hphi_eq]

/-! ### Elementary Direct Positivity Proof (ZERO Calculus, ZERO Monotonicity!) -/

/-- Normalized Weil-term bound inside `phiISharp_pos`: all four Weil terms combined divide by
`scale = L^4 / (p q)` to at most `1 - 3/√p + 3/p`. -/
private lemma phiISharp_weil_bound {q p : ℕ} (hq : 3 ≤ q) (hp_ge : (R_I_sharp q) ^ 2 ≤ p) :
    let L : ℝ := ((p : ℝ) - 1) / 2
    let lam : ℝ := L / (p : ℝ)
    let scale : ℝ := L ^ 4 / ((p : ℝ) * (q : ℝ))
    ((1 / (q : ℝ)) * (2 * Real.sqrt (p : ℝ) * L ^ 2 * (1 - lam) ^ 2) +
     (4 / (q : ℝ)) * Real.sqrt (p : ℝ) * L ^ 2 * (1 - lam) +
     2 * (1 - 1 / (q : ℝ)) * Real.sqrt (q : ℝ) * Real.sqrt (p : ℝ) * L ^ 2 +
     Real.sqrt 2 * (q : ℝ) * Real.sqrt (p : ℝ) * L ^ 2) / scale ≤
    1 - 3 / Real.sqrt (p : ℝ) + 3 / (p : ℝ) := by
  dsimp only
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  set r : ℝ := Real.sqrt (q : ℝ)
  have hr_ge : (173 : ℝ) / 100 ≤ r := le_trans sqrt_three_ge (Real.sqrt_le_sqrt hqR)
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_gt : 4 * Real.sqrt 2 * (q : ℝ) ^ 2 + 8 * (q : ℝ) * r < s := by
    have hR_lt := R_I_sharp_gt_real hq
    have hR_le_s : (R_I_sharp q : ℝ) ≤ s := by
      have hpR : ((R_I_sharp q : ℝ) ^ 2) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (R_I_sharp q : ℝ))]
      exact Real.sqrt_le_sqrt hpR
    exact lt_of_lt_of_le hR_lt hR_le_s
  have hs_ge92 : (92 : ℝ) < s := by
    have h1 : (141 : ℝ) / 100 ≤ Real.sqrt 2 := sqrt_two_ge
    have h2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
    have h3 : (3 : ℝ) * (173 / 100) ≤ (q : ℝ) * r := by nlinarith only [hqR, hr_ge]
    nlinarith only [hs_gt, h1, h2, h3]
  have hs_pos : 0 < s := by linarith only [hs_ge92]
  have hp_sq : s ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hp_ge8464 : (8464 : ℝ) < (p : ℝ) := by nlinarith only [hs_ge92, hp_sq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge8464]
  set L : ℝ := ((p : ℝ) - 1) / 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hp_ge8464]
  set lam : ℝ := L / (p : ℝ)
  have h1lam_eq : 1 - lam = 1 / 2 + 1 / (2 * (p : ℝ)) := by
    dsimp only [lam, L]; field_simp [ne_of_gt hp_pos]; ring
  set scale : ℝ := L ^ 4 / ((p : ℝ) * (q : ℝ))
  have hW_quad : 2 * (1 - lam) ^ 2 + 4 * (1 - lam) ≤ 5 / 2 + 4 / (p : ℝ) := by
    rw [h1lam_eq]
    have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp_pos]; nlinarith only [hp_ge8464]
    have hexp : 2 * (1 / 2 + 1 / (2 * (p : ℝ))) ^ 2 + 4 * (1 / 2 + 1 / (2 * (p : ℝ))) =
        5 / 2 + 3 * (1 / (p : ℝ)) + (1 / 2) * (1 / (p : ℝ) ^ 2) := by
      field_simp [ne_of_gt hp_pos]; ring
    have h4p : 4 / (p : ℝ) = 4 * (1 / (p : ℝ)) := by ring
    have hp_inv_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith only [hexp, hinv, h4p, hp_inv_nn]
  have hW_coef_le :
      4 * (Real.sqrt 2 * (q : ℝ) ^ 2 + 2 * ((q : ℝ) - 1) * r +
           2 * (1 - lam) ^ 2 + 4 * (1 - lam)) ≤ s - 3 := by
    have h16p : 16 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith only [hp_ge8464]
    have h8r : (138 : ℝ) / 10 ≤ 8 * r := by linarith only [hr_ge]
    have hexp : 4 * (Real.sqrt 2 * (q : ℝ) ^ 2 + 2 * ((q : ℝ) - 1) * r +
          2 * (1 - lam) ^ 2 + 4 * (1 - lam)) =
        4 * Real.sqrt 2 * (q : ℝ) ^ 2 + 8 * (q : ℝ) * r - 8 * r +
          4 * (2 * (1 - lam) ^ 2 + 4 * (1 - lam)) := by ring
    have h4x : 4 * (5 / 2 + 4 / (p : ℝ)) = 10 + 16 / (p : ℝ) := by ring
    linarith only [hexp, hW_quad, h4x, hs_gt, h16p, h8r]
  have hW_ratio : (p : ℝ) * s / L ^ 2 = (4 / s) * ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) := by
    dsimp only [L]; field_simp [ne_of_gt hs_pos, show (p : ℝ) - 1 ≠ 0 by linarith only [hp_ge8464]]
    nlinarith only [hp_sq]
  have hpp1_sq : (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 ≤ 1 + 3 / (p : ℝ) := by
    have hd : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp_ge8464]
    rw [div_le_iff₀ hd]
    have hexp : (1 + 3 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2 = (p : ℝ) ^ 2 + (p : ℝ) - 5 + 3 / (p : ℝ) := by
      field_simp [ne_of_gt hp_pos]; ring
    have h3p : 0 ≤ 3 / (p : ℝ) := by positivity
    linarith only [hexp, hp_ge8464, h3p]
  have hident :
      ((1 / (q : ℝ)) * (2 * s * L ^ 2 * (1 - lam) ^ 2) +
       (4 / (q : ℝ)) * s * L ^ 2 * (1 - lam) +
       2 * (1 - 1 / (q : ℝ)) * r * s * L ^ 2 +
       Real.sqrt 2 * (q : ℝ) * s * L ^ 2) / scale =
      ((p : ℝ) * s / L ^ 2) *
        (Real.sqrt 2 * (q : ℝ) ^ 2 + 2 * ((q : ℝ) - 1) * r +
         2 * (1 - lam) ^ 2 + 4 * (1 - lam)) := by
    dsimp only [scale]; field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos, ne_of_gt hL_pos]; ring
  rw [hident, hW_ratio]
  have hA : (4 / s) * (Real.sqrt 2 * (q : ℝ) ^ 2 + 2 * ((q : ℝ) - 1) * r +
      2 * (1 - lam) ^ 2 + 4 * (1 - lam)) ≤ (s - 3) / s := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hW_coef_le (le_of_lt hs_pos)
  have hre : (4 / s) * ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
      (Real.sqrt 2 * (q : ℝ) ^ 2 + 2 * ((q : ℝ) - 1) * r +
       2 * (1 - lam) ^ 2 + 4 * (1 - lam)) =
      ((4 / s) * (Real.sqrt 2 * (q : ℝ) ^ 2 + 2 * ((q : ℝ) - 1) * r +
       2 * (1 - lam) ^ 2 + 4 * (1 - lam))) * ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) := by ring
  rw [hre]
  have hstep1 := mul_le_mul hA hpp1_sq (by positivity) (div_nonneg (by linarith only [hs_ge92]) (le_of_lt hs_pos))
  have hstep2 : ((s - 3) / s) * (1 + 3 / (p : ℝ)) ≤ 1 - 3 / s + 3 / (p : ℝ) := by
    have hsub : (s - 3) / s = 1 - 3 / s := by field_simp [ne_of_gt hs_pos]
    rw [hsub]
    have hpos9 : 0 ≤ (3 / s) * (3 / (p : ℝ)) := by positivity
    linarith only [hpos9, show (1 - 3 / s) * (1 + 3 / (p : ℝ)) = 1 - 3 / s + 3 / (p : ℝ) - (3 / s) * (3 / (p : ℝ)) by ring]
  exact le_trans hstep1 hstep2

/-- Normalized non-Weil error bound inside `phiISharp_pos`: the eight non-Weil error terms, grouped
in four sums and divided by `scale = L^4 / (p q)`, total at most `10 / p`. -/
private lemma phiISharp_nonweil_bound {q p : ℕ} (hq : 3 ≤ q) (hp_ge : (R_I_sharp q) ^ 2 ≤ p) :
    let L : ℝ := ((p : ℝ) - 1) / 2
    let lam : ℝ := L / (p : ℝ)
    let scale : ℝ := L ^ 4 / ((p : ℝ) * (q : ℝ))
    (((q : ℝ) / (2 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * L ^ 2) / scale +
    (((q : ℝ) ^ 3 / 16) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) +
     ((q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2)) / scale +
    ((1 / (q : ℝ)) * (2 * L ^ 3 * (1 - lam) / (p : ℝ)) + (2 / (q : ℝ)) * (L ^ 3 / (p : ℝ))) / scale +
    (((q : ℝ) / (2 * ((q : ℝ) - 1))) * (L / (p : ℝ)) +
     ((q : ℝ) * Real.sqrt (q : ℝ) / 2) * (L / (p : ℝ)) +
     ((q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1))) * (L / (p : ℝ))) / scale ≤
    10 / (p : ℝ) := by
  dsimp only
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hqR]
  have hq1_ge : (2 : ℝ) ≤ (q : ℝ) - 1 := by linarith only [hqR]
  set r : ℝ := Real.sqrt (q : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_sq : r ^ 2 = (q : ℝ) := Real.sq_sqrt (le_of_lt hq_pos)
  have hr_ge : (173 : ℝ) / 100 ≤ r := le_trans sqrt_three_ge (Real.sqrt_le_sqrt hqR)
  have hr_le_q : r ≤ (q : ℝ) := by nlinarith only [hqR, hr_sq, hr_pos]
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_gt : 4 * Real.sqrt 2 * (q : ℝ) ^ 2 + 8 * (q : ℝ) * r < s := by
    have hR_lt := R_I_sharp_gt_real hq
    have hR_le_s : (R_I_sharp q : ℝ) ≤ s := by
      have hpR : ((R_I_sharp q : ℝ) ^ 2) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (R_I_sharp q : ℝ))]
      exact Real.sqrt_le_sqrt hpR
    exact lt_of_lt_of_le hR_lt hR_le_s
  have hs_ge92 : (92 : ℝ) < s := by
    have h1 : (141 : ℝ) / 100 ≤ Real.sqrt 2 := sqrt_two_ge
    have h2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
    have h3 : (3 : ℝ) * (173 / 100) ≤ (q : ℝ) * r := by nlinarith only [hqR, hr_ge]
    nlinarith only [hs_gt, h1, h2, h3]
  have hp_sq : s ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hp_ge8464 : (8464 : ℝ) < (p : ℝ) := by nlinarith only [hs_ge92, hp_sq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge8464]
  have hpm1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith only [hp_ge8464]
  have hp_ge_32q4 : 32 * (q : ℝ) ^ 4 < (p : ℝ) := by
    have h1 : 4 * Real.sqrt 2 * (q : ℝ) ^ 2 < s := by nlinarith only [hs_gt, hq_pos, hr_pos]
    have hsq : (4 * Real.sqrt 2 * (q : ℝ) ^ 2) ^ 2 = 32 * (q : ℝ) ^ 4 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hnn : 0 ≤ 4 * Real.sqrt 2 * (q : ℝ) ^ 2 := by positivity
    nlinarith only [h1, hsq, hp_sq, hnn]
  set L : ℝ := ((p : ℝ) - 1) / 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hp_ge8464]
  have hL_ge : (p : ℝ) * 499 / 1000 ≤ L := by dsimp only [L]; linarith only [hp_ge8464]
  set lam : ℝ := L / (p : ℝ)
  have h1lam_eq : 1 - lam = 1 / 2 + 1 / (2 * (p : ℝ)) := by
    dsimp only [lam, L]; field_simp [ne_of_gt hp_pos]; ring
  set scale : ℝ := L ^ 4 / ((p : ℝ) * (q : ℝ))
  have h1_L : 1 / L ≤ 21 / (10 * (p : ℝ)) := by
    rw [div_le_div_iff₀ hL_pos (by positivity)]; linarith only [hL_ge]
  have hq_pow := q_pow_bounds hq
  have hL2_ge : (p : ℝ) ^ 2 / 5 ≤ L ^ 2 := by
    have h1 : ((p : ℝ) * 499 / 1000) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
    have h2 : ((p : ℝ) * 499 / 1000) ^ 2 = (499 ^ 2 / 1000 ^ 2 : ℝ) * (p : ℝ) ^ 2 := by ring
    rw [h2] at h1
    have h3 : (1 / 5 : ℝ) * (p : ℝ) ^ 2 ≤ (499 ^ 2 / 1000 ^ 2 : ℝ) * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (p : ℝ))
    linarith only [h1, h3]
  have hN1 : ((q : ℝ) / (2 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * L ^ 2 / scale ≤ 1 / (p : ℝ) := by
    have hid : ((q : ℝ) / (2 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * L ^ 2 / scale =
        ((q : ℝ) ^ 2 / (2 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / ((p : ℝ) * L ^ 2)) := by
      dsimp only [scale]; field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos, ne_of_gt hp_pos, ne_of_gt hL_pos]
    rw [hid]
    have hq2_le : (q : ℝ) ^ 2 / (2 * ((q : ℝ) - 1)) ≤ (q : ℝ) ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [hq1_ge])
    have hfrac : ((p : ℝ) - 1) / ((p : ℝ) * L ^ 2) ≤ 5 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpm1 : ((p : ℝ) - 1) * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by nlinarith only [sq_nonneg (p : ℝ)]
      have h5 : (p : ℝ) ^ 3 ≤ 5 * ((p : ℝ) * L ^ 2) := by
        have := mul_le_mul_of_nonneg_left hL2_ge (le_of_lt hp_pos)
        linarith only [this, show (p : ℝ) * ((p : ℝ) ^ 2 / 5) = (p : ℝ) ^ 3 / 5 by ring]
      linarith only [hpm1, h5]
    have hmul := mul_le_mul hq2_le hfrac (div_nonneg hpm1_nn (by positivity)) (by positivity)
    have hfin : ((q : ℝ) ^ 2 / 4) * (5 / (p : ℝ) ^ 2) ≤ 1 / (p : ℝ) := by
      have : ((q : ℝ) ^ 2 / 4) * (5 / (p : ℝ) ^ 2) = 5 * (q : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) := by ring
      rw [this, div_le_div_iff₀ (by positivity) hp_pos]
      have hq2_le_p : 5 * (q : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
        linarith only [hp_ge_32q4, hq_pow.1, hq_pow.2.1, hq_pow.2.2]
      have := mul_le_mul_of_nonneg_right hq2_le_p (le_of_lt hp_pos)
      linarith only [this, show 4 * (p : ℝ) * (p : ℝ) = 4 * (p : ℝ) ^ 2 by ring]
    exact le_trans hmul hfin
  have hN23 : (((q : ℝ) ^ 3 / 16) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) +
      ((q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2)) / scale ≤ 1 / (p : ℝ) := by
    have hq7 : (q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1)) ≤ (q : ℝ) ^ 7 / 32 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hq1_ge])
    have hq3_le : (q : ℝ) ^ 3 / 16 ≤ (q : ℝ) ^ 7 / 32 := by
      have hq2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
      have h1 : (81 : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith only [hq2, show (q : ℝ) ^ 4 = ((q : ℝ) ^ 2) ^ 2 by ring]
      have h2 : (q : ℝ) ^ 7 = (q : ℝ) ^ 3 * (q : ℝ) ^ 4 := by ring
      nlinarith only [h1, h2, show (0 : ℝ) ≤ (q : ℝ) ^ 3 by positivity]
    have hnum_le : ((q : ℝ) ^ 3 / 16) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) +
        ((q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) ≤ ((q : ℝ) ^ 7 / 16) * (1 / (p : ℝ)) := by
      have hp1 : ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hp_pos]; nlinarith only [hp_pos]
      have hsum : (q : ℝ) ^ 3 / 16 + (q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1)) ≤ (q : ℝ) ^ 7 / 16 := by
        linarith only [hq3_le, hq7]
      have : ((q : ℝ) ^ 3 / 16) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) +
          ((q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) =
          ((q : ℝ) ^ 3 / 16 + (q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by ring
      rw [this]; exact mul_le_mul hsum hp1 (div_nonneg hpm1_nn (by positivity)) (by positivity)
    have hL4_ge25 : (p : ℝ) ^ 4 / 25 ≤ L ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hL2_ge 2
      linarith only [h1, show ((p : ℝ) ^ 2 / 5) ^ 2 = (p : ℝ) ^ 4 / 25 by ring, show (L ^ 2) ^ 2 = L ^ 4 by ring]
    have hscale_ge : (p : ℝ) ^ 3 / (25 * (q : ℝ)) ≤ scale := by
      dsimp only [scale]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hL4_ge25 (by positivity : (0 : ℝ) ≤ 25 * (q : ℝ))
      linarith only [this, show (p : ℝ) ^ 3 * ((p : ℝ) * (q : ℝ)) = (p : ℝ) ^ 4 / 25 * (25 * (q : ℝ)) by ring]
    calc _ ≤ (((q : ℝ) ^ 7 / 16) * (1 / (p : ℝ))) / ((p : ℝ) ^ 3 / (25 * (q : ℝ))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hscale_ge
      _ = 25 * (q : ℝ) ^ 8 / (16 * (p : ℝ) ^ 4) := by field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
      _ ≤ 1 / (p : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hp_pos]
          have hq8_le_p2 : 1024 * (q : ℝ) ^ 8 < (p : ℝ) ^ 2 := by
            have : (32 * (q : ℝ) ^ 4) ^ 2 < (p : ℝ) ^ 2 := by
              nlinarith only [hp_ge_32q4, show (0 : ℝ) ≤ (q : ℝ) ^ 4 by positivity]
            linarith only [this, show (32 * (q : ℝ) ^ 4) ^ 2 = 1024 * (q : ℝ) ^ 8 by ring]
          have hp2_le_p3 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
            have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (p : ℝ) by linarith only [hp_ge8464]) (sq_nonneg (p : ℝ))
            linarith only [this, show (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) ^ 3 by ring]
          have hstep : 25 * (q : ℝ) ^ 8 ≤ 16 * (p : ℝ) ^ 3 := by
            linarith only [hq8_le_p2, hp2_le_p3, show (0 : ℝ) ≤ (q : ℝ) ^ 8 by positivity]
          have := mul_le_mul_of_nonneg_right hstep (le_of_lt hp_pos)
          linarith only [this, show 16 * (p : ℝ) ^ 3 * (p : ℝ) = 16 * (p : ℝ) ^ 4 by ring]
  have hN45 : ((1 / (q : ℝ)) * (2 * L ^ 3 * (1 - lam) / (p : ℝ)) + (2 / (q : ℝ)) * (L ^ 3 / (p : ℝ))) / scale ≤
      7 / (p : ℝ) := by
    have hid : ((1 / (q : ℝ)) * (2 * L ^ 3 * (1 - lam) / (p : ℝ)) + (2 / (q : ℝ)) * (L ^ 3 / (p : ℝ))) / scale =
        (2 * (1 - lam) + 2) * (1 / L) := by
      dsimp only [scale]; field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos, ne_of_gt hL_pos]
    rw [hid]
    have h1l_le : 1 - lam ≤ 6 / 10 := by
      rw [h1lam_eq]
      have : 1 / (2 * (p : ℝ)) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hp_ge8464]
      linarith only [this]
    have hmul := mul_le_mul (show 2 * (1 - lam) + 2 ≤ 32 / 10 by linarith only [h1l_le]) h1_L (by positivity) (by norm_num)
    have hfin : (32 / 10 : ℝ) * (21 / (10 * (p : ℝ))) ≤ 7 / (p : ℝ) := by
      rw [show (32 / 10 : ℝ) * (21 / (10 * (p : ℝ))) = (672 / 100) / (p : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp_pos)
    exact le_trans hmul hfin
  have hN6 : (((q : ℝ) / (2 * ((q : ℝ) - 1))) * (L / (p : ℝ)) +
      ((q : ℝ) * r / 2) * (L / (p : ℝ)) +
      ((q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1))) * (L / (p : ℝ))) / scale ≤ 1 / (p : ℝ) := by
    have hid : (((q : ℝ) / (2 * ((q : ℝ) - 1))) * (L / (p : ℝ)) +
        ((q : ℝ) * r / 2) * (L / (p : ℝ)) +
        ((q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1))) * (L / (p : ℝ))) / scale =
        (((q : ℝ) / (2 * ((q : ℝ) - 1))) + (q : ℝ) * r / 2 +
         (q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1))) * ((q : ℝ) / L ^ 3) := by
      dsimp only [scale]; field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos, ne_of_gt hp_pos, ne_of_gt hL_pos]
    rw [hid]
    have ha : (q : ℝ) / (2 * ((q : ℝ) - 1)) ≤ (q : ℝ) ^ 4 := by
      have : (q : ℝ) / (2 * ((q : ℝ) - 1)) ≤ (q : ℝ) := div_le_self (le_of_lt hq_pos) (by linarith only [hq1_ge])
      linarith only [this, hq_pow.1, hq_pow.2.1, hq_pow.2.2]
    have hb : (q : ℝ) * r / 2 ≤ (q : ℝ) ^ 4 := by
      have : (q : ℝ) * r ≤ (q : ℝ) ^ 2 := by nlinarith only [hr_le_q, hq_pos]
      linarith only [this, hq_pow.2.1, hq_pow.2.2, show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity]
    have hc : (q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1)) ≤ (q : ℝ) ^ 4 := by
      refine div_le_self (by positivity) ?_
      have h2 := sqrt_two_ge
      nlinarith only [h2, hq1_ge]
    have hcoeff : (q : ℝ) / (2 * ((q : ℝ) - 1)) + (q : ℝ) * r / 2 +
        (q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1)) ≤ 3 * (q : ℝ) ^ 4 := by linarith only [ha, hb, hc]
    have hL3_ge10 : (p : ℝ) ^ 3 / 10 ≤ L ^ 3 := by
      have h2 : ((p : ℝ) * 499 / 1000) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hL_ge 3
      have h3 : (p : ℝ) ^ 3 / 10 ≤ ((p : ℝ) * 499 / 1000) ^ 3 := by
        rw [show ((p : ℝ) * 499 / 1000) ^ 3 = (499 ^ 3 / 1000 ^ 3 : ℝ) * (p : ℝ) ^ 3 by ring]
        have := mul_le_mul_of_nonneg_right (by norm_num : (1 / 10 : ℝ) ≤ 499 ^ 3 / 1000 ^ 3)
          (show (0 : ℝ) ≤ (p : ℝ) ^ 3 by positivity)
        linarith only [this]
      exact le_trans h3 h2
    have hqL3 : (q : ℝ) / L ^ 3 ≤ 10 * (q : ℝ) / (p : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hL3_ge10 (by positivity : (0 : ℝ) ≤ 10 * (q : ℝ))
      linarith only [this, show 10 * (q : ℝ) * ((p : ℝ) ^ 3 / 10) = (q : ℝ) * (p : ℝ) ^ 3 by ring]
    have hmul := mul_le_mul hcoeff hqL3 (by positivity) (by positivity)
    have hfin : (3 * (q : ℝ) ^ 4) * (10 * (q : ℝ) / (p : ℝ) ^ 3) ≤ 1 / (p : ℝ) := by
      rw [show (3 * (q : ℝ) ^ 4) * (10 * (q : ℝ) / (p : ℝ) ^ 3) = 30 * (q : ℝ) ^ 5 / (p : ℝ) ^ 3 by ring,
        div_le_div_iff₀ (by positivity) hp_pos]
      have hq5 : (q : ℝ) ^ 5 ≤ (q : ℝ) ^ 8 := by
        have hq3_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := by linarith only [hqR, hq_pow.1, hq_pow.2.1]
        nlinarith only [hq3_ge1, show (q : ℝ) ^ 8 = (q : ℝ) ^ 5 * (q : ℝ) ^ 3 by ring, show (0 : ℝ) ≤ (q : ℝ) ^ 5 by positivity]
      have hp2 : 1024 * (q : ℝ) ^ 8 < (p : ℝ) ^ 2 := by
        have : (32 * (q : ℝ) ^ 4) ^ 2 < (p : ℝ) ^ 2 := by nlinarith only [hp_ge_32q4, show (0 : ℝ) ≤ (q : ℝ) ^ 4 by positivity]
        linarith only [this, show (32 * (q : ℝ) ^ 4) ^ 2 = 1024 * (q : ℝ) ^ 8 by ring]
      have hq5_le_p2 : 30 * (q : ℝ) ^ 5 ≤ (p : ℝ) ^ 2 := by linarith only [hq5, hp2, show (0 : ℝ) ≤ (q : ℝ) ^ 5 by positivity]
      have := mul_le_mul_of_nonneg_right hq5_le_p2 (le_of_lt hp_pos)
      linarith only [this, show (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) ^ 3 by ring]
    exact le_trans hmul hfin
  have h10 : 1 / (p : ℝ) + 1 / (p : ℝ) + 7 / (p : ℝ) + 1 / (p : ℝ) = 10 / (p : ℝ) := by ring
  dsimp only [lam] at hN45 ⊢
  linarith only [hN1, hN23, hN45, hN6, h10]

/-- Direct positivity of `phiISharp q p ((p - 1)/2)` for EVERY `q ≥ 3` and EVERY odd `p ≥ (R_I^*(q))²`. -/
theorem phiISharp_pos {q p : ℕ} (hq : 3 ≤ q) (hp_ge : (R_I_sharp q) ^ 2 ≤ p) :
    0 < phiISharp q (p : ℝ) (((p : ℝ) - 1) / 2) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  set r : ℝ := Real.sqrt (q : ℝ)
  have hr_ge : (173 : ℝ) / 100 ≤ r := le_trans sqrt_three_ge (Real.sqrt_le_sqrt hqR)
  set s : ℝ := Real.sqrt (p : ℝ)
  have hs_gt : 4 * Real.sqrt 2 * (q : ℝ) ^ 2 + 8 * (q : ℝ) * r < s := by
    have hR_lt := R_I_sharp_gt_real hq
    have hR_le_s : (R_I_sharp q : ℝ) ≤ s := by
      have hpR : ((R_I_sharp q : ℝ) ^ 2) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (R_I_sharp q : ℝ))]
      exact Real.sqrt_le_sqrt hpR
    exact lt_of_lt_of_le hR_lt hR_le_s
  have hs_ge92 : (92 : ℝ) < s := by
    have h1 : (141 : ℝ) / 100 ≤ Real.sqrt 2 := sqrt_two_ge
    have h2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR]
    have h3 : (3 : ℝ) * (173 / 100) ≤ (q : ℝ) * r := by nlinarith only [hqR, hr_ge]
    nlinarith only [hs_gt, h1, h2, h3]
  have hs_pos : 0 < s := by linarith only [hs_ge92]
  have hp_sq : s ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hp_ge8464 : (8464 : ℝ) < (p : ℝ) := by nlinarith only [hs_ge92, hp_sq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge8464]
  set L : ℝ := ((p : ℝ) - 1) / 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hp_ge8464]
  set lam : ℝ := L / (p : ℝ)
  set scale : ℝ := L ^ 4 / ((p : ℝ) * (q : ℝ))
  have hscale_pos : 0 < scale := by positivity
  have hWeil := phiISharp_weil_bound hq hp_ge
  have hNonWeil := phiISharp_nonweil_bound hq hp_ge
  dsimp only at hWeil hNonWeil
  have hmain_norm : ((p : ℝ) - 1) * L ^ 4 / ((p : ℝ) ^ 2 * (q : ℝ)) / scale = 1 - 1 / (p : ℝ) := by
    dsimp only [scale]; field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos, ne_of_gt hL_pos]
  have hmargin : (0 : ℝ) < 3 / s - 14 / (p : ℝ) := by
    rw [sub_pos, div_lt_div_iff₀ hp_pos hs_pos]; nlinarith only [hs_ge92, hp_sq]
  have hphi_div : 0 < phiISharp q (p : ℝ) L / scale := by
    unfold phiISharp
    have hsplit_div :
        (((p : ℝ) - 1) * L ^ 4 / ((p : ℝ) ^ 2 * (q : ℝ)) -
          (((q : ℝ) / (2 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * L ^ 2 +
           ((q : ℝ) ^ 3 / 16) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) +
           ((q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) +
           (1 / (q : ℝ)) * (2 * L ^ 3 * (1 - lam) / (p : ℝ) + 2 * s * L ^ 2 * (1 - lam) ^ 2) +
           (2 / (q : ℝ)) * (L ^ 3 / (p : ℝ)) + (4 / (q : ℝ)) * s * L ^ 2 * (1 - lam) +
           ((q : ℝ) / (2 * ((q : ℝ) - 1))) * (L / (p : ℝ)) +
           ((q : ℝ) * r / 2) * (L / (p : ℝ)) +
           2 * (1 - 1 / (q : ℝ)) * r * s * L ^ 2 +
           ((q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1))) * (L / (p : ℝ)) +
           Real.sqrt 2 * (q : ℝ) * s * L ^ 2)) / scale =
        ((p : ℝ) - 1) * L ^ 4 / ((p : ℝ) ^ 2 * (q : ℝ)) / scale -
        (((1 / (q : ℝ)) * (2 * s * L ^ 2 * (1 - lam) ^ 2) +
          (4 / (q : ℝ)) * s * L ^ 2 * (1 - lam) +
          2 * (1 - 1 / (q : ℝ)) * r * s * L ^ 2 +
          Real.sqrt 2 * (q : ℝ) * s * L ^ 2) / scale +
         ((((q : ℝ) / (2 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * L ^ 2) / scale +
          (((q : ℝ) ^ 3 / 16) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) +
           ((q : ℝ) ^ 7 / (16 * ((q : ℝ) - 1))) * (((p : ℝ) - 1) / (p : ℝ) ^ 2)) / scale +
          ((1 / (q : ℝ)) * (2 * L ^ 3 * (1 - lam) / (p : ℝ)) + (2 / (q : ℝ)) * (L ^ 3 / (p : ℝ))) / scale +
          (((q : ℝ) / (2 * ((q : ℝ) - 1))) * (L / (p : ℝ)) +
           ((q : ℝ) * r / 2) * (L / (p : ℝ)) +
           ((q : ℝ) ^ 4 / (2 * Real.sqrt 2 * ((q : ℝ) - 1))) * (L / (p : ℝ))) / scale)) := by
      ring
    dsimp only
    rw [hsplit_div, hmain_norm]
    dsimp only [scale, lam, L, s, r] at hmargin ⊢
    have h14 : 1 / (p : ℝ) + 3 / (p : ℝ) + 10 / (p : ℝ) = 14 / (p : ℝ) := by ring
    linarith only [hWeil, hNonWeil, hmargin, h14]
  exact (div_pos_iff_of_pos_right hscale_pos).mp hphi_div

/-! ### Sharpened Step Theorem (`theorem1_I_step_sharp`, `theorem1_step_sharp`) -/

/-- **Theorem 1(b), sharpened (I-step)**: For every odd prime `q` and every prime
`p ≥ (R_I^*(q))²`, `p` admits an I-witness (assuming `WeilKloostermanBound`, applied only at `p`). -/
theorem theorem1_I_step_sharp (hWeil : WeilKloostermanBound)
    {q p : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (hp_ge : (R_I_sharp q) ^ 2 ≤ p) :
    HasIWitness q p := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le; rcases hqodd with ⟨r, rfl⟩; omega
  have hR_ge3 : 93 ≤ R_I_sharp q := by
    have hq2 : 9 ≤ q ^ 2 := by nlinarith
    have hq3' : 27 ≤ q ^ 3 := by nlinarith [show q ^ 3 = q * q ^ 2 by ring]
    have hq4 : 81 ≤ q ^ 4 := by nlinarith [show q ^ 4 = q ^ 2 * q ^ 2 by ring]
    have h1 : 2592 ≤ 32 * q ^ 4 := by omega
    have h2 : 1728 ≤ 64 * q ^ 3 := by omega
    have hs1 : 50 ≤ Nat.sqrt (32 * q ^ 4) := Nat.le_sqrt.mpr (by omega)
    have hs2 : 41 ≤ Nat.sqrt (64 * q ^ 3) := Nat.le_sqrt.mpr (by omega)
    unfold R_I_sharp; omega
  have hp_big : 8649 ≤ p := le_trans (by norm_num : 8649 ≤ 93 ^ 2)
    (le_trans (Nat.pow_le_pow_left hR_ge3 2) hp_ge)
  have hp2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set L : ℕ := (p - 1) / 2
  have h2L : 2 * L = p - 1 := by rcases hpodd with ⟨k, rfl⟩; omega
  have hL_le_p : L ≤ p := by omega
  have hL_R : (L : ℝ) = ((p : ℝ) - 1) / 2 := by
    have h1 : (2 : ℝ) * (L : ℝ) = (p : ℝ) - 1 := by
      have : ((2 * L : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h2L
      rw [Nat.cast_mul, Nat.cast_sub hp.pos] at this; push_cast at this; linarith
    linarith
  set τ : ℤ := (L : ℤ)
  set S : Finset ℤ := Finset.Icc (τ - (L : ℤ)) (τ + (L : ℤ))
  have hG_ge := G_I_sharp_ge hWeil hq hqodd hp hp2 hL_le_p τ
  dsimp only at hG_ge
  have hphi_pos : 0 < phiISharp q (p : ℝ) (L : ℝ) := by
    rw [hL_R]; exact phiISharp_pos hq3 hp_ge
  have h1q_pos : (0 : ℝ) < 1 - 1 / (q : ℝ) := by
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hG_pos : (0 : ℝ) < ∑ u ∈ S, ∑ v ∈ S,
      if (2 : ZMod p) * (u : ZMod p) * (v : ZMod p) = 1 ∧
         (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
         (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
      then (fejerWeight L (u - τ) : ℝ) * (fejerWeight L (v - τ) : ℝ)
      else 0 :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos h1q_pos) hphi_pos) hG_ge
  -- Extract a positive-weight pair `(u, v)` from the positive sum.
  have hex : ∃ u ∈ S, ∃ v ∈ S,
      (2 : ZMod p) * (u : ZMod p) * (v : ZMod p) = 1 ∧
      (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
      (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1 ∧
      0 < fejerWeight L (u - τ) ∧ 0 < fejerWeight L (v - τ) := by
    by_contra hnone
    push Not at hnone
    have hsum0 : (∑ u ∈ S, ∑ v ∈ S,
        if (2 : ZMod p) * (u : ZMod p) * (v : ZMod p) = 1 ∧
           (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) = 1 ∧
           (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) ≠ 1
        then (fejerWeight L (u - τ) : ℝ) * (fejerWeight L (v - τ) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      split_ifs with hc
      · by_cases hu0 : 0 < fejerWeight L (u - τ)
        · have hv0 : fejerWeight L (v - τ) = 0 :=
            Nat.eq_zero_of_le_zero (hnone u hu v hv hc.1 hc.2.1 hc.2.2 hu0)
          simp [hv0]
        · have hu0' : fejerWeight L (u - τ) = 0 := by omega
          simp [hu0']
      · rfl
    linarith
  rcases hex with ⟨u, _, v, _, hp_eq, hq_eq, hq2_ne, hwu, hwv⟩
  have hu_abs : (u - τ).natAbs < L := fejerWeight_pos_iff.mp hwu
  have hv_abs : (v - τ).natAbs < L := fejerWeight_pos_iff.mp hwv
  have hu_pos : 1 ≤ u := by dsimp only [τ] at hu_abs; omega
  have hu_lt : u < (p : ℤ) := by dsimp only [τ] at hu_abs; omega
  have hv_pos : 1 ≤ v := by dsimp only [τ] at hv_abs; omega
  have hv_lt : v < (p : ℤ) := by dsimp only [τ] at hv_abs; omega
  set D : ℕ := u.toNat
  set m : ℕ := v.toNat
  have hD_eq : (D : ℤ) = u := Int.toNat_of_nonneg (by omega)
  have hm_eq : (m : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hD1 : 1 ≤ D := by omega
  have hDp : D < p := by omega
  have hm1 : 1 ≤ m := by omega
  have hmp : m < p := by omega
  have h2Dm_ge : 1 ≤ 2 * D * m := by nlinarith
  have hp_dvd : p ∣ 2 * D * m - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2Dm_ge, Nat.cast_one]
    have : ((2 * D * m : ℕ) : ZMod p) = (2 : ZMod p) * (u : ZMod p) * (v : ZMod p) := by
      rw [← hD_eq, ← hm_eq]; push_cast; rfl
    rw [this, hp_eq, sub_self]
  have hq_dvd : q ∣ 2 * D * m - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2Dm_ge, Nat.cast_one]
    have : ((2 * D * m : ℕ) : ZMod q) = (2 : ZMod q) * (u : ZMod q) * (v : ZMod q) := by
      rw [← hD_eq, ← hm_eq]; push_cast; rfl
    rw [this, hq_eq, sub_self]
  have hq2_ndvd : ¬ q ^ 2 ∣ 2 * D * m - 1 := by
    intro hd
    apply hq2_ne
    have h0 : ((2 * D * m - 1 : ℕ) : ZMod (q ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub h2Dm_ge, Nat.cast_one] at h0
    have : ((2 * D * m : ℕ) : ZMod (q ^ 2)) =
        (2 : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) * (v : ZMod (q ^ 2)) := by
      rw [← hD_eq, ← hm_eq]; push_cast; rfl
    rw [this] at h0
    exact sub_eq_zero.mp h0
  have hpq_ne : p ≠ q := by
    intro heq; subst heq
    have h1 : 32 * p ^ 4 < (R_I_sharp p) ^ 2 := by
      have := R_I_sharp_gt_real hq3
      have hsq : (4 * Real.sqrt 2 * (p : ℝ) ^ 2) ^ 2 = 32 * (p : ℝ) ^ 4 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hR : (4 * Real.sqrt 2 * (p : ℝ) ^ 2) < (R_I_sharp p : ℝ) := by
        have : 0 ≤ 8 * (p : ℝ) * Real.sqrt (p : ℝ) := by positivity
        linarith
      have hRsq : 32 * (p : ℝ) ^ 4 < ((R_I_sharp p : ℝ) ^ 2) := by
        have hnn : 0 ≤ 4 * Real.sqrt 2 * (p : ℝ) ^ 2 := by positivity
        nlinarith [hR, hsq, hnn]
      exact_mod_cast hRsq
    have h2 : p < 32 * p ^ 4 := by
      have hp_le : p ≤ p ^ 4 := Nat.le_self_pow (by decide) p
      omega
    omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq_ne
  have hpq_dvd : p * q ∣ 2 * D * m - 1 := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hkq_ndvd : ¬ q ∣ (2 * D * m - 1) / (p * q) := by
    intro hd
    apply hq2_ndvd
    rcases hd with ⟨t, ht⟩
    have heq : 2 * D * m - 1 = p * q * (q * t) := by
      have := (Nat.mul_div_cancel' hpq_dvd).symm
      rw [ht] at this; exact this
    refine ⟨p * t, ?_⟩
    rw [heq]; ring
  exact ⟨D, m, hD1, hDp, hm1, hmp, hpq_dvd, hkq_ndvd⟩

/-- **Theorem 1, sharpened (Step Theorem for every odd prime `q`)**:
For every odd prime `q` and every prime `p ≥ P^*(q)`, `p` admits both a P-witness and an
I-witness (assuming `WeilKloostermanBound`, applied only at `p`). -/
theorem theorem1_step_sharp (hWeil : WeilKloostermanBound)
    {q p : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (hp_ge : P_sharp q ≤ p) :
    HasPWitness q p ∧ HasIWitness q p := by
  have hP : (64 * q + 1) ^ 2 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hI : (R_I_sharp q) ^ 2 ≤ p := le_trans (le_max_right _ _) hp_ge
  exact ⟨theorem1_P_step hWeil hq hqodd hp hP, theorem1_I_step_sharp hWeil hq hqodd hp hI⟩

/-- Comparison with the single-residue threshold `P_1(q) = P_bound q`: `P^*(q) ≤ P_1(q)` for every
`q ≥ 3`. -/
theorem P_sharp_le_P_bound {q : ℕ} (hq : 3 ≤ q) : P_sharp q ≤ P_bound q := by
  unfold P_sharp P_bound
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  refine Nat.pow_le_pow_left ?_ 2
  have hs1 : Nat.sqrt (32 * q ^ 4) ≤ 6 * q ^ 2 := by
    have hlt : 32 * q ^ 4 < (6 * q ^ 2 + 1) * (6 * q ^ 2 + 1) := by
      have : (6 * q ^ 2 + 1) * (6 * q ^ 2 + 1) = 36 * q ^ 4 + 12 * q ^ 2 + 1 := by ring
      omega
    exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hlt)
  have hs2 : Nat.sqrt (64 * q ^ 3) ≤ 5 * q ^ 2 := by
    have hlt : 64 * q ^ 3 < (5 * q ^ 2 + 1) * (5 * q ^ 2 + 1) := by
      have h1 : (5 * q ^ 2 + 1) * (5 * q ^ 2 + 1) = 25 * q ^ 4 + 10 * q ^ 2 + 1 := by ring
      have h2 : 64 * q ^ 3 ≤ 25 * q ^ 4 := by
        have : 25 * q ^ 4 = 25 * q * q ^ 3 := by ring
        nlinarith [show 0 ≤ q ^ 3 by exact Nat.zero_le _]
      omega
    exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hlt)
  unfold R_I_sharp
  nlinarith

end CaraianiSemigroup
