/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.Defs
public import CaraianiSemigroup.StepTheorem
public import CaraianiSemigroup.StepTheoremSharp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite Reduction and Caraiani's Largeness Conjecture (Theorems 2 and 3)

Formalizes the finite reduction (Theorem 2) and Caraiani's largeness conjecture (Theorem 3) for
every odd prime `q`, using Lemma C (`Defs.lean`) and Theorem 1 (`StepTheorem.lean` /
`StepTheoremSharp.lean`, modulo `WeilKloostermanBound`):

* **Theorem 2** (`theorem2_finite_reduction`, `theorem2_y_reduction`):
  equivalence of (1) Caraiani Conjectures 2.1 and 2.2 for `q`,
  (2) `W_q = {x ∈ ℚ_{>0} | q ∤ x.num}`, and
  (3) `1 ∈ W_q` and `r, 1/r ∈ W_q` for all primes `r < P(q)` with `r ≠ q`;
  plus the `y`-reduction corollary combining a base bound `y` with a witness range `(y, P(q))`.
* **Theorem 3** (`WqAug`, `WqAugFull`, `theorem3_caraiani_large_Wq`, `theorem3_caraiani_adjoin_q`):
  conditional resolution (assuming `WeilKloostermanBound`) of Caraiani's Section 1 largeness
  conjecture for every odd prime `q`, with explicit bound `B ≥ P(q) - 1 = O(q⁴)`.
-/

@[expose] public section

namespace CaraianiSemigroup

/-! ### Theorem 2: Finite reduction for every odd prime `q` -/

/-- **Theorem 2 (Finite reduction)** (`report.md` §3.2): For every odd prime `q`,
Conjectures 2.1 & 2.2, the full description `W_q = WqTargetSet q`, and the finite prime check
below `P(q)` are pairwise equivalent (given `WeilKloostermanBound`). -/
theorem theorem2_finite_reduction (hWeil : WeilKloostermanBound)
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    ((WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔ (Wq q : Set ℚ) = WqTargetSet q) ∧
    ((Wq q : Set ℚ) = WqTargetSet q ↔
      (1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_bound q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q) := by
  have h2_to_1 : (Wq q : Set ℚ) = WqTargetSet q → WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q :=
    Wq_eq_target_implies_conj21_22
  have h1_to_3 : (WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) →
      (1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_bound q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q := by
    rintro ⟨h21, h22⟩
    refine ⟨?_, ?_⟩
    · have h1q : ¬ q ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt
      simpa using (h22 1 Nat.one_pos).mpr h1q
    · intro r _ hrp hrq
      have hndvd : ¬ q ∣ r := by
        intro hd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hd).symm
      exact ⟨⟨hrp.pos, (h22 r hrp.pos).mpr hndvd⟩, ⟨hrp.pos, h21 r hrp.pos⟩⟩
  have h3_to_2 :
      ((1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_bound q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q) →
      (Wq q : Set ℚ) = WqTargetSet q := by
    rintro ⟨h1, hfin⟩
    have hP_pos : 1 ≤ P_bound q := by
      unfold P_bound
      have : 1 ≤ (64 * q + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      exact le_trans this (le_max_left _ _)
    refine (lemmaC_induction (y := P_bound q - 1) hq hqodd h1 ?_ ?_).1
    · intro r hr hrp hrq
      exact hfin r (by omega) hrp hrq
    · intro p hp hpp _
      exact theorem1_step hWeil hq hqodd hpp (by omega)
  exact ⟨⟨fun h1 => h3_to_2 (h1_to_3 h1), h2_to_1⟩,
    ⟨fun h2 => h1_to_3 (h2_to_1 h2), h3_to_2⟩⟩

/-- **Theorem 2 (`y`-reduction corollary)** (`report.md` §3.2):
For every odd prime `q`, assuming `WeilKloostermanBound` (which supplies witnesses for all primes
`p ≥ P(q)`), if `1 ∈ W_q`, every prime `r ≤ y` (`r ≠ q`) lies in `A_q ∩ B_q`, and every prime
`p ∈ (y, P(q))` (`p ≠ q`) has both a P-witness and an I-witness, then `W_q = WqTargetSet q`
and both Caraiani Conjectures 2.1 and 2.2 hold for `q`. -/
theorem theorem2_y_reduction (hWeil : WeilKloostermanBound)
    {q y : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (h1 : (1 : ℚ) ∈ Wq q)
    (hbase : ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q)
    (hwit : ∀ p : ℕ, y < p → p < P_bound q → p.Prime → p ≠ q →
      HasPWitness q p ∧ HasIWitness q p) :
    (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  refine lemmaC_induction hq hqodd h1 hbase ?_
  intro p hp hpp hpq
  by_cases hlt : p < P_bound q
  · exact hwit p hp hlt hpp hpq
  · exact theorem1_step hWeil hq hqodd hpp (Nat.le_of_not_lt hlt)

/-! ### Theorem 3: Caraiani's largeness conjecture for every odd prime `q` -/

/-- The generating set of Caraiani's augmented semigroup `W_q[B]` (Caraiani 2010 §2):
the generators of `W_q`, `1/q`, and `r, 1/r` for every prime `r ≤ B` with `r ≠ q`. -/
def _root_.CaraianiSemigroupChallenge.WqAugGenSet (q B : ℕ) : Set ℚ :=
  WqGenSet q ∪ {((q : ℚ)⁻¹)} ∪
    {x : ℚ | ∃ r : ℕ, r ≤ B ∧ r.Prime ∧ r ≠ q ∧ (x = (r : ℚ) ∨ x = ((r : ℚ)⁻¹))}

export CaraianiSemigroupChallenge (WqAugGenSet)

/-- Caraiani's augmented multiplicative semigroup `W_q[B] ⊆ ℚ`. -/
def _root_.CaraianiSemigroupChallenge.WqAug (q B : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqAugGenSet q B)

export CaraianiSemigroupChallenge (WqAug)

/-- `W_q[B]` with `q` also adjoined. Assuming `WeilKloostermanBound`, it is all of `ℚ_{>0}` for
every odd prime `q` and every `B ≥ P^*(q) - 1` (`theorem3_caraiani_adjoin_q_sharp`). -/
def _root_.CaraianiSemigroupChallenge.WqAugFull (q B : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqAugGenSet q B ∪ {(q : ℚ)})

export CaraianiSemigroupChallenge (WqAugFull)

theorem Wq_le_WqAug (q B : ℕ) : Wq q ≤ WqAug q B := by
  unfold Wq WqAug
  refine Subsemigroup.closure_mono ?_
  intro x hx
  exact Or.inl (Or.inl hx)

theorem WqAug_le_WqAugFull (q B : ℕ) : WqAug q B ≤ WqAugFull q B :=
  Subsemigroup.closure_mono Set.subset_union_left

theorem WqAug_le_targetSubsemigroup {q : ℕ} (hq : q.Prime) (B : ℕ) :
    WqAug q B ≤ WqTargetSubsemigroup hq := by
  rw [WqAug, Subsemigroup.closure_le]
  intro x hx
  rcases hx with (hxW | rfl) | ⟨r, _, hrp, hrq, rfl | rfl⟩
  · exact Wq_le_targetSubsemigroup hq (Subsemigroup.subset_closure hxW)
  · refine ⟨inv_pos.mpr (Nat.cast_pos.mpr hq.pos), ?_⟩
    have hnum : ((q : ℚ)⁻¹).num = 1 := by
      have hpos : (0 : ℚ) < (q : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hq.pos)
      have hndvd : ((q : ℚ)⁻¹).num ∣ 1 :=
        rat_num_dvd_of_eq_div (Int.natCast_ne_zero.mpr hq.ne_zero) (by simp [one_div])
      have hnum_pos : 0 < ((q : ℚ)⁻¹).num := Rat.num_pos.mpr hpos
      have habs : ((q : ℚ)⁻¹).num.natAbs = 1 :=
        Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hndvd)
      omega
    rw [hnum]
    intro hdvd
    have hle : q ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using Nat.le_of_dvd (by decide) this
    exact absurd hle (not_le_of_gt hq.one_lt)
  · refine ⟨Nat.cast_pos.mpr hrp.pos, ?_⟩
    rw [Rat.num_natCast]
    intro hdvd
    have hdN : q ∣ r := by exact_mod_cast hdvd
    exact hrq ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hdN).symm
  · refine ⟨inv_pos.mpr (Nat.cast_pos.mpr hrp.pos), ?_⟩
    have hnum : ((r : ℚ)⁻¹).num = 1 := by
      have hpos : (0 : ℚ) < (r : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hrp.pos)
      have hndvd : ((r : ℚ)⁻¹).num ∣ 1 :=
        rat_num_dvd_of_eq_div (Int.natCast_ne_zero.mpr hrp.ne_zero) (by simp [one_div])
      have hnum_pos : 0 < ((r : ℚ)⁻¹).num := Rat.num_pos.mpr hpos
      have habs : ((r : ℚ)⁻¹).num.natAbs = 1 :=
        Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hndvd)
      omega
    rw [hnum]
    intro hdvd
    have hle : q ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using Nat.le_of_dvd (by decide) this
    exact absurd hle (not_le_of_gt hq.one_lt)

/-- **Theorem 3 (Caraiani's largeness conjecture, `W_q[B]`)** (`report.md` §3.3):
For every odd prime `q` and every `B ≥ P(q) - 1`, Caraiani's augmented semigroup `W_q[B]`
equals `{x ∈ ℚ_{>0} | q ∤ x.num}` (given `WeilKloostermanBound`). -/
theorem theorem3_caraiani_large_Wq (hWeil : WeilKloostermanBound)
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_bound q - 1 ≤ B) :
    (WqAug q B : Set ℚ) = WqTargetSet q := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rcases hqodd with ⟨r, rfl⟩
    omega
  have hP_big : 37249 ≤ P_bound q := by
    unfold P_bound
    have : 193 ^ 2 ≤ (64 * q + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact le_trans (by norm_num : 37249 ≤ 193 ^ 2) (le_trans this (le_max_left _ _))
  have h2_le_B : 2 ≤ B := by omega
  have h2_ne_q : (2 : ℕ) ≠ q := by omega
  have h2_mem : (2 : ℚ) ∈ WqAug q B :=
    Subsemigroup.subset_closure (Or.inr ⟨2, h2_le_B, Nat.prime_two, h2_ne_q, Or.inl rfl⟩)
  have h2inv_mem : ((2 : ℚ)⁻¹) ∈ WqAug q B :=
    Subsemigroup.subset_closure (Or.inr ⟨2, h2_le_B, Nat.prime_two, h2_ne_q, Or.inr rfl⟩)
  have h1_mem : (1 : ℚ) ∈ WqAug q B := by
    have : (1 : ℚ) = (2 : ℚ) * ((2 : ℚ)⁻¹) := by norm_num
    rw [this]
    exact (WqAug q B).mul_mem h2_mem h2inv_mem
  refine lemmaC_induction_subsemigroup (y := B) hq hqodd
    (Wq_le_WqAug q B) (WqAug_le_targetSubsemigroup hq B) h1_mem ?_ ?_
  · intro r hr hrp hrq
    exact ⟨Subsemigroup.subset_closure (Or.inr ⟨r, hr, hrp, hrq, Or.inl rfl⟩),
      Subsemigroup.subset_closure (Or.inr ⟨r, hr, hrp, hrq, Or.inr rfl⟩)⟩
  · intro p hp hpp _
    exact theorem1_step hWeil hq hqodd hpp (by omega)

/-- **Theorem 3 (adjoining `q` yields all of `ℚ_{>0}`)** (`report.md` §3.3):
For every odd prime `q` and every `B ≥ P(q) - 1`, adjoining `q` to `W_q[B]` generates the
entire positive rational group `ℚ_{>0}` (given `WeilKloostermanBound`). -/
theorem theorem3_caraiani_adjoin_q (hWeil : WeilKloostermanBound)
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_bound q - 1 ≤ B) :
    (WqAugFull q B : Set ℚ) = {x : ℚ | 0 < x} := by
  have hAug : (WqAug q B : Set ℚ) = WqTargetSet q :=
    theorem3_caraiani_large_Wq hWeil hq hqodd hB
  have hq_mem : (q : ℚ) ∈ WqAugFull q B :=
    Subsemigroup.subset_closure (Or.inr rfl)
  ext x
  constructor
  · intro hx
    refine Subsemigroup.closure_induction (s := WqAugGenSet q B ∪ {(q : ℚ)})
      (p := fun y _ => (0 : ℚ) < y) ?_ (fun _ _ _ _ ha hb => mul_pos ha hb) hx
    intro y hy
    rcases hy with hyA | rfl
    · exact (WqAug_le_targetSubsemigroup hq B (Subsemigroup.subset_closure hyA)).1
    · exact Nat.cast_pos.mpr hq.pos
  · intro hxpos
    change 0 < x at hxpos
    -- Pull out all factors of `q` from the numerator `x.num.toNat`.
    have hpull : ∀ n : ℕ, 0 < n → ∃ e m : ℕ, 0 < m ∧ ¬ q ∣ m ∧ n = q ^ e * m := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        by_cases hd : q ∣ n
        · rcases hd with ⟨k, rfl⟩
          have hkpos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
            rw [hk0, mul_zero] at hn
            omega
          have hklt : k < q * k := lt_mul_of_one_lt_left hkpos hq.one_lt
          obtain ⟨e, m, hmpos, hmq, rfl⟩ := ih k hklt hkpos
          refine ⟨e + 1, m, hmpos, hmq, ?_⟩
          rw [pow_succ']
          ring
        · exact ⟨0, n, hn, hd, by simp⟩
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hxpos
    set a : ℕ := x.num.toNat
    have ha_eq : (a : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hapos : 0 < a := by omega
    obtain ⟨e, m, hmpos, hmq, ha_fac⟩ := hpull a hapos
    set y : ℚ := (m : ℚ) / (x.den : ℚ)
    have hy_target : y ∈ WqTargetSet q := by
      refine ⟨by positivity, ?_⟩
      have hdvd : y.num ∣ (m : ℤ) :=
        rat_num_dvd_of_eq_div (Int.natCast_ne_zero.mpr x.den_nz) (by simp [y])
      intro hqnum
      have hqm : (q : ℤ) ∣ (m : ℤ) := dvd_trans hqnum hdvd
      exact hmq (by exact_mod_cast hqm)
    have hy_mem : y ∈ WqAugFull q B :=
      WqAug_le_WqAugFull q B ((Set.ext_iff.mp hAug y).mpr hy_target)
    have hx_eq : x = (q : ℚ) ^ e * y := by
      have h1 : x = (a : ℚ) / (x.den : ℚ) := by
        calc
          x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
          _ = (a : ℚ) / (x.den : ℚ) := by rw [← ha_eq]; push_cast; rfl
      have h2 : (a : ℚ) = (q : ℚ) ^ e * (m : ℚ) := by exact_mod_cast ha_fac
      rw [h1, h2]
      dsimp only [y]
      ring
    rw [hx_eq]
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simpa using hy_mem
    · exact (WqAugFull q B).mul_mem (subsemigroup_pow_mem hq_mem hepos) hy_mem

/-! ### Sharpened Theorems 2 and 3 Using `P_sharp` (`32 q⁴ + O(q^{7/2})`) -/

/-- **Theorem 2, sharpened (Finite reduction below `P^*(q)`)**:
For every odd prime `q`, Conjectures 2.1 & 2.2, `W_q = WqTargetSet q`, and the finite prime
check below `P^*(q) = max((64q+1)², (⌊√(32q⁴)⌋ + ⌊√(64q³)⌋ + 2)²)` are pairwise equivalent
(modulo ONLY `WeilKloostermanBound`). -/
theorem theorem2_finite_reduction_sharp (hWeil : WeilKloostermanBound)
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    ((WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔ (Wq q : Set ℚ) = WqTargetSet q) ∧
    ((Wq q : Set ℚ) = WqTargetSet q ↔
      (1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_sharp q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q) := by
  have h2_to_1 : (Wq q : Set ℚ) = WqTargetSet q → WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q :=
    Wq_eq_target_implies_conj21_22
  have h1_to_3 : (WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) →
      (1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_sharp q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q := by
    rintro ⟨h21, h22⟩
    refine ⟨?_, ?_⟩
    · have h1q : ¬ q ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt
      simpa using (h22 1 Nat.one_pos).mpr h1q
    · intro r _ hrp hrq
      have hndvd : ¬ q ∣ r := by
        intro hd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hd).symm
      exact ⟨⟨hrp.pos, (h22 r hrp.pos).mpr hndvd⟩, ⟨hrp.pos, h21 r hrp.pos⟩⟩
  have h3_to_2 :
      ((1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_sharp q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q) →
      (Wq q : Set ℚ) = WqTargetSet q := by
    rintro ⟨h1, hfin⟩
    have hP_pos : 1 ≤ P_sharp q := by
      unfold P_sharp
      have : 1 ≤ (64 * q + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      exact le_trans this (le_max_left _ _)
    refine (lemmaC_induction (y := P_sharp q - 1) hq hqodd h1 ?_ ?_).1
    · intro r hr hrp hrq
      exact hfin r (by omega) hrp hrq
    · intro p hp hpp _
      exact theorem1_step_sharp hWeil hq hqodd hpp (by omega)
  exact ⟨⟨fun h1 => h3_to_2 (h1_to_3 h1), h2_to_1⟩,
    ⟨fun h2 => h1_to_3 (h2_to_1 h2), h3_to_2⟩⟩

/-- **Theorem 2, sharpened (`y`-reduction corollary below `P^*(q)`)**:
For every odd prime `q`, assuming `WeilKloostermanBound` (which supplies witnesses for all primes
`p ≥ P^*(q)`), if `1 ∈ W_q`, every prime `r ≤ y` (`r ≠ q`) lies in `A_q ∩ B_q`, and every prime
`p ∈ (y, P^*(q))` (`p ≠ q`) has both a P-witness and an I-witness, then `W_q = WqTargetSet q`
and both Caraiani Conjectures 2.1 and 2.2 hold for `q`. -/
theorem theorem2_y_reduction_sharp (hWeil : WeilKloostermanBound)
    {q y : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (h1 : (1 : ℚ) ∈ Wq q)
    (hbase : ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q)
    (hwit : ∀ p : ℕ, y < p → p < P_sharp q → p.Prime → p ≠ q →
      HasPWitness q p ∧ HasIWitness q p) :
    (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  refine lemmaC_induction hq hqodd h1 hbase ?_
  intro p hp hpp hpq
  by_cases hlt : p < P_sharp q
  · exact hwit p hp hlt hpp hpq
  · exact theorem1_step_sharp hWeil hq hqodd hpp (Nat.le_of_not_lt hlt)

/-- **Theorem 3, sharpened (Caraiani's largeness conjecture for `W_q[B]`, `B ≥ P^*(q) - 1`)**:
For every odd prime `q` and every `B ≥ P^*(q) - 1 = 32 q⁴ + O(q^{7/2})`, Caraiani's augmented
semigroup `W_q[B]` equals `{x ∈ ℚ_{>0} | q ∤ x.num}` (modulo ONLY `WeilKloostermanBound`). -/
theorem theorem3_caraiani_large_Wq_sharp (hWeil : WeilKloostermanBound)
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_sharp q - 1 ≤ B) :
    (WqAug q B : Set ℚ) = WqTargetSet q := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le; rcases hqodd with ⟨r, rfl⟩; omega
  have hP_big : 37249 ≤ P_sharp q := by
    unfold P_sharp
    have : 193 ^ 2 ≤ (64 * q + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact le_trans (by norm_num : 37249 ≤ 193 ^ 2) (le_trans this (le_max_left _ _))
  have h2_le_B : 2 ≤ B := by omega
  have h2_ne_q : (2 : ℕ) ≠ q := by omega
  have h2_mem : (2 : ℚ) ∈ WqAug q B :=
    Subsemigroup.subset_closure (Or.inr ⟨2, h2_le_B, Nat.prime_two, h2_ne_q, Or.inl rfl⟩)
  have h2inv_mem : ((2 : ℚ)⁻¹) ∈ WqAug q B :=
    Subsemigroup.subset_closure (Or.inr ⟨2, h2_le_B, Nat.prime_two, h2_ne_q, Or.inr rfl⟩)
  have h1_mem : (1 : ℚ) ∈ WqAug q B := by
    have : (1 : ℚ) = (2 : ℚ) * ((2 : ℚ)⁻¹) := by norm_num
    rw [this]; exact (WqAug q B).mul_mem h2_mem h2inv_mem
  refine lemmaC_induction_subsemigroup (y := B) hq hqodd
    (Wq_le_WqAug q B) (WqAug_le_targetSubsemigroup hq B) h1_mem ?_ ?_
  · intro r hr hrp hrq
    exact ⟨Subsemigroup.subset_closure (Or.inr ⟨r, hr, hrp, hrq, Or.inl rfl⟩),
      Subsemigroup.subset_closure (Or.inr ⟨r, hr, hrp, hrq, Or.inr rfl⟩)⟩
  · intro p hp hpp _
    exact theorem1_step_sharp hWeil hq hqodd hpp (by omega)

/-- **Theorem 3, sharpened (adjoining `q` to `W_q[B]` yields all of `ℚ_{>0}`)**:
For every odd prime `q` and every `B ≥ P^*(q) - 1`, adjoining `q` to `W_q[B]` generates all of
`ℚ_{>0}` (modulo ONLY `WeilKloostermanBound`). -/
theorem theorem3_caraiani_adjoin_q_sharp (hWeil : WeilKloostermanBound)
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_sharp q - 1 ≤ B) :
    (WqAugFull q B : Set ℚ) = {x : ℚ | 0 < x} := by
  have hAug : (WqAug q B : Set ℚ) = WqTargetSet q :=
    theorem3_caraiani_large_Wq_sharp hWeil hq hqodd hB
  have hq_mem : (q : ℚ) ∈ WqAugFull q B :=
    Subsemigroup.subset_closure (Or.inr rfl)
  ext x
  constructor
  · intro hx
    refine Subsemigroup.closure_induction (s := WqAugGenSet q B ∪ {(q : ℚ)})
      (p := fun y _ => (0 : ℚ) < y) ?_ (fun _ _ _ _ ha hb => mul_pos ha hb) hx
    intro y hy
    rcases hy with hyA | rfl
    · exact (WqAug_le_targetSubsemigroup hq B (Subsemigroup.subset_closure hyA)).1
    · exact Nat.cast_pos.mpr hq.pos
  · intro hxpos
    change 0 < x at hxpos
    have hpull : ∀ n : ℕ, 0 < n → ∃ e m : ℕ, 0 < m ∧ ¬ q ∣ m ∧ n = q ^ e * m := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        by_cases hd : q ∣ n
        · rcases hd with ⟨k, rfl⟩
          have hkpos : 0 < k := by
            by_contra h0; have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
            rw [hk0, mul_zero] at hn; omega
          have hklt : k < q * k := lt_mul_of_one_lt_left hkpos hq.one_lt
          obtain ⟨e, m, hmpos, hmq, rfl⟩ := ih k hklt hkpos
          exact ⟨e + 1, m, hmpos, hmq, by rw [pow_succ']; ring⟩
        · exact ⟨0, n, hn, hd, by simp⟩
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hxpos
    set a : ℕ := x.num.toNat
    have ha_eq : (a : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hapos : 0 < a := by omega
    obtain ⟨e, m, hmpos, hmq, ha_fac⟩ := hpull a hapos
    set y : ℚ := (m : ℚ) / (x.den : ℚ)
    have hy_target : y ∈ WqTargetSet q := by
      refine ⟨by positivity, ?_⟩
      have hdvd : y.num ∣ (m : ℤ) :=
        rat_num_dvd_of_eq_div (Int.natCast_ne_zero.mpr x.den_nz) (by simp [y])
      intro hqnum
      exact hmq (by exact_mod_cast dvd_trans hqnum hdvd)
    have hy_mem : y ∈ WqAugFull q B :=
      WqAug_le_WqAugFull q B ((Set.ext_iff.mp hAug y).mpr hy_target)
    have hx_eq : x = (q : ℚ) ^ e * y := by
      have h1 : x = (a : ℚ) / (x.den : ℚ) := by
        calc x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
          _ = (a : ℚ) / (x.den : ℚ) := by rw [← ha_eq]; push_cast; rfl
      have h2 : (a : ℚ) = (q : ℚ) ^ e * (m : ℚ) := by exact_mod_cast ha_fac
      rw [h1, h2]; dsimp only [y]; ring
    rw [hx_eq]
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simpa using hy_mem
    · exact (WqAugFull q B).mul_mem (subsemigroup_pow_mem hq_mem hepos) hy_mem

end CaraianiSemigroup
