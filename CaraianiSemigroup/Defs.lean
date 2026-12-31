/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caraiani's Weak `qx + 1` Multiplicative Semigroup `W_q`: Core Definitions and Elementary Lemmas

Formalizes the foundational definitions and unconditional elementary results for Caraiani's
weak `qx + 1` multiplicative semigroup `W_q` (Caraiani, *Adv. Appl. Math.* 45 (2010), 373–389):

* `Tq`, `hGen`, `gGen`, `WqGenSet`, `Wq`: Caraiani's weak `qx + 1` multiplicative semigroup `W_q`.
  For odd `q` its generating set is proved equal to the set of `1/2` and all
  `(q k + (q+1)/2)/(2k + 1)` (`k : ℕ`).
* `Aset`, `Bset`, `WeakQxPlusOneConj21`, `WeakQxPlusOneConj22`, `WqTargetSet`.
* **Lemma 0** (`lemma0_numerator_coprime`, `lemma0_Aset_not_dvd`): every `x ∈ W_q` is positive and
  has `¬ (q : ℤ) ∣ x.num`, establishing the "only if" half of Conjecture 2.2 unconditionally for
  every odd prime `q`.
* **Lemma B** (`lemmaB_P_identity`, `lemmaB_I_identity`, `lemmaB_P_step`, `lemmaB_I_step`):
  the P-step and I-step identities, witness predicates `IsPWitness`, `IsIWitness`, `HasPWitness`,
  `HasIWitness`, and the witness-factor remark (`P_witness_k_bounds`, `I_witness_k_bounds`).
* **Lemma C** (`lemmaC_induction_subsemigroup`, `lemmaC_induction`): strong induction on primes.
  For an odd prime `q` and any `y : ℕ`, if `1 ∈ W_q`, if `r, r⁻¹ ∈ W_q` for every prime `r ≤ y` with
  `r ≠ q`, and if every prime `p > y` with `p ≠ q` has both a P-witness and an I-witness, then
  `W_q = WqTargetSet q` and Caraiani Conjectures 2.1 and 2.2 hold for `q` (`lemmaC_induction`).
  `lemmaC_induction_subsemigroup` is the same induction for a subsemigroup `S` with
  `W_q ≤ S ≤ WqTargetSubsemigroup q` in place of `W_q`, and concludes `S = WqTargetSet q`.
* **Lemma G** (`lemmaG_positive_relation_group`): a finite positive relation forces the generated
  subsemigroup to be closed under inverses.
-/

@[expose] public section

namespace CaraianiSemigroup

open Finset

/-! ### Core definitions -/

/-- The accelerated one-step `qx + 1` map `T_q(m) = (q * m + 1) / 2` on natural numbers. -/
def Tq (q m : ℕ) : ℕ := (q * m + 1) / 2

/-- The halving generator `h = 1/2 ∈ ℚ`. -/
def _root_.CaraianiSemigroupChallenge.hGen : ℚ := 1 / 2

export CaraianiSemigroupChallenge (hGen)

/-- The one-step ratio generator `g_q(m) = (q * m + 1) / (2 * m) ∈ ℚ`. -/
def _root_.CaraianiSemigroupChallenge.gGen (q m : ℕ) : ℚ := ((q : ℚ) * (m : ℚ) + 1) / (2 * (m : ℚ))

export CaraianiSemigroupChallenge (gGen)

/-- The generating set of Caraiani's weak `qx + 1` semigroup `W_q`:
`{1/2} ∪ {g_q(m) | m odd}`. -/
def _root_.CaraianiSemigroupChallenge.WqGenSet (q : ℕ) : Set ℚ :=
  {hGen} ∪ {x : ℚ | ∃ m : ℕ, Odd m ∧ x = gGen q m}

export CaraianiSemigroupChallenge (WqGenSet)

/-- Caraiani's weak `qx + 1` multiplicative semigroup `W_q ⊆ ℚ`. -/
def _root_.CaraianiSemigroupChallenge.Wq (q : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqGenSet q)

export CaraianiSemigroupChallenge (Wq)

/-- The positive integer subset `A_q = {n > 0 | n ∈ W_q}`. -/
def _root_.CaraianiSemigroupChallenge.Aset (q : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ (n : ℚ) ∈ Wq q}

export CaraianiSemigroupChallenge (Aset)

/-- The unit-fraction denominator subset `B_q = {n > 0 | 1/n ∈ W_q}`. -/
def _root_.CaraianiSemigroupChallenge.Bset (q : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ((n : ℚ)⁻¹) ∈ Wq q}

export CaraianiSemigroupChallenge (Bset)

/-- Caraiani's Conjecture 2.1 (Weak `qx + 1` Conjecture): `1/n ∈ W_q` for all `n ≥ 1`. -/
def _root_.CaraianiSemigroupChallenge.WeakQxPlusOneConj21 (q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ((n : ℚ)⁻¹) ∈ Wq q

export CaraianiSemigroupChallenge (WeakQxPlusOneConj21)

/-- Caraiani's Conjecture 2.2: for all `n ≥ 1`, `n ∈ W_q ↔ ¬ q ∣ n`. -/
def _root_.CaraianiSemigroupChallenge.WeakQxPlusOneConj22 (q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ((n : ℚ) ∈ Wq q ↔ ¬ q ∣ n)

export CaraianiSemigroupChallenge (WeakQxPlusOneConj22)

/-- The full conjectured carrier `{x ∈ ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num}` of `W_q`. -/
def _root_.CaraianiSemigroupChallenge.WqTargetSet (q : ℕ) : Set ℚ :=
  {x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num}

export CaraianiSemigroupChallenge (WqTargetSet)

/-! ### Elementary identities for `Tq`, `hGen`, `gGen`, `Wq` -/

theorem subsemigroup_pow_mem {T : Subsemigroup ℚ} {x : ℚ} {n : ℕ}
    (hx : x ∈ T) (hn : 1 ≤ n) : x ^ n ∈ T := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simpa using hx
    · rw [pow_succ]
      exact T.mul_mem (ih (by omega)) hx

theorem two_mul_Tq {q m : ℕ} (hq : Odd q) (hm : Odd m) :
    2 * Tq q m = q * m + 1 := by
  unfold Tq
  have heven : Even (q * m + 1) := (hq.mul hm).add_one
  rcases heven with ⟨k, hk⟩
  omega

theorem gGen_eq_Tq_div {q m : ℕ} (hq : Odd q) (hm : Odd m) :
    gGen q m = (Tq q m : ℚ) / (m : ℚ) := by
  unfold gGen
  have h2 : (2 : ℚ) * (Tq q m : ℚ) = (q : ℚ) * (m : ℚ) + 1 := by
    exact_mod_cast two_mul_Tq hq hm
  have hm0 : (m : ℚ) ≠ 0 := by
    rcases hm with ⟨k, rfl⟩
    positivity
  rw [← h2]
  field_simp [hm0]

theorem gGen_two_mul_add_one {q : ℕ} (hq : Odd q) (k : ℕ) :
    gGen q (2 * k + 1) =
      ((q : ℚ) * (k : ℚ) + (((q + 1) / 2 : ℕ) : ℚ)) / (2 * (k : ℚ) + 1) := by
  unfold gGen
  rcases hq with ⟨r, rfl⟩
  have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [hdiv]
  push_cast
  have hden : (2 : ℚ) * (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem WqGenSet_eq_caraiani {q : ℕ} (hq : Odd q) :
    WqGenSet q =
      {1 / 2} ∪ Set.range (fun k : ℕ =>
        ((q : ℚ) * (k : ℚ) + (((q + 1) / 2 : ℕ) : ℚ)) / (2 * (k : ℚ) + 1)) := by
  ext x
  simp only [WqGenSet, hGen, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Set.mem_range]
  constructor
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact Or.inl rfl
    · rcases hm with ⟨k, rfl⟩
      exact Or.inr ⟨k, (gGen_two_mul_add_one hq k).symm⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨2 * k + 1, ⟨k, rfl⟩, (gGen_two_mul_add_one hq k).symm⟩

theorem hGen_pos : (0 : ℚ) < hGen := by
  unfold hGen
  norm_num

theorem gGen_pos {q m : ℕ} (hm : 0 < m) : (0 : ℚ) < gGen q m := by
  unfold gGen
  positivity

theorem hGen_mem_Wq (q : ℕ) : hGen ∈ Wq q :=
  Subsemigroup.subset_closure (Or.inl rfl)

theorem gGen_mem_Wq {q m : ℕ} (hm : Odd m) : gGen q m ∈ Wq q :=
  Subsemigroup.subset_closure (Or.inr ⟨m, hm, rfl⟩)

theorem Aset_mul_mem {q a b : ℕ} (ha : a ∈ Aset q) (hb : b ∈ Aset q) :
    a * b ∈ Aset q := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  rw [Nat.cast_mul]
  exact (Wq q).mul_mem ha.2 hb.2

theorem Bset_mul_mem {q a b : ℕ} (ha : a ∈ Bset q) (hb : b ∈ Bset q) :
    a * b ∈ Bset q := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  rw [Nat.cast_mul, mul_inv]
  exact (Wq q).mul_mem ha.2 hb.2

theorem one_mem_Aset_iff (q : ℕ) : 1 ∈ Aset q ↔ (1 : ℚ) ∈ Wq q := by
  simp [Aset]

theorem one_mem_Bset_iff (q : ℕ) : 1 ∈ Bset q ↔ (1 : ℚ) ∈ Wq q := by
  simp [Bset]

/-! ### Lemma 0: Numerator coprimality and the target subsemigroup -/

/-- If `x : ℚ` satisfies `x = (a : ℚ) / (b : ℚ)` with `b ≠ 0`, then `x.num ∣ a`. -/
theorem rat_num_dvd_of_eq_div {x : ℚ} {a b : ℤ} (hb : b ≠ 0)
    (hx : x = (a : ℚ) / (b : ℚ)) : x.num ∣ a := by
  have hmul : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    have h1 : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
    rw [← h1, hx]
    field_simp [hbQ]
  have hmulZ : x.num * b = a * (x.den : ℤ) := by exact_mod_cast hmul
  have habs : x.num.natAbs * b.natAbs = a.natAbs * x.den := by
    have := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using this
  have hdvd_nat : x.num.natAbs ∣ a.natAbs * x.den := ⟨b.natAbs, habs.symm⟩
  exact Int.natAbs_dvd_natAbs.mp (x.reduced.dvd_of_dvd_mul_right hdvd_nat)

theorem hGen_num_eq_one : hGen.num = 1 := by
  have hndvd : hGen.num ∣ 1 :=
    rat_num_dvd_of_eq_div (by decide : (2 : ℤ) ≠ 0) (by unfold hGen; norm_num)
  have hpos : 0 < hGen.num := Rat.num_pos.mpr hGen_pos
  have habs : hGen.num.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hndvd)
  omega

/-- For any two rationals `x, y`, `(x * y).num ∣ x.num * y.num`. -/
theorem rat_mul_num_dvd (x y : ℚ) : (x * y).num ∣ x.num * y.num := by
  have hden : ((x.den : ℤ) * (y.den : ℤ)) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz)
  refine rat_num_dvd_of_eq_div hden ?_
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  conv_lhs => rw [hx, hy]
  push_cast
  ring

/-- The set `{x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num}` forms a subsemigroup of `ℚ` for every prime `q`. -/
def WqTargetSubsemigroup {q : ℕ} (hq : q.Prime) : Subsemigroup ℚ where
  carrier := WqTargetSet q
  mul_mem' := by
    intro x y hx hy
    refine ⟨mul_pos hx.1 hy.1, ?_⟩
    intro hdvd
    have hprod : (q : ℤ) ∣ x.num * y.num := dvd_trans hdvd (rat_mul_num_dvd x y)
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hqp.dvd_or_dvd hprod with h1 | h2
    · exact hx.2 h1
    · exact hy.2 h2

theorem Wq_le_targetSubsemigroup {q : ℕ} (hq : q.Prime) :
    Wq q ≤ WqTargetSubsemigroup hq := by
  rw [Wq, Subsemigroup.closure_le]
  intro x hx
  rcases hx with rfl | ⟨m, hm, rfl⟩
  · refine ⟨hGen_pos, ?_⟩
    rw [hGen_num_eq_one]
    intro hdvd
    have hle : q ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using Nat.le_of_dvd (by decide) this
    exact absurd hle (not_le_of_gt hq.one_lt)
  · have hm_pos : 0 < m := by
      rcases hm with ⟨k, rfl⟩
      omega
    refine ⟨gGen_pos hm_pos, ?_⟩
    have hb : (2 * (m : ℤ)) ≠ 0 := by positivity
    have hdiv : gGen q m = (((q : ℤ) * (m : ℤ) + 1 : ℤ) : ℚ) / ((2 * (m : ℤ) : ℤ) : ℚ) := by
      unfold gGen
      push_cast
      rfl
    have hnum_dvd : (gGen q m).num ∣ (q : ℤ) * (m : ℤ) + 1 :=
      rat_num_dvd_of_eq_div hb hdiv
    intro hdvd
    have h1 : (q : ℤ) ∣ (q : ℤ) * (m : ℤ) + 1 := dvd_trans hdvd hnum_dvd
    have h2 : (q : ℤ) ∣ (1 : ℤ) := by
      have hqm : (q : ℤ) ∣ (q : ℤ) * (m : ℤ) := dvd_mul_right _ _
      exact (dvd_add_right hqm).mp h1
    have hle : q ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr h2
      simpa using Nat.le_of_dvd (by decide) this
    exact absurd hle (not_le_of_gt hq.one_lt)

/-- **Lemma 0** (report §3.0): Every element `x ∈ W_q` is positive and in lowest terms has
`q ∤ x.num`. -/
theorem lemma0_numerator_coprime {q : ℕ} (hq : q.Prime) {x : ℚ} (hx : x ∈ Wq q) :
    0 < x ∧ ¬ (q : ℤ) ∣ x.num :=
  Wq_le_targetSubsemigroup hq hx

/-- Immediate corollary of Lemma 0: the "only if" direction of Caraiani's Conjecture 2.2 holds
unconditionally for every prime `q`. -/
theorem lemma0_Aset_not_dvd {q n : ℕ} (hq : q.Prime) (hn : n ∈ Aset q) : ¬ q ∣ n := by
  have h := (lemma0_numerator_coprime hq hn.2).2
  intro hdvd
  apply h
  rw [Rat.num_natCast]
  exact_mod_cast hdvd

theorem Wq_eq_target_implies_conj21_22 {q : ℕ} (h : (Wq q : Set ℚ) = WqTargetSet q) :
    WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  constructor
  · intro n hn
    have hmem : ((n : ℚ)⁻¹) ∈ WqTargetSet q := by
      refine ⟨inv_pos.mpr (Nat.cast_pos.mpr hn), ?_⟩
      have hnum : ((n : ℚ)⁻¹).num = 1 := by
        have hpos : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
        have hndvd : ((n : ℚ)⁻¹).num ∣ 1 :=
          rat_num_dvd_of_eq_div (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)) (by simp [one_div])
        have hnum_pos : 0 < ((n : ℚ)⁻¹).num := Rat.num_pos.mpr hpos
        have habs : ((n : ℚ)⁻¹).num.natAbs = 1 :=
          Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hndvd)
        omega
      rw [hnum]
      intro hdvd
      have h12 : hGen ∈ WqTargetSet q := h ▸ hGen_mem_Wq q
      exact h12.2 (hGen_num_eq_one ▸ hdvd)
    exact (Set.ext_iff.mp h ((n : ℚ)⁻¹)).mpr hmem
  · intro n hn
    have hmem : (n : ℚ) ∈ Wq q ↔ (n : ℚ) ∈ WqTargetSet q := Set.ext_iff.mp h (n : ℚ)
    rw [hmem]
    simp only [WqTargetSet, Set.mem_ofPred_eq, Nat.cast_pos, hn, true_and, Rat.num_natCast]
    exact_mod_cast Iff.rfl

/-! ### Witnesses and Lemma B -/

/-- A **P-witness** for a prime `p` (with respect to `q`) is a pair of odd integers
`s1, s2 ∈ [1, p - 1]` not divisible by `q` such that `2 * p ∣ q * s1 * s2 + 1` and
`k = (q * s1 * s2 + 1) / (2 * p) < p`. -/
def _root_.CaraianiSemigroupChallenge.IsPWitness (q p s1 s2 : ℕ) : Prop :=
  1 ≤ s1 ∧ s1 < p ∧ 1 ≤ s2 ∧ s2 < p ∧
  Odd s1 ∧ Odd s2 ∧
  ¬ q ∣ s1 ∧ ¬ q ∣ s2 ∧
  (2 * p) ∣ (q * s1 * s2 + 1) ∧
  (q * s1 * s2 + 1) / (2 * p) < p

export CaraianiSemigroupChallenge (IsPWitness)

/-- Existence of a P-witness for `p` with respect to `q`. -/
def _root_.CaraianiSemigroupChallenge.HasPWitness (q p : ℕ) : Prop :=
  ∃ s1 s2 : ℕ, IsPWitness q p s1 s2

export CaraianiSemigroupChallenge (HasPWitness)

/-- An **I-witness** for a prime `p` (with respect to `q`) is a pair `D, m ∈ [1, p - 1]`
such that `p * q ∣ 2 * D * m - 1` and `¬ q ∣ (2 * D * m - 1) / (p * q)`. -/
def _root_.CaraianiSemigroupChallenge.IsIWitness (q p D m : ℕ) : Prop :=
  1 ≤ D ∧ D < p ∧ 1 ≤ m ∧ m < p ∧
  (p * q) ∣ (2 * D * m - 1) ∧
  ¬ q ∣ ((2 * D * m - 1) / (p * q))

export CaraianiSemigroupChallenge (IsIWitness)

/-- Existence of an I-witness for `p` with respect to `q`. -/
def _root_.CaraianiSemigroupChallenge.HasIWitness (q p : ℕ) : Prop :=
  ∃ D m : ℕ, IsIWitness q p D m

export CaraianiSemigroupChallenge (HasIWitness)

/-- Key remark on P-witnesses: `k = (q * s1 * s2 + 1) / (2 * p)` satisfies `0 < k < p`
and `¬ q ∣ k`, and `s1 * s2` is odd and not divisible by `q`. -/
theorem P_witness_k_bounds {q p s1 s2 : ℕ} (hq : q.Prime)
    (hw : IsPWitness q p s1 s2) :
    let k := (q * s1 * s2 + 1) / (2 * p)
    2 * p * k = q * s1 * s2 + 1 ∧ 0 < k ∧ k < p ∧ ¬ q ∣ k ∧
      Odd (s1 * s2) ∧ ¬ q ∣ (s1 * s2) := by
  rcases hw with ⟨_, _, _, _, hs1o, hs2o, hs1q, hs2q, hdvd, hklt⟩
  set k := (q * s1 * s2 + 1) / (2 * p)
  have heq : 2 * p * k = q * s1 * s2 + 1 := Nat.mul_div_cancel' hdvd
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, mul_zero] at heq
    exact Nat.succ_ne_zero (q * s1 * s2) heq.symm
  have hkq : ¬ q ∣ k := by
    intro hdiv
    have h1 : q ∣ 2 * p * k := dvd_mul_of_dvd_right hdiv (2 * p)
    rw [heq] at h1
    have h2 : q ∣ q * s1 * s2 := by
      rw [mul_assoc]
      exact dvd_mul_right q (s1 * s2)
    have h3 : q ∣ 1 := (Nat.dvd_add_right h2).mp h1
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt h3
  have hs12q : ¬ q ∣ (s1 * s2) := by
    intro hdiv
    rcases hq.dvd_mul.mp hdiv with h1 | h2
    · exact hs1q h1
    · exact hs2q h2
  exact ⟨heq, hkpos, hklt, hkq, hs1o.mul hs2o, hs12q⟩

/-- Key remark on I-witnesses: `k = (2 * D * m - 1) / (p * q)` satisfies `0 < k < p`,
`Odd (k * p)`, `¬ q ∣ D`, `¬ q ∣ m`, and (when `p ≠ q`) `¬ q ∣ k * p`. -/
theorem I_witness_k_bounds {q p D m : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hp : p.Prime) (hpq : p ≠ q) (hw : IsIWitness q p D m) :
    let k := (2 * D * m - 1) / (p * q)
    p * q * k = 2 * D * m - 1 ∧ 0 < k ∧ k < p ∧ ¬ q ∣ k ∧
      ¬ q ∣ D ∧ ¬ q ∣ m ∧ Odd (k * p) ∧ ¬ q ∣ (k * p) := by
  rcases hw with ⟨hD1, hDp, hm1, hmp, hdvd, hkq⟩
  set k := (2 * D * m - 1) / (p * q)
  have h2Dm_ge : 2 ≤ 2 * D * m := by nlinarith
  have heq : p * q * k = 2 * D * m - 1 := Nat.mul_div_cancel' hdvd
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, mul_zero] at heq
    have : 1 ≤ 2 * D * m - 1 := by omega
    omega
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := hq.two_le
    rcases hqodd with ⟨r, rfl⟩
    omega
  have hklt : k < p := by
    have hmul : p * q * k < p * q * p := by
      have h1 : 2 * D * m < 2 * p * p := by nlinarith
      have h2 : 2 * p * p ≤ p * q * p := by nlinarith
      have h3 : 2 * D * m - 1 < 2 * D * m := by omega
      linarith
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  have h2Dm_eq : 2 * D * m = p * q * k + 1 := by
    have : 1 ≤ 2 * D * m := by omega
    omega
  have hDq : ¬ q ∣ D := by
    intro hdiv
    have h1 : q ∣ 2 * D * m := by
      have : q ∣ D * m := dvd_mul_of_dvd_left hdiv m
      simpa [mul_assoc] using dvd_mul_of_dvd_right this 2
    rw [h2Dm_eq] at h1
    have h2 : q ∣ p * q * k := by
      have : q ∣ p * q := dvd_mul_left q p
      exact dvd_mul_of_dvd_left this k
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt ((Nat.dvd_add_right h2).mp h1)
  have hmq : ¬ q ∣ m := by
    intro hdiv
    have h1 : q ∣ 2 * D * m := dvd_mul_of_dvd_right hdiv (2 * D)
    rw [h2Dm_eq] at h1
    have h2 : q ∣ p * q * k := dvd_mul_of_dvd_left (dvd_mul_left q p) k
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt ((Nat.dvd_add_right h2).mp h1)
  have hodd_prod : Odd (p * q * k) := by
    rw [heq]
    refine ⟨D * m - 1, ?_⟩
    have hDm1 : 1 ≤ D * m := by nlinarith
    have h2assoc : 2 * D * m = 2 * (D * m) := by ring
    omega
  have hkp_odd : Odd (k * p) := by
    have h1 : Odd (p * q) := (Nat.odd_mul.mp hodd_prod).1
    have hk_odd : Odd k := (Nat.odd_mul.mp hodd_prod).2
    have hp_odd : Odd p := (Nat.odd_mul.mp h1).1
    exact hk_odd.mul hp_odd
  have hkpq : ¬ q ∣ (k * p) := by
    intro hdiv
    rcases hq.dvd_mul.mp hdiv with h1 | h2
    · exact hkq h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h2).symm
  exact ⟨heq, hkpos, hklt, hkq, hDq, hmq, hkp_odd, hkpq⟩

/-- **Lemma B (P-step algebraic identity)**:
for a P-witness `(s1, s2)` of `p`, `p = g_q(s1 * s2) * s1 * s2 * k⁻¹`. -/
theorem lemmaB_P_identity {q p s1 s2 : ℕ} (hq : q.Prime)
    (hw : IsPWitness q p s1 s2) :
    let k := (q * s1 * s2 + 1) / (2 * p)
    (p : ℚ) = gGen q (s1 * s2) * (s1 : ℚ) * (s2 : ℚ) * ((k : ℚ)⁻¹) := by
  have hb := P_witness_k_bounds hq hw
  rcases hw with ⟨hs1, _, hs2, _, _, _, _, _, _, _⟩
  dsimp only at hb ⊢
  rcases hb with ⟨heq, hkpos, _, _, _, _⟩
  unfold gGen
  have heqQ : (2 : ℚ) * (p : ℚ) * ((q * s1 * s2 + 1) / (2 * p) : ℕ) =
      (q : ℚ) * (s1 : ℚ) * (s2 : ℚ) + 1 := by
    exact_mod_cast heq
  have hs1Q : (s1 : ℚ) ≠ 0 := by positivity
  have hs2Q : (s2 : ℚ) ≠ 0 := by positivity
  have hkQ : (((q * s1 * s2 + 1) / (2 * p) : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hs1Q, hs2Q, hkQ]
  linarith

/-- **Lemma B (I-step algebraic identity)**:
for an I-witness `(D, m)` of `p`, `p⁻¹ = g_q(k * p) * k * D⁻¹ * m⁻¹`. -/
theorem lemmaB_I_identity {q p D m : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hp : p.Prime) (hpq : p ≠ q) (hw : IsIWitness q p D m) :
    let k := (2 * D * m - 1) / (p * q)
    ((p : ℚ)⁻¹) = gGen q (k * p) * (k : ℚ) * ((D : ℚ)⁻¹) * ((m : ℚ)⁻¹) := by
  have hb := I_witness_k_bounds hq hqodd hp hpq hw
  rcases hw with ⟨hD1, _, hm1, _, _, _⟩
  dsimp only at hb ⊢
  rcases hb with ⟨heq, hkpos, _, _, _, _, _, _⟩
  unfold gGen
  have h2Dm_ge : 1 ≤ 2 * D * m := by nlinarith
  have heqN : p * q * ((2 * D * m - 1) / (p * q)) + 1 = 2 * D * m := by omega
  have heqQ : (p : ℚ) * (q : ℚ) * (((2 * D * m - 1) / (p * q) : ℕ) : ℚ) + 1 =
      2 * (D : ℚ) * (m : ℚ) := by
    exact_mod_cast heqN
  have hDQ : (D : ℚ) ≠ 0 := by positivity
  have hmQ : (m : ℚ) ≠ 0 := by positivity
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hkQ : (((2 * D * m - 1) / (p * q) : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hDQ, hmQ, hpQ, hkQ]
  linarith

/-- **Lemma B (P-step membership)** for any subsemigroup `S` containing `Wq q`. -/
theorem lemmaB_P_step_of_le {q p s1 s2 : ℕ} {S : Subsemigroup ℚ}
    (hS : Wq q ≤ S) (hq : q.Prime) (hw : IsPWitness q p s1 s2)
    (hs1 : (s1 : ℚ) ∈ S) (hs2 : (s2 : ℚ) ∈ S)
    (hk : ((((q * s1 * s2 + 1) / (2 * p) : ℕ) : ℚ)⁻¹) ∈ S) :
    (p : ℚ) ∈ S := by
  have hb := P_witness_k_bounds hq hw
  rw [lemmaB_P_identity hq hw]
  have hg : gGen q (s1 * s2) ∈ S := hS (gGen_mem_Wq hb.2.2.2.2.1)
  exact S.mul_mem (S.mul_mem (S.mul_mem hg hs1) hs2) hk

/-- **Lemma B (P-step)** for `W_q`: `s1, s2 ∈ A_q` and `k ∈ B_q` imply `p ∈ A_q`. -/
theorem lemmaB_P_step {q p s1 s2 : ℕ} (hq : q.Prime) (hp : 0 < p)
    (hw : IsPWitness q p s1 s2) (hs1 : s1 ∈ Aset q) (hs2 : s2 ∈ Aset q)
    (hk : (q * s1 * s2 + 1) / (2 * p) ∈ Bset q) :
    p ∈ Aset q :=
  ⟨hp, lemmaB_P_step_of_le le_rfl hq hw hs1.2 hs2.2 hk.2⟩

/-- **Lemma B (I-step membership)** for any subsemigroup `S` containing `Wq q`. -/
theorem lemmaB_I_step_of_le {q p D m : ℕ} {S : Subsemigroup ℚ}
    (hS : Wq q ≤ S) (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime) (hpq : p ≠ q)
    (hw : IsIWitness q p D m)
    (hk : (((2 * D * m - 1) / (p * q) : ℕ) : ℚ) ∈ S)
    (hD : ((D : ℚ)⁻¹) ∈ S) (hm : ((m : ℚ)⁻¹) ∈ S) :
    ((p : ℚ)⁻¹) ∈ S := by
  have hb := I_witness_k_bounds hq hqodd hp hpq hw
  rw [lemmaB_I_identity hq hqodd hp hpq hw]
  have hg : gGen q (((2 * D * m - 1) / (p * q)) * p) ∈ S :=
    hS (gGen_mem_Wq hb.2.2.2.2.2.2.1)
  exact S.mul_mem (S.mul_mem (S.mul_mem hg hk) hD) hm

/-- **Lemma B (I-step)** for `W_q`: `k ∈ A_q` and `D, m ∈ B_q` imply `p ∈ B_q`. -/
theorem lemmaB_I_step {q p D m : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hp : p.Prime) (hpq : p ≠ q) (hw : IsIWitness q p D m)
    (hk : (2 * D * m - 1) / (p * q) ∈ Aset q)
    (hD : D ∈ Bset q) (hm : m ∈ Bset q) :
    p ∈ Bset q :=
  ⟨hp.pos, lemmaB_I_step_of_le le_rfl hq hqodd hp hpq hw hk.2 hD.2 hm.2⟩

/-- **Lemma B (unconstrained P-step and I-step identities and cofactor bounds)**
(paper Lemma 9 `lem:steps`): for an odd prime `q` and a prime `p ≠ q`, proves:
- **P-step:** for any positive odd `s₁, s₂` with `2p ∣ q s₁ s₂ + 1` and
  `k = (q s₁ s₂ + 1) / (2p)`, `p = g_q(s₁ s₂) · s₁ · s₂ · k⁻¹`, `0 < k`, `q ∤ k`, and
  `(s₁ ∈ A_q → s₂ ∈ A_q → k ∈ B_q → p ∈ A_q)` (the smaller-factor bounds `s₁, s₂, k < p` and
  `q ∤ s₁, s₂` are separate conditions in `IsPWitness`).
- **I-step:** for any `D, m ≥ 1` with `p q ∣ 2 D m - 1` and `k = (2 D m - 1) / (p q)`,
  `Odd (k p)`, `p⁻¹ = g_q(k p) · k · D⁻¹ · m⁻¹`, `0 < k`, `q ∤ D`, `q ∤ m`,
  `(D < p → m < p → k < p)`, and `(k ∈ A_q → D ∈ B_q → m ∈ B_q → p ∈ B_q)` (`D, m < p` and
  `q ∤ k` are separate conditions in `IsIWitness`). -/
theorem lemmaB_steps_full {q p : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hp : p.Prime) (hpq : p ≠ q) :
    (∀ s1 s2 : ℕ, 1 ≤ s1 → 1 ≤ s2 → Odd s1 → Odd s2 → (2 * p) ∣ (q * s1 * s2 + 1) →
      let k := (q * s1 * s2 + 1) / (2 * p)
      (p : ℚ) = gGen q (s1 * s2) * (s1 : ℚ) * (s2 : ℚ) * ((k : ℚ)⁻¹) ∧
      0 < k ∧ ¬ q ∣ k ∧
      (s1 ∈ Aset q → s2 ∈ Aset q → k ∈ Bset q → p ∈ Aset q)) ∧
    (∀ D m : ℕ, 1 ≤ D → 1 ≤ m → (p * q) ∣ (2 * D * m - 1) →
      let k := (2 * D * m - 1) / (p * q)
      Odd (k * p) ∧
      ((p : ℚ)⁻¹) = gGen q (k * p) * (k : ℚ) * ((D : ℚ)⁻¹) * ((m : ℚ)⁻¹) ∧
      0 < k ∧ ¬ q ∣ D ∧ ¬ q ∣ m ∧
      (D < p → m < p → k < p) ∧
      (k ∈ Aset q → D ∈ Bset q → m ∈ Bset q → p ∈ Bset q)) := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le; rcases hqodd with ⟨r, rfl⟩; omega
  constructor
  · intro s1 s2 hs1 hs2 hs1o hs2o hdvd
    set k := (q * s1 * s2 + 1) / (2 * p)
    have heq : 2 * p * k = q * s1 * s2 + 1 := Nat.mul_div_cancel' hdvd
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, mul_zero] at heq
      exact Nat.succ_ne_zero (q * s1 * s2) heq.symm
    have hkq : ¬ q ∣ k := by
      intro hdiv
      have h1 : q ∣ 2 * p * k := dvd_mul_of_dvd_right hdiv (2 * p)
      rw [heq] at h1
      have h2 : q ∣ q * s1 * s2 := by rw [mul_assoc]; exact dvd_mul_right q (s1 * s2)
      exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt ((Nat.dvd_add_right h2).mp h1)
    have hid : (p : ℚ) = gGen q (s1 * s2) * (s1 : ℚ) * (s2 : ℚ) * ((k : ℚ)⁻¹) := by
      unfold gGen
      have heqQ : (2 : ℚ) * (p : ℚ) * (k : ℚ) = (q : ℚ) * (s1 : ℚ) * (s2 : ℚ) + 1 := by
        exact_mod_cast heq
      have hs1Q : (s1 : ℚ) ≠ 0 := by positivity
      have hs2Q : (s2 : ℚ) ≠ 0 := by positivity
      have hkQ : (k : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hs1Q, hs2Q, hkQ]; linarith
    refine ⟨hid, hkpos, hkq, fun hA1 hA2 hBk => ⟨hp.pos, ?_⟩⟩
    rw [hid]
    exact (Wq q).mul_mem ((Wq q).mul_mem ((Wq q).mul_mem
      (gGen_mem_Wq (hs1o.mul hs2o)) hA1.2) hA2.2) hBk.2
  · intro D m hD hm hdvd
    set k := (2 * D * m - 1) / (p * q)
    have h2Dm_ge : 2 ≤ 2 * D * m := by nlinarith
    have heq : p * q * k = 2 * D * m - 1 := Nat.mul_div_cancel' hdvd
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, mul_zero] at heq; omega
    have h2Dm_eq : 2 * D * m = p * q * k + 1 := by omega
    have hodd_prod : Odd (p * q * k) := by
      rw [heq]; refine ⟨D * m - 1, ?_⟩
      have : 1 ≤ D * m := by nlinarith
      have : 2 * D * m = 2 * (D * m) := by ring
      omega
    have hkp_odd : Odd (k * p) :=
      ((Nat.odd_mul.mp hodd_prod).2).mul ((Nat.odd_mul.mp (Nat.odd_mul.mp hodd_prod).1).1)
    have hDq : ¬ q ∣ D := by
      intro hdiv
      have h1 : q ∣ 2 * D * m := by
        simpa [mul_assoc] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv m) 2
      rw [h2Dm_eq] at h1
      have h2 : q ∣ p * q * k := dvd_mul_of_dvd_left (dvd_mul_left q p) k
      exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt ((Nat.dvd_add_right h2).mp h1)
    have hmq : ¬ q ∣ m := by
      intro hdiv
      have h1 : q ∣ 2 * D * m := dvd_mul_of_dvd_right hdiv (2 * D)
      rw [h2Dm_eq] at h1
      have h2 : q ∣ p * q * k := dvd_mul_of_dvd_left (dvd_mul_left q p) k
      exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt ((Nat.dvd_add_right h2).mp h1)
    have hid : ((p : ℚ)⁻¹) = gGen q (k * p) * (k : ℚ) * ((D : ℚ)⁻¹) * ((m : ℚ)⁻¹) := by
      unfold gGen
      have heqQ : (p : ℚ) * (q : ℚ) * (k : ℚ) + 1 = 2 * (D : ℚ) * (m : ℚ) := by
        exact_mod_cast h2Dm_eq.symm
      have hDQ : (D : ℚ) ≠ 0 := by positivity
      have hmQ : (m : ℚ) ≠ 0 := by positivity
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hkQ : (k : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hDQ, hmQ, hpQ, hkQ]; linarith
    have hklt : D < p → m < p → k < p := by
      intro hDp hmp
      have hmul : p * q * k < p * q * p := by
        have h1 : 2 * D * m < 2 * p * p := by nlinarith
        have h2 : 2 * p * p ≤ p * q * p := by nlinarith
        omega
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
    refine ⟨hkp_odd, hid, hkpos, hDq, hmq, hklt, fun hAk hBD hBm => ⟨hp.pos, ?_⟩⟩
    rw [hid]
    exact (Wq q).mul_mem ((Wq q).mul_mem ((Wq q).mul_mem
      (gGen_mem_Wq hkp_odd) hAk.2) hBD.2) hBm.2

/-! ### Lemma C: Strong induction from a base bound `y : ℕ` -/

/-- Helper: if `1 ∈ S` and every prime `r < N` (`r ≠ q`) has `r, r⁻¹ ∈ S`, then every
positive integer `n < N` not divisible by `q` has `n, n⁻¹ ∈ S`. -/
theorem nat_and_inv_mem_of_lt_primes {q N : ℕ} {S : Subsemigroup ℚ}
    (h1 : (1 : ℚ) ∈ S)
    (hpr : ∀ r : ℕ, r < N → r.Prime → r ≠ q → (r : ℚ) ∈ S ∧ ((r : ℚ)⁻¹) ∈ S) :
    ∀ n : ℕ, 0 < n → n < N → ¬ q ∣ n → (n : ℚ) ∈ S ∧ ((n : ℚ)⁻¹) ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnpos hnlt hnq
    by_cases hn1 : n = 1
    · subst hn1
      simpa using And.intro h1 h1
    · obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨m, rfl⟩ := hrdvd
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hnpos
        omega
      have hrq : r ≠ q := by
        intro heq
        subst heq
        exact hnq (dvd_mul_right r m)
      have hmq : ¬ q ∣ m := fun hd => hnq (dvd_mul_of_dvd_right hd r)
      have hrle : r ≤ r * m := Nat.le_mul_of_pos_right r hmpos
      have hrlt : r < N := lt_of_le_of_lt hrle hnlt
      have hmlt : m < r * m := lt_mul_of_one_lt_left hmpos hrp.one_lt
      have hrS := hpr r hrlt hrp hrq
      have hmS := ih m hmlt hmpos (lt_trans hmlt hnlt) hmq
      refine ⟨?_, ?_⟩
      · rw [Nat.cast_mul]
        exact S.mul_mem hrS.1 hmS.1
      · rw [Nat.cast_mul, mul_inv]
        exact S.mul_mem hrS.2 hmS.2

/-- **Lemma C (generalized to any subsemigroup `S` with `W_q ≤ S ≤ WqTargetSubsemigroup q`)**:
shared core of Lemma C (`S = W_q`) and Theorem 3 (`S = W_q[B]`). -/
theorem lemmaC_induction_subsemigroup {q y : ℕ} {S : Subsemigroup ℚ}
    (hq : q.Prime) (hqodd : Odd q)
    (hW : Wq q ≤ S) (hT : S ≤ WqTargetSubsemigroup hq)
    (h1 : (1 : ℚ) ∈ S)
    (hbase : ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → (r : ℚ) ∈ S ∧ ((r : ℚ)⁻¹) ∈ S)
    (hstep : ∀ p : ℕ, y < p → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p) :
    (S : Set ℚ) = WqTargetSet q := by
  -- Step 1: Every prime `p ≠ q` has `p ∈ S` and `p⁻¹ ∈ S`, by strong induction on `p`.
  have hall_primes : ∀ p : ℕ, p.Prime → p ≠ q → (p : ℚ) ∈ S ∧ ((p : ℚ)⁻¹) ∈ S := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpq
      by_cases hle : p ≤ y
      · exact hbase p hle hp hpq
      · have hgt : y < p := Nat.lt_of_not_le hle
        have hlt_all := nat_and_inv_mem_of_lt_primes (q := q) (N := p) h1
          (fun r hr hrp hrq => ih r hr hrp hrq)
        obtain ⟨⟨s1, s2, hPw⟩, ⟨D, m, hIw⟩⟩ := hstep p hgt hp hpq
        have hPb := P_witness_k_bounds hq hPw
        have hIb := I_witness_k_bounds hq hqodd hp hpq hIw
        have hpA : (p : ℚ) ∈ S :=
          lemmaB_P_step_of_le hW hq hPw
            (hlt_all s1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hPw.1) hPw.2.1
              hPw.2.2.2.2.2.2.1).1
            (hlt_all s2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hPw.2.2.1) hPw.2.2.2.1
              hPw.2.2.2.2.2.2.2.1).1
            (hlt_all _ hPb.2.1 hPb.2.2.1 hPb.2.2.2.1).2
        have hpB : ((p : ℚ)⁻¹) ∈ S :=
          lemmaB_I_step_of_le hW hq hqodd hp hpq hIw
            (hlt_all _ hIb.2.1 hIb.2.2.1 hIb.2.2.2.1).1
            (hlt_all D (Nat.lt_of_lt_of_le Nat.zero_lt_one hIw.1) hIw.2.1
              hIb.2.2.2.2.1).2
            (hlt_all m (Nat.lt_of_lt_of_le Nat.zero_lt_one hIw.2.2.1) hIw.2.2.2.1
              hIb.2.2.2.2.2.1).2
        exact ⟨hpA, hpB⟩
  -- Step 2: Every positive integer coprime to `q` has `n ∈ S` and `n⁻¹ ∈ S`.
  have hall_coprime : ∀ n : ℕ, 0 < n → ¬ q ∣ n → (n : ℚ) ∈ S ∧ ((n : ℚ)⁻¹) ∈ S := by
    intro n hn hnq
    exact nat_and_inv_mem_of_lt_primes (q := q) (N := n + 1) h1
      (fun r _ hrp hrq => hall_primes r hrp hrq) n hn (Nat.lt_succ_self n) hnq
  -- Step 3: `1/q ∈ S` via `1/q = g_q(q) * ((q^2 + 1)/2)⁻¹`.
  have hinv_q : ((q : ℚ)⁻¹) ∈ S := by
    set t := Tq q q with ht_def
    have h2t : 2 * t = q * q + 1 := two_mul_Tq hqodd hqodd
    have htpos : 0 < t := by nlinarith [hq.pos]
    have htq : ¬ q ∣ t := by
      intro hdvd
      have h1 : q ∣ 2 * t := dvd_mul_of_dvd_right hdvd 2
      rw [h2t] at h1
      have h2 : q ∣ q * q := dvd_mul_right q q
      exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt ((Nat.dvd_add_right h2).mp h1)
    have htB : ((t : ℚ)⁻¹) ∈ S := (hall_coprime t htpos htq).2
    have hgq : gGen q q ∈ S := hW (gGen_mem_Wq hqodd)
    have hid : ((q : ℚ)⁻¹) = gGen q q * ((t : ℚ)⁻¹) := by
      rw [gGen_eq_Tq_div hqodd hqodd, ← ht_def]
      have htQ : (t : ℚ) ≠ 0 := by positivity
      have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      field_simp [htQ, hqQ]
    rw [hid]
    exact S.mul_mem hgq htB
  -- Step 4: Every positive integer `n` has `n⁻¹ ∈ S`.
  have hall_inv : ∀ n : ℕ, 0 < n → ((n : ℚ)⁻¹) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnpos
      by_cases hdvd : q ∣ n
      · rcases hdvd with ⟨m, rfl⟩
        have hmpos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
          rw [hm0, mul_zero] at hnpos
          omega
        have hmlt : m < q * m := lt_mul_of_one_lt_left hmpos hq.one_lt
        have hmS : ((m : ℚ)⁻¹) ∈ S := ih m hmlt hmpos
        rw [Nat.cast_mul, mul_inv]
        exact S.mul_mem hinv_q hmS
      · exact (hall_coprime n hnpos hdvd).2
  -- Step 5: Equality of sets `(S : Set ℚ) = WqTargetSet q`.
  ext x
  constructor
  · intro hx
    exact hT hx
  · rintro ⟨hxpos, hxnum⟩
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hxpos
    set a : ℕ := x.num.toNat
    have ha_eq : (a : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hapos : 0 < a := by omega
    have haq : ¬ q ∣ a := by
      intro hd
      apply hxnum
      rw [← ha_eq]
      exact_mod_cast hd
    have haS : (a : ℚ) ∈ S := (hall_coprime a hapos haq).1
    have hbS : ((x.den : ℚ)⁻¹) ∈ S := hall_inv x.den x.pos
    have hx_eq : x = (a : ℚ) * ((x.den : ℚ)⁻¹) := by
      calc
        x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
        _ = (a : ℚ) / (x.den : ℚ) := by rw [← ha_eq]; push_cast; rfl
        _ = (a : ℚ) * ((x.den : ℚ)⁻¹) := div_eq_mul_inv _ _
    rw [hx_eq]
    exact S.mul_mem haS hbS

/-- **Lemma C** (report §3.0): For an odd prime `q`, strong induction characterizing `W_q` and
establishing both Caraiani Conjectures 2.1 and 2.2 from `1 ∈ W_q`, base memberships for all primes
`r ≤ y` (`r ≠ q`), and P- and I-witnesses for every prime `p > y` (`p ≠ q`). -/
theorem lemmaC_induction {q y : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (h1 : (1 : ℚ) ∈ Wq q)
    (hbase : ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q)
    (hstep : ∀ p : ℕ, y < p → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p) :
    (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  have heq : (Wq q : Set ℚ) = WqTargetSet q :=
    lemmaC_induction_subsemigroup hq hqodd le_rfl (Wq_le_targetSubsemigroup hq) h1
      (fun r hr hrp hrq => ⟨(hbase r hr hrp hrq).1.2, (hbase r hr hrp hrq).2.2⟩) hstep
  exact ⟨heq, Wq_eq_target_implies_conj21_22 heq⟩

/-! ### Lemma G: Positive relation implies generated subsemigroup is a group -/

/-- Helper: a finite product of positive powers of elements in a subsemigroup lies in that
subsemigroup whenever the finset is nonempty. -/
theorem prod_pow_mem_subsemigroup {S : Finset ℚ} {T : Subsemigroup ℚ}
    {c : ℚ → ℕ} (hS : S.Nonempty) (hmem : ∀ s ∈ S, s ∈ T) (hc : ∀ s ∈ S, 1 ≤ c s) :
    ∏ s ∈ S, s ^ c s ∈ T := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pow : a ^ c a ∈ T :=
      subsemigroup_pow_mem (hmem a (Finset.mem_insert_self a s)) (hc a (Finset.mem_insert_self a s))
    by_cases hs : s.Nonempty
    · have hs_prod : ∏ x ∈ s, x ^ c x ∈ T :=
        ih hs (fun x hx => hmem x (Finset.mem_insert_of_mem hx))
          (fun x hx => hc x (Finset.mem_insert_of_mem hx))
      exact T.mul_mem ha_pow hs_prod
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty, mul_one]
      exact ha_pow

/-- **Lemma G** (report §3.5): If a finite set `S ⊆ ℚ \ {0}` satisfies a positive relation
`∏ s ∈ S, s ^ c s = 1` with `c s ≥ 1` for all `s ∈ S`, then the subsemigroup generated by `S`
contains `1` (when `S.Nonempty`) and is closed under multiplicative inverses. -/
theorem lemmaG_positive_relation_group {S : Finset ℚ} {c : ℚ → ℕ}
    (hS0 : ∀ s ∈ S, s ≠ 0) (hc : ∀ s ∈ S, 1 ≤ c s)
    (hrel : ∏ s ∈ S, s ^ c s = 1) :
    (S.Nonempty → (1 : ℚ) ∈ Subsemigroup.closure (S : Set ℚ)) ∧
    ∀ x ∈ Subsemigroup.closure (S : Set ℚ), x⁻¹ ∈ Subsemigroup.closure (S : Set ℚ) := by
  classical
  set T := Subsemigroup.closure (S : Set ℚ)
  have h1 : S.Nonempty → (1 : ℚ) ∈ T := by
    intro hne
    rw [← hrel]
    exact prod_pow_mem_subsemigroup hne (fun s hs => Subsemigroup.subset_closure hs) hc
  have hgen_inv : ∀ s ∈ S, s⁻¹ ∈ T := by
    intro s hs
    have h1T : (1 : ℚ) ∈ T := h1 ⟨s, hs⟩
    have hsplit : s ^ c s * ∏ t ∈ S.erase s, t ^ c t = 1 := by
      rw [Finset.mul_prod_erase S (fun t => t ^ c t) hs, hrel]
    have hcs : 1 ≤ c s := hc s hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hcs
    have hpow : s ^ c s = s * s ^ k := by rw [hk, pow_succ']
    have hs_inv_eq : s⁻¹ = s ^ k * ∏ t ∈ S.erase s, t ^ c t := by
      have hs0 : s ≠ 0 := hS0 s hs
      apply mul_left_cancel₀ hs0
      rw [mul_inv_cancel₀ hs0, ← mul_assoc, ← hpow, hsplit]
    rw [hs_inv_eq]
    have hsk_mem : k = 0 ∨ s ^ k ∈ T := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Or.inl rfl
      · exact Or.inr (subsemigroup_pow_mem (Subsemigroup.subset_closure hs) hkpos)
    by_cases herase : (S.erase s).Nonempty
    · have hrest : ∏ t ∈ S.erase s, t ^ c t ∈ T :=
        prod_pow_mem_subsemigroup herase
          (fun t ht => Subsemigroup.subset_closure (Finset.mem_of_mem_erase ht))
          (fun t ht => hc t (Finset.mem_of_mem_erase ht))
      rcases hsk_mem with rfl | hskT
      · simpa using hrest
      · exact T.mul_mem hskT hrest
    · rw [Finset.not_nonempty_iff_eq_empty.mp herase, Finset.prod_empty, mul_one]
      rcases hsk_mem with rfl | hskT
      · simpa using h1T
      · exact hskT
  refine ⟨h1, ?_⟩
  intro x hx
  refine Subsemigroup.closure_induction (s := (S : Set ℚ))
    (p := fun y _ => y⁻¹ ∈ T) (fun y hy => hgen_inv y hy) ?_ hx
  intro y z _ _ hy hz
  rw [mul_inv]
  exact T.mul_mem hy hz

end CaraianiSemigroup
