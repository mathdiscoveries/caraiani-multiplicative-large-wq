/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import CaraianiSemigroup.Defs
public import CaraianiSemigroup.StepTheorem
public import CaraianiSemigroup.ReductionAndLargeness

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Caraiani's Weak `qx + 1` Semigroup: Proposition 14, Lemma S, and Theorem 6

This module formalizes:
- The positive rational multiplicative group `QPos` (`ℚ_{>0}`), the `q`-coprime subgroup
  `GPrime q hq` (`G'_q`), the generated groups `GammaPrime q` (`Γ'_q`) and `GammaFull q` (`Γ_q`),
  and the monoid `MMonoid q hq` (`M`) inside `G'_q`.
- Unconditional character separation on arbitrary commutative groups (`exists_circle_hom_ne_one`).
- **Lemma S** (`lemmaS_order_unit_state`): unconditional construction of a normalized state from
  an order unit `u ∈ M` in a torsion-free abelian group `G` satisfying the inverse-power exclusion
  `u⁻¹ ^ j ∉ M` for every `j > 0` (via Zorn's lemma).
- Minimal published literature hypothesis `ElliottKishThm2`: Theorem 2 of Elliott–Kish
  (Mathematika 63 (2017), no. 3, 919–943), with the explicit modulus
  `δ = |6 * gcd(a, A) * (a * A)^2 * (a * B - A * b)^3|` from their 2023 restatement
  (Ramanujan J. 61 (2023), 237–250; arXiv:1906.10060v2, p. 1).
- **Proposition 14 of the paper** (`proposition9_group_generated`): assuming `ElliottKishThm2`, for every odd
  prime `q`, `GammaPrime q = GPrime q hq` and `GammaFull q = QPos`, covering BOTH `q = 3`
  (modulus `2^3 * 3^11`) and `q ≠ 3` (modulus `2^3 * 3 * q^10`, via Relation `(R')` and Steps A–F
  repairing the prime-3 factor).
- **Theorem 6 of the paper** (`theorem10_duality`): assuming `WeilKloostermanBound` and `ElliottKishThm2`,
  for every odd prime `q`, Conjectures 2.1 and 2.2 hold for `q` if and only if the only state
  for `q` is the zero homomorphism.
-/

@[expose] public section

namespace CaraianiSemigroup

lemma odd_prime_ge_three {q : ℕ} (hq : q.Prime) (hqodd : Odd q) : 3 ≤ q := by
  have h2 := hq.two_le
  rcases hqodd with ⟨k, hk⟩
  omega

lemma odd_pos {m : ℕ} (hm : Odd m) : 0 < m := by
  rcases hm with ⟨k, hk⟩
  omega

/-! ### Groups `QPos`, `GPrime`, `GammaPrime`, `GammaFull`, and States -/

/-- The positive rational multiplicative group `ℚ_{>0}` as a subgroup of `ℚˣ`. -/
def QPos : Subgroup ℚˣ where
  carrier := {u : ℚˣ | (0 : ℚ) < (u : ℚ)}
  mul_mem' {a b} ha hb := by
    show (0 : ℚ) < ((a * b : ℚˣ) : ℚ)
    rw [Units.val_mul]
    exact mul_pos ha hb
  one_mem' := by show (0 : ℚ) < ((1 : ℚˣ) : ℚ); simp
  inv_mem' ha := by
    show (0 : ℚ) < ((_⁻¹ : ℚˣ) : ℚ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

@[simp]
lemma mem_QPos_iff (u : ℚˣ) : u ∈ QPos ↔ (0 : ℚ) < (u : ℚ) := Iff.rfl

/-- Construct the unit in `ℚˣ` associated with a positive rational `x > 0`. -/
def qPosUnit {x : ℚ} (hx : 0 < x) : ℚˣ := Units.mk0 x (ne_of_gt hx)

@[simp]
lemma qPosUnit_val {x : ℚ} (hx : 0 < x) : ((qPosUnit hx : ℚˣ) : ℚ) = x := rfl

lemma qPosUnit_mem_QPos {x : ℚ} (hx : 0 < x) : qPosUnit hx ∈ QPos :=
  (mem_QPos_iff _).mpr hx

lemma rat_mul_den_dvd {x y : ℚ} : (x * y).den ∣ x.den * y.den := by
  have h : ((x * y).num : ℚ) / ((x * y).den : ℚ) =
      ((x.num * y.num : ℤ) : ℚ) / (((x.den * y.den : ℕ) : ℚ)) := by
    conv_lhs => rw [Rat.num_div_den (x * y), ← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  have hd1 : ((x * y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x * y).den_nz
  have hd2 : ((x.den * y.den : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero x.den_nz y.den_nz)
  have hcross : ((x * y).num : ℤ) * ((x.den * y.den : ℕ) : ℤ) =
      (x.num * y.num) * ((x * y).den : ℤ) := by
    have hq : ((x * y).num : ℚ) * ((x.den * y.den : ℕ) : ℚ) =
        ((x.num * y.num : ℤ) : ℚ) * ((x * y).den : ℚ) := by
      have := (div_eq_div_iff hd1 hd2).mp h
      simpa using this
    exact_mod_cast hq
  have hdvd_nat : (x * y).den ∣ (x * y).num.natAbs * (x.den * y.den) := by
    refine ⟨x.num.natAbs * y.num.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hcross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    linarith
  exact ((x * y).reduced.symm).dvd_of_dvd_mul_left hdvd_nat

lemma rat_inv_num_den_dvd {x : ℚ} (hx : x ≠ 0) :
    (x⁻¹).num.natAbs ∣ x.den ∧ (x⁻¹).den ∣ x.num.natAbs := by
  set y : ℚ := x⁻¹
  have h1 : x * y = 1 := mul_inv_cancel₀ hx
  have hfrac : (x.num : ℚ) * (y.num : ℚ) = (x.den : ℚ) * (y.den : ℚ) := by
    have hx' := Rat.num_div_den x
    have hy' := Rat.num_div_den y
    have hd1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hd2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hprod : ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ)) = 1 := by
      rw [hx', hy', h1]
    field_simp [hd1, hd2] at hprod
    exact hprod
  have hcross : x.num * y.num = (x.den : ℤ) * (y.den : ℤ) := by exact_mod_cast hfrac
  have habs : x.num.natAbs * y.num.natAbs = x.den * y.den := by
    have h := congrArg Int.natAbs hcross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  constructor
  · have h : y.num.natAbs ∣ x.den * y.den := ⟨x.num.natAbs, by linarith⟩
    exact y.reduced.dvd_of_dvd_mul_right h
  · have h : y.den ∣ x.num.natAbs * y.num.natAbs := ⟨x.den, by linarith⟩
    exact (y.reduced.symm).dvd_of_dvd_mul_right h

/-- The subgroup `G'_q` of positive rationals whose reduced numerator and denominator are
both coprime to the prime `q`. -/
def GPrime (q : ℕ) (hq : q.Prime) : Subgroup ℚˣ where
  carrier := {u : ℚˣ | (0 : ℚ) < (u : ℚ) ∧ ¬ (q : ℤ) ∣ (u : ℚ).num ∧ ¬ q ∣ (u : ℚ).den}
  mul_mem' {a b} ha hb := by
    refine ⟨mul_pos ha.1 hb.1, ?_, ?_⟩
    · intro hdvd
      have hd1 : (a * b : ℚ).num ∣ (a : ℚ).num * (b : ℚ).num := rat_mul_num_dvd (a : ℚ) (b : ℚ)
      have hprod : (q : ℤ) ∣ (a : ℚ).num * (b : ℚ).num := dvd_trans hdvd hd1
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hprod with h | h
      · exact ha.2.1 h
      · exact hb.2.1 h
    · intro hdvd
      have hprod : q ∣ (a : ℚ).den * (b : ℚ).den := dvd_trans hdvd rat_mul_den_dvd
      rcases hq.dvd_mul.mp hprod with h | h
      · exact ha.2.2 h
      · exact hb.2.2 h
  one_mem' := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · intro h
      have h1 : q ∣ 1 := by simpa using Int.natCast_dvd.mp h
      exact hq.not_dvd_one h1
    · intro h
      exact hq.not_dvd_one (by simpa using h)
  inv_mem' {a} ha := by
    have hne : (a : ℚ) ≠ 0 := ne_of_gt ha.1
    have hd := rat_inv_num_den_dvd hne
    change (0 : ℚ) < ((a⁻¹ : ℚˣ) : ℚ) ∧ ¬ (q : ℤ) ∣ ((a⁻¹ : ℚˣ) : ℚ).num ∧ ¬ q ∣ ((a⁻¹ : ℚˣ) : ℚ).den
    rw [Units.val_inv_eq_inv_val]
    refine ⟨inv_pos.mpr ha.1, ?_, ?_⟩
    · intro h
      have hnat : q ∣ ((a : ℚ)⁻¹).num.natAbs := Int.natCast_dvd.mp h
      exact ha.2.2 (dvd_trans hnat hd.1)
    · intro h
      have hnat : q ∣ (a : ℚ).num.natAbs := dvd_trans h hd.2
      exact ha.2.1 (Int.natCast_dvd.mpr hnat)

lemma GPrime_le_QPos {q : ℕ} (hq : q.Prime) : GPrime q hq ≤ QPos :=
  fun _ hu => (mem_QPos_iff _).mpr hu.1

lemma nat_mem_GPrime {q n : ℕ} (hq : q.Prime) (hn : 0 < n) (hnq : ¬ q ∣ n) :
    qPosUnit (show (0 : ℚ) < (n : ℚ) by positivity) ∈ GPrime q hq := by
  change (0 : ℚ) < (n : ℚ) ∧ ¬ (q : ℤ) ∣ (n : ℚ).num ∧ ¬ q ∣ (n : ℚ).den
  refine ⟨by positivity, ?_, ?_⟩
  · simp only [Rat.num_natCast]
    intro hdvd
    exact hnq (Int.natCast_dvd_natCast.mp hdvd)
  · simp only [Rat.den_natCast]
    exact hq.not_dvd_one

lemma hGen_mem_GPrime {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    qPosUnit hGen_pos ∈ GPrime q hq := by
  have h2 : ¬ q ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    have hq3 := odd_prime_ge_three hq hqodd
    omega
  have h2u := nat_mem_GPrime hq (by decide : 0 < 2) h2
  have hinv := (GPrime q hq).inv_mem h2u
  have heq : qPosUnit hGen_pos = (qPosUnit (show (0 : ℚ) < (2 : ℕ) by positivity))⁻¹ := by
    ext
    simp [hGen]
  rw [heq]
  exact hinv

lemma gGen_mem_GPrime {q m : ℕ} (hq : q.Prime) (hqodd : Odd q) (hm : Odd m) (hmq : ¬ q ∣ m) :
    qPosUnit (gGen_pos (q := q) (odd_pos hm)) ∈ GPrime q hq := by
  have hmpos : 0 < m := odd_pos hm
  have h2 : ¬ q ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    have hq3 := odd_prime_ge_three hq hqodd
    omega
  have hnum_not_dvd : ¬ q ∣ (q * m + 1) := by
    intro h
    have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q m)).mp h
    exact hq.not_dvd_one h1
  have h2m_not_dvd : ¬ q ∣ (2 * m) := fun h => by
    rcases hq.dvd_mul.mp h with h | h
    · exact h2 h
    · exact hmq h
  have hu1 := nat_mem_GPrime hq (by positivity : 0 < q * m + 1) hnum_not_dvd
  have hu2 := nat_mem_GPrime hq (by positivity : 0 < 2 * m) h2m_not_dvd
  have hmul := (GPrime q hq).mul_mem hu1 ((GPrime q hq).inv_mem hu2)
  have heq : qPosUnit (gGen_pos (q := q) hmpos) =
      qPosUnit (show (0 : ℚ) < ((q * m + 1 : ℕ) : ℚ) by positivity) *
      (qPosUnit (show (0 : ℚ) < ((2 * m : ℕ) : ℚ) by positivity))⁻¹ := by
    ext
    simp [gGen, div_eq_mul_inv]
  rw [heq]
  exact hmul

/-- The subgroup `Γ'_q` of `ℚˣ` generated by `h = 1/2` and `g_q(m)` for odd `m` with `q ∤ m`.
For an odd prime `q` it lies in `G'_q` (`GammaPrime_le_GPrime`). -/
def GammaPrime (q : ℕ) : Subgroup ℚˣ :=
  Subgroup.closure
    {u : ℚˣ | (u : ℚ) = hGen ∨ ∃ m : ℕ, Odd m ∧ ¬ q ∣ m ∧ (u : ℚ) = gGen q m}

/-- The subgroup `Γ_q ⊆ ℚ_{>0}` generated by `W_q` (i.e., by `h` and all `g_q(m)` for odd `m`). -/
def GammaFull (q : ℕ) : Subgroup ℚˣ :=
  Subgroup.closure {u : ℚˣ | (u : ℚ) ∈ WqGenSet q}

lemma GammaPrime_le_GPrime {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    GammaPrime q ≤ GPrime q hq := by
  rw [GammaPrime, Subgroup.closure_le]
  rintro u (hu | ⟨m, hm, hmq, hu⟩)
  · have heq : u = qPosUnit hGen_pos := Units.ext hu
    rw [heq]
    exact hGen_mem_GPrime hq hqodd
  · have heq : u = qPosUnit (gGen_pos (odd_pos hm)) := Units.ext hu
    rw [heq]
    exact gGen_mem_GPrime hq hqodd hm hmq

lemma GammaPrime_le_GammaFull (q : ℕ) : GammaPrime q ≤ GammaFull q := by
  rw [GammaPrime, GammaFull]
  refine Subgroup.closure_mono ?_
  rintro u (hu | ⟨m, hm, _, hu⟩)
  · exact Or.inl hu
  · exact Or.inr ⟨m, hm, hu⟩

lemma GammaFull_le_QPos {q : ℕ} : GammaFull q ≤ QPos := by
  rw [GammaFull, Subgroup.closure_le]
  rintro u (hu | ⟨m, hm, hu⟩)
  · exact (mem_QPos_iff u).mpr (by rw [hu]; exact hGen_pos)
  · exact (mem_QPos_iff u).mpr (by rw [hu]; exact gGen_pos (odd_pos hm))

/-- The submonoid `M` of `G'_q` generated by those elements of `G'_q` that equal `h = 1/2` or
`g_q(m)` for some odd `m` with `q ∤ m`. For an odd prime `q` all these numbers lie in `G'_q`. -/
def MMonoid (q : ℕ) (hq : q.Prime) : Submonoid (GPrime q hq) :=
  Submonoid.closure
    {x : GPrime q hq |
      ((x : ℚˣ) : ℚ) = hGen ∨ ∃ m : ℕ, Odd m ∧ ¬ q ∣ m ∧ ((x : ℚˣ) : ℚ) = gGen q m}

lemma MMonoid_eq_one_or_mem_Wq {q : ℕ} (hq : q.Prime) {x : GPrime q hq} (hx : x ∈ MMonoid q hq) :
    x = 1 ∨ ((x : ℚˣ) : ℚ) ∈ Wq q := by
  unfold MMonoid at hx
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨m, hm, _, hy⟩
    · right; rw [hy]; exact hGen_mem_Wq q
    · right; rw [hy]; exact gGen_mem_Wq hm
  | one => exact Or.inl rfl
  | mul a b _ _ ha hb =>
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact Or.inl (mul_one 1)
      · right; simpa using hb
    · rcases hb with rfl | hb
      · right; simpa using ha
      · right; exact (Wq q).mul_mem ha hb

/-- A *state* for an odd prime `q` is a group homomorphism `f : G'_q → (ℝ, +)` such that
`f(h) ≥ 0` (i.e. `f(2) ≤ 0`) and `f(g_q(m)) ≥ 0` (i.e. `f(qm+1) ≥ f(2m)`) for every odd `m`
coprime to `q`. -/
def IsState (q : ℕ) (hq : q.Prime) (hqodd : Odd q) (f : GPrime q hq →* Multiplicative ℝ) : Prop :=
  (0 : ℝ) ≤ Multiplicative.toAdd (f ⟨qPosUnit hGen_pos, hGen_mem_GPrime hq hqodd⟩) ∧
  ∀ m : ℕ, ∀ hm : Odd m, ∀ hmq : ¬ q ∣ m,
    (0 : ℝ) ≤ Multiplicative.toAdd (f ⟨qPosUnit (gGen_pos (odd_pos hm)),
      gGen_mem_GPrime hq hqodd hm hmq⟩)

lemma isState_iff_nonneg_on_MMonoid {q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (f : GPrime q hq →* Multiplicative ℝ) :
    IsState q hq hqodd f ↔ ∀ x ∈ MMonoid q hq, (0 : ℝ) ≤ Multiplicative.toAdd (f x) := by
  constructor
  · intro ⟨hh, hg⟩ x hx
    unfold MMonoid at hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨m, hm, hmq, hy⟩
      · have heq : y = ⟨qPosUnit hGen_pos, hGen_mem_GPrime hq hqodd⟩ :=
          Subtype.ext (Units.ext hy)
        rw [heq]; exact hh
      · have heq : y = ⟨qPosUnit (gGen_pos (odd_pos hm)),
            gGen_mem_GPrime hq hqodd hm hmq⟩ := Subtype.ext (Units.ext hy)
        rw [heq]; exact hg m hm hmq
    | one => simp
    | mul a b _ _ ha hb =>
      simp only [map_mul, toAdd_mul]
      linarith
  · intro hall
    refine ⟨hall _ (Submonoid.subset_closure (Or.inl rfl)), fun m hm hmq =>
      hall _ (Submonoid.subset_closure (Or.inr ⟨m, hm, hmq, rfl⟩))⟩

/-- Equivalent formulation of a state in terms of `f(2) ≤ 0` and `f(2m) ≤ f(qm + 1)`. -/
lemma isState_iff_ineq {q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (f : GPrime q hq →* Multiplicative ℝ) :
    IsState q hq hqodd f ↔
      Multiplicative.toAdd (f ⟨qPosUnit (by positivity : (0 : ℚ) < (2 : ℕ)),
        nat_mem_GPrime hq (by decide) (by
          intro h; have := Nat.le_of_dvd (by decide) h
          have := odd_prime_ge_three hq hqodd; omega)⟩) ≤ 0 ∧
      ∀ m : ℕ, ∀ hm : Odd m, ∀ hmq : ¬ q ∣ m,
        Multiplicative.toAdd (f ⟨qPosUnit (by have := odd_pos hm; positivity : (0 : ℚ) < ((2 * m : ℕ) : ℚ)),
          nat_mem_GPrime hq (by have := odd_pos hm; positivity) (fun h => by
            rcases hq.dvd_mul.mp h with h2 | h'
            · have := Nat.le_of_dvd (by decide) h2
              have := odd_prime_ge_three hq hqodd; omega
            · exact hmq h')⟩) ≤
        Multiplicative.toAdd (f ⟨qPosUnit (by positivity : (0 : ℚ) < ((q * m + 1 : ℕ) : ℚ)),
          nat_mem_GPrime hq (by positivity) (fun h =>
            hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q m)).mp h))⟩) := by
  have h2nd : ¬ q ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by decide) h
    have := odd_prime_ge_three hq hqodd; omega
  have hh_inv : (⟨qPosUnit hGen_pos, hGen_mem_GPrime hq hqodd⟩ : GPrime q hq) =
      (⟨qPosUnit (by positivity : (0 : ℚ) < (2 : ℕ)),
        nat_mem_GPrime hq (by decide) h2nd⟩ : GPrime q hq)⁻¹ := by
    ext; simp [hGen]
  constructor
  · intro ⟨hh, hg⟩
    refine ⟨?_, fun m hm hmq => ?_⟩
    · rw [hh_inv, map_inv, toAdd_inv] at hh; linarith
    · have hgm := hg m hm hmq
      have hg_eq : (⟨qPosUnit (gGen_pos (odd_pos hm)),
            gGen_mem_GPrime hq hqodd hm hmq⟩ : GPrime q hq) =
          ⟨qPosUnit (by positivity : (0 : ℚ) < ((q * m + 1 : ℕ) : ℚ)),
            nat_mem_GPrime hq (by positivity) (fun h =>
              hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q m)).mp h))⟩ *
          (⟨qPosUnit (by have := odd_pos hm; positivity : (0 : ℚ) < ((2 * m : ℕ) : ℚ)),
            nat_mem_GPrime hq (by have := odd_pos hm; positivity) (fun h => by
              rcases hq.dvd_mul.mp h with h2 | h'
              · exact h2nd h2
              · exact hmq h')⟩)⁻¹ := by
        ext; simp [gGen, div_eq_mul_inv]
      rw [hg_eq, map_mul, map_inv, toAdd_mul, toAdd_inv] at hgm
      linarith
  · intro ⟨h2, hgm⟩
    refine ⟨?_, fun m hm hmq => ?_⟩
    · rw [hh_inv, map_inv, toAdd_inv]; linarith
    · have hle := hgm m hm hmq
      have hg_eq : (⟨qPosUnit (gGen_pos (odd_pos hm)),
            gGen_mem_GPrime hq hqodd hm hmq⟩ : GPrime q hq) =
          ⟨qPosUnit (by positivity : (0 : ℚ) < ((q * m + 1 : ℕ) : ℚ)),
            nat_mem_GPrime hq (by positivity) (fun h =>
              hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q m)).mp h))⟩ *
          (⟨qPosUnit (by have := odd_pos hm; positivity : (0 : ℚ) < ((2 * m : ℕ) : ℚ)),
            nat_mem_GPrime hq (by have := odd_pos hm; positivity) (fun h => by
              rcases hq.dvd_mul.mp h with h2' | h'
              · exact h2nd h2'
              · exact hmq h')⟩)⁻¹ := by
        ext; simp [gGen, div_eq_mul_inv]
      rw [hg_eq, map_mul, map_inv, toAdd_mul, toAdd_inv]
      linarith

/-! ### Unconditional Character Separation on Commutative Groups -/

private lemma circle_exists_root (z : Circle) {d : ℕ} (hd : 0 < d) :
    ∃ w : Circle, w ^ d = z := by
  let θ : ℝ := Complex.arg (z : ℂ) / (d : ℝ)
  let w : Circle := ⟨Complex.exp ((θ : ℂ) * Complex.I), by
    simp [Submonoid.unitSphere, Complex.norm_exp_ofReal_mul_I]⟩
  refine ⟨w, ?_⟩
  ext
  change ((w : ℂ) ^ d) = (z : ℂ)
  change (Complex.exp ((θ : ℂ) * Complex.I)) ^ d = (z : ℂ)
  rw [← Complex.exp_nat_mul]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hmul : (d : ℂ) * ((θ : ℂ) * Complex.I) = (Complex.arg (z : ℂ) : ℂ) * Complex.I := by
    dsimp only [θ]
    push_cast
    field_simp [hd_ne]
  rw [hmul]
  have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at this
  exact this

private lemma circle_exists_prim_root {d : ℕ} (hd : 2 ≤ d) :
    ∃ w : Circle, w ^ d = 1 ∧ w ≠ 1 := by
  let θ : ℝ := 2 * Real.pi / (d : ℝ)
  let w : Circle := ⟨Complex.exp ((θ : ℂ) * Complex.I), by
    simp [Submonoid.unitSphere, Complex.norm_exp_ofReal_mul_I]⟩
  refine ⟨w, ?_, ?_⟩
  · ext
    change (Complex.exp ((θ : ℂ) * Complex.I)) ^ d = 1
    rw [← Complex.exp_nat_mul]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (d : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      dsimp only [θ]; push_cast; field_simp [hd_ne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  · intro heq
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) = 1 := congrArg Subtype.val heq
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
    have him : θ = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re] at this
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h0 : 0 < θ := by dsimp only [θ]; positivity
    have hlt : θ < 2 * Real.pi := by
      dsimp only [θ]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith
    have hn1 : (n : ℝ) < 1 := by nlinarith
    have hn0Z : (0 : ℤ) < n := by exact_mod_cast hn0
    have hn1Z : n < 1 := by exact_mod_cast hn1
    omega

/-- Partial circle homomorphism on a subgroup of `G`, ordered by extension. -/
private structure PartialCircleHom (G : Type*) [CommGroup G] where
  K : Subgroup G
  φ : K →* Circle

private instance {G : Type*} [CommGroup G] : LE (PartialCircleHom G) where
  le p q := ∃ h : p.K ≤ q.K, ∀ x : p.K, q.φ ⟨x.1, h x.2⟩ = p.φ x

private instance {G : Type*} [CommGroup G] : Preorder (PartialCircleHom G) where
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r hpq hqr := by
    rcases hpq with ⟨h1, hf1⟩
    rcases hqr with ⟨h2, hf2⟩
    exact ⟨le_trans h1 h2, fun x => (hf2 ⟨x.1, h1 x.2⟩).trans (hf1 x)⟩

private lemma extend_circle_hom_one {G : Type*} [CommGroup G]
    (K : Subgroup G) (φ : K →* Circle) (y : G) :
    ∀ (t : Circle),
      (∀ n : ℤ, ∀ hn : y ^ n ∈ K, t ^ n = φ ⟨y ^ n, hn⟩) →
      ∃ ψ : (K ⊔ Subgroup.zpowers y : Subgroup G) →* Circle,
        (∀ k : K, ψ ⟨k.1, Subgroup.mem_sup_left k.2⟩ = φ k) ∧
        ψ ⟨y, Subgroup.mem_sup_right (Subgroup.mem_zpowers y)⟩ = t := by
  intro t ht
  have hex : ∀ x : (K ⊔ Subgroup.zpowers y : Subgroup G),
      ∃ k : K, ∃ n : ℤ, (k : G) * y ^ n = (x : G) := by
    intro x
    rcases Subgroup.mem_sup.mp x.2 with ⟨k, hk, z, hz, hmul⟩
    rcases Subgroup.mem_zpowers_iff.mp hz with ⟨n, rfl⟩
    exact ⟨⟨k, hk⟩, n, hmul⟩
  have hwd : ∀ (k₁ k₂ : K) (n₁ n₂ : ℤ),
      (k₁ : G) * y ^ n₁ = (k₂ : G) * y ^ n₂ →
      φ k₁ * t ^ n₁ = φ k₂ * t ^ n₂ := by
    intro k₁ k₂ n₁ n₂ heq
    have hyn : y ^ (n₁ - n₂) = (k₁⁻¹ * k₂ : K) := by
      rw [zpow_sub]
      calc y ^ n₁ * (y ^ n₂)⁻¹
          = (k₁ : G)⁻¹ * ((k₁ : G) * y ^ n₁) * (y ^ n₂)⁻¹ := by group
        _ = (k₁ : G)⁻¹ * ((k₂ : G) * y ^ n₂) * (y ^ n₂)⁻¹ := by rw [heq]
        _ = (k₁ : G)⁻¹ * (k₂ : G) := by group
    have hmem : y ^ (n₁ - n₂) ∈ K := by rw [hyn]; exact (k₁⁻¹ * k₂).2
    have htn : t ^ (n₁ - n₂) = φ (k₁⁻¹ * k₂) := by
      have := ht (n₁ - n₂) hmem
      convert this using 2
      exact Subtype.ext hyn.symm
    rw [zpow_sub, map_mul, map_inv] at htn
    calc φ k₁ * t ^ n₁ = φ k₁ * (t ^ n₁ * (t ^ n₂)⁻¹) * t ^ n₂ := by group
      _ = φ k₁ * ((φ k₁)⁻¹ * φ k₂) * t ^ n₂ := by rw [htn]
      _ = φ k₂ * t ^ n₂ := by group
  let f : (K ⊔ Subgroup.zpowers y : Subgroup G) → Circle := fun x =>
    let k := (hex x).choose
    let n := (hex x).choose_spec.choose
    φ k * t ^ n
  have hf_eq : ∀ (x : (K ⊔ Subgroup.zpowers y : Subgroup G)) (k : K) (n : ℤ),
      (k : G) * y ^ n = (x : G) → f x = φ k * t ^ n := by
    intro x k n hkn
    dsimp only [f]
    exact hwd _ k _ n ((hex x).choose_spec.choose_spec.trans hkn.symm)
  let ψ : (K ⊔ Subgroup.zpowers y : Subgroup G) →* Circle :=
    { toFun := f
      map_one' := by
        rw [hf_eq 1 1 0 (by simp)]
        simp
      map_mul' := fun x₁ x₂ => by
        rcases hex x₁ with ⟨k₁, n₁, h₁⟩
        rcases hex x₂ with ⟨k₂, n₂, h₂⟩
        rw [hf_eq x₁ k₁ n₁ h₁, hf_eq x₂ k₂ n₂ h₂]
        have h12 : ((k₁ * k₂ : K) : G) * y ^ (n₁ + n₂) = ((x₁ * x₂ : _) : G) := by
          push_cast [Subgroup.coe_mul, zpow_add]
          rw [← h₁, ← h₂, mul_mul_mul_comm]
        rw [hf_eq (x₁ * x₂) (k₁ * k₂) (n₁ + n₂) h12, map_mul, zpow_add, mul_mul_mul_comm] }
  refine ⟨ψ, fun k => ?_, ?_⟩
  · change f ⟨k.1, Subgroup.mem_sup_left k.2⟩ = φ k
    rw [hf_eq _ k 0 (by simp)]
    simp
  · change f ⟨y, Subgroup.mem_sup_right (Subgroup.mem_zpowers y)⟩ = t
    rw [hf_eq _ 1 1 (by simp)]
    simp

open Classical in
private lemma zpow_mem_subgroup_iff_dvd {G : Type*} [CommGroup G]
    (K : Subgroup G) (y : G) (h : ∃ n : ℕ, 0 < n ∧ y ^ n ∈ K) :
    let d := Nat.find h
    0 < d ∧ y ^ d ∈ K ∧ ∀ n : ℤ, y ^ n ∈ K ↔ (d : ℤ) ∣ n := by
  dsimp only
  set d := Nat.find h
  have hd_spec : 0 < d ∧ y ^ d ∈ K := Nat.find_spec h
  refine ⟨hd_spec.1, hd_spec.2, fun n => ?_⟩
  constructor
  · intro hn
    have hd_posZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_spec.1
    set r : ℤ := n % (d : ℤ)
    set qZ : ℤ := n / (d : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg n (ne_of_gt hd_posZ)
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos n hd_posZ
    have hdiv : (d : ℤ) * qZ + r = n := Int.mul_ediv_add_emod n (d : ℤ)
    have hr_mem : y ^ r ∈ K := by
      have heq : y ^ r = y ^ n * ((y ^ d) ^ qZ)⁻¹ := by
        rw [← zpow_natCast y d, ← zpow_mul, ← zpow_neg, ← zpow_add]
        congr 1; linarith
      rw [heq]
      exact K.mul_mem hn (K.inv_mem (K.zpow_mem hd_spec.2 qZ))
    have hr0 : r = 0 := by
      by_contra hne
      have hrN_pos : 0 < r.toNat := by omega
      have hrN_lt : r.toNat < d := by omega
      have hrN_mem : y ^ r.toNat ∈ K := by
        have : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
        rw [← zpow_natCast, this]; exact hr_mem
      exact Nat.find_min h hrN_lt ⟨hrN_pos, hrN_mem⟩
    exact ⟨qZ, by linarith⟩
  · rintro ⟨m, rfl⟩
    rw [zpow_mul, zpow_natCast]
    exact K.zpow_mem hd_spec.2 m

/-- Unconditional character separation: for any commutative group `G`, subgroup `H`, and
`x ∉ H`, there exists a character `χ : G →* Circle` trivial on `H` with `χ x ≠ 1`. -/
theorem exists_circle_hom_ne_one {G : Type*} [CommGroup G] (H : Subgroup G) {x : G} (hx : x ∉ H) :
    ∃ χ : G →* Circle, (∀ h ∈ H, χ h = 1) ∧ χ x ≠ 1 := by
  classical
  -- Step 1: extend trivial homomorphism on `H` to `H ⊔ zpowers x` with `χ₀ x ≠ 1`.
  have hbase : ∃ p₀ : PartialCircleHom G,
      ∃ hHp₀ : H ≤ p₀.K, (∀ h (hh : h ∈ H), p₀.φ ⟨h, hHp₀ hh⟩ = 1) ∧
      ∃ hx0 : x ∈ p₀.K, p₀.φ ⟨x, hx0⟩ ≠ 1 := by
    let φH : H →* Circle := 1
    by_cases hord : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ H
    · have hspec := zpow_mem_subgroup_iff_dvd H x hord
      set d := Nat.find hord
      have hd_pos : 0 < d := hspec.1
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        have : x ∈ H := by simpa [hd1] using hspec.2.1
        exact hx this
      obtain ⟨t, ht_pow, ht_ne⟩ := circle_exists_prim_root hd_ge2
      have ht_compat : ∀ n : ℤ, ∀ hn : x ^ n ∈ H, t ^ n = φH ⟨x ^ n, hn⟩ := by
        intro n hn
        rcases (hspec.2.2 n).mp hn with ⟨m, rfl⟩
        rw [zpow_mul, zpow_natCast, ht_pow, one_zpow]
        rfl
      obtain ⟨ψ, hψH, hψx⟩ := extend_circle_hom_one H φH x t ht_compat
      refine ⟨⟨H ⊔ Subgroup.zpowers x, ψ⟩, le_sup_left, fun h hh => hψH ⟨h, hh⟩,
        Subgroup.mem_sup_right (Subgroup.mem_zpowers x), by rwa [hψx]⟩
    · let t : Circle := ⟨-1, by simp [Submonoid.unitSphere]⟩
      have ht_ne : t ≠ 1 := by
        intro h
        have : (-1 : ℂ) = 1 := congrArg Subtype.val h
        norm_num at this
      have ht_compat : ∀ n : ℤ, ∀ hn : x ^ n ∈ H, t ^ n = φH ⟨x ^ n, hn⟩ := by
        intro n hn
        have hn0 : n = 0 := by
          by_contra hne
          have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
          have hmem : x ^ n.natAbs ∈ H := by
            rcases Int.natAbs_eq n with hpos' | hneg'
            · rw [← zpow_natCast, ← hpos']; exact hn
            · have : x ^ (n.natAbs : ℤ) = (x ^ n)⁻¹ := by
                rw [← zpow_neg]; congr 1; omega
              rw [← zpow_natCast, this]; exact H.inv_mem hn
          exact hord ⟨n.natAbs, hpos, hmem⟩
        subst hn0; rfl
      obtain ⟨ψ, hψH, hψx⟩ := extend_circle_hom_one H φH x t ht_compat
      refine ⟨⟨H ⊔ Subgroup.zpowers x, ψ⟩, le_sup_left, fun h hh => hψH ⟨h, hh⟩,
        Subgroup.mem_sup_right (Subgroup.mem_zpowers x), by rwa [hψx]⟩
  rcases hbase with ⟨p₀, hHp₀, hφH, hxp₀, hφx⟩
  -- Step 2: Zorn's lemma on partial circle homomorphisms above `p₀`.
  have hchain : ∀ c : Set (PartialCircleHom G), c ⊆ Set.univ → IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ Set.univ, ∀ z ∈ c, z ≤ ub := by
    intro c _ hc y hy
    have hne : Nonempty c := ⟨⟨y, hy⟩⟩
    have hdir : Directed (· ≤ ·) (fun p : c => p.1.K) := by
      intro p₁ p₂
      rcases hc.total p₁.2 p₂.2 with h12 | h21
      · exact ⟨p₂, h12.1, le_rfl⟩
      · exact ⟨p₁, le_rfl, h21.1⟩
    let Ksup : Subgroup G := ⨆ p : c, p.1.K
    have hmem_Ksup : ∀ g : G, g ∈ Ksup ↔ ∃ p : c, g ∈ p.1.K :=
      fun _ => Subgroup.mem_iSup_of_directed hdir
    have hcompat : ∀ (p₁ p₂ : c) (g : G) (h₁ : g ∈ p₁.1.K) (h₂ : g ∈ p₂.1.K),
        p₁.1.φ ⟨g, h₁⟩ = p₂.1.φ ⟨g, h₂⟩ := by
      intro p₁ p₂ g h₁ h₂
      rcases hc.total p₁.2 p₂.2 with ⟨hle, hf⟩ | ⟨hle, hf⟩
      · exact (hf ⟨g, h₁⟩).symm
      · exact hf ⟨g, h₂⟩
    let φsup_fun : Ksup → Circle := fun g =>
      let p := ((hmem_Ksup g.1).mp g.2).choose
      let hp := ((hmem_Ksup g.1).mp g.2).choose_spec
      p.1.φ ⟨g.1, hp⟩
    have hφsup_eq : ∀ (p : c) (g : Ksup) (hg : g.1 ∈ p.1.K),
        φsup_fun g = p.1.φ ⟨g.1, hg⟩ := by
      intro p g hg
      dsimp only [φsup_fun]
      exact hcompat _ p g.1 _ hg
    let φsup : Ksup →* Circle :=
      { toFun := φsup_fun
        map_one' := by
          rw [hφsup_eq ⟨y, hy⟩ 1 y.K.one_mem]
          exact y.φ.map_one
        map_mul' := fun g₁ g₂ => by
          obtain ⟨p₁, hp₁⟩ := (hmem_Ksup g₁.1).mp g₁.2
          obtain ⟨p₂, hp₂⟩ := (hmem_Ksup g₂.1).mp g₂.2
          obtain ⟨p, h1, h2⟩ := hdir p₁ p₂
          have hg₁ : g₁.1 ∈ p.1.K := h1 hp₁
          have hg₂ : g₂.1 ∈ p.1.K := h2 hp₂
          have hg₁₂ : (g₁ * g₂ : Ksup).1 ∈ p.1.K := p.1.K.mul_mem hg₁ hg₂
          rw [hφsup_eq p g₁ hg₁, hφsup_eq p g₂ hg₂, hφsup_eq p (g₁ * g₂) hg₁₂]
          exact p.1.φ.map_mul ⟨g₁.1, hg₁⟩ ⟨g₂.1, hg₂⟩ }
    refine ⟨⟨Ksup, φsup⟩, Set.mem_univ _, fun z hz => ?_⟩
    refine ⟨le_iSup (fun p : c => p.1.K) ⟨z, hz⟩, fun g => ?_⟩
    exact hφsup_eq ⟨z, hz⟩ ⟨g.1, le_iSup (fun p : c => p.1.K) ⟨z, hz⟩ g.2⟩ g.2
  obtain ⟨m, hp₀m, hmax⟩ := zorn_le_nonempty₀ Set.univ hchain p₀ (Set.mem_univ p₀)
  -- Step 3: a maximal partial homomorphism has domain `⊤`.
  have hm_top : ∀ g : G, g ∈ m.K := by
    intro g
    by_contra hg
    have hext : ∃ q : PartialCircleHom G, m ≤ q ∧ g ∈ q.K := by
      by_cases hord : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ m.K
      · have hspec := zpow_mem_subgroup_iff_dvd m.K g hord
        set d := Nat.find hord
        obtain ⟨t, ht_pow⟩ := circle_exists_root (m.φ ⟨g ^ d, hspec.2.1⟩) hspec.1
        have ht_compat : ∀ n : ℤ, ∀ hn : g ^ n ∈ m.K, t ^ n = m.φ ⟨g ^ n, hn⟩ := by
          intro n hn
          rcases (hspec.2.2 n).mp hn with ⟨k, rfl⟩
          rw [zpow_mul, zpow_natCast, ht_pow, ← map_zpow]
          congr 1; ext; simp [zpow_mul, zpow_natCast]
        obtain ⟨ψ, hψm, _⟩ := extend_circle_hom_one m.K m.φ g t ht_compat
        exact ⟨⟨m.K ⊔ Subgroup.zpowers g, ψ⟩, ⟨le_sup_left, hψm⟩,
          Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩
      · have ht_compat : ∀ n : ℤ, ∀ hn : g ^ n ∈ m.K, (1 : Circle) ^ n = m.φ ⟨g ^ n, hn⟩ := by
          intro n hn
          have hn0 : n = 0 := by
            by_contra hne
            have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
            have hmem : g ^ n.natAbs ∈ m.K := by
              rcases Int.natAbs_eq n with hpos' | hneg'
              · rw [← zpow_natCast, ← hpos']; exact hn
              · have : g ^ (n.natAbs : ℤ) = (g ^ n)⁻¹ := by
                  rw [← zpow_neg]; congr 1; omega
                rw [← zpow_natCast, this]; exact m.K.inv_mem hn
            exact hord ⟨n.natAbs, hpos, hmem⟩
          subst hn0
          have h1 : (⟨g ^ (0 : ℤ), hn⟩ : m.K) = 1 := by ext; simp
          rw [h1, map_one, one_zpow]
        obtain ⟨ψ, hψm, _⟩ := extend_circle_hom_one m.K m.φ g 1 ht_compat
        exact ⟨⟨m.K ⊔ Subgroup.zpowers g, ψ⟩, ⟨le_sup_left, hψm⟩,
          Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩
    obtain ⟨q, hmq, hgq⟩ := hext
    have hqm : q ≤ m := hmax.2 (Set.mem_univ q) hmq
    exact hg (hqm.1 hgq)
  let χ : G →* Circle :=
    { toFun := fun g => m.φ ⟨g, hm_top g⟩
      map_one' := m.φ.map_one
      map_mul' := fun a b => m.φ.map_mul ⟨a, hm_top a⟩ ⟨b, hm_top b⟩ }
  refine ⟨χ, fun h hh => ?_, ?_⟩
  · change m.φ ⟨h, hm_top h⟩ = 1
    have := hp₀m.2 ⟨h, hHp₀ hh⟩
    simpa [hφH h hh] using this
  · change m.φ ⟨x, hm_top x⟩ ≠ 1
    have := hp₀m.2 ⟨x, hxp₀⟩
    simpa [this] using hφx

/-! ### Published Elliott–Kish Theorem 2 and Proposition 14 of the paper (Repaired for Prime 3) -/

/-- Minimal published literature hypothesis: **Theorem 2 of P. D. T. A. Elliott and J. Kish**,
*Harmonic analysis on the positive rationals. Determination of the group generated by the ratios (an+b)/(An+B)*,
Mathematika 63 (2017), no. 3, 919–943 (as restated in arXiv:1906.10060v2, p. 1, published in Ramanujan J. 61 (2023), 237–250),
restricted to unit-circle completely multiplicative functions.

Crucially, this uses the published modulus `δ = |6 * gcd(a, A) * (a * A)^2 * (a * B - A * b)^3|`
carrying the factor `6` (including the prime `3`), NOT the arXiv preprint's `2 * (a * A * Δ)^3`. -/
def _root_.CaraianiSemigroupChallenge.ElliottKishThm2 : Prop :=
  ∀ (a A : ℕ) (b B : ℤ), 0 < a → 0 < A →
    let Δ : ℤ := (a : ℤ) * B - (A : ℤ) * b
    Δ ≠ 0 →
    let δ : ℕ := (6 * (Int.gcd (a : ℤ) (A : ℤ) : ℤ) * ((a : ℤ) * (A : ℤ)) ^ 2 * Δ ^ 3).natAbs
    ∀ (g : ℕ → ℂ) (c : ℂ),
      g 1 = 1 →
      (∀ m n, g (m * n) = g m * g n) →
      (∀ n, 1 ≤ n → ‖g n‖ = 1) →
      c ≠ 0 →
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        0 < (a : ℤ) * (n : ℤ) + b ∧ 0 < (A : ℤ) * (n : ℤ) + B ∧
        g ((a : ℤ) * (n : ℤ) + b).toNat = c * g ((A : ℤ) * (n : ℤ) + B).toNat) →
      ∃ ψ : DirichletCharacter ℂ δ,
        ∀ p : ℕ, p.Prime → ¬ p ∣ δ → g p = ψ p

export CaraianiSemigroupChallenge (ElliottKishThm2)

/-- Factor a Dirichlet character modulo a coprime product `m * n` into characters modulo `m`
and `n`. -/
lemma dirichlet_factor {m n : ℕ} (hcop : m.Coprime n) (ψ : DirichletCharacter ℂ (m * n)) :
    ∃ (ψ₁ : DirichletCharacter ℂ m) (ψ₂ : DirichletCharacter ℂ n),
      ∀ k : ℕ, k.Coprime (m * n) → ψ k = ψ₁ k * ψ₂ k := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  let toProd1 : (ZMod m)ˣ →* (ZMod m × ZMod n)ˣ :=
    { toFun := fun u => ⟨(u.1, 1), (u.2, 1), by simp, by simp⟩
      map_one' := by ext <;> rfl
      map_mul' := fun _ _ => by ext <;> simp }
  let toProd2 : (ZMod n)ˣ →* (ZMod m × ZMod n)ˣ :=
    { toFun := fun v => ⟨(1, v.1), (1, v.2), by simp, by simp⟩
      map_one' := by ext <;> rfl
      map_mul' := fun _ _ => by ext <;> simp }
  let inl : (ZMod m)ˣ →* (ZMod (m * n))ˣ :=
    (Units.map e.symm.toMonoidHom).comp toProd1
  let inr : (ZMod n)ˣ →* (ZMod (m * n))ˣ :=
    (Units.map e.symm.toMonoidHom).comp toProd2
  let ψ₁ : DirichletCharacter ℂ m := MulChar.ofUnitHom (ψ.toUnitHom.comp inl)
  let ψ₂ : DirichletCharacter ℂ n := MulChar.ofUnitHom (ψ.toUnitHom.comp inr)
  refine ⟨ψ₁, ψ₂, fun k hk => ?_⟩
  have hkm : k.Coprime m := Nat.Coprime.coprime_mul_right_right hk
  have hkn : k.Coprime n := Nat.Coprime.coprime_mul_right_right (mul_comm m n ▸ hk)
  let u := ZMod.unitOfCoprime k hkm
  let v := ZMod.unitOfCoprime k hkn
  let w := ZMod.unitOfCoprime k hk
  have hu : (u : ZMod m) = (k : ZMod m) := ZMod.coe_unitOfCoprime k hkm
  have hv : (v : ZMod n) = (k : ZMod n) := ZMod.coe_unitOfCoprime k hkn
  have hw : (w : ZMod (m * n)) = (k : ZMod (m * n)) := ZMod.coe_unitOfCoprime k hk
  have hprod_eq : inl u * inr v = w := by
    apply Units.ext
    apply e.injective
    have he_inl : e (inl u : ZMod (m * n)) = ((k : ZMod m), (1 : ZMod n)) := by
      simp [inl, toProd1, hu]
    have he_inr : e (inr v : ZMod (m * n)) = ((1 : ZMod m), (k : ZMod n)) := by
      simp [inr, toProd2, hv]
    have he_w : e (w : ZMod (m * n)) = ((k : ZMod m), (k : ZMod n)) := by
      rw [hw, map_natCast]
      rfl
    rw [Units.val_mul, map_mul, he_inl, he_inr, he_w]
    ext <;> simp
  calc
    ψ (k : ZMod (m * n)) = ψ (w : ZMod (m * n)) := by rw [hw]
    _ = ((ψ.toUnitHom w : ℂˣ) : ℂ) := by simp
    _ = ((ψ.toUnitHom (inl u * inr v) : ℂˣ) : ℂ) := by rw [hprod_eq]
    _ = ((ψ.toUnitHom (inl u) : ℂˣ) : ℂ) * ((ψ.toUnitHom (inr v) : ℂˣ) : ℂ) := by
          rw [map_mul, Units.val_mul]
    _ = ψ₁ (u : ZMod m) * ψ₂ (v : ZMod n) := by simp [ψ₁, ψ₂]
    _ = ψ₁ (k : ZMod m) * ψ₂ (k : ZMod n) := by rw [hu, hv]

private lemma exists_pos_modEq_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (a b : ℕ) : ∃ x : ℕ, 0 < x ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  let r := Nat.chineseRemainder hcop a b
  refine ⟨r.1 + m * n, by positivity, ?_, ?_⟩
  · have h1 : r.1 + m * n ≡ r.1 + 0 [MOD m] :=
      Nat.ModEq.add_left r.1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m n))
    exact (show r.1 + m * n ≡ r.1 [MOD m] from by simpa only [add_zero] using h1).trans r.2.1
  · have h2 : r.1 + m * n ≡ r.1 + 0 [MOD n] :=
      Nat.ModEq.add_left r.1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left n m))
    exact (show r.1 + m * n ≡ r.1 [MOD n] from by simpa only [add_zero] using h2).trans r.2.2

private lemma exists_pos_modEq_three {m₁ m₂ m₃ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (h12 : m₁.Coprime m₂) (h13 : m₁.Coprime m₃) (h23 : m₂.Coprime m₃) (a b c : ℕ) :
    ∃ x : ℕ, 0 < x ∧ x ≡ a [MOD m₁] ∧ x ≡ b [MOD m₂] ∧ x ≡ c [MOD m₃] := by
  obtain ⟨y, _, hy1, hy2⟩ := exists_pos_modEq_two h₁ h₂ h12 a b
  obtain ⟨x, hxpos, hxy, hx3⟩ := exists_pos_modEq_two (Nat.mul_pos h₁ h₂) h₃
    (h13.mul_left h23) y c
  exact ⟨x, hxpos, (hxy.of_dvd (dvd_mul_right m₁ m₂)).trans hy1,
    (hxy.of_dvd (dvd_mul_left m₂ m₁)).trans hy2, hx3⟩

private lemma dirichlet_apply_ne_zero_of_coprime {n : ℕ} (ψ : DirichletCharacter ℂ n)
    {k : ℕ} (hk : k.Coprime n) : ψ k ≠ 0 := by
  rw [MulChar.apply_ne_zero_iff]
  exact (ZMod.isUnit_iff_coprime k n).mpr hk

private lemma dirichlet_eq_of_modEq {n : ℕ} (ψ : DirichletCharacter ℂ n)
    {a b : ℕ} (hab : a ≡ b [MOD n]) : ψ a = ψ b := by
  congr 1
  exact (ZMod.natCast_eq_natCast_iff a b n).mpr hab

private lemma odd_of_modEq_pow_two {α t ρ : ℕ} (hα : 1 ≤ α) (hρ : Odd ρ)
    (ht : t ≡ ρ [MOD 2 ^ α]) : Odd t := by
  have h2 : 2 ∣ 2 ^ α := dvd_pow_self 2 (by omega)
  have hmod2 : t ≡ ρ [MOD 2] := ht.of_dvd h2
  rw [Nat.odd_iff] at hρ ⊢
  change t % 2 = ρ % 2 at hmod2
  rw [hmod2, hρ]

/-- Helper for Proposition 14 of the paper (used for `q = 3`, where `24 * 3^10 = 2^3 * 3^11`
has only prime factors `2` and `q`): a character `ψ₂ * ψ_q` modulo `2^α * q^E` agreeing with a
completely multiplicative `g` satisfying `g(2) = 1` and `g(qm + 1) = g(m)` on odd `m` coprime
to `q` must be trivial on both factors. -/
private lemma prop9_two_factor_trivial {q α E : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hα : 1 ≤ α) (hE : 1 ≤ E)
    (g : ℕ → ℂ) (hg2 : g 2 = 1) (hgmul : ∀ m n, g (m * n) = g m * g n)
    (hstep : ∀ m : ℕ, Odd m → ¬ q ∣ m → g (q * m + 1) = g m)
    (ψ₂ : DirichletCharacter ℂ (2 ^ α)) (ψq : DirichletCharacter ℂ (q ^ E))
    (hagree : ∀ n : ℕ, Odd n → ¬ q ∣ n → g n = ψ₂ n * ψq n) :
    (∀ n : ℕ, Odd n → ψ₂ n = 1) ∧ (∀ n : ℕ, ¬ q ∣ n → ψq n = 1) := by
  have hg2pow : ∀ s : ℕ, g (2 ^ s) = 1 := by
    intro s; induction s with
    | zero =>
      have h' := hgmul 1 2
      rw [one_mul, hg2, mul_one] at h'
      exact h'.symm
    | succ s ih => rw [pow_succ, hgmul, ih, hg2, mul_one]
  have hq3 := odd_prime_ge_three hq hqodd
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  -- Step 2: Relation (R).
  have hRel : ∀ (s t : ℕ), 1 ≤ s → Odd t → q ∣ (2 ^ s * t - 1) → ¬ q ^ 2 ∣ (2 ^ s * t - 1) →
      let m := (2 ^ s * t - 1) / q
      q * m + 1 = 2 ^ s * t ∧ ψ₂ t * ψq t = ψ₂ m * ψq m := by
    intro s t hs ht hq1 hq2
    dsimp only
    set m := (2 ^ s * t - 1) / q
    have h2st_pos : 1 ≤ 2 ^ s * t := Nat.mul_pos (by positivity) (odd_pos ht)
    have hqm : q * m = 2 ^ s * t - 1 := Nat.mul_div_cancel' hq1
    have hqm1 : q * m + 1 = 2 ^ s * t := by omega
    have h2st_even : Even (2 ^ s * t) := by
      have h2dvd : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
      rcases h2dvd with ⟨k, hk⟩
      exact ⟨k * t, by rw [hk]; ring⟩
    have hqm_odd : Odd (q * m) := by
      rcases h2st_even with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      omega
    have hm_odd : Odd m := (Nat.odd_mul.mp hqm_odd).2
    have hmq : ¬ q ∣ m := by
      intro h
      rcases h with ⟨k, hk⟩
      exact hq2 ⟨k, by rw [← hqm, hk]; ring⟩
    have htq : ¬ q ∣ t := by
      intro h
      have h1 : q ∣ 2 ^ s * t := dvd_mul_of_dvd_right h _
      have hsum : (2 ^ s * t - 1) + 1 = 2 ^ s * t := by omega
      have h2 : q ∣ 1 := (Nat.dvd_add_right hq1).mp (hsum.symm ▸ h1)
      exact hq.not_dvd_one h2
    refine ⟨hqm1, ?_⟩
    calc ψ₂ t * ψq t = g t := (hagree t ht htq).symm
      _ = g (2 ^ s) * g t := by rw [hg2pow s, one_mul]
      _ = g (2 ^ s * t) := (hgmul (2 ^ s) t).symm
      _ = g (q * m + 1) := by rw [hqm1]
      _ = g m := hstep m hm_odd hmq
      _ = ψ₂ m * ψq m := hagree m hm_odd hmq
  -- Step 3: `ψ₂` is trivial on all odd integers.
  have hψ₂_triv : ∀ ρ : ℕ, Odd ρ → ψ₂ ρ = 1 := by
    have : NeZero (q ^ (E + 1)) := ⟨by positivity⟩
    have hcop_2a_q : Nat.Coprime (2 ^ α) (q ^ (E + 1)) := (h2q.pow_left α).pow_right (E + 1)
    let u2 := ZMod.unitOfCoprime (2 ^ α) hcop_2a_q
    let t0 : ℕ := ((u2⁻¹ : (ZMod (q ^ (E + 1)))ˣ) : ZMod (q ^ (E + 1))).val * (1 + q)
    have ht0_mod : 2 ^ α * t0 ≡ 1 + q [MOD q ^ (E + 1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      dsimp only [t0]
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
        ← ZMod.coe_unitOfCoprime (2 ^ α) hcop_2a_q]
      have hmul : (u2 : ZMod (q ^ (E + 1))) *
          ((u2⁻¹ : (ZMod (q ^ (E + 1)))ˣ) : ZMod (q ^ (E + 1))) = 1 := by
        exact_mod_cast Units.mul_inv u2
      change (u2 : ZMod (q ^ (E + 1))) *
          ((u2⁻¹ : (ZMod (q ^ (E + 1)))ˣ) : ZMod (q ^ (E + 1))) * _ = _
      rw [hmul, one_mul]
    have ht0_cop : t0.Coprime (q ^ E) := by
      refine Nat.Coprime.pow_right E (hq.coprime_iff_not_dvd.mpr fun h => ?_).symm
      have hq_dvd_mod : q ∣ q ^ (E + 1) := dvd_pow_self q (by omega)
      have h1 : 2 ^ α * t0 ≡ 1 + q [MOD q] := ht0_mod.of_dvd hq_dvd_mod
      have h2 : q ∣ 2 ^ α * t0 := dvd_mul_of_dvd_right h _
      have h3 : q ∣ 1 + q := (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2)))
      exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp h3)
    have hconst : ∀ ρ : ℕ, Odd ρ →
        ∃ c₀ : ℂ, ψ₂ ρ * ψq t0 = c₀ ∧
          (∀ ρ' : ℕ, Odd ρ' → ψ₂ ρ' * ψq t0 = ψ₂ ρ * ψq t0) := by
      -- Prove `ψ₂ ρ * ψq t0 = ψ₂ (m_fixed)` directly for every odd `ρ`.
      have hval : ∀ ρ : ℕ, Odd ρ →
          ψ₂ ρ * ψq t0 = ψ₂ (-(((ZMod.unitOfCoprime q (h2q.symm.pow_right α))⁻¹ : (ZMod (2 ^ α))ˣ) : ZMod (2 ^ α))) := by
        intro ρ hρ
        obtain ⟨t, htpos, ht2, htq⟩ :=
          exists_pos_modEq_two (by positivity : 0 < 2 ^ α) (by positivity : 0 < q ^ (E + 1))
            hcop_2a_q ρ t0
        have ht_odd : Odd t := odd_of_modEq_pow_two hα hρ ht2
        have h2at : 2 ^ α * t ≡ 1 + q [MOD q ^ (E + 1)] :=
          (Nat.ModEq.mul_left (2 ^ α) htq).trans ht0_mod
        have hq2_dvd : q ^ 2 ∣ q ^ (E + 1) := Nat.pow_dvd_pow q (by omega)
        have h2at_q2 : 2 ^ α * t ≡ 1 + q [MOD q ^ 2] := h2at.of_dvd hq2_dvd
        have h2at_pos : 1 ≤ 2 ^ α * t := Nat.mul_pos (by positivity) htpos
        have hq_dvd : q ∣ (2 ^ α * t - 1) := by
          have hmodq : 2 ^ α * t ≡ 1 + q [MOD q] := h2at.of_dvd (dvd_pow_self q (by omega))
          have h1 : (2 ^ α * t - 1) + 1 ≡ q + 1 [MOD q] := by
            have : (2 ^ α * t - 1) + 1 = 2 ^ α * t := by omega
            rw [this, add_comm q 1]; exact hmodq
          have h2 : 2 ^ α * t - 1 ≡ q [MOD q] := Nat.ModEq.add_right_cancel' 1 h1
          exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
        have hq2_ndvd : ¬ q ^ 2 ∣ (2 ^ α * t - 1) := by
          intro h
          have h1 : (2 ^ α * t - 1) + 1 ≡ 0 + 1 [MOD q ^ 2] :=
            Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h)
          have h2 : 2 ^ α * t ≡ 1 [MOD q ^ 2] := by
            have : (2 ^ α * t - 1) + 1 = 2 ^ α * t := by omega
            simpa [this] using h1
          have h3 : q + 1 ≡ 0 + 1 [MOD q ^ 2] := by
            simpa [add_comm] using h2at_q2.symm.trans h2
          have h4 : q ^ 2 ∣ q := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h3)
          have := Nat.le_of_dvd hq.pos h4
          nlinarith
        obtain ⟨hqm1, hrel⟩ := hRel α t hα ht_odd hq_dvd hq2_ndvd
        set m := (2 ^ α * t - 1) / q
        have hm_qE : m ≡ 1 [MOD q ^ E] := by
          have hqm_mod : q * m + 1 ≡ q * 1 + 1 [MOD q ^ (E + 1)] := by
            rw [hqm1, mul_one, add_comm q 1]; exact h2at
          have hqm_mod' : q * m ≡ q * 1 [MOD q * q ^ E] := by
            rw [pow_succ'] at hqm_mod
            exact Nat.ModEq.add_right_cancel' 1 hqm_mod
          exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hq.pos) hqm_mod'
        have hm_2a : (m : ZMod (2 ^ α)) = -(((ZMod.unitOfCoprime q (h2q.symm.pow_right α))⁻¹ : (ZMod (2 ^ α))ˣ) : ZMod (2 ^ α)) := by
          have h1 : (q : ZMod (2 ^ α)) * (m : ZMod (2 ^ α)) + 1 = 0 := by
            have hcast : ((q * m + 1 : ℕ) : ZMod (2 ^ α)) = ((2 ^ α * t : ℕ) : ZMod (2 ^ α)) := by
              rw [hqm1]
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, zero_mul] at hcast
            exact hcast
          let uq := ZMod.unitOfCoprime q (h2q.symm.pow_right α)
          have huq : (uq : ZMod (2 ^ α)) = (q : ZMod (2 ^ α)) := ZMod.coe_unitOfCoprime q _
          have hmul : (uq⁻¹ : ZMod (2 ^ α)) * (uq : ZMod (2 ^ α)) = 1 := by
            exact_mod_cast Units.inv_mul uq
          calc (m : ZMod (2 ^ α))
              = ((uq⁻¹ : ZMod (2 ^ α)) * (uq : ZMod (2 ^ α))) * (m : ZMod (2 ^ α)) := by
                  rw [hmul, one_mul]
            _ = (uq⁻¹ : ZMod (2 ^ α)) * ((q : ZMod (2 ^ α)) * (m : ZMod (2 ^ α))) := by
                  rw [huq, mul_assoc]
            _ = (uq⁻¹ : ZMod (2 ^ α)) * (-1) := by
                  congr 1; linear_combination h1
            _ = -(uq⁻¹ : ZMod (2 ^ α)) := by ring
        have hψ₂_t : ψ₂ t = ψ₂ ρ := dirichlet_eq_of_modEq ψ₂ ht2
        have hψq_t : ψq t = ψq t0 := dirichlet_eq_of_modEq ψq (htq.of_dvd (Nat.pow_dvd_pow q (by omega)))
        have hψq_m : ψq m = 1 := by
          rw [dirichlet_eq_of_modEq ψq hm_qE]; simp
        rw [hψ₂_t, hψq_t, hψq_m, mul_one] at hrel
        rw [hrel, hm_2a]
      intro ρ hρ
      exact ⟨_, hval ρ hρ, fun ρ' hρ' => (hval ρ' hρ').trans (hval ρ hρ).symm⟩
    intro ρ hρ
    obtain ⟨_, _, hall⟩ := hconst 1 odd_one
    have heq := hall ρ hρ
    have hne : ψq t0 ≠ 0 := dirichlet_apply_ne_zero_of_coprime ψq ht0_cop
    have h1 : ψ₂ (1 : ℕ) = 1 := by simp
    rw [h1, one_mul] at heq
    exact mul_right_cancel₀ hne (by simpa using heq)
  -- Step 4: `ψq 2 = 1`.
  have hψq_2 : ψq 2 = 1 := by
    have hval_s : ∀ s : ℕ, 1 ≤ s → (ψq 2) ^ s = ψq ((1 + q : ℕ) : ZMod (q ^ E)) := by
      intro s hs
      have hcop_s : Nat.Coprime (2 ^ (s + 1)) (q ^ (E + 1)) :=
        (h2q.pow_left (s + 1)).pow_right (E + 1)
      obtain ⟨u, hupos, hu2, huq⟩ :=
        exists_pos_modEq_two (by positivity : 0 < 2 ^ (s + 1)) (by positivity : 0 < q ^ (E + 1))
          hcop_s (2 ^ s) (1 + q)
      have h2s_dvd : 2 ^ s ∣ u := by
        have h1 : u ≡ 2 ^ s [MOD 2 ^ s] := hu2.of_dvd (Nat.pow_dvd_pow 2 (by omega))
        exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
      set t := u / 2 ^ s
      have h2st : 2 ^ s * t = u := Nat.mul_div_cancel' h2s_dvd
      have ht_odd : Odd t := by
        have hmod : 2 ^ s * t ≡ 2 ^ s * 1 [MOD 2 ^ s * 2] := by
          rw [h2st, mul_one, ← pow_succ]; exact hu2
        have hmod2 : t ≡ 1 [MOD 2] := Nat.ModEq.mul_left_cancel' (by positivity) hmod
        exact Nat.odd_iff.mpr hmod2
      have hq2_dvd : q ^ 2 ∣ q ^ (E + 1) := Nat.pow_dvd_pow q (by omega)
      have hu_q2 : u ≡ 1 + q [MOD q ^ 2] := huq.of_dvd hq2_dvd
      have hq_dvd : q ∣ (2 ^ s * t - 1) := by
        rw [h2st]
        have hmodq : u ≡ 1 + q [MOD q] := huq.of_dvd (dvd_pow_self q (by omega))
        have h1 : (u - 1) + 1 ≡ q + 1 [MOD q] := by
          have : (u - 1) + 1 = u := by omega
          rw [this, add_comm q 1]; exact hmodq
        exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel' 1 h1).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
      have hq2_ndvd : ¬ q ^ 2 ∣ (2 ^ s * t - 1) := by
        rw [h2st]; intro h
        have h1 : (u - 1) + 1 ≡ 0 + 1 [MOD q ^ 2] :=
          Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h)
        have h2 : u ≡ 1 [MOD q ^ 2] := by
          have : (u - 1) + 1 = u := by omega
          simpa [this] using h1
        have h3 : q + 1 ≡ 0 + 1 [MOD q ^ 2] := by
          simpa [add_comm] using hu_q2.symm.trans h2
        have h4 : q ^ 2 ∣ q := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h3)
        have := Nat.le_of_dvd hq.pos h4
        nlinarith
      obtain ⟨hqm1, hrel⟩ := hRel s t hs ht_odd hq_dvd hq2_ndvd
      set m := (2 ^ s * t - 1) / q
      have hm_odd : Odd m := by
        have h2e : Even (2 ^ s * t) := by
          rcases dvd_pow_self 2 (by omega : s ≠ 0) with ⟨k, hk⟩
          exact ⟨k * t, by rw [hk]; ring⟩
        have hqm_odd : Odd (q * m) := by rcases h2e with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        exact (Nat.odd_mul.mp hqm_odd).2
      rw [hψ₂_triv t ht_odd, hψ₂_triv m hm_odd, one_mul, one_mul] at hrel
      have hm_qE : m ≡ 1 [MOD q ^ E] := by
        have hqm_mod : q * m + 1 ≡ q * 1 + 1 [MOD q ^ (E + 1)] := by
          rw [hqm1, h2st, mul_one, add_comm q 1]; exact huq
        rw [pow_succ'] at hqm_mod
        exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hq.pos) (Nat.ModEq.add_right_cancel' 1 hqm_mod)
      have hψq_m : ψq m = 1 := by rw [dirichlet_eq_of_modEq ψq hm_qE]; simp
      have hψq_t : ψq t = 1 := hrel.trans hψq_m
      have hψq_u : ψq u = ψq ((1 + q : ℕ) : ZMod (q ^ E)) :=
        dirichlet_eq_of_modEq ψq (huq.of_dvd (Nat.pow_dvd_pow q (by omega)))
      calc (ψq 2) ^ s = (ψq 2) ^ s * ψq t := by rw [hψq_t, mul_one]
        _ = ψq (((2 ^ s : ℕ) : ZMod (q ^ E))) * ψq t := by simp only [Nat.cast_pow, Nat.cast_ofNat, map_pow]
        _ = ψq ((2 ^ s * t : ℕ) : ZMod (q ^ E)) := by rw [Nat.cast_mul, map_mul]
        _ = ψq u := by rw [h2st]
        _ = ψq ((1 + q : ℕ) : ZMod (q ^ E)) := hψq_u
    have h1 := hval_s 1 (by decide)
    have h2 := hval_s 2 (by decide)
    have hne : ψq 2 ≠ 0 := dirichlet_apply_ne_zero_of_coprime ψq (h2q.pow_right E)
    have hsq : ψq 2 * ψq 2 = ψq 2 * 1 := by
      have : (ψq 2) ^ 2 = (ψq 2) ^ 1 := h2.trans h1.symm
      simpa [sq] using this
    exact mul_left_cancel₀ hne hsq
  -- Step 5: `ψq (1 + q * y) = ψq y` for all `y` coprime to `q`.
  have hshift : ∀ y : ℕ, ¬ q ∣ y → ψq ((1 + q * y : ℕ) : ZMod (q ^ E)) = ψq y := by
    intro y hyq
    have hcop_4q : Nat.Coprime 4 (q ^ (E + 1)) := by
      simpa using (h2q.pow_left 2).pow_right (E + 1)
    obtain ⟨u, hupos, hu4, huq⟩ :=
      exists_pos_modEq_two (by decide : 0 < 4) (by positivity : 0 < q ^ (E + 1))
        hcop_4q 2 (1 + q * y)
    have h2_dvd : 2 ∣ u := by
      have h1 : u ≡ 2 [MOD 2] := hu4.of_dvd (by decide)
      exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl 2)))
    set t := u / 2
    have h2t : 2 * t = u := Nat.mul_div_cancel' h2_dvd
    have ht_odd : Odd t := by
      have hmod : 2 * t ≡ 2 * 1 [MOD 2 * 2] := by rw [h2t]; exact hu4
      exact Nat.odd_iff.mpr (Nat.ModEq.mul_left_cancel' (by decide) hmod)
    have hq2_dvd : q ^ 2 ∣ q ^ (E + 1) := Nat.pow_dvd_pow q (by omega)
    have hu_q2 : u ≡ 1 + q * y [MOD q ^ 2] := huq.of_dvd hq2_dvd
    have hq_dvd : q ∣ (2 ^ 1 * t - 1) := by
      rw [pow_one, h2t]
      have hmodq : u ≡ 1 + q * y [MOD q] := huq.of_dvd (dvd_pow_self q (by omega))
      have h1 : (u - 1) + 1 ≡ q * y + 1 [MOD q] := by
        have : (u - 1) + 1 = u := by omega
        rw [this, add_comm (q * y) 1]; exact hmodq
      exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel' 1 h1).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q y)))
    have hq2_ndvd : ¬ q ^ 2 ∣ (2 ^ 1 * t - 1) := by
      rw [pow_one, h2t]; intro h
      have h1 : (u - 1) + 1 ≡ 0 + 1 [MOD q ^ 2] :=
        Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h)
      have h2 : u ≡ 1 [MOD q ^ 2] := by
        have : (u - 1) + 1 = u := by omega
        simpa [this] using h1
      have h3 : q * y + 1 ≡ 0 + 1 [MOD q ^ 2] := by
        simpa [add_comm] using hu_q2.symm.trans h2
      have h4 : q ^ 2 ∣ q * y := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h3)
      rw [sq] at h4
      exact hyq ((mul_dvd_mul_iff_left (Nat.ne_of_gt hq.pos)).mp h4)
    obtain ⟨hqm1, hrel⟩ := hRel 1 t (by decide) ht_odd hq_dvd hq2_ndvd
    set m := (2 ^ 1 * t - 1) / q
    have hm_odd : Odd m := by
      have hqm_odd : Odd (q * m) := by
        refine ⟨t - 1, ?_⟩; have := odd_pos ht_odd; omega
      exact (Nat.odd_mul.mp hqm_odd).2
    rw [hψ₂_triv t ht_odd, hψ₂_triv m hm_odd, one_mul, one_mul] at hrel
    have hm_qE : m ≡ y [MOD q ^ E] := by
      have hqm_mod : q * m + 1 ≡ q * y + 1 [MOD q ^ (E + 1)] := by
        rw [hqm1, pow_one, h2t, add_comm (q * y) 1]; exact huq
      rw [pow_succ'] at hqm_mod
      exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hq.pos) (Nat.ModEq.add_right_cancel' 1 hqm_mod)
    calc ψq ((1 + q * y : ℕ) : ZMod (q ^ E)) = ψq u :=
          (dirichlet_eq_of_modEq ψq (huq.of_dvd (Nat.pow_dvd_pow q (by omega)))).symm
      _ = ψq ((2 * t : ℕ) : ZMod (q ^ E)) := by rw [h2t]
      _ = ψq 2 * ψq t := by simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul]
      _ = ψq t := by rw [hψq_2, one_mul]
      _ = ψq m := hrel
      _ = ψq y := dirichlet_eq_of_modEq ψq hm_qE
  -- Step 6: Descent from `q^E` down to `q^1`.
  have hdescent : ∀ k : ℕ, k < E →
      ∀ a b : ℕ, ¬ q ∣ a → ¬ q ∣ b → a ≡ b [MOD q ^ (E - k)] → ψq a = ψq b := by
    intro k
    induction k with
    | zero =>
      intro _ a b _ _ hab
      exact dirichlet_eq_of_modEq ψq (by simpa using hab)
    | succ k ih =>
      intro hk a b ha hb hab
      have hstep_eq : E - k = (E - (k + 1)) + 1 := by omega
      have h1 : 1 + q * a ≡ 1 + q * b [MOD q ^ (E - k)] := by
        rw [hstep_eq, pow_succ']
        exact Nat.ModEq.add_left 1 (Nat.ModEq.mul_left' q hab)
      have ha1 : ¬ q ∣ (1 + q * a) := fun h =>
        hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q a)).mp h)
      have hb1 : ¬ q ∣ (1 + q * b) := fun h =>
        hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q b)).mp h)
      calc ψq a = ψq ((1 + q * a : ℕ) : ZMod (q ^ E)) := (hshift a ha).symm
        _ = ψq ((1 + q * b : ℕ) : ZMod (q ^ E)) := ih (by omega) _ _ ha1 hb1 h1
        _ = ψq b := hshift b hb
  have hmod_q : ∀ a b : ℕ, ¬ q ∣ a → ¬ q ∣ b → a ≡ b [MOD q] → ψq a = ψq b := by
    have h := hdescent (E - 1) (by omega)
    have hsub : E - (E - 1) = 1 := by omega
    simpa [hsub] using h
  refine ⟨hψ₂_triv, fun y hy => ?_⟩
  have hy1 : 1 + q * y ≡ 1 [MOD q] := by
    have h := Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q y))
    simpa only [add_zero] using h
  have h1nd : ¬ q ∣ (1 + q * y) := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q y)).mp h)
  calc ψq y = ψq ((1 + q * y : ℕ) : ZMod (q ^ E)) := (hshift y hy).symm
    _ = ψq (1 : ℕ) := hmod_q (1 + q * y) 1 h1nd hq.not_dvd_one hy1
    _ = 1 := by simp

/-- Helper for Proposition 14 of the paper when `q ≠ 3`:
a character `ψ₂ * ψ₃ * ψ_q` modulo `2^α * 3 * q^E` agreeing with a completely multiplicative `g`
satisfying `g(2) = 1` and `g(qm + 1) = g(m)` on odd `m` coprime to `q` must be trivial on all
three factors. -/
private lemma prop9_three_factor_trivial {q α E : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hq3ne : q ≠ 3) (hα : 1 ≤ α) (hE : 1 ≤ E)
    (g : ℕ → ℂ) (hg2 : g 2 = 1) (hgmul : ∀ m n, g (m * n) = g m * g n)
    (hstep : ∀ m : ℕ, Odd m → ¬ q ∣ m → g (q * m + 1) = g m)
    (ψ₂ : DirichletCharacter ℂ (2 ^ α)) (ψ₃ : DirichletCharacter ℂ 3)
    (ψq : DirichletCharacter ℂ (q ^ E))
    (hagree : ∀ n : ℕ, Odd n → ¬ 3 ∣ n → ¬ q ∣ n → g n = ψ₂ n * ψ₃ n * ψq n) :
    (∀ n : ℕ, Odd n → ψ₂ n = 1) ∧
    (∀ n : ℕ, ¬ 3 ∣ n → ψ₃ n = 1) ∧
    (∀ n : ℕ, ¬ q ∣ n → ψq n = 1) := by
  have hg2pow : ∀ s : ℕ, g (2 ^ s) = 1 := by
    intro s; induction s with
    | zero =>
      have h' := hgmul 1 2; rw [one_mul, hg2, mul_one] at h'; exact h'.symm
    | succ s ih => rw [pow_succ, hgmul, ih, hg2, mul_one]
  have hq3 := odd_prime_ge_three hq hqodd
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm hq3ne)
  have h23 : Nat.Coprime 2 3 := by decide
  -- Relation (R').
  have hRel' : ∀ (s t : ℕ), 1 ≤ s → Odd t → q ∣ (2 ^ s * t - 1) → ¬ q ^ 2 ∣ (2 ^ s * t - 1) →
      2 ^ s * t ≡ 2 [MOD 3] →
      let m := (2 ^ s * t - 1) / q
      q * m + 1 = 2 ^ s * t ∧ ψ₂ t * ψ₃ t * ψq t = ψ₂ m * ψ₃ m * ψq m := by
    intro s t hs ht hq1 hq2 hmod3
    dsimp only
    set m := (2 ^ s * t - 1) / q
    have h2st_pos : 1 ≤ 2 ^ s * t := Nat.mul_pos (by positivity) (odd_pos ht)
    have hqm : q * m = 2 ^ s * t - 1 := Nat.mul_div_cancel' hq1
    have hqm1 : q * m + 1 = 2 ^ s * t := by omega
    have h2st_even : Even (2 ^ s * t) := by
      rcases dvd_pow_self 2 (by omega : s ≠ 0) with ⟨k, hk⟩
      exact ⟨k * t, by rw [hk]; ring⟩
    have hqm_odd : Odd (q * m) := by rcases h2st_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have hm_odd : Odd m := (Nat.odd_mul.mp hqm_odd).2
    have hmq : ¬ q ∣ m := by
      intro ⟨k, hk⟩; exact hq2 ⟨k, by rw [← hqm, hk]; ring⟩
    have htq : ¬ q ∣ t := by
      intro h
      have h1 : q ∣ 2 ^ s * t := dvd_mul_of_dvd_right h _
      have hsum : (2 ^ s * t - 1) + 1 = 2 ^ s * t := by omega
      have h2 : q ∣ 1 := (Nat.dvd_add_right hq1).mp (hsum.symm ▸ h1)
      exact hq.not_dvd_one h2
    have ht3 : ¬ 3 ∣ t := by
      intro h
      have h1 : 3 ∣ 2 ^ s * t := dvd_mul_of_dvd_right h _
      have h2 : 2 ≡ 0 [MOD 3] := hmod3.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1)
      revert h2; decide
    have hm3 : ¬ 3 ∣ m := by
      intro h
      have h1 : 3 ∣ q * m := dvd_mul_of_dvd_right h _
      have h2 : q * m + 1 ≡ 0 + 1 [MOD 3] := Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h1)
      have h3 : 2 ≡ 1 [MOD 3] := hmod3.symm.trans (hqm1 ▸ h2)
      revert h3; decide
    refine ⟨hqm1, ?_⟩
    calc ψ₂ t * ψ₃ t * ψq t = g t := (hagree t ht ht3 htq).symm
      _ = g (2 ^ s) * g t := by rw [hg2pow s, one_mul]
      _ = g (2 ^ s * t) := (hgmul (2 ^ s) t).symm
      _ = g (q * m + 1) := by rw [hqm1]
      _ = g m := hstep m hm_odd hmq
      _ = ψ₂ m * ψ₃ m * ψq m := hagree m hm_odd hm3 hmq
  -- Step A: `ψ₂` is trivial on all odd integers.
  have hψ₂_triv : ∀ ρ : ℕ, Odd ρ → ψ₂ ρ = 1 := by
    have : NeZero (q ^ (E + 1)) := ⟨by positivity⟩
    have hcop_2a_q : Nat.Coprime (2 ^ α) (q ^ (E + 1)) := (h2q.pow_left α).pow_right (E + 1)
    let u2 := ZMod.unitOfCoprime (2 ^ α) hcop_2a_q
    let t_q : ℕ := ((u2⁻¹ : (ZMod (q ^ (E + 1)))ˣ) : ZMod (q ^ (E + 1))).val * (1 + q)
    have htq_mod : 2 ^ α * t_q ≡ 1 + q [MOD q ^ (E + 1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      dsimp only [t_q]
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
        ← ZMod.coe_unitOfCoprime (2 ^ α) hcop_2a_q]
      have hmul : (u2 : ZMod (q ^ (E + 1))) *
          ((u2⁻¹ : (ZMod (q ^ (E + 1)))ˣ) : ZMod (q ^ (E + 1))) = 1 := by
        exact_mod_cast Units.mul_inv u2
      change (u2 : ZMod (q ^ (E + 1))) *
          ((u2⁻¹ : (ZMod (q ^ (E + 1)))ˣ) : ZMod (q ^ (E + 1))) * _ = _
      rw [hmul, one_mul]
    have htq_cop : t_q.Coprime (q ^ E) := by
      refine Nat.Coprime.pow_right E (hq.coprime_iff_not_dvd.mpr fun h => ?_).symm
      have h1 : 2 ^ α * t_q ≡ 1 + q [MOD q] := htq_mod.of_dvd (dvd_pow_self q (by omega))
      have h2 : q ∣ 2 ^ α * t_q := dvd_mul_of_dvd_right h _
      have h3 : q ∣ 1 + q := Nat.modEq_zero_iff_dvd.mp (h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
      exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp h3)
    have hcop_2a_3 : Nat.Coprime (2 ^ α) 3 := h23.pow_left α
    let v2 := ZMod.unitOfCoprime (2 ^ α) hcop_2a_3
    let t_3 : ℕ := ((v2⁻¹ : (ZMod 3)ˣ) : ZMod 3).val * 2
    have ht3_mod : 2 ^ α * t_3 ≡ 2 [MOD 3] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      dsimp only [t_3]
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
        ← ZMod.coe_unitOfCoprime (2 ^ α) hcop_2a_3]
      have hmul : (v2 : ZMod 3) * ((v2⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by
        exact_mod_cast Units.mul_inv v2
      change (v2 : ZMod 3) * ((v2⁻¹ : (ZMod 3)ˣ) : ZMod 3) * _ = _
      rw [hmul, one_mul]
    have ht3_cop : t_3.Coprime 3 := by
      refine (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => ?_).symm
      have h1 : 3 ∣ 2 ^ α * t_3 := dvd_mul_of_dvd_right h _
      have h2 : 2 ≡ 0 [MOD 3] := ht3_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1)
      revert h2; decide
    have hval : ∀ ρ : ℕ, Odd ρ →
        ψ₂ ρ * ψ₃ t_3 * ψq t_q =
        ψ₂ (-(((ZMod.unitOfCoprime q (h2q.symm.pow_right α))⁻¹ : (ZMod (2 ^ α))ˣ) : ZMod (2 ^ α))) *
        ψ₃ ((ZMod.unitOfCoprime q h3q.symm)⁻¹ : ZMod 3) := by
      intro ρ hρ
      obtain ⟨t, htpos, ht2, ht3, htq⟩ :=
        exists_pos_modEq_three (by positivity : 0 < 2 ^ α) (by decide : 0 < 3)
          (by positivity : 0 < q ^ (E + 1)) hcop_2a_3 hcop_2a_q (h3q.pow_right (E + 1))
          ρ t_3 t_q
      have ht_odd : Odd t := odd_of_modEq_pow_two hα hρ ht2
      have h2at_q : 2 ^ α * t ≡ 1 + q [MOD q ^ (E + 1)] :=
        (Nat.ModEq.mul_left (2 ^ α) htq).trans htq_mod
      have h2at_3 : 2 ^ α * t ≡ 2 [MOD 3] := (Nat.ModEq.mul_left (2 ^ α) ht3).trans ht3_mod
      have h2at_q2 : 2 ^ α * t ≡ 1 + q [MOD q ^ 2] := h2at_q.of_dvd (Nat.pow_dvd_pow q (by omega))
      have h2at_pos : 1 ≤ 2 ^ α * t := Nat.mul_pos (by positivity) htpos
      have hq_dvd : q ∣ (2 ^ α * t - 1) := by
        have hmodq : 2 ^ α * t ≡ 1 + q [MOD q] := h2at_q.of_dvd (dvd_pow_self q (by omega))
        have h1 : (2 ^ α * t - 1) + 1 ≡ q + 1 [MOD q] := by
          have : (2 ^ α * t - 1) + 1 = 2 ^ α * t := by omega
          rw [this, add_comm q 1]; exact hmodq
        exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel' 1 h1).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
      have hq2_ndvd : ¬ q ^ 2 ∣ (2 ^ α * t - 1) := by
        intro h
        have h1 : (2 ^ α * t - 1) + 1 ≡ 0 + 1 [MOD q ^ 2] :=
          Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h)
        have h2 : 2 ^ α * t ≡ 1 [MOD q ^ 2] := by
          have : (2 ^ α * t - 1) + 1 = 2 ^ α * t := by omega
          simpa [this] using h1
        have h3 : q + 1 ≡ 0 + 1 [MOD q ^ 2] := by
          simpa [add_comm] using h2at_q2.symm.trans h2
        have h4 : q ^ 2 ∣ q := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h3)
        have := Nat.le_of_dvd hq.pos h4
        nlinarith
      obtain ⟨hqm1, hrel⟩ := hRel' α t hα ht_odd hq_dvd hq2_ndvd h2at_3
      set m := (2 ^ α * t - 1) / q
      have hm_qE : m ≡ 1 [MOD q ^ E] := by
        have hqm_mod : q * m + 1 ≡ q * 1 + 1 [MOD q ^ (E + 1)] := by
          rw [hqm1, mul_one, add_comm q 1]; exact h2at_q
        rw [pow_succ'] at hqm_mod
        exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hq.pos) (Nat.ModEq.add_right_cancel' 1 hqm_mod)
      have hm_2a : (m : ZMod (2 ^ α)) =
          -(((ZMod.unitOfCoprime q (h2q.symm.pow_right α))⁻¹ : (ZMod (2 ^ α))ˣ) : ZMod (2 ^ α)) := by
        have h1 : (q : ZMod (2 ^ α)) * (m : ZMod (2 ^ α)) + 1 = 0 := by
          have hcast : ((q * m + 1 : ℕ) : ZMod (2 ^ α)) = ((2 ^ α * t : ℕ) : ZMod (2 ^ α)) := by
            rw [hqm1]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, zero_mul] at hcast
          exact hcast
        let uq := ZMod.unitOfCoprime q (h2q.symm.pow_right α)
        have huq : (uq : ZMod (2 ^ α)) = (q : ZMod (2 ^ α)) := ZMod.coe_unitOfCoprime q _
        have hmul : (uq⁻¹ : ZMod (2 ^ α)) * (uq : ZMod (2 ^ α)) = 1 := by exact_mod_cast Units.inv_mul uq
        calc (m : ZMod (2 ^ α))
            = ((uq⁻¹ : ZMod (2 ^ α)) * (uq : ZMod (2 ^ α))) * (m : ZMod (2 ^ α)) := by rw [hmul, one_mul]
          _ = (uq⁻¹ : ZMod (2 ^ α)) * ((q : ZMod (2 ^ α)) * (m : ZMod (2 ^ α))) := by rw [huq, mul_assoc]
          _ = (uq⁻¹ : ZMod (2 ^ α)) * (-1) := by congr 1; linear_combination h1
          _ = -(uq⁻¹ : ZMod (2 ^ α)) := by ring
      have hm_3 : (m : ZMod 3) = ((ZMod.unitOfCoprime q h3q.symm)⁻¹ : ZMod 3) := by
        have h1 : (q : ZMod 3) * (m : ZMod 3) + 1 = 2 := by
          have hcast : ((q * m + 1 : ℕ) : ZMod 3) = (2 : ZMod 3) := by
            rw [hqm1]
            exact (ZMod.natCast_eq_natCast_iff _ _ 3).mpr h2at_3
          simpa using hcast
        let uq3 := ZMod.unitOfCoprime q h3q.symm
        have huq3 : (uq3 : ZMod 3) = (q : ZMod 3) := ZMod.coe_unitOfCoprime q _
        have hmul : (uq3⁻¹ : ZMod 3) * (uq3 : ZMod 3) = 1 := by exact_mod_cast Units.inv_mul uq3
        calc (m : ZMod 3)
            = ((uq3⁻¹ : ZMod 3) * (uq3 : ZMod 3)) * (m : ZMod 3) := by rw [hmul, one_mul]
          _ = (uq3⁻¹ : ZMod 3) * ((q : ZMod 3) * (m : ZMod 3)) := by rw [huq3, mul_assoc]
          _ = (uq3⁻¹ : ZMod 3) * 1 := by congr 1; linear_combination h1
          _ = (uq3⁻¹ : ZMod 3) := mul_one _
      have hψ₂_t : ψ₂ t = ψ₂ ρ := dirichlet_eq_of_modEq ψ₂ ht2
      have hψ₃_t : ψ₃ t = ψ₃ t_3 := dirichlet_eq_of_modEq ψ₃ ht3
      have hψq_t : ψq t = ψq t_q := dirichlet_eq_of_modEq ψq (htq.of_dvd (Nat.pow_dvd_pow q (by omega)))
      have hψq_m : ψq m = 1 := by rw [dirichlet_eq_of_modEq ψq hm_qE]; simp
      rw [hψ₂_t, hψ₃_t, hψq_t, hψq_m, mul_one, hm_2a, hm_3] at hrel
      exact hrel
    intro ρ hρ
    have heq : ψ₂ ρ * (ψ₃ t_3 * ψq t_q) = 1 * (ψ₃ t_3 * ψq t_q) := by
      have h1 := hval 1 odd_one
      have h2 := hval ρ hρ
      have hψ₂_1 : ψ₂ (1 : ℕ) = 1 := by simp
      rw [hψ₂_1] at h1
      linear_combination h2 - h1
    have hne : ψ₃ t_3 * ψq t_q ≠ 0 :=
      mul_ne_zero (dirichlet_apply_ne_zero_of_coprime ψ₃ ht3_cop)
        (dirichlet_apply_ne_zero_of_coprime ψq htq_cop)
    exact mul_right_cancel₀ hne heq
  -- Fixed nonzero value `c3 := ψ₃ (q⁻¹ mod 3)`.
  let uq3 := ZMod.unitOfCoprime q h3q.symm
  have hc3_ne : ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) ≠ 0 := by
    rw [MulChar.apply_ne_zero_iff]; exact Units.isUnit uq3⁻¹
  have hψ₃_2_ne : ψ₃ 2 ≠ 0 := dirichlet_apply_ne_zero_of_coprime ψ₃ h23
  have hψq_2_ne : ψq 2 ≠ 0 := dirichlet_apply_ne_zero_of_coprime ψq (h2q.pow_right E)
  -- Helper: congruence for `m = (u - 1) / q` mod `3` when `u ≡ 2 [MOD 3]`.
  have hm_mod3 : ∀ {u m : ℕ}, q * m + 1 = u → u ≡ 2 [MOD 3] →
      (m : ZMod 3) = ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) := by
    intro u m hqm1 hu3
    have h1 : (q : ZMod 3) * (m : ZMod 3) + 1 = 2 := by
      have hcast : ((q * m + 1 : ℕ) : ZMod 3) = (2 : ZMod 3) := by
        rw [hqm1]; exact (ZMod.natCast_eq_natCast_iff _ _ 3).mpr hu3
      simpa using hcast
    have huq3 : (uq3 : ZMod 3) = (q : ZMod 3) := ZMod.coe_unitOfCoprime q _
    have hmul : (uq3⁻¹ : ZMod 3) * (uq3 : ZMod 3) = 1 := by exact_mod_cast Units.inv_mul uq3
    calc (m : ZMod 3)
        = ((uq3⁻¹ : ZMod 3) * (uq3 : ZMod 3)) * (m : ZMod 3) := by rw [hmul, one_mul]
      _ = (uq3⁻¹ : ZMod 3) * ((q : ZMod 3) * (m : ZMod 3)) := by rw [huq3, mul_assoc]
      _ = (uq3⁻¹ : ZMod 3) * 1 := by congr 1; linear_combination h1
      _ = (uq3⁻¹ : ZMod 3) := mul_one _
  -- Step B: `ψ₃ 2 * ψq 2 = 1`.
  have hψ'_2 : ψ₃ 2 * ψq 2 = 1 := by
    have hval_s : ∀ s : ℕ, 1 ≤ s →
        (ψ₃ 2 * ψq 2) ^ s * ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) = ψ₃ 2 * ψq ((1 + q : ℕ) : ZMod (q ^ E)) := by
      intro s hs
      obtain ⟨u, hupos, hu2, hu3, huq⟩ :=
        exists_pos_modEq_three (by positivity : 0 < 2 ^ (s + 1)) (by decide : 0 < 3)
          (by positivity : 0 < q ^ (E + 1)) (h23.pow_left (s + 1))
          ((h2q.pow_left (s + 1)).pow_right (E + 1)) (h3q.pow_right (E + 1))
          (2 ^ s) 2 (1 + q)
      have h2s_dvd : 2 ^ s ∣ u := by
        have h1 : u ≡ 2 ^ s [MOD 2 ^ s] := hu2.of_dvd (Nat.pow_dvd_pow 2 (by omega))
        exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
      set t := u / 2 ^ s
      have h2st : 2 ^ s * t = u := Nat.mul_div_cancel' h2s_dvd
      have ht_odd : Odd t := by
        have hmod : 2 ^ s * t ≡ 2 ^ s * 1 [MOD 2 ^ s * 2] := by
          rw [h2st, mul_one, ← pow_succ]; exact hu2
        exact Nat.odd_iff.mpr (Nat.ModEq.mul_left_cancel' (by positivity) hmod)
      have hu_q2 : u ≡ 1 + q [MOD q ^ 2] := huq.of_dvd (Nat.pow_dvd_pow q (by omega))
      have hq_dvd : q ∣ (2 ^ s * t - 1) := by
        rw [h2st]
        have hmodq : u ≡ 1 + q [MOD q] := huq.of_dvd (dvd_pow_self q (by omega))
        have h1 : (u - 1) + 1 ≡ q + 1 [MOD q] := by
          have : (u - 1) + 1 = u := by omega
          rw [this, add_comm q 1]; exact hmodq
        exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel' 1 h1).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
      have hq2_ndvd : ¬ q ^ 2 ∣ (2 ^ s * t - 1) := by
        rw [h2st]; intro h
        have h1 : (u - 1) + 1 ≡ 0 + 1 [MOD q ^ 2] :=
          Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h)
        have h2 : u ≡ 1 [MOD q ^ 2] := by
          have : (u - 1) + 1 = u := by omega
          simpa [this] using h1
        have h3 : q + 1 ≡ 0 + 1 [MOD q ^ 2] := by
          simpa [add_comm] using hu_q2.symm.trans h2
        have h4 : q ^ 2 ∣ q := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h3)
        have := Nat.le_of_dvd hq.pos h4
        nlinarith
      obtain ⟨hqm1, hrel⟩ := hRel' s t hs ht_odd hq_dvd hq2_ndvd (by rwa [h2st])
      set m := (2 ^ s * t - 1) / q
      have hm_odd : Odd m := by
        have h2e : Even (2 ^ s * t) := by
          rcases dvd_pow_self 2 (by omega : s ≠ 0) with ⟨k, hk⟩
          exact ⟨k * t, by rw [hk]; ring⟩
        have hqm_odd : Odd (q * m) := by rcases h2e with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        exact (Nat.odd_mul.mp hqm_odd).2
      rw [hψ₂_triv t ht_odd, hψ₂_triv m hm_odd, one_mul, one_mul] at hrel
      have hm_qE : m ≡ 1 [MOD q ^ E] := by
        have hqm_mod : q * m + 1 ≡ q * 1 + 1 [MOD q ^ (E + 1)] := by
          rw [hqm1, h2st, mul_one, add_comm q 1]; exact huq
        rw [pow_succ'] at hqm_mod
        exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hq.pos) (Nat.ModEq.add_right_cancel' 1 hqm_mod)
      have hψq_m : ψq m = 1 := by rw [dirichlet_eq_of_modEq ψq hm_qE]; simp
      have hψ₃_m : ψ₃ m = ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) := by
        rw [hm_mod3 (hqm1.trans h2st) hu3]
      have hrel' : ψ₃ t * ψq t = ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) := by
        rw [hrel, hψ₃_m, hψq_m, mul_one]
      calc (ψ₃ 2 * ψq 2) ^ s * ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3)
          = (ψ₃ 2) ^ s * (ψq 2) ^ s * (ψ₃ t * ψq t) := by rw [hrel', mul_pow]
        _ = (ψ₃ ((2 ^ s : ℕ) : ZMod 3) * ψ₃ t) * (ψq ((2 ^ s : ℕ) : ZMod (q ^ E)) * ψq t) := by
            simp only [Nat.cast_pow, Nat.cast_ofNat, map_pow]; ring
        _ = ψ₃ ((2 ^ s * t : ℕ) : ZMod 3) * ψq ((2 ^ s * t : ℕ) : ZMod (q ^ E)) := by
            rw [Nat.cast_mul, map_mul, Nat.cast_mul, map_mul]
        _ = ψ₃ u * ψq u := by rw [h2st]
        _ = ψ₃ 2 * ψq ((1 + q : ℕ) : ZMod (q ^ E)) := by
            have h3 := dirichlet_eq_of_modEq ψ₃ hu3
            simp only [Nat.cast_ofNat] at h3
            rw [h3, dirichlet_eq_of_modEq ψq (huq.of_dvd (Nat.pow_dvd_pow q (by omega)))]
    have h1 := hval_s 1 (by decide)
    have h2 := hval_s 2 (by decide)
    have hpow_eq : (ψ₃ 2 * ψq 2) ^ 2 = (ψ₃ 2 * ψq 2) ^ 1 :=
      mul_right_cancel₀ hc3_ne (h2.trans h1.symm)
    have hne : ψ₃ 2 * ψq 2 ≠ 0 := mul_ne_zero hψ₃_2_ne hψq_2_ne
    exact mul_left_cancel₀ hne (by simpa [sq] using hpow_eq)
  -- Step C: `ψq (1 + q * y) = ε * ψq y` for all `y` coprime to `q`.
  set ε : ℂ := ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (ψ₃ 2)⁻¹
  have hε_ne : ε ≠ 0 := mul_ne_zero hc3_ne (inv_ne_zero hψ₃_2_ne)
  have hshift : ∀ y : ℕ, ¬ q ∣ y → ψq ((1 + q * y : ℕ) : ZMod (q ^ E)) = ε * ψq y := by
    intro y hyq
    obtain ⟨u, hupos, hu4, hu3, huq⟩ :=
      exists_pos_modEq_three (by decide : 0 < 4) (by decide : 0 < 3)
        (by positivity : 0 < q ^ (E + 1)) (by decide : Nat.Coprime 4 3)
        (by simpa using (h2q.pow_left 2).pow_right (E + 1)) (h3q.pow_right (E + 1))
        2 2 (1 + q * y)
    have h2_dvd : 2 ∣ u := by
      have h1 : u ≡ 2 [MOD 2] := hu4.of_dvd (by decide)
      exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl 2)))
    set t := u / 2
    have h2t : 2 * t = u := Nat.mul_div_cancel' h2_dvd
    have ht_odd : Odd t := by
      have hmod : 2 * t ≡ 2 * 1 [MOD 2 * 2] := by rw [h2t]; exact hu4
      exact Nat.odd_iff.mpr (Nat.ModEq.mul_left_cancel' (by decide) hmod)
    have hu_q2 : u ≡ 1 + q * y [MOD q ^ 2] := huq.of_dvd (Nat.pow_dvd_pow q (by omega))
    have hq_dvd : q ∣ (2 ^ 1 * t - 1) := by
      rw [pow_one, h2t]
      have hmodq : u ≡ 1 + q * y [MOD q] := huq.of_dvd (dvd_pow_self q (by omega))
      have h1 : (u - 1) + 1 ≡ q * y + 1 [MOD q] := by
        have : (u - 1) + 1 = u := by omega
        rw [this, add_comm (q * y) 1]; exact hmodq
      exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel' 1 h1).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q y)))
    have hq2_ndvd : ¬ q ^ 2 ∣ (2 ^ 1 * t - 1) := by
      rw [pow_one, h2t]; intro h
      have h1 : (u - 1) + 1 ≡ 0 + 1 [MOD q ^ 2] :=
        Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr h)
      have h2 : u ≡ 1 [MOD q ^ 2] := by
        have : (u - 1) + 1 = u := by omega
        simpa [this] using h1
      have h3 : q * y + 1 ≡ 0 + 1 [MOD q ^ 2] := by
        simpa [add_comm] using hu_q2.symm.trans h2
      have h4 : q ^ 2 ∣ q * y := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h3)
      rw [sq] at h4
      exact hyq ((mul_dvd_mul_iff_left (Nat.ne_of_gt hq.pos)).mp h4)
    obtain ⟨hqm1, hrel⟩ := hRel' 1 t (by decide) ht_odd hq_dvd hq2_ndvd (by rwa [pow_one, h2t])
    set m := (2 ^ 1 * t - 1) / q
    have hm_odd : Odd m := by
      have hqm_odd : Odd (q * m) := by
        refine ⟨t - 1, ?_⟩; have := odd_pos ht_odd; omega
      exact (Nat.odd_mul.mp hqm_odd).2
    rw [hψ₂_triv t ht_odd, hψ₂_triv m hm_odd, one_mul, one_mul] at hrel
    have hm_qE : m ≡ y [MOD q ^ E] := by
      have hqm_mod : q * m + 1 ≡ q * y + 1 [MOD q ^ (E + 1)] := by
        rw [hqm1, pow_one, h2t, add_comm (q * y) 1]; exact huq
      rw [pow_succ'] at hqm_mod
      exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hq.pos) (Nat.ModEq.add_right_cancel' 1 hqm_mod)
    have hψ₃_m : ψ₃ m = ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) := by
      rw [hm_mod3 (by rw [← h2t, ← pow_one 2]; exact hqm1) hu3]
    have hψq_m : ψq m = ψq y := dirichlet_eq_of_modEq ψq hm_qE
    have hprod_eq : ψ₃ 2 * ψq ((1 + q * y : ℕ) : ZMod (q ^ E)) =
        ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) * ψq y := by
      calc ψ₃ 2 * ψq ((1 + q * y : ℕ) : ZMod (q ^ E))
          = ψ₃ u * ψq u := by
              have h3 := dirichlet_eq_of_modEq ψ₃ hu3
              simp only [Nat.cast_ofNat] at h3
              rw [h3, dirichlet_eq_of_modEq ψq (huq.of_dvd (Nat.pow_dvd_pow q (by omega)))]
        _ = ψ₃ ((2 * t : ℕ) : ZMod 3) * ψq ((2 * t : ℕ) : ZMod (q ^ E)) := by rw [h2t]
        _ = (ψ₃ 2 * ψq 2) * (ψ₃ t * ψq t) := by
              simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul]; ring
        _ = ψ₃ t * ψq t := by rw [hψ'_2, one_mul]
        _ = ψ₃ m * ψq m := hrel
        _ = ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) * ψq y := by rw [hψ₃_m, hψq_m]
    calc ψq ((1 + q * y : ℕ) : ZMod (q ^ E)) =
          (ψ₃ 2)⁻¹ * (ψ₃ 2 * ψq ((1 + q * y : ℕ) : ZMod (q ^ E))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hψ₃_2_ne, one_mul]
      _ = (ψ₃ 2)⁻¹ * (ψ₃ ((uq3⁻¹ : (ZMod 3)ˣ) : ZMod 3) * ψq y) := by rw [hprod_eq]
      _ = ε * ψq y := by dsimp only [ε]; ring
  -- Step D: Descent on `ψq` from `q^E` down to `q`, giving `ψq = 1`.
  have hdescent : ∀ k : ℕ, k < E →
      ∀ a b : ℕ, ¬ q ∣ a → ¬ q ∣ b → a ≡ b [MOD q ^ (E - k)] → ψq a = ψq b := by
    intro k
    induction k with
    | zero =>
      intro _ a b _ _ hab
      exact dirichlet_eq_of_modEq ψq (by simpa using hab)
    | succ k ih =>
      intro hk a b ha hb hab
      have hstep_eq : E - k = (E - (k + 1)) + 1 := by omega
      have h1 : 1 + q * a ≡ 1 + q * b [MOD q ^ (E - k)] := by
        rw [hstep_eq, pow_succ']
        exact Nat.ModEq.add_left 1 (Nat.ModEq.mul_left' q hab)
      have ha1 : ¬ q ∣ (1 + q * a) := fun h =>
        hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q a)).mp h)
      have hb1 : ¬ q ∣ (1 + q * b) := fun h =>
        hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q b)).mp h)
      have heq : ε * ψq a = ε * ψq b := by
        rw [← hshift a ha, ← hshift b hb]
        exact ih (by omega) _ _ ha1 hb1 h1
      exact mul_left_cancel₀ hε_ne heq
  have hmod_q : ∀ a b : ℕ, ¬ q ∣ a → ¬ q ∣ b → a ≡ b [MOD q] → ψq a = ψq b := by
    have h := hdescent (E - 1) (by omega)
    have hsub : E - (E - 1) = 1 := by omega
    simpa [hsub] using h
  have hε_mul : ∀ y : ℕ, ¬ q ∣ y → ε * ψq y = 1 := by
    intro y hy
    have hy1 : 1 + q * y ≡ 1 [MOD q] := by
      have h := Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q y))
      simpa only [add_zero] using h
    have h1nd : ¬ q ∣ (1 + q * y) := fun h =>
      hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q y)).mp h)
    calc ε * ψq y = ψq ((1 + q * y : ℕ) : ZMod (q ^ E)) := (hshift y hy).symm
      _ = ψq (1 : ℕ) := hmod_q (1 + q * y) 1 h1nd hq.not_dvd_one hy1
      _ = 1 := by simp
  have hε_one : ε = 1 := by
    have h := hε_mul 1 hq.not_dvd_one
    simpa using h
  have hψq_triv : ∀ y : ℕ, ¬ q ∣ y → ψq y = 1 := by
    intro y hy
    have h := hε_mul y hy
    simpa [hε_one] using h
  -- Step E: `ψ₃ 2 = 1`, hence `ψ₃ = 1` on all units mod `3`.
  have hψ₃_2 : ψ₃ 2 = 1 := by
    have hq2 : ¬ q ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide) h; omega
    have h := hψq_triv 2 hq2
    simp only [Nat.cast_ofNat] at h
    rw [h, mul_one] at hψ'_2
    exact hψ'_2
  have hψ₃_triv : ∀ n : ℕ, ¬ 3 ∣ n → ψ₃ n = 1 := by
    intro n hn
    have hrem : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hrem with h1 | h2
    · have : n ≡ 1 [MOD 3] := h1
      rw [dirichlet_eq_of_modEq ψ₃ this]; simp
    · have : n ≡ 2 [MOD 3] := h2
      rw [dirichlet_eq_of_modEq ψ₃ this]; exact hψ₃_2
  exact ⟨hψ₂_triv, hψ₃_triv, hψq_triv⟩

/-- **Proposition 14 of the paper (group generated by `W_q`, repaired with published Elliott–Kish Thm. 2):**
For every odd prime `q`, assuming `ElliottKishThm2`, the generators of `W_q` prime to `q`
generate the entire group `G'_q`, and all generators of `W_q` generate all of `ℚ_{>0}`. -/
theorem proposition9_group_generated (hEK : ElliottKishThm2) {q : ℕ}
    (hq : q.Prime) (hqodd : Odd q) :
    GammaPrime q = GPrime q hq ∧ GammaFull q = QPos := by
  have hq3 := odd_prime_ge_three hq hqodd
  -- Part 1: `GammaPrime q = GPrime q hq`.
  have hGammaPrime : GammaPrime q = GPrime q hq := by
    apply le_antisymm (GammaPrime_le_GPrime hq hqodd)
    intro x hx
    by_contra hxnot
    -- Work inside the commutative group `GPrime q hq`.
    let Hsub : Subgroup (GPrime q hq) := (GammaPrime q).subgroupOf (GPrime q hq)
    have hxnot' : (⟨x, hx⟩ : GPrime q hq) ∉ Hsub := hxnot
    obtain ⟨χ, hχH, hχx⟩ := exists_circle_hom_ne_one Hsub hxnot'
    -- Extend `χ` to a completely multiplicative `g : ℕ → ℂ` with `g q = 1`.
    let toG : ∀ n : ℕ, 0 < n → GPrime q hq := fun n hn =>
      ⟨qPosUnit (show (0 : ℚ) < ((ordCompl[q] n : ℕ) : ℚ) by
          exact_mod_cast Nat.ordCompl_pos q (Nat.ne_of_gt hn)),
        nat_mem_GPrime hq (Nat.ordCompl_pos q (Nat.ne_of_gt hn))
          (Nat.not_dvd_ordCompl hq (Nat.ne_of_gt hn))⟩
    let g : ℕ → ℂ := fun n =>
      if hn : 0 < n then (χ (toG n hn) : ℂ) else 0
    have hg1 : g 1 = 1 := by
      simp only [g, Nat.zero_lt_one, ↓reduceDIte]
      have h1 : toG 1 Nat.zero_lt_one = 1 := by
        ext; simp [toG]
      rw [h1, map_one]; rfl
    have hgmul : ∀ m n : ℕ, g (m * n) = g m * g n := by
      intro m n
      by_cases hm : 0 < m
      · by_cases hn : 0 < n
        · have hmn : 0 < m * n := Nat.mul_pos hm hn
          simp only [g, hm, hn, hmn, ↓reduceDIte]
          have hto : toG (m * n) hmn = toG m hm * toG n hn := by
            ext
            simp [toG, Nat.ordCompl_mul]
          rw [hto, map_mul]; rfl
        · have hn0 : n = 0 := by omega
          subst hn0; simp [g]
      · have hm0 : m = 0 := by omega
        subst hm0; simp [g]
    have hgnorm : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1 := by
      intro n hn
      simp only [g, show 0 < n by omega, ↓reduceDIte]
      exact Circle.norm_coe _
    have hg_cop : ∀ n : ℕ, (hn : 0 < n) → (hnq : ¬ q ∣ n) →
        g n = (χ ⟨qPosUnit (by positivity : (0 : ℚ) < (n : ℚ)),
          nat_mem_GPrime hq hn hnq⟩ : ℂ) := by
      intro n hn hnq
      simp only [g, hn, ↓reduceDIte]
      congr 2
      ext
      simp only [toG, qPosUnit_val, Nat.cast_inj]
      have hfac0 : n.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnq
      rw [hfac0, pow_zero, Nat.div_one]
    have hg2 : g 2 = 1 := by
      have h2nd : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      rw [hg_cop 2 (by decide) h2nd]
      have hhmem : (⟨qPosUnit hGen_pos, hGen_mem_GPrime hq hqodd⟩ : GPrime q hq) ∈ Hsub :=
        Subgroup.subset_closure (Or.inl rfl)
      have hh1 : χ ⟨qPosUnit hGen_pos, hGen_mem_GPrime hq hqodd⟩ = 1 := hχH _ hhmem
      have hinv : (⟨qPosUnit (by positivity : (0 : ℚ) < (2 : ℕ)),
          nat_mem_GPrime hq (by decide) h2nd⟩ : GPrime q hq) =
          (⟨qPosUnit hGen_pos, hGen_mem_GPrime hq hqodd⟩ : GPrime q hq)⁻¹ := by
        ext; simp [hGen]
      rw [hinv, map_inv, hh1, inv_one]; rfl
    have hgstep : ∀ m : ℕ, Odd m → ¬ q ∣ m → g (q * m + 1) = g m := by
      intro m hm hmq
      have hmpos := odd_pos hm
      have h2nd : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have hnum_nd : ¬ q ∣ (q * m + 1) := fun h =>
        hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q m)).mp h)
      have h2m_nd : ¬ q ∣ (2 * m) := fun h => by
        rcases hq.dvd_mul.mp h with h | h
        · exact h2nd h
        · exact hmq h
      have hgm_mem : (⟨qPosUnit (gGen_pos hmpos),
          gGen_mem_GPrime hq hqodd hm hmq⟩ : GPrime q hq) ∈ Hsub :=
        Subgroup.subset_closure (Or.inr ⟨m, hm, hmq, rfl⟩)
      have hgm1 : χ ⟨qPosUnit (gGen_pos hmpos),
          gGen_mem_GPrime hq hqodd hm hmq⟩ = 1 := hχH _ hgm_mem
      have hrel : (⟨qPosUnit (by positivity : (0 : ℚ) < ((q * m + 1 : ℕ) : ℚ)),
            nat_mem_GPrime hq (by positivity) hnum_nd⟩ : GPrime q hq) =
          ⟨qPosUnit (gGen_pos hmpos), gGen_mem_GPrime hq hqodd hm hmq⟩ *
          ⟨qPosUnit (by positivity : (0 : ℚ) < ((2 * m : ℕ) : ℚ)),
            nat_mem_GPrime hq (by positivity) h2m_nd⟩ := by
        ext; simp [gGen, div_eq_mul_inv]; field_simp
      have h2m : g (q * m + 1) = g (2 * m) := by
        rw [hg_cop (q * m + 1) (by positivity) hnum_nd,
          hg_cop (2 * m) (by positivity) h2m_nd, hrel, map_mul, hgm1, one_mul]
      rw [h2m, hgmul 2 m, hg2, one_mul]
    -- Apply published Elliott–Kish Theorem 2 with `a = q^2, A = 2*q, b = (q+1)/2, B = 1`.
    let a : ℕ := q ^ 2
    let A : ℕ := 2 * q
    let bN : ℕ := (q + 1) / 2
    let b : ℤ := (bN : ℤ)
    let B : ℤ := 1
    have h2bN : 2 * bN = q + 1 := by rcases hqodd with ⟨k, hk⟩; omega
    have hΔ : (a : ℤ) * B - (A : ℤ) * b = -(q : ℤ) := by
      dsimp only [a, A, B, b]
      have h2bZ : (2 : ℤ) * (bN : ℤ) = (q : ℤ) + 1 := by exact_mod_cast h2bN
      push_cast
      nlinarith
    have hΔ_ne : (a : ℤ) * B - (A : ℤ) * b ≠ 0 := by rw [hΔ]; omega
    have hgcd : Int.gcd (a : ℤ) (A : ℤ) = q := by
      change Nat.gcd (q ^ 2) (2 * q) = q
      have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
      calc Nat.gcd (q ^ 2) (2 * q) = Nat.gcd (q * q) (q * 2) := by ring_nf
        _ = q * Nat.gcd q 2 := Nat.gcd_mul_left q q 2
        _ = q * 1 := by rw [h2q.symm.gcd_eq_one]
        _ = q := mul_one q
    have hδ : (6 * (Int.gcd (a : ℤ) (A : ℤ) : ℤ) * ((a : ℤ) * (A : ℤ)) ^ 2 *
        ((a : ℤ) * B - (A : ℤ) * b) ^ 3).natAbs = 24 * q ^ 10 := by
      rw [hgcd, hΔ]
      have hval : 6 * (q : ℤ) * ((a : ℤ) * (A : ℤ)) ^ 2 * (-(q : ℤ)) ^ 3 =
          -((24 * q ^ 10 : ℕ) : ℤ) := by
        dsimp only [a, A]; push_cast; ring
      rw [hval, Int.natAbs_neg, Int.natAbs_natCast]
    have hEK_hyp : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        0 < (a : ℤ) * (n : ℤ) + b ∧ 0 < (A : ℤ) * (n : ℤ) + B ∧
        g ((a : ℤ) * (n : ℤ) + b).toNat = 1 * g ((A : ℤ) * (n : ℤ) + B).toNat := by
      refine ⟨1, fun n hn => ?_⟩
      have hpos1 : 0 < (a : ℤ) * (n : ℤ) + b := by dsimp only [a, b, bN]; positivity
      have hpos2 : 0 < (A : ℤ) * (n : ℤ) + B := by dsimp only [A, B]; positivity
      refine ⟨hpos1, hpos2, ?_⟩
      have hto1 : ((a : ℤ) * (n : ℤ) + b).toNat = a * n + bN := by
        dsimp only [b]; exact_mod_cast Int.toNat_natCast (a * n + bN)
      have hto2 : ((A : ℤ) * (n : ℤ) + B).toNat = A * n + 1 := by
        dsimp only [B]; exact_mod_cast Int.toNat_natCast (A * n + 1)
      rw [hto1, hto2, one_mul]
      have h2lhs : 2 * (a * n + bN) = q * (A * n + 1) + 1 := by
        dsimp only [a, A]
        calc 2 * (q ^ 2 * n + bN) = 2 * q ^ 2 * n + 2 * bN := by ring
          _ = 2 * q ^ 2 * n + (q + 1) := by rw [h2bN]
          _ = q * (2 * q * n + 1) + 1 := by ring
      have hm_odd : Odd (A * n + 1) := ⟨q * n, by dsimp only [A]; ring⟩
      have hmq : ¬ q ∣ (A * n + 1) := fun h => by
        have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left q 2) n)).mp h
        exact hq.not_dvd_one h1
      calc g (a * n + bN) = g 2 * g (a * n + bN) := by rw [hg2, one_mul]
        _ = g (2 * (a * n + bN)) := (hgmul _ _).symm
        _ = g (q * (A * n + 1) + 1) := by rw [h2lhs]
        _ = g (A * n + 1) := hgstep (A * n + 1) hm_odd hmq
    have hEK_res := hEK a A b B (by positivity) (by positivity) hΔ_ne g 1 hg1 hgmul hgnorm
      one_ne_zero hEK_hyp
    rw [hδ] at hEK_res
    obtain ⟨ψ₀, hψ₀⟩ := hEK_res
    -- Extend `g p = ψ₀ p` from primes not dividing `24 * q^10` to all `n` coprime to `24 * q^10`.
    have hagree_all : ∀ n : ℕ, n.Coprime (24 * q ^ 10) → g n = ψ₀ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hcop
        by_cases hn0 : n = 0
        · subst hn0; simp at hcop
        by_cases hn1 : n = 1
        · subst hn1; simp [hg1]
        have hmin_p : n.minFac.Prime := Nat.minFac_prime hn1
        have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
        set p := n.minFac
        set m := n / p
        have hpm : p * m = n := Nat.mul_div_cancel' hdvd
        have hm_lt : m < n := by
          have hp2 : 2 ≤ p := hmin_p.two_le
          have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hmin_p.pos
          nlinarith
        have hp_cop : p.Coprime (24 * q ^ 10) := hcop.coprime_dvd_left hdvd
        have hm_cop : m.Coprime (24 * q ^ 10) := hcop.coprime_dvd_left ⟨p, by rw [mul_comm, hpm]⟩
        have hp_ndvd : ¬ p ∣ (24 * q ^ 10) := fun h =>
          hmin_p.not_dvd_one (hp_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) h)
        rw [← hpm, hgmul p m, Nat.cast_mul, map_mul, hψ₀ p hmin_p hp_ndvd, ih m hm_lt hm_cop]
    -- Show `g n = 1` for all `n ≥ 1` coprime to `q`, splitting on `q = 3` vs `q ≠ 3`.
    have hg_one_cop : ∀ n : ℕ, 0 < n → ¬ q ∣ n → g n = 1 := by
      have hcast : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (ψ : DirichletCharacter ℂ M₁) (k : ℕ),
          (hM ▸ ψ : DirichletCharacter ℂ M₂) k = ψ k := by
        intro M₁ M₂ hM ψ k; subst hM; rfl
      by_cases hqeq3 : q = 3
      · subst hqeq3
        have h24 : 24 * 3 ^ 10 = 2 ^ 3 * 3 ^ 11 := by norm_num
        let ψ₁ : DirichletCharacter ℂ (2 ^ 3 * 3 ^ 11) := h24 ▸ ψ₀
        obtain ⟨ψ₂, ψq, hfac⟩ := dirichlet_factor (by decide : Nat.Coprime (2 ^ 3) (3 ^ 11)) ψ₁
        have hagree2 : ∀ n : ℕ, Odd n → ¬ 3 ∣ n → g n = ψ₂ n * ψq n := by
          intro n hn h3
          have hcop : n.Coprime (2 ^ 3 * 3 ^ 11) := by
            refine Nat.Coprime.mul_right ?_ ?_
            · exact (Nat.prime_two.coprime_iff_not_dvd.mpr
                (fun h => by rcases hn with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega)).symm.pow_right 3
            · exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right 11
          have hcop0 : n.Coprime (24 * 3 ^ 10) := by rwa [h24]
          rw [hagree_all n hcop0, ← hcast h24 ψ₀ n, hfac n hcop]
        obtain ⟨hψ₂_1, hψq_1⟩ := prop9_two_factor_trivial hq hqodd (by decide) (by decide)
          g hg2 hgmul hgstep ψ₂ ψq hagree2
        -- Strip powers of 2 from `n`.
        intro n hn h3n
        have h2odd : Odd (ordCompl[2] n) := by
          have hnd := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hn)
          rw [Nat.odd_iff]
          omega
        have h3_oc : ¬ 3 ∣ ordCompl[2] n := fun h => h3n (dvd_trans h (Nat.ordCompl_dvd n 2))
        have hdecomp : 2 ^ n.factorization 2 * ordCompl[2] n = n :=
          Nat.ordProj_mul_ordCompl_eq_self n 2
        have hg2p : g (2 ^ n.factorization 2) = 1 := by
          induction (n.factorization 2) with
          | zero => exact hg1
          | succ k ih => rw [pow_succ, hgmul, ih, hg2, mul_one]
        rw [← hdecomp, hgmul, hg2p, one_mul, hagree2 _ h2odd h3_oc,
          hψ₂_1 _ h2odd, hψq_1 _ h3_oc, mul_one]
      · have h24 : 24 * q ^ 10 = 2 ^ 3 * (3 * q ^ 10) := by ring
        let ψ₁ : DirichletCharacter ℂ (2 ^ 3 * (3 * q ^ 10)) := h24 ▸ ψ₀
        have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
        have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm hqeq3)
        have hcop1 : Nat.Coprime (2 ^ 3) (3 * q ^ 10) :=
          Nat.Coprime.mul_right (by decide) ((h2q.pow_left 3).pow_right 10)
        obtain ⟨ψ₂, ψ', hfac1⟩ := dirichlet_factor hcop1 ψ₁
        obtain ⟨ψ₃, ψq, hfac2⟩ := dirichlet_factor (h3q.pow_right 10) ψ'
        have hagree3 : ∀ n : ℕ, Odd n → ¬ 3 ∣ n → ¬ q ∣ n → g n = ψ₂ n * ψ₃ n * ψq n := by
          intro n hn h3 hqn
          have hc2 : n.Coprime (2 ^ 3) :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr
              (fun h => by rcases hn with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega)).symm.pow_right 3
          have hc3 : n.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
          have hcq : n.Coprime (q ^ 10) := (hq.coprime_iff_not_dvd.mpr hqn).symm.pow_right 10
          have hc3q : n.Coprime (3 * q ^ 10) := hc3.mul_right hcq
          have hcall : n.Coprime (2 ^ 3 * (3 * q ^ 10)) := hc2.mul_right hc3q
          have hcall0 : n.Coprime (24 * q ^ 10) := by rwa [h24]
          rw [hagree_all n hcall0, ← hcast h24 ψ₀ n, hfac1 n hcall, hfac2 n hc3q, mul_assoc]
        obtain ⟨hψ₂_1, hψ₃_1, hψq_1⟩ := prop9_three_factor_trivial hq hqodd hqeq3
          (by decide) (by decide) g hg2 hgmul hgstep ψ₂ ψ₃ ψq hagree3
        -- Step F: First strip powers of 2 to get `g n = 1` for all `n` coprime to `3q`.
        have hg_cop3q : ∀ n : ℕ, 0 < n → ¬ 3 ∣ n → ¬ q ∣ n → g n = 1 := by
          intro n hn h3n hqn
          have h2odd : Odd (ordCompl[2] n) := by
            have hnd := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hn)
            rw [Nat.odd_iff]
            omega
          have h3_oc : ¬ 3 ∣ ordCompl[2] n := fun h => h3n (dvd_trans h (Nat.ordCompl_dvd n 2))
          have hq_oc : ¬ q ∣ ordCompl[2] n := fun h => hqn (dvd_trans h (Nat.ordCompl_dvd n 2))
          have hdecomp : 2 ^ n.factorization 2 * ordCompl[2] n = n :=
            Nat.ordProj_mul_ordCompl_eq_self n 2
          have hg2p : g (2 ^ n.factorization 2) = 1 := by
            induction (n.factorization 2) with
            | zero => exact hg1
            | succ k ih => rw [pow_succ, hgmul, ih, hg2, mul_one]
          rw [← hdecomp, hgmul, hg2p, one_mul, hagree3 _ h2odd h3_oc hq_oc,
            hψ₂_1 _ h2odd, hψ₃_1 _ h3_oc, hψq_1 _ hq_oc, one_mul, one_mul]
        -- Then `m = 3` gives `g 3 = g (3q + 1) = 1`.
        have hg3 : g 3 = 1 := by
          have hqnd3 : ¬ q ∣ 3 := fun h => hqeq3 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hq3)
          have h1 := hgstep 3 (by decide : Odd 3) hqnd3
          have h3nd : ¬ 3 ∣ (q * 3 + 1) := fun h =>
            Nat.prime_three.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left 3 q)).mp h)
          have hqnd : ¬ q ∣ (q * 3 + 1) := fun h =>
            hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q 3)).mp h)
          rw [← h1]
          exact hg_cop3q (q * 3 + 1) (by positivity) h3nd hqnd
        -- Finally strip powers of 3 from any `n` coprime to `q`.
        intro n hn hqn
        have h3pos := Nat.ordCompl_pos 3 (Nat.ne_of_gt hn)
        have h3_oc : ¬ 3 ∣ ordCompl[3] n := Nat.not_dvd_ordCompl Nat.prime_three (Nat.ne_of_gt hn)
        have hq_oc : ¬ q ∣ ordCompl[3] n := fun h => hqn (dvd_trans h (Nat.ordCompl_dvd n 3))
        have hdecomp : 3 ^ n.factorization 3 * ordCompl[3] n = n :=
          Nat.ordProj_mul_ordCompl_eq_self n 3
        have hg3p : g (3 ^ n.factorization 3) = 1 := by
          induction (n.factorization 3) with
          | zero => exact hg1
          | succ k ih => rw [pow_succ, hgmul, ih, hg3, mul_one]
        rw [← hdecomp, hgmul, hg3p, one_mul]
        exact hg_cop3q _ h3pos h3_oc hq_oc
    -- Deduce `χ ⟨x, hx⟩ = 1`, contradicting `hχx`.
    have hx_num_pos : 0 < (x : ℚ).num := Rat.num_pos.mpr hx.1
    set a := (x : ℚ).num.natAbs
    set b := (x : ℚ).den
    have ha_pos : 0 < a := Int.natAbs_pos.mpr (ne_of_gt hx_num_pos)
    have hb_pos : 0 < b := (x : ℚ).pos
    have haq : ¬ q ∣ a := fun h => hx.2.1 (Int.natCast_dvd.mpr h)
    have hbq : ¬ q ∣ b := hx.2.2
    have hga : (χ ⟨qPosUnit (by positivity : (0 : ℚ) < (a : ℚ)),
        nat_mem_GPrime hq ha_pos haq⟩ : ℂ) = 1 := by
      rw [← hg_cop a ha_pos haq]; exact hg_one_cop a ha_pos haq
    have hgb : (χ ⟨qPosUnit (by positivity : (0 : ℚ) < (b : ℚ)),
        nat_mem_GPrime hq hb_pos hbq⟩ : ℂ) = 1 := by
      rw [← hg_cop b hb_pos hbq]; exact hg_one_cop b hb_pos hbq
    have hx_eq : (⟨x, hx⟩ : GPrime q hq) =
        ⟨qPosUnit (by positivity : (0 : ℚ) < (a : ℚ)), nat_mem_GPrime hq ha_pos haq⟩ *
        (⟨qPosUnit (by positivity : (0 : ℚ) < (b : ℚ)), nat_mem_GPrime hq hb_pos hbq⟩)⁻¹ := by
      ext
      have hnum : ((a : ℤ) : ℚ) = ((x : ℚ).num : ℚ) := by
        dsimp only [a]; rw [Int.natAbs_of_nonneg (le_of_lt hx_num_pos)]
      change (x : ℚ) = (a : ℚ) * (b : ℚ)⁻¹
      rw [← div_eq_mul_inv, show (a : ℚ) = ((a : ℤ) : ℚ) by norm_cast, hnum, Rat.num_div_den]
    have hχ_one : χ ⟨x, hx⟩ = 1 := by
      ext
      rw [hx_eq, map_mul, map_inv]
      change (χ _ : ℂ) * ((χ _ : ℂ)⁻¹) = 1
      rw [hga, hgb]; simp
    exact hχx hχ_one
  -- Part 2: `GammaFull q = QPos`.
  refine ⟨hGammaPrime, ?_⟩
  apply le_antisymm GammaFull_le_QPos
  intro x hx
  -- `g(q) = (q^2 + 1) / (2q) ∈ GammaFull q`, and `(q^2 + 1) / 2 ∈ GPrime q hq = GammaPrime q ≤ GammaFull q`,
  -- so `q ∈ GammaFull q`.
  have hgq_mem : qPosUnit (gGen_pos hq.pos) ∈ GammaFull q :=
    Subgroup.subset_closure (Or.inr ⟨q, hqodd, rfl⟩)
  have hq21_nd : ¬ q ∣ (q ^ 2 + 1) := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self q (by decide))).mp h)
  have h2_nd : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hnum_mem : qPosUnit (show (0 : ℚ) < ((q ^ 2 + 1 : ℕ) : ℚ) by positivity) ∈ GammaFull q :=
    GammaPrime_le_GammaFull q (hGammaPrime.symm ▸ nat_mem_GPrime hq (by positivity) hq21_nd)
  have h2_mem : qPosUnit (show (0 : ℚ) < (2 : ℕ) by positivity) ∈ GammaFull q :=
    GammaPrime_le_GammaFull q (hGammaPrime.symm ▸ nat_mem_GPrime hq (by decide) h2_nd)
  have hq_mem : qPosUnit (show (0 : ℚ) < (q : ℚ) by positivity) ∈ GammaFull q := by
    have heq : qPosUnit (show (0 : ℚ) < (q : ℚ) by positivity) =
        qPosUnit (show (0 : ℚ) < ((q ^ 2 + 1 : ℕ) : ℚ) by positivity) *
        (qPosUnit (show (0 : ℚ) < (2 : ℕ) by positivity))⁻¹ *
        (qPosUnit (gGen_pos (q := q) hq.pos))⁻¹ := by
      ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, qPosUnit_val, gGen]
      push_cast; field_simp
    rw [heq]
    exact (GammaFull q).mul_mem ((GammaFull q).mul_mem hnum_mem ((GammaFull q).inv_mem h2_mem))
      ((GammaFull q).inv_mem hgq_mem)
  -- Every positive natural `n` splits into `q ^ (n.factorization q) * ordCompl[q] n`.
  have hnat_mem : ∀ n : ℕ, (hn : 0 < n) →
      qPosUnit (show (0 : ℚ) < (n : ℚ) by positivity) ∈ GammaFull q := by
    intro n hn
    have hoc_pos := Nat.ordCompl_pos q (Nat.ne_of_gt hn)
    have hoc_nd := Nat.not_dvd_ordCompl hq (Nat.ne_of_gt hn)
    have hoc_mem : qPosUnit (show (0 : ℚ) < ((ordCompl[q] n : ℕ) : ℚ) by positivity) ∈ GammaFull q :=
      GammaPrime_le_GammaFull q (hGammaPrime.symm ▸ nat_mem_GPrime hq hoc_pos hoc_nd)
    have heq : qPosUnit (show (0 : ℚ) < (n : ℚ) by positivity) =
        (qPosUnit (show (0 : ℚ) < (q : ℚ) by positivity)) ^ (n.factorization q) *
        qPosUnit (show (0 : ℚ) < ((ordCompl[q] n : ℕ) : ℚ) by positivity) := by
      ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, qPosUnit_val]
      have hd := Nat.ordProj_mul_ordCompl_eq_self n q
      exact_mod_cast hd.symm
    rw [heq]
    exact (GammaFull q).mul_mem ((GammaFull q).pow_mem hq_mem _) hoc_mem
  have hx_num_pos : 0 < (x : ℚ).num := Rat.num_pos.mpr ((mem_QPos_iff x).mp hx)
  set a := (x : ℚ).num.natAbs
  set b := (x : ℚ).den
  have ha_pos : 0 < a := Int.natAbs_pos.mpr (ne_of_gt hx_num_pos)
  have hb_pos : 0 < b := (x : ℚ).pos
  have hx_eq : x = qPosUnit (show (0 : ℚ) < (a : ℚ) by positivity) *
      (qPosUnit (show (0 : ℚ) < (b : ℚ) by positivity))⁻¹ := by
    ext
    have hnum : ((a : ℤ) : ℚ) = ((x : ℚ).num : ℚ) := by
      dsimp only [a]; rw [Int.natAbs_of_nonneg (le_of_lt hx_num_pos)]
    change (x : ℚ) = (a : ℚ) * (b : ℚ)⁻¹
    rw [← div_eq_mul_inv, show (a : ℚ) = ((a : ℤ) : ℚ) by norm_cast, hnum, Rat.num_div_den]
  rw [hx_eq]
  exact (GammaFull q).mul_mem (hnat_mem a ha_pos) ((GammaFull q).inv_mem (hnat_mem b hb_pos))

/-! ### Lemma S: Unconditional State Construction from an Order Unit -/

private structure PartialState (G : Type*) [CommGroup G] (M : Submonoid G) (u : G) where
  H : Subgroup G
  f : H →* Multiplicative ℝ
  hu : u ∈ H
  hfu : Multiplicative.toAdd (f ⟨u, hu⟩) = 1
  hpos : ∀ m, m ∈ M → ∀ hmH : m ∈ H, (0 : ℝ) ≤ Multiplicative.toAdd (f ⟨m, hmH⟩)

private instance {G : Type*} [CommGroup G] {M : Submonoid G} {u : G} :
    LE (PartialState G M u) where
  le p q := ∃ h : p.H ≤ q.H, ∀ x : p.H, q.f ⟨x.1, h x.2⟩ = p.f x

private instance {G : Type*} [CommGroup G] {M : Submonoid G} {u : G} :
    Preorder (PartialState G M u) where
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r hpq hqr := by
    rcases hpq with ⟨h1, hf1⟩
    rcases hqr with ⟨h2, hf2⟩
    exact ⟨le_trans h1 h2, fun x => (hf2 ⟨x.1, h1 x.2⟩).trans (hf1 x)⟩

private lemma additive_toAdd_zpow {G : Type*} [CommGroup G] (f : G →* Multiplicative ℝ) (x : G) (n : ℤ) :
    Multiplicative.toAdd (f (x ^ n)) = (n : ℝ) * Multiplicative.toAdd (f x) := by
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul]

private lemma additive_toAdd_pow {G : Type*} [CommGroup G] (f : G →* Multiplicative ℝ) (x : G) (n : ℕ) :
    Multiplicative.toAdd (f (x ^ n)) = (n : ℝ) * Multiplicative.toAdd (f x) := by
  rw [map_pow, toAdd_pow, nsmul_eq_mul]

/-- **Lemma S (unconditional state from an order unit):**
Let `G` be a torsion-free commutative group, `M` a submonoid of `G`, and `u ∈ M` an order unit
(`∀ x, ∃ N, u^N * x ∈ M ∧ u^N * x⁻¹ ∈ M`) such that `u⁻¹ ^ j ∉ M` for all `j ≥ 1`.
Then there exists a homomorphism `f : G →* Multiplicative ℝ` with `f(m) ≥ 0` for all `m ∈ M` and
`f(u) = 1`. -/
theorem lemmaS_order_unit_state {G : Type*} [CommGroup G]
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (M : Submonoid G) {u : G} (huM : u ∈ M)
    (hunit : ∀ x : G, ∃ N : ℕ, u ^ N * x ∈ M ∧ u ^ N * x⁻¹ ∈ M)
    (hneg : ∀ j : ℕ, 0 < j → u⁻¹ ^ j ∉ M) :
    ∃ f : G →* Multiplicative ℝ,
      (∀ m ∈ M, (0 : ℝ) ≤ Multiplicative.toAdd (f m)) ∧ Multiplicative.toAdd (f u) = 1 := by
  classical
  have _ := huM
  -- Step 1: base partial state on `zpowers u`.
  have hu_ne : u ≠ 1 := by
    intro h1
    have : u⁻¹ ^ 1 ∈ M := by rw [h1, inv_one, one_pow]; exact M.one_mem
    exact hneg 1 Nat.zero_lt_one this
  have huz_inj : Function.Injective (fun n : ℤ => u ^ n) := by
    intro a b hab
    by_contra hne
    have hdiff : u ^ (a - b) = 1 := by dsimp only at hab; rw [zpow_sub, hab, mul_inv_cancel]
    have hpos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hpow : u ^ (a - b).natAbs = 1 := by
      rcases Int.natAbs_eq (a - b) with hp | hn
      · rw [← zpow_natCast, ← hp]; exact hdiff
      · have : u ^ ((a - b).natAbs : ℤ) = (u ^ (a - b))⁻¹ := by
          rw [← zpow_neg]; congr 1; omega
        rw [← zpow_natCast, this, hdiff, inv_one]
    exact hu_ne (htf u _ hpos hpow)
  let H₀ : Subgroup G := Subgroup.zpowers u
  let f₀_fun : H₀ → Multiplicative ℝ := fun x =>
    Multiplicative.ofAdd ((Subgroup.mem_zpowers_iff.mp x.2).choose : ℝ)
  have hf₀_val : ∀ n : ℤ,
      Multiplicative.toAdd (f₀_fun ⟨u ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩) = (n : ℝ) := by
    intro n
    dsimp only [f₀_fun]
    rw [toAdd_ofAdd]
    have heq := huz_inj (Subgroup.mem_zpowers_iff.mp
      (Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩ : u ^ n ∈ H₀)).choose_spec
    exact_mod_cast heq
  let f₀ : H₀ →* Multiplicative ℝ :=
    { toFun := f₀_fun
      map_one' := by
        apply Multiplicative.toAdd.injective
        have h1 : (1 : H₀) = ⟨u ^ (0 : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨0, rfl⟩⟩ := by ext; simp
        rw [h1, toAdd_one]
        simpa using hf₀_val 0
      map_mul' := fun x y => by
        obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp x.2
        obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp y.2
        apply Multiplicative.toAdd.injective
        have hx : x = ⟨u ^ a, Subgroup.mem_zpowers_iff.mpr ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
        have hy : y = ⟨u ^ b, Subgroup.mem_zpowers_iff.mpr ⟨b, rfl⟩⟩ := Subtype.ext hb.symm
        have hxy : x * y = ⟨u ^ (a + b), Subgroup.mem_zpowers_iff.mpr ⟨a + b, rfl⟩⟩ := by
          ext; change x.1 * y.1 = u ^ (a + b); rw [← ha, ← hb, zpow_add]
        rw [hxy, hx, hy, toAdd_mul]
        rw [hf₀_val (a + b), hf₀_val a, hf₀_val b]; push_cast; rfl }
  have hp₀_pos : ∀ m (hmM : m ∈ M) (hmH : m ∈ H₀), (0 : ℝ) ≤ Multiplicative.toAdd (f₀ ⟨m, hmH⟩) := by
    intro m hmM hmH
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmH
    have heq : (⟨m, hmH⟩ : H₀) = ⟨u ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩ :=
      Subtype.ext hn.symm
    rw [heq]
    change (0 : ℝ) ≤ Multiplicative.toAdd (f₀_fun _)
    rw [hf₀_val n]
    by_contra hlt
    have hn_neg : n < 0 := by exact_mod_cast lt_of_not_ge hlt
    let j := (-n).toNat
    have hj_pos : 0 < j := by omega
    have hj_eq : u⁻¹ ^ j = u ^ n := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1; omega
    exact hneg j hj_pos (by rw [hj_eq, hn]; exact hmM)
  let p₀ : PartialState G M u :=
    { H := H₀
      f := f₀
      hu := Subgroup.mem_zpowers u
      hfu := by
        have heq : (⟨u, Subgroup.mem_zpowers u⟩ : H₀) =
            ⟨u ^ (1 : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨1, rfl⟩⟩ := by ext; simp
        rw [heq]
        change Multiplicative.toAdd (f₀_fun _) = 1
        simpa using hf₀_val 1
      hpos := hp₀_pos }
  -- Step 2: Zorn's lemma on partial states above `p₀`.
  have hchain : ∀ c : Set (PartialState G M u), c ⊆ Set.univ → IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ Set.univ, ∀ z ∈ c, z ≤ ub := by
    intro c _ hc y hy
    have hne : Nonempty c := ⟨⟨y, hy⟩⟩
    have hdir : Directed (· ≤ ·) (fun p : c => p.1.H) := by
      intro p₁ p₂
      rcases hc.total p₁.2 p₂.2 with h12 | h21
      · exact ⟨p₂, h12.1, le_rfl⟩
      · exact ⟨p₁, le_rfl, h21.1⟩
    let Hsup : Subgroup G := ⨆ p : c, p.1.H
    have hmem_Hsup : ∀ g : G, g ∈ Hsup ↔ ∃ p : c, g ∈ p.1.H :=
      fun _ => Subgroup.mem_iSup_of_directed hdir
    have hcompat : ∀ (p₁ p₂ : c) (g : G) (h₁ : g ∈ p₁.1.H) (h₂ : g ∈ p₂.1.H),
        p₁.1.f ⟨g, h₁⟩ = p₂.1.f ⟨g, h₂⟩ := by
      intro p₁ p₂ g h₁ h₂
      rcases hc.total p₁.2 p₂.2 with ⟨hle, hf⟩ | ⟨hle, hf⟩
      · exact (hf ⟨g, h₁⟩).symm
      · exact hf ⟨g, h₂⟩
    let fsup_fun : Hsup → Multiplicative ℝ := fun g =>
      let p := ((hmem_Hsup g.1).mp g.2).choose
      let hp := ((hmem_Hsup g.1).mp g.2).choose_spec
      p.1.f ⟨g.1, hp⟩
    have hfsup_eq : ∀ (p : c) (g : Hsup) (hg : g.1 ∈ p.1.H),
        fsup_fun g = p.1.f ⟨g.1, hg⟩ := by
      intro p g hg
      dsimp only [fsup_fun]
      exact hcompat _ p g.1 _ hg
    let fsup : Hsup →* Multiplicative ℝ :=
      { toFun := fsup_fun
        map_one' := by
          rw [hfsup_eq ⟨y, hy⟩ 1 y.H.one_mem]; exact y.f.map_one
        map_mul' := fun g₁ g₂ => by
          obtain ⟨p₁, hp₁⟩ := (hmem_Hsup g₁.1).mp g₁.2
          obtain ⟨p₂, hp₂⟩ := (hmem_Hsup g₂.1).mp g₂.2
          obtain ⟨p, h1, h2⟩ := hdir p₁ p₂
          have hg₁ := h1 hp₁
          have hg₂ := h2 hp₂
          have hg₁₂ := p.1.H.mul_mem hg₁ hg₂
          rw [hfsup_eq p g₁ hg₁, hfsup_eq p g₂ hg₂, hfsup_eq p (g₁ * g₂) hg₁₂]
          exact p.1.f.map_mul ⟨g₁.1, hg₁⟩ ⟨g₂.1, hg₂⟩ }
    have hu_sup : u ∈ Hsup := (hmem_Hsup u).mpr ⟨⟨y, hy⟩, y.hu⟩
    let ub : PartialState G M u :=
      { H := Hsup
        f := fsup
        hu := hu_sup
        hfu := by
          change Multiplicative.toAdd (fsup_fun ⟨u, hu_sup⟩) = 1
          rw [hfsup_eq ⟨y, hy⟩ ⟨u, hu_sup⟩ y.hu]
          exact y.hfu
        hpos := fun m hmM hmH => by
          obtain ⟨p, hp⟩ := (hmem_Hsup m).mp hmH
          change (0 : ℝ) ≤ Multiplicative.toAdd (fsup_fun ⟨m, hmH⟩)
          rw [hfsup_eq p ⟨m, hmH⟩ hp]
          exact p.1.hpos m hmM hp }
    refine ⟨ub, Set.mem_univ _, fun z hz => ⟨le_iSup (fun p : c => p.1.H) ⟨z, hz⟩, fun g => ?_⟩⟩
    exact hfsup_eq ⟨z, hz⟩ ⟨g.1, le_iSup (fun p : c => p.1.H) ⟨z, hz⟩ g.2⟩ g.2
  obtain ⟨m, _, hmax⟩ := zorn_le_nonempty₀ Set.univ hchain p₀ (Set.mem_univ p₀)
  -- Step 3: 1-element extension shows `m.H = ⊤`.
  have hm_top : ∀ x : G, x ∈ m.H := by
    intro x
    by_contra hx
    -- Define lower and upper sets `Lset`, `Uset`.
    let Lset : Set ℝ :=
      {r : ℝ | ∃ (y : m.H) (i : ℕ), 0 < i ∧ x ^ i * (y : G)⁻¹ ∈ M ∧
        r = Multiplicative.toAdd (m.f y) / (i : ℝ)}
    let Uset : Set ℝ :=
      {r : ℝ | ∃ (z : m.H) (j : ℕ), 0 < j ∧ (z : G) * (x ^ j)⁻¹ ∈ M ∧
        r = Multiplicative.toAdd (m.f z) / (j : ℝ)}
    have hL_ne : Lset.Nonempty := by
      obtain ⟨N, hNx, _⟩ := hunit x
      let y : m.H := ⟨u⁻¹ ^ N, m.H.pow_mem (m.H.inv_mem m.hu) N⟩
      refine ⟨Multiplicative.toAdd (m.f y) / 1, y, 1, Nat.zero_lt_one, ?_, by norm_num⟩
      have heq : x ^ 1 * (y : G)⁻¹ = u ^ N * x := by
        change x ^ 1 * (u⁻¹ ^ N)⁻¹ = u ^ N * x
        rw [inv_pow, inv_inv, pow_one, mul_comm]
      rw [heq]; exact hNx
    have hU_ne : Uset.Nonempty := by
      obtain ⟨N, _, hNxi⟩ := hunit x
      let z : m.H := ⟨u ^ N, m.H.pow_mem m.hu N⟩
      refine ⟨Multiplicative.toAdd (m.f z) / 1, z, 1, Nat.zero_lt_one, ?_, by norm_num⟩
      have heq : (z : G) * (x ^ 1)⁻¹ = u ^ N * x⁻¹ := by simp [z]
      rw [heq]; exact hNxi
    have hLU : ∀ a ∈ Lset, ∀ b ∈ Uset, a ≤ b := by
      rintro a ⟨y, i, hi, hxiM, rfl⟩ b ⟨z, j, hj, hzxM, rfl⟩
      have hprodM : (x ^ i * (y : G)⁻¹) ^ j * ((z : G) * (x ^ j)⁻¹) ^ i ∈ M :=
        M.mul_mem (M.pow_mem hxiM j) (M.pow_mem hzxM i)
      have hsimp : (x ^ i * (y : G)⁻¹) ^ j * ((z : G) * (x ^ j)⁻¹) ^ i =
          ((z ^ i * (y ^ j)⁻¹ : m.H) : G) := by
        push_cast [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv]
        rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i j]
        calc x ^ (j * i) * ((y : G) ^ j)⁻¹ * ((z : G) ^ i * (x ^ (j * i))⁻¹)
            = (x ^ (j * i) * ((z : G) ^ i)) * (((y : G) ^ j)⁻¹ * (x ^ (j * i))⁻¹) :=
                mul_mul_mul_comm _ _ _ _
          _ = ((z : G) ^ i * x ^ (j * i)) * ((x ^ (j * i))⁻¹ * ((y : G) ^ j)⁻¹) := by
                rw [mul_comm (x ^ (j * i)) ((z : G) ^ i), mul_comm ((y : G) ^ j)⁻¹ (x ^ (j * i))⁻¹]
          _ = (z : G) ^ i * (x ^ (j * i) * (x ^ (j * i))⁻¹) * ((y : G) ^ j)⁻¹ := by
                simp only [mul_assoc]
          _ = (z : G) ^ i * ((y : G) ^ j)⁻¹ := by rw [mul_inv_cancel, mul_one]
      rw [hsimp] at hprodM
      have hnonneg := m.hpos _ hprodM (z ^ i * (y ^ j)⁻¹).2
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, additive_toAdd_pow, additive_toAdd_pow] at hnonneg
      have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      rw [div_le_div_iff₀ hiR hjR]
      linarith
    have hL_bdd : BddAbove Lset := by
      obtain ⟨b, hb⟩ := hU_ne
      exact ⟨b, fun a ha => hLU a ha b hb⟩
    let t : ℝ := sSup Lset
    have hL_le : ∀ a ∈ Lset, a ≤ t := fun a ha => le_csSup hL_bdd ha
    have hU_ge : ∀ b ∈ Uset, t ≤ b := fun b hb => csSup_le hL_ne (fun a ha => hLU a ha b hb)
    -- Construct the extended homomorphism on `m.H ⊔ zpowers x`.
    have hex : ∀ g : (m.H ⊔ Subgroup.zpowers x : Subgroup G),
        ∃ y : m.H, ∃ n : ℤ, (y : G) * x ^ n = (g : G) := by
      intro g
      rcases Subgroup.mem_sup.mp g.2 with ⟨y, hy, z, hz, hmul⟩
      rcases Subgroup.mem_zpowers_iff.mp hz with ⟨n, rfl⟩
      exact ⟨⟨y, hy⟩, n, hmul⟩
    have hwd_pos : ∀ (y : m.H) (k : ℕ), 0 < k → x ^ k = (y : G) →
        (k : ℝ) * t = Multiplicative.toAdd (m.f y) := by
      intro y k hk heq
      have h1 : x ^ k * (y : G)⁻¹ ∈ M := by rw [heq, mul_inv_cancel]; exact M.one_mem
      have h2 : (y : G) * (x ^ k)⁻¹ ∈ M := by rw [heq, mul_inv_cancel]; exact M.one_mem
      have hlo : Multiplicative.toAdd (m.f y) / (k : ℝ) ≤ t := hL_le _ ⟨y, k, hk, h1, rfl⟩
      have hhi : t ≤ Multiplicative.toAdd (m.f y) / (k : ℝ) := hU_ge _ ⟨y, k, hk, h2, rfl⟩
      have hteq : t = Multiplicative.toAdd (m.f y) / (k : ℝ) := le_antisymm hhi hlo
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      rw [hteq]; field_simp [hkR]
    have hwd : ∀ (y₁ y₂ : m.H) (n₁ n₂ : ℤ),
        (y₁ : G) * x ^ n₁ = (y₂ : G) * x ^ n₂ →
        Multiplicative.toAdd (m.f y₁) + (n₁ : ℝ) * t = Multiplicative.toAdd (m.f y₂) + (n₂ : ℝ) * t := by
      intro y₁ y₂ n₁ n₂ heq
      have hdiff : x ^ (n₁ - n₂) = ((y₁⁻¹ * y₂ : m.H) : G) := by
        push_cast [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [zpow_sub]
        calc x ^ n₁ * (x ^ n₂)⁻¹
            = (y₁ : G)⁻¹ * ((y₁ : G) * x ^ n₁) * (x ^ n₂)⁻¹ := by group
          _ = (y₁ : G)⁻¹ * ((y₂ : G) * x ^ n₂) * (x ^ n₂)⁻¹ := by rw [heq]
          _ = (y₁ : G)⁻¹ * (y₂ : G) := by group
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · let k : ℕ := (n₂ - n₁).toNat
        have hk : 0 < k := by omega
        have hkZ : (k : ℤ) = n₂ - n₁ := by omega
        have hxk : x ^ k = ((y₂⁻¹ * y₁ : m.H) : G) := by
          have : x ^ (k : ℤ) = (x ^ (n₁ - n₂))⁻¹ := by rw [← zpow_neg]; congr 1; omega
          rw [← zpow_natCast, this, hdiff]
          push_cast [Subgroup.coe_mul, Subgroup.coe_inv]; group
        have hkt := hwd_pos (y₂⁻¹ * y₁) k hk hxk
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at hkt
        have hkR : (k : ℝ) = (n₂ : ℝ) - (n₁ : ℝ) := by exact_mod_cast hkZ
        rw [hkR] at hkt
        linarith
      · have hy : y₁ = y₂ := Subtype.ext (mul_right_cancel heq)
        rw [hy]
      · let k : ℕ := (n₁ - n₂).toNat
        have hk : 0 < k := by omega
        have hkZ : (k : ℤ) = n₁ - n₂ := by omega
        have hxk : x ^ k = ((y₁⁻¹ * y₂ : m.H) : G) := by
          rw [← zpow_natCast, hkZ]; exact hdiff
        have hkt := hwd_pos (y₁⁻¹ * y₂) k hk hxk
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at hkt
        have hkR : (k : ℝ) = (n₁ : ℝ) - (n₂ : ℝ) := by exact_mod_cast hkZ
        rw [hkR] at hkt
        linarith
    let fext_fun : (m.H ⊔ Subgroup.zpowers x : Subgroup G) → Multiplicative ℝ := fun g =>
      let y := (hex g).choose
      let n := (hex g).choose_spec.choose
      Multiplicative.ofAdd (Multiplicative.toAdd (m.f y) + (n : ℝ) * t)
    have hfext_val : ∀ (g : (m.H ⊔ Subgroup.zpowers x : Subgroup G)) (y : m.H) (n : ℤ),
        (y : G) * x ^ n = (g : G) →
        Multiplicative.toAdd (fext_fun g) = Multiplicative.toAdd (m.f y) + (n : ℝ) * t := by
      intro g y n hyn
      dsimp only [fext_fun]
      rw [toAdd_ofAdd]
      exact hwd _ y _ n ((hex g).choose_spec.choose_spec.trans hyn.symm)
    let fext : (m.H ⊔ Subgroup.zpowers x : Subgroup G) →* Multiplicative ℝ :=
      { toFun := fext_fun
        map_one' := by
          apply Multiplicative.toAdd.injective
          rw [hfext_val 1 1 0 (by simp)]; simp
        map_mul' := fun g₁ g₂ => by
          rcases hex g₁ with ⟨y₁, n₁, h₁⟩
          rcases hex g₂ with ⟨y₂, n₂, h₂⟩
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, hfext_val g₁ y₁ n₁ h₁, hfext_val g₂ y₂ n₂ h₂]
          have h12 : ((y₁ * y₂ : m.H) : G) * x ^ (n₁ + n₂) = ((g₁ * g₂ : _) : G) := by
            push_cast [Subgroup.coe_mul, zpow_add]
            rw [← h₁, ← h₂, mul_mul_mul_comm]
          rw [hfext_val (g₁ * g₂) (y₁ * y₂) (n₁ + n₂) h12, map_mul, toAdd_mul]
          push_cast; ring }
    have hfext_pos : ∀ g (hgM : g ∈ M) (hgH : g ∈ m.H ⊔ Subgroup.zpowers x),
        (0 : ℝ) ≤ Multiplicative.toAdd (fext ⟨g, hgH⟩) := by
      intro g hgM hgH
      rcases hex ⟨g, hgH⟩ with ⟨y, n, hyn⟩
      change (0 : ℝ) ≤ Multiplicative.toAdd (fext_fun ⟨g, hgH⟩)
      rw [hfext_val ⟨g, hgH⟩ y n hyn]
      rcases lt_trichotomy n 0 with hneg | rfl | hpos
      · let k : ℕ := (-n).toNat
        have hk : 0 < k := by omega
        have hkZ : -(k : ℤ) = n := by omega
        have hM : (y : G) * (x ^ k)⁻¹ ∈ M := by
          have : (y : G) * (x ^ k)⁻¹ = g := by
            dsimp only at hyn
            rw [← hyn, ← zpow_natCast, ← zpow_neg, hkZ]
          rw [this]; exact hgM
        have hle : t ≤ Multiplicative.toAdd (m.f y) / (k : ℝ) := hU_ge _ ⟨y, k, hk, hM, rfl⟩
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hkn : (k : ℝ) = -(n : ℝ) := by exact_mod_cast (by omega : (k : ℤ) = -n)
        have h1 := (le_div_iff₀ hkR).mp hle
        rw [hkn] at h1
        linarith
      · have hgH' : g ∈ m.H := by
          have : (y : G) = g := by simpa using hyn
          rw [← this]; exact y.2
        have hyeq : y = ⟨g, hgH'⟩ := Subtype.ext (by simpa using hyn)
        rw [hyeq]; simpa using m.hpos g hgM hgH'
      · let k : ℕ := n.toNat
        have hk : 0 < k := by omega
        have hkZ : (k : ℤ) = n := by omega
        have hM : x ^ k * ((y⁻¹ : m.H) : G)⁻¹ ∈ M := by
          have : x ^ k * ((y⁻¹ : m.H) : G)⁻¹ = g := by
            rw [Subgroup.coe_inv, inv_inv, mul_comm, ← zpow_natCast, hkZ]
            exact hyn
          rw [this]; exact hgM
        have hle : Multiplicative.toAdd (m.f y⁻¹) / (k : ℝ) ≤ t := hL_le _ ⟨y⁻¹, k, hk, hM, rfl⟩
        rw [map_inv, toAdd_inv] at hle
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hkn : (k : ℝ) = (n : ℝ) := by exact_mod_cast hkZ
        have h1 := (div_le_iff₀ hkR).mp hle
        rw [hkn] at h1
        linarith
    let q : PartialState G M u :=
      { H := m.H ⊔ Subgroup.zpowers x
        f := fext
        hu := Subgroup.mem_sup_left m.hu
        hfu := by
          change Multiplicative.toAdd (fext_fun ⟨u, Subgroup.mem_sup_left m.hu⟩) = 1
          rw [hfext_val _ ⟨u, m.hu⟩ 0 (by simp)]
          simpa using m.hfu
        hpos := hfext_pos }
    have hmq : m ≤ q := ⟨le_sup_left, fun y => by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (fext_fun _) = Multiplicative.toAdd (m.f y)
      rw [hfext_val _ y 0 (by simp)]; simp⟩
    have hqm : q ≤ m := hmax.2 (Set.mem_univ q) hmq
    exact hx (hqm.1 (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
  let f : G →* Multiplicative ℝ :=
    { toFun := fun x => m.f ⟨x, hm_top x⟩
      map_one' := m.f.map_one
      map_mul' := fun a b => m.f.map_mul ⟨a, hm_top a⟩ ⟨b, hm_top b⟩ }
  exact ⟨f, fun x hx => m.hpos x hx (hm_top x), m.hfu⟩

/-! ### Theorem 6 of the paper: Duality Characterization of Conjectures 2.1 and 2.2 -/

lemma GPrime_torsion_free {q : ℕ} (hq : q.Prime) :
    ∀ g : GPrime q hq, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1 := by
  intro g n hn hgn
  have hval : ((g : ℚˣ) : ℚ) ^ n = 1 := by
    have := congrArg (fun x : GPrime q hq => ((x : ℚˣ) : ℚ)) hgn
    simpa using this
  have hgpos : (0 : ℚ) < ((g : ℚˣ) : ℚ) := g.2.1
  have hg1 : ((g : ℚˣ) : ℚ) = 1 := by
    rcases lt_trichotomy ((g : ℚˣ) : ℚ) 1 with hlt | heq | hgt
    · have : ((g : ℚˣ) : ℚ) ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (le_of_lt hgpos) (Nat.ne_of_gt hn)
      rw [one_pow] at this; linarith
    · exact heq
    · have : (1 : ℚ) ^ n < ((g : ℚˣ) : ℚ) ^ n := pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hn)
      rw [one_pow] at this; linarith
  exact Subtype.ext (Units.ext hg1)

/-- Every element of `GammaPrime q` (as a subgroup of `GPrime q hq`) is a quotient `a * b⁻¹`
with `a, b ∈ MMonoid q hq`. -/
lemma GammaPrime_eq_quotient_MMonoid {q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    {x : GPrime q hq} (hx : (x : ℚˣ) ∈ GammaPrime q) :
    ∃ a b : GPrime q hq, a ∈ MMonoid q hq ∧ b ∈ MMonoid q hq ∧ x = a * b⁻¹ := by
  -- Induction on `Subgroup.closure` defining `GammaPrime q`.
  have hmem : ∀ u : ℚˣ, u ∈ GammaPrime q →
      ∀ hu : u ∈ GPrime q hq,
        ∃ a b : GPrime q hq, a ∈ MMonoid q hq ∧ b ∈ MMonoid q hq ∧ ⟨u, hu⟩ = a * b⁻¹ := by
    intro u hu
    unfold GammaPrime at hu
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
    · intro g hg hgu
      exact ⟨⟨g, hgu⟩, 1, Submonoid.subset_closure hg, (MMonoid q hq).one_mem, by simp⟩
    · intro h1
      exact ⟨1, 1, (MMonoid q hq).one_mem, (MMonoid q hq).one_mem, by simp⟩
    · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu12
      have h1G := GammaPrime_le_GPrime hq hqodd hu₁
      have h2G := GammaPrime_le_GPrime hq hqodd hu₂
      obtain ⟨a₁, b₁, ha₁, hb₁, heq₁⟩ := ih₁ h1G
      obtain ⟨a₂, b₂, ha₂, hb₂, heq₂⟩ := ih₂ h2G
      refine ⟨a₁ * a₂, b₁ * b₂, (MMonoid q hq).mul_mem ha₁ ha₂,
        (MMonoid q hq).mul_mem hb₁ hb₂, ?_⟩
      apply Subtype.ext
      have h1 := congrArg (fun z : GPrime q hq => (z : ℚˣ)) heq₁
      have h2 := congrArg (fun z : GPrime q hq => (z : ℚˣ)) heq₂
      change u₁ * u₂ = ((a₁ * a₂ : GPrime q hq) : ℚˣ) * ((b₁ * b₂ : GPrime q hq) : ℚˣ)⁻¹
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1 h2 ⊢
      rw [h1, h2, mul_inv, mul_mul_mul_comm]
    · intro u₁ hu₁ ih₁ hu1i
      have h1G := GammaPrime_le_GPrime hq hqodd hu₁
      obtain ⟨a₁, b₁, ha₁, hb₁, heq₁⟩ := ih₁ h1G
      refine ⟨b₁, a₁, hb₁, ha₁, ?_⟩
      apply Subtype.ext
      have h1 := congrArg (fun z : GPrime q hq => (z : ℚˣ)) heq₁
      change u₁⁻¹ = (b₁ : ℚˣ) * (a₁ : ℚˣ)⁻¹
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1
      rw [h1, mul_inv, inv_inv, mul_comm]
  exact hmem x.1 hx x.2

/-- **Theorem 6 of the paper (duality):** For every odd prime `q`, assuming `WeilKloostermanBound` and
`ElliottKishThm2`, Conjectures 2.1 and 2.2 hold for `q` if and only if the only state for `q`
is the identically zero homomorphism `f = 0`. -/
theorem theorem10_duality (hWeil : WeilKloostermanBound) (hEK : ElliottKishThm2)
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    (WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔
      ∀ f : GPrime q hq →* Multiplicative ℝ, IsState q hq hqodd f →
        ∀ x : GPrime q hq, Multiplicative.toAdd (f x) = 0 := by
  have hq3 := odd_prime_ge_three hq hqodd
  have h2nd : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  constructor
  · -- Only if: Conjectures 2.1 & 2.2 imply every `x ∈ G'_q` lies in `M`, so `f ≥ 0` on `G'_q`,
    -- hence `f = 0`.
    intro ⟨h21, h22⟩ f hf x
    have hnonneg : ∀ y : GPrime q hq, (0 : ℝ) ≤ Multiplicative.toAdd (f y) := by
      intro y
      -- Every `y ∈ G'_q` satisfies `y ∈ W_q`; wait: we need `y ∈ MMonoid q hq`!
      -- Use Lemma 0: in any expression of `y ∈ W_q` as a product of generators of `W_q`,
      -- no generator `g(m)` with `q ∣ m` can appear because its denominator is divisible by `q`
      -- and no numerator is divisible by `q` (Lemma 0)!
      have hyW : ((y : ℚˣ) : ℚ) ∈ Wq q := by
        have hW := (theorem2_finite_reduction hWeil hq hqodd).1.mp ⟨h21, h22⟩
        have hmem : ((y : ℚˣ) : ℚ) ∈ WqTargetSet q := ⟨y.2.1, y.2.2.1⟩
        rwa [← hW] at hmem
      have hyM : y ∈ MMonoid q hq := by
        -- Prove by induction on `Subsemigroup.closure`: any `w ∈ Wq q` with `¬ q ∣ w.den`
        -- lies in `MMonoid q hq` (as a unit in `GPrime q hq`).
        have hgen : ∀ w : ℚ, w ∈ Wq q → ∀ (hw : 0 < w) (hnd : ¬ (q : ℤ) ∣ w.num) (hd : ¬ q ∣ w.den),
            (⟨qPosUnit hw, ⟨hw, hnd, hd⟩⟩ : GPrime q hq) ∈ MMonoid q hq := by
          intro w hw
          unfold Wq at hw
          refine Subsemigroup.closure_induction ?_ ?_ hw
          · rintro z (hz | ⟨m, hm, hz⟩) hzpos hznum hzden
            · exact Submonoid.subset_closure (Or.inl hz)
            · have hmq : ¬ q ∣ m := by
                intro hq_dvd_m
                have hmpos := odd_pos hm
                -- Direct proof that `q ∣ z.den`, contradicting `hzden`:
                have hcross : z.num * ((2 * m : ℕ) : ℤ) = ((q * m + 1 : ℕ) : ℤ) * (z.den : ℤ) := by
                  have hq' : (z.num : ℚ) / (z.den : ℚ) = ((q * m + 1 : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ) := by
                    rw [Rat.num_div_den, hz, gGen]; push_cast; rfl
                  have hd1 : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
                  have hd2 : ((2 * m : ℕ) : ℚ) ≠ 0 := by positivity
                  have := (div_eq_div_iff hd1 hd2).mp hq'
                  exact_mod_cast this
                have hq_lhs : (q : ℤ) ∣ z.num * ((2 * m : ℕ) : ℤ) :=
                  dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hq_dvd_m) 2) _
                have hq_rhs : (q : ℤ) ∣ ((q * m + 1 : ℕ) : ℤ) * (z.den : ℤ) := hcross ▸ hq_lhs
                rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq_rhs with h1 | h2
                · have h1N : q ∣ q * m + 1 := Int.natCast_dvd_natCast.mp h1
                  exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q m)).mp h1N)
                · exact hzden (Int.natCast_dvd_natCast.mp h2)
              exact Submonoid.subset_closure (Or.inr ⟨m, hm, hmq, hz⟩)
          · intro a b ha hb iha ihb habpos habnum habden
            have ha0 := lemma0_numerator_coprime hq ha
            have hb0 := lemma0_numerator_coprime hq hb
            -- Check `¬ q ∣ a.den` and `¬ q ∣ b.den`!
            have haden : ¬ q ∣ a.den := by
              intro hq_da
              have hcross : (a * b).num * ((a.den * b.den : ℕ) : ℤ) =
                  (a.num * b.num) * ((a * b).den : ℤ) := by
                have hq' : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
                    ((a.num * b.num : ℤ) : ℚ) / (((a.den * b.den : ℕ) : ℚ)) := by
                  conv_lhs => rw [Rat.num_div_den, ← Rat.num_div_den a, ← Rat.num_div_den b]
                  push_cast; ring
                have hd1 : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a * b).den_nz
                have hd2 : ((a.den * b.den : ℕ) : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero a.den_nz b.den_nz)
                exact_mod_cast (div_eq_div_iff hd1 hd2).mp hq'
              have hql : (q : ℤ) ∣ (a * b).num * ((a.den * b.den : ℕ) : ℤ) :=
                dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left hq_da b.den)) _
              have hqr : (q : ℤ) ∣ (a.num * b.num) * ((a * b).den : ℤ) := hcross ▸ hql
              rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hqr with hnum | hden
              · rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hnum with h1 | h2
                · exact ha0.2 h1
                · exact hb0.2 h2
              · exact habden (Int.natCast_dvd_natCast.mp hden)
            have hbden : ¬ q ∣ b.den := by
              intro hq_db
              have hcross : (a * b).num * ((a.den * b.den : ℕ) : ℤ) =
                  (a.num * b.num) * ((a * b).den : ℤ) := by
                have hq' : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
                    ((a.num * b.num : ℤ) : ℚ) / (((a.den * b.den : ℕ) : ℚ)) := by
                  conv_lhs => rw [Rat.num_div_den, ← Rat.num_div_den a, ← Rat.num_div_den b]
                  push_cast; ring
                have hd1 : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a * b).den_nz
                have hd2 : ((a.den * b.den : ℕ) : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero a.den_nz b.den_nz)
                exact_mod_cast (div_eq_div_iff hd1 hd2).mp hq'
              have hql : (q : ℤ) ∣ (a * b).num * ((a.den * b.den : ℕ) : ℤ) :=
                dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hq_db a.den)) _
              have hqr : (q : ℤ) ∣ (a.num * b.num) * ((a * b).den : ℤ) := hcross ▸ hql
              rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hqr with hnum | hden
              · rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hnum with h1 | h2
                · exact ha0.2 h1
                · exact hb0.2 h2
              · exact habden (Int.natCast_dvd_natCast.mp hden)
            have hmul := (MMonoid q hq).mul_mem (iha ha0.1 ha0.2 haden) (ihb hb0.1 hb0.2 hbden)
            convert hmul using 1
            ext; simp
        have := hgen ((y : ℚˣ) : ℚ) hyW y.2.1 y.2.2.1 y.2.2.2
        convert this using 1
        ext; rfl
      exact (isState_iff_nonneg_on_MMonoid hq hqodd f).mp hf y hyM
    have h1 := hnonneg x
    have h2 := hnonneg x⁻¹
    rw [map_inv, toAdd_inv] at h2
    linarith
  · -- If: assume every state is zero. Construct an order unit `u ∈ MMonoid q hq` via
    -- Proposition 14 of the paper and Theorem 1, then apply Lemma S to rule out Case B.
    intro hzero
    have hProp9 := (proposition9_group_generated hEK hq hqodd).1
    -- Step 1: build `u ∈ MMonoid q hq` such that `u * r ∈ M` and `u * r⁻¹ ∈ M` for all
    -- primes `r < P_bound q` with `r ≠ q`.
    let S : Finset ℕ := (Finset.range (P_bound q)).filter (fun r => r.Prime ∧ r ≠ q)
    have hS_repr : ∀ (r : ℕ) (hr : r ∈ S), ∃ a b : GPrime q hq,
        a ∈ MMonoid q hq ∧ b ∈ MMonoid q hq ∧
        ((a * b⁻¹ : GPrime q hq) : ℚˣ) = qPosUnit (Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2.1.pos) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hrp : r.Prime := hr'.2.1
      have hrq : r ≠ q := hr'.2.2
      have hnd : ¬ q ∣ r := fun h => hrq ((hrp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
      let rG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr hrp.pos),
        nat_mem_GPrime hq hrp.pos hnd⟩
      have hrGamma : (rG : ℚˣ) ∈ GammaPrime q := by rw [hProp9]; exact rG.2
      obtain ⟨a, b, ha, hb, heq⟩ := GammaPrime_eq_quotient_MMonoid hq hqodd hrGamma
      exact ⟨a, b, ha, hb, by rw [← heq]⟩
    -- Build `u` by `Finset.induction` on `S`: `u ∈ MMonoid q hq` and `∀ r ∈ S, u * r ∈ M ∧ u * r⁻¹ ∈ M`.
    have hex_u : ∃ u : GPrime q hq, u ∈ MMonoid q hq ∧
        ∀ r : ℕ, (hr : r.Prime) → (hrq : r ≠ q) → r < P_bound q →
          let rG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr hr.pos),
            nat_mem_GPrime hq hr.pos (fun h => hrq ((hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm)⟩
          u * rG ∈ MMonoid q hq ∧ u * rG⁻¹ ∈ MMonoid q hq := by
      have hind : ∀ T : Finset ℕ, T ⊆ S →
          ∃ u : GPrime q hq, u ∈ MMonoid q hq ∧
            ∀ r ∈ T, ∀ (hr : r.Prime) (hrq : r ≠ q),
              let rG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr hr.pos),
                nat_mem_GPrime hq hr.pos (fun h => hrq ((hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm)⟩
              u * rG ∈ MMonoid q hq ∧ u * rG⁻¹ ∈ MMonoid q hq := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨1, (MMonoid q hq).one_mem, fun _ h => (Finset.notMem_empty _ h).elim⟩
        | @insert r T hrT ih =>
          intro hsub
          have hrS : r ∈ S := hsub (Finset.mem_insert_self r T)
          obtain ⟨u₀, hu₀M, hu₀⟩ := ih (Finset.Subset.trans (Finset.subset_insert r T) hsub)
          obtain ⟨a, b, haM, hbM, hab⟩ := hS_repr r hrS
          refine ⟨u₀ * (a * b), (MMonoid q hq).mul_mem hu₀M ((MMonoid q hq).mul_mem haM hbM), ?_⟩
          intro r' hr' hr'p hr'q
          rcases Finset.mem_insert.mp hr' with rfl | hr'T
          · dsimp only
            set rG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr hr'p.pos),
              nat_mem_GPrime hq hr'p.pos (fun h => hr'q ((hr'p.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm)⟩
            have hrG_eq : rG = a * b⁻¹ := Subtype.ext hab.symm
            constructor
            · have heq : u₀ * (a * b) * rG = u₀ * (a * a) := by
                rw [hrG_eq]
                calc u₀ * (a * b) * (a * b⁻¹) = u₀ * (a * a * (b * b⁻¹)) := by
                      rw [mul_assoc, mul_mul_mul_comm a b a b⁻¹]
                  _ = u₀ * (a * a) := by rw [mul_inv_cancel, mul_one]
              rw [heq]; exact (MMonoid q hq).mul_mem hu₀M ((MMonoid q hq).mul_mem haM haM)
            · have heq : u₀ * (a * b) * rG⁻¹ = u₀ * (b * b) := by
                rw [hrG_eq, mul_inv, inv_inv]
                calc u₀ * (a * b) * (a⁻¹ * b) = u₀ * ((a * a⁻¹) * (b * b)) := by
                      rw [mul_assoc, mul_mul_mul_comm a b a⁻¹ b]
                  _ = u₀ * (b * b) := by rw [mul_inv_cancel, one_mul]
              rw [heq]; exact (MMonoid q hq).mul_mem hu₀M ((MMonoid q hq).mul_mem hbM hbM)
          · obtain ⟨h1, h2⟩ := hu₀ r' hr'T hr'p hr'q
            have habM := (MMonoid q hq).mul_mem haM hbM
            refine ⟨?_, ?_⟩
            · convert (MMonoid q hq).mul_mem h1 habM using 1
              rw [mul_assoc u₀ (a * b), mul_comm (a * b), ← mul_assoc]
            · convert (MMonoid q hq).mul_mem h2 habM using 1
              rw [mul_assoc u₀ (a * b), mul_comm (a * b), ← mul_assoc]
      obtain ⟨u, huM, hu⟩ := hind S (Finset.Subset.refl S)
      refine ⟨u, huM, fun r hr hrq hlt => hu r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hr, hrq⟩) hr hrq⟩
    obtain ⟨u, huM, hu_small⟩ := hex_u
    -- Show `u` is an order unit on all positive naturals coprime to `q`, hence on all of `G'_q`.
    have hu_nat : ∀ (n : ℕ) (hn : 0 < n) (hnq : ¬ q ∣ n),
        ∃ N : ℕ,
          let nG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩
          u ^ N * nG ∈ MMonoid q hq ∧ u ^ N * nG⁻¹ ∈ MMonoid q hq := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn hnq
        by_cases hn1 : n = 1
        · subst hn1
          have h1G : (⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩ : GPrime q hq) = 1 := by
            ext; simp
          exact ⟨0, by simp [h1G, (MMonoid q hq).one_mem], by simp [h1G, (MMonoid q hq).one_mem]⟩
        by_cases hnp : n.Prime
        · have hnq_ne : n ≠ q := fun h => hnq (h ▸ dvd_refl q)
          by_cases hlt : n < P_bound q
          · obtain ⟨h1, h2⟩ := hu_small n hnp hnq_ne hlt
            exact ⟨1, by simpa using h1, by simpa using h2⟩
          · -- `n ≥ P_bound q`: apply Theorem 1 to get P-witness and I-witness!
            have hge : P_bound q ≤ n := Nat.le_of_not_lt hlt
            obtain ⟨⟨s₁, s₂, hP⟩, ⟨D, m, hI⟩⟩ := theorem1_step hWeil hq hqodd hnp hge
            have hP_k := P_witness_k_bounds hq hP
            have hI_k := I_witness_k_bounds hq hqodd hnp hnq_ne hI
            -- P-witness gives `u ^ N_P * n ∈ M`.
            rcases hP with ⟨hs1_ge, hs1_lt, hs2_ge, hs2_lt, hs1_odd, hs2_odd, hs1_nd, hs2_nd, hPdvd, hPklt⟩
            have hP_full : IsPWitness q n s₁ s₂ :=
              ⟨hs1_ge, hs1_lt, hs2_ge, hs2_lt, hs1_odd, hs2_odd, hs1_nd, hs2_nd, hPdvd, hPklt⟩
            obtain ⟨N1, hN1, _⟩ := ih s₁ hs1_lt (by omega) hs1_nd
            obtain ⟨N2, hN2, _⟩ := ih s₂ hs2_lt (by omega) hs2_nd
            set kP := (q * s₁ * s₂ + 1) / (2 * n)
            obtain ⟨N3, _, hN3⟩ := ih kP hP_k.2.2.1 hP_k.2.1 hP_k.2.2.2.1
            have hs12_odd : Odd (s₁ * s₂) := hP_k.2.2.2.2.1
            have hs12_nd : ¬ q ∣ (s₁ * s₂) := hP_k.2.2.2.2.2
            let gP : GPrime q hq := ⟨qPosUnit (gGen_pos (odd_pos hs12_odd)),
              gGen_mem_GPrime hq hqodd hs12_odd hs12_nd⟩
            have hgP_M : gP ∈ MMonoid q hq :=
              Submonoid.subset_closure (Or.inr ⟨s₁ * s₂, hs12_odd, hs12_nd, rfl⟩)
            have hP_prod : u ^ (N1 + N2 + N3) *
                ⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩ ∈ MMonoid q hq := by
              have hid := lemmaB_P_identity hq hP_full
              have heq : u ^ (N1 + N2 + N3) *
                  (⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩ : GPrime q hq) =
                  gP * (u ^ N1 * ⟨qPosUnit (Nat.cast_pos.mpr (by omega : 0 < s₁)),
                    nat_mem_GPrime hq (by omega) hs1_nd⟩) *
                  (u ^ N2 * ⟨qPosUnit (Nat.cast_pos.mpr (by omega : 0 < s₂)),
                    nat_mem_GPrime hq (by omega) hs2_nd⟩) *
                  (u ^ N3 * (⟨qPosUnit (Nat.cast_pos.mpr hP_k.2.1),
                    nat_mem_GPrime hq hP_k.2.1 hP_k.2.2.2.1⟩)⁻¹) := by
                ext
                simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv, Units.val_mul,
                  Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, qPosUnit_val, gP]
                rw [hid]
                ring
              rw [heq]
              exact (MMonoid q hq).mul_mem
                ((MMonoid q hq).mul_mem ((MMonoid q hq).mul_mem hgP_M hN1) hN2) hN3
            -- I-witness gives `u ^ N_I * n⁻¹ ∈ M`.
            rcases hI with ⟨hD_ge, hD_lt, hm_ge, hm_lt, hIdvd, hIknd⟩
            have hI_full : IsIWitness q n D m := ⟨hD_ge, hD_lt, hm_ge, hm_lt, hIdvd, hIknd⟩
            have hD_nd : ¬ q ∣ D := hI_k.2.2.2.2.1
            have hm_nd : ¬ q ∣ m := hI_k.2.2.2.2.2.1
            obtain ⟨M1, _, hM1⟩ := ih D hD_lt (by omega) hD_nd
            obtain ⟨M2, _, hM2⟩ := ih m hm_lt (by omega) hm_nd
            set kI := (2 * D * m - 1) / (n * q)
            obtain ⟨M3, hM3, _⟩ := ih kI hI_k.2.2.1 hI_k.2.1 hI_k.2.2.2.1
            have hkn_odd : Odd (kI * n) := hI_k.2.2.2.2.2.2.1
            have hkn_nd : ¬ q ∣ (kI * n) := hI_k.2.2.2.2.2.2.2
            let gI : GPrime q hq := ⟨qPosUnit (gGen_pos (odd_pos hkn_odd)),
              gGen_mem_GPrime hq hqodd hkn_odd hkn_nd⟩
            have hgI_M : gI ∈ MMonoid q hq :=
              Submonoid.subset_closure (Or.inr ⟨kI * n, hkn_odd, hkn_nd, rfl⟩)
            have hI_prod : u ^ (M1 + M2 + M3) *
                (⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩ : GPrime q hq)⁻¹ ∈ MMonoid q hq := by
              have hid := lemmaB_I_identity hq hqodd hnp hnq_ne hI_full
              have heq : u ^ (M1 + M2 + M3) *
                  (⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩ : GPrime q hq)⁻¹ =
                  gI * (u ^ M3 * ⟨qPosUnit (Nat.cast_pos.mpr hI_k.2.1),
                    nat_mem_GPrime hq hI_k.2.1 hI_k.2.2.2.1⟩) *
                  (u ^ M1 * (⟨qPosUnit (Nat.cast_pos.mpr (by omega : 0 < D)),
                    nat_mem_GPrime hq (by omega) hD_nd⟩)⁻¹) *
                  (u ^ M2 * (⟨qPosUnit (Nat.cast_pos.mpr (by omega : 0 < m)),
                    nat_mem_GPrime hq (by omega) hm_nd⟩)⁻¹) := by
                ext
                simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv, Units.val_mul,
                  Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, qPosUnit_val, gI]
                rw [hid]
                ring
              rw [heq]
              exact (MMonoid q hq).mul_mem
                ((MMonoid q hq).mul_mem ((MMonoid q hq).mul_mem hgI_M hM3) hM1) hM2
            -- Take common exponent `N = (N1 + N2 + N3) + (M1 + M2 + M3)`.
            refine ⟨(N1 + N2 + N3) + (M1 + M2 + M3), ?_, ?_⟩
            · rw [pow_add, mul_assoc, mul_comm (u ^ (M1 + M2 + M3)), ← mul_assoc]
              exact (MMonoid q hq).mul_mem hP_prod ((MMonoid q hq).pow_mem huM _)
            · rw [pow_add, mul_assoc]
              exact (MMonoid q hq).mul_mem ((MMonoid q hq).pow_mem huM _) hI_prod
        · -- Composite `n`: factor by `minFac`.
          set r := n.minFac
          have hrp : r.Prime := Nat.minFac_prime hn1
          have hrdvd : r ∣ n := Nat.minFac_dvd n
          set m := n / r
          have hrm : r * m = n := Nat.mul_div_cancel' hrdvd
          have hr_lt : r < n := lt_of_le_of_ne (Nat.le_of_dvd hn hrdvd) (fun h => hnp (h ▸ hrp))
          have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hrdvd) hrp.pos
          have hm_lt : m < n := by have := hrp.two_le; nlinarith
          have hrnd : ¬ q ∣ r := fun h => hnq (dvd_trans h hrdvd)
          have hmnd : ¬ q ∣ m := fun h => hnq (dvd_trans h ⟨r, by rw [mul_comm, hrm]⟩)
          obtain ⟨Nr, hNr1, hNr2⟩ := ih r hr_lt hrp.pos hrnd
          obtain ⟨Nm, hNm1, hNm2⟩ := ih m hm_lt hm_pos hmnd
          refine ⟨Nr + Nm, ?_, ?_⟩
          · have heq : u ^ (Nr + Nm) *
                (⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩ : GPrime q hq) =
                (u ^ Nr * ⟨qPosUnit (Nat.cast_pos.mpr hrp.pos), nat_mem_GPrime hq hrp.pos hrnd⟩) *
                (u ^ Nm * ⟨qPosUnit (Nat.cast_pos.mpr hm_pos), nat_mem_GPrime hq hm_pos hmnd⟩) := by
              ext
              simp only [Subgroup.coe_mul, Subgroup.coe_pow, Units.val_mul,
                Units.val_pow_eq_pow_val, qPosUnit_val]
              rw [pow_add, ← hrm]; push_cast; ring
            rw [heq]; exact (MMonoid q hq).mul_mem hNr1 hNm1
          · have heq : u ^ (Nr + Nm) *
                (⟨qPosUnit (Nat.cast_pos.mpr hn), nat_mem_GPrime hq hn hnq⟩ : GPrime q hq)⁻¹ =
                (u ^ Nr * (⟨qPosUnit (Nat.cast_pos.mpr hrp.pos), nat_mem_GPrime hq hrp.pos hrnd⟩)⁻¹) *
                (u ^ Nm * (⟨qPosUnit (Nat.cast_pos.mpr hm_pos), nat_mem_GPrime hq hm_pos hmnd⟩)⁻¹) := by
              ext
              simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv, Units.val_mul,
                Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, qPosUnit_val]
              rw [pow_add, ← hrm]; push_cast; rw [mul_inv]; ring
            rw [heq]; exact (MMonoid q hq).mul_mem hNr2 hNm2
    have hu_unit : ∀ x : GPrime q hq, ∃ N : ℕ, u ^ N * x ∈ MMonoid q hq ∧ u ^ N * x⁻¹ ∈ MMonoid q hq := by
      intro x
      have hx_num_pos : 0 < ((x : ℚˣ) : ℚ).num := Rat.num_pos.mpr x.2.1
      set a := ((x : ℚˣ) : ℚ).num.natAbs
      set b := ((x : ℚˣ) : ℚ).den
      have ha_pos : 0 < a := Int.natAbs_pos.mpr (ne_of_gt hx_num_pos)
      have hb_pos : 0 < b := ((x : ℚˣ) : ℚ).pos
      have haq : ¬ q ∣ a := fun h => x.2.2.1 (Int.natCast_dvd.mpr h)
      have hbq : ¬ q ∣ b := x.2.2.2
      obtain ⟨Na, hNa1, hNa2⟩ := hu_nat a ha_pos haq
      obtain ⟨Nb, hNb1, hNb2⟩ := hu_nat b hb_pos hbq
      set aG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr ha_pos), nat_mem_GPrime hq ha_pos haq⟩
      set bG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr hb_pos), nat_mem_GPrime hq hb_pos hbq⟩
      have hx_eq : x = aG * bG⁻¹ := by
        ext
        have hnum : ((a : ℤ) : ℚ) = (((x : ℚˣ) : ℚ).num : ℚ) := by
          dsimp only [a]; rw [Int.natAbs_of_nonneg (le_of_lt hx_num_pos)]
        change ((x : ℚˣ) : ℚ) = (a : ℚ) * (b : ℚ)⁻¹
        rw [← div_eq_mul_inv, show (a : ℚ) = ((a : ℤ) : ℚ) by norm_cast, hnum, Rat.num_div_den]
      refine ⟨Na + Nb, ?_, ?_⟩
      · have heq : u ^ (Na + Nb) * x = (u ^ Na * aG) * (u ^ Nb * bG⁻¹) := by
          conv_lhs => rw [hx_eq]
          rw [pow_add, mul_mul_mul_comm]
        rw [heq]; exact (MMonoid q hq).mul_mem hNa1 hNb2
      · have heq : u ^ (Na + Nb) * x⁻¹ = (u ^ Na * aG⁻¹) * (u ^ Nb * bG) := by
          conv_lhs => rw [hx_eq]
          rw [mul_inv, inv_inv, pow_add, mul_mul_mul_comm]
        rw [heq]; exact (MMonoid q hq).mul_mem hNa2 hNb1
    -- Step 2: Case B is impossible because the only state is 0.
    have hCaseA : ∃ j : ℕ, 0 < j ∧ u⁻¹ ^ j ∈ MMonoid q hq := by
      by_contra hB
      push Not at hB
      obtain ⟨f, hfpos, hfu⟩ := lemmaS_order_unit_state (GPrime_torsion_free hq) (MMonoid q hq)
        huM hu_unit hB
      have hf_state : IsState q hq hqodd f := (isState_iff_nonneg_on_MMonoid hq hqodd f).mpr hfpos
      have hf0 := hzero f hf_state u
      rw [hf0] at hfu
      norm_num at hfu
    obtain ⟨j, hjpos, hujM⟩ := hCaseA
    -- Hence `MMonoid q hq = ⊤`.
    have hM_all : ∀ x : GPrime q hq, x ∈ MMonoid q hq := by
      intro x
      obtain ⟨N, hNx, _⟩ := hu_unit x
      let i : ℕ := N + 1
      have hrem : N ≤ j * i := by dsimp only [i]; nlinarith
      have hpad : u ^ (j * i) * x ∈ MMonoid q hq := by
        have heq : u ^ (j * i) * x = u ^ (j * i - N) * (u ^ N * x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hrem]
        rw [heq]; exact (MMonoid q hq).mul_mem ((MMonoid q hq).pow_mem huM _) hNx
      have hcancel : (u ^ (j * i) * x) * (u⁻¹ ^ j) ^ i = x := by
        rw [← pow_mul, inv_pow, mul_comm (u ^ (j * i)) x, mul_assoc, mul_inv_cancel, mul_one]
      rw [← hcancel]
      exact (MMonoid q hq).mul_mem hpad ((MMonoid q hq).pow_mem hujM i)
    -- Apply Theorem 2 (finite reduction): `1 ∈ Wq q` and all primes `r < P_bound q` (`r ≠ q`)
    -- lie in `Aset q ∩ Bset q`.
    have h2_mem : (2 : ℚ) ∈ Wq q := by
      let twoG : GPrime q hq := ⟨qPosUnit (by positivity : (0 : ℚ) < (2 : ℕ)),
        nat_mem_GPrime hq (by decide) h2nd⟩
      rcases MMonoid_eq_one_or_mem_Wq hq (hM_all twoG) with h1 | hW
      · have : (2 : ℚ) = 1 := congrArg (fun z : GPrime q hq => ((z : ℚˣ) : ℚ)) h1
        norm_num at this
      · simpa [twoG] using hW
    have h1_mem : (1 : ℚ) ∈ Wq q := by
      have : (1 : ℚ) = (2 : ℚ) * hGen := by unfold hGen; norm_num
      rw [this]; exact (Wq q).mul_mem h2_mem (hGen_mem_Wq q)
    refine (theorem2_finite_reduction hWeil hq hqodd).1.mpr
      ((theorem2_finite_reduction hWeil hq hqodd).2.mpr ⟨h1_mem, fun r _ hrp hrq => ?_⟩)
    have hrnd : ¬ q ∣ r := fun h => hrq ((hrp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
    let rG : GPrime q hq := ⟨qPosUnit (Nat.cast_pos.mpr hrp.pos),
      nat_mem_GPrime hq hrp.pos hrnd⟩
    have hr_ne1 : rG ≠ 1 := by
      intro h
      have : (r : ℚ) = 1 := congrArg (fun z : GPrime q hq => ((z : ℚˣ) : ℚ)) h
      have : r = 1 := by exact_mod_cast this
      exact hrp.ne_one this
    have hrA : (r : ℚ) ∈ Wq q :=
      (MMonoid_eq_one_or_mem_Wq hq (hM_all rG)).resolve_left hr_ne1
    have hrB : ((r : ℚ)⁻¹) ∈ Wq q := by
      have hne : rG⁻¹ ≠ 1 := fun h => hr_ne1 (inv_eq_one.mp h)
      simpa [rG] using (MMonoid_eq_one_or_mem_Wq hq (hM_all rG⁻¹)).resolve_left hne
    exact ⟨⟨hrp.pos, hrA⟩, ⟨hrp.pos, hrB⟩⟩

end CaraianiSemigroup
