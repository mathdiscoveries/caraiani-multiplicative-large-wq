/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import CaraianiSemigroup

/-!
# Solution Module for `caraiani-multiplicative-large-wq`

Discharges all 30 compared theorems in `Challenge.lean` via the pure-kernel `CaraianiSemigroup`
library (55 submodules, 262 of 262 public declarations verified in `CaraianiSemigroup/Verify.lean`;
zero `sorry`, zero `native_decide`, standard Lean 4 axioms only).
-/

@[expose] public section

namespace CaraianiSemigroupChallenge

open Finset

/-! ### Core definitions (identical to `Challenge.lean`) -/

def hGen : ℚ := 1 / 2

def gGen (q m : ℕ) : ℚ := ((q : ℚ) * (m : ℚ) + 1) / (2 * (m : ℚ))

def WqGenSet (q : ℕ) : Set ℚ :=
  {hGen} ∪ {x : ℚ | ∃ m : ℕ, Odd m ∧ x = gGen q m}

def Wq (q : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqGenSet q)

def Aset (q : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ (n : ℚ) ∈ Wq q}

def Bset (q : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ((n : ℚ)⁻¹) ∈ Wq q}

def WeakQxPlusOneConj21 (q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ((n : ℚ)⁻¹) ∈ Wq q

def WeakQxPlusOneConj22 (q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ((n : ℚ) ∈ Wq q ↔ ¬ q ∣ n)

def WqTargetSet (q : ℕ) : Set ℚ :=
  {x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num}

def IsPWitness (q p s1 s2 : ℕ) : Prop :=
  1 ≤ s1 ∧ s1 < p ∧ 1 ≤ s2 ∧ s2 < p ∧
  Odd s1 ∧ Odd s2 ∧
  ¬ q ∣ s1 ∧ ¬ q ∣ s2 ∧
  (2 * p) ∣ (q * s1 * s2 + 1) ∧
  (q * s1 * s2 + 1) / (2 * p) < p

def HasPWitness (q p : ℕ) : Prop :=
  ∃ s1 s2 : ℕ, IsPWitness q p s1 s2

def IsIWitness (q p D m : ℕ) : Prop :=
  1 ≤ D ∧ D < p ∧ 1 ≤ m ∧ m < p ∧
  (p * q) ∣ (2 * D * m - 1) ∧
  ¬ q ∣ ((2 * D * m - 1) / (p * q))

def HasIWitness (q p : ℕ) : Prop :=
  ∃ D m : ℕ, IsIWitness q p D m

noncomputable def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

def fejerWeight (L : ℕ) (t : ℤ) : ℕ :=
  if t.natAbs < L then L - t.natAbs else 0

noncomputable def fejerDirichlet (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ Finset.range L, eAdd ((a : ℝ) * θ)

noncomputable def kloostermanSum (p : ℕ) [NeZero p] (u v : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ,
    eAdd (((u * (x : ZMod p) + v * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)).val : ℝ) / (p : ℝ))

noncomputable def hyperbolaErr (p L₁ L₂ : ℕ) (f₁ f₂ : ℝ) : ℝ :=
  (f₁ * ((p : ℝ) * (L₂ : ℝ) - f₂) + f₂ * ((p : ℝ) * (L₁ : ℝ) - f₁) +
    2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L₁ : ℝ) - f₁) * ((p : ℝ) * (L₂ : ℝ) - f₂)) /
    (p : ℝ) ^ 2

def WeilKloostermanBound : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 2 →
    ∀ (u v : ZMod p), u ≠ 0 → v ≠ 0 →
      ‖kloostermanSum p u v‖ ≤ 2 * Real.sqrt (p : ℝ)

def R_I_sharp (q : ℕ) : ℕ :=
  Nat.sqrt (32 * q ^ 4) + Nat.sqrt (64 * q ^ 3) + 2

def P_sharp (q : ℕ) : ℕ :=
  max ((64 * q + 1) ^ 2) ((R_I_sharp q) ^ 2)

def WqAugGenSet (q B : ℕ) : Set ℚ :=
  WqGenSet q ∪ {((q : ℚ)⁻¹)} ∪
    {x : ℚ | ∃ r : ℕ, r ≤ B ∧ r.Prime ∧ r ≠ q ∧ (x = (r : ℚ) ∨ x = ((r : ℚ)⁻¹))}

def WqAug (q B : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqAugGenSet q B)

def WqAugFull (q B : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqAugGenSet q B ∪ {(q : ℚ)})

def WitnessRangeHypSharp (q y : ℕ) : Prop :=
  ∀ p : ℕ, y < p → p < P_sharp q → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p

/-! ### Compared Lemmas (discharged via `CaraianiSemigroup`) -/

theorem lemma0_numerator_coprime {q : ℕ} (hq : q.Prime) {x : ℚ} (hx : x ∈ Wq q) :
    0 < x ∧ ¬ (q : ℤ) ∣ x.num :=
  CaraianiSemigroup.lemma0_numerator_coprime hq hx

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
      (k ∈ Aset q → D ∈ Bset q → m ∈ Bset q → p ∈ Bset q)) :=
  CaraianiSemigroup.lemmaB_steps_full hq hqodd hp hpq

theorem lemmaC_induction {q y : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (h1 : (1 : ℚ) ∈ Wq q)
    (hbase : ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q)
    (hstep : ∀ p : ℕ, y < p → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p) :
    (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q :=
  CaraianiSemigroup.lemmaC_induction hq hqodd h1 hbase hstep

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
  CaraianiSemigroup.lemma1_fejer_all L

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
      hyperbolaErr p L₁ L₂ ‖z₁‖ ‖z₂‖ :=
  CaraianiSemigroup.lemma2_twisted_hyperbola hWeil hp hp2 hL₁ hL₂ hc ha₁ ha₂ α₁ α₂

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
      ZMod.castHom (⟨q, sq q⟩ : q ∣ q ^ 2) (ZMod q) a = 0 →
      ZMod.castHom (⟨q, sq q⟩ : q ∣ q ^ 2) (ZMod q) b ≠ 0 →
      kloostermanSum (q ^ 2) a b = 0) ∧
    (∀ a b : ZMod (q ^ 2),
      ZMod.castHom (⟨q, sq q⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0 →
      ZMod.castHom (⟨q, sq q⟩ : q ∣ q ^ 2) (ZMod q) b = 0 →
      kloostermanSum (q ^ 2) a b = 0) ∧
    (∀ a : ZMod (q ^ 2),
      ZMod.castHom (⟨q, sq q⟩ : q ∣ q ^ 2) (ZMod q) a ≠ 0 →
      ∑ b ∈ (Finset.univ : Finset (ZMod (q ^ 2))).filter
          (fun b => ZMod.castHom (⟨q, sq q⟩ : q ∣ q ^ 2) (ZMod q) b ≠ 0),
        ‖kloostermanSum (q ^ 2) a b‖ ≤
        (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) :=
  CaraianiSemigroup.lemma_composite_kloosterman_l1 hq hqodd

theorem lemmaS_order_unit_state {G : Type*} [CommGroup G]
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (M : Submonoid G) {u : G} (huM : u ∈ M)
    (hunit : ∀ x : G, ∃ N : ℕ, u ^ N * x ∈ M ∧ u ^ N * x⁻¹ ∈ M)
    (hneg : ∀ j : ℕ, 0 < j → u⁻¹ ^ j ∉ M) :
    ∃ f : G →* Multiplicative ℝ,
      (∀ m ∈ M, (0 : ℝ) ≤ Multiplicative.toAdd (f m)) ∧ Multiplicative.toAdd (f u) = 1 :=
  CaraianiSemigroup.lemmaS_order_unit_state htf M huM hunit hneg

/-! ### Compared Main Theorems (discharged via `CaraianiSemigroup`) -/

theorem theorem1_step_sharp (hWeil : WeilKloostermanBound)
    {q p : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (hp_ge : P_sharp q ≤ p) :
    HasPWitness q p ∧ HasIWitness q p :=
  CaraianiSemigroup.theorem1_step_sharp hWeil hq hqodd hp hp_ge

theorem theorem2_finite_reduction_sharp (hWeil : WeilKloostermanBound)
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    ((WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔ (Wq q : Set ℚ) = WqTargetSet q) ∧
    ((Wq q : Set ℚ) = WqTargetSet q ↔
      (1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_sharp q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q) :=
  CaraianiSemigroup.theorem2_finite_reduction_sharp hWeil hq hqodd

theorem theorem3_caraiani_large_Wq_sharp (hWeil : WeilKloostermanBound)
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_sharp q - 1 ≤ B) :
    (WqAug q B : Set ℚ) = WqTargetSet q :=
  CaraianiSemigroup.theorem3_caraiani_large_Wq_sharp hWeil hq hqodd hB

theorem theorem3_caraiani_adjoin_q_sharp (hWeil : WeilKloostermanBound)
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_sharp q - 1 ≤ B) :
    (WqAugFull q B : Set ℚ) = {x : ℚ | 0 < x} :=
  CaraianiSemigroup.theorem3_caraiani_adjoin_q_sharp hWeil hq hqodd hB

theorem theorem4_pure_kernel_primes (hWeil : WeilKloostermanBound) :
    ∀ q ∈ ({3, 5, 7, 11, 13} : Finset ℕ),
      (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q :=
  CaraianiSemigroup.theorem4_pure_kernel_primes hWeil

theorem theorem5_further_primes_of_witnesses (hWeil : WeilKloostermanBound)
    (h17 : WitnessRangeHypSharp 17 89)
    (h19 : WitnessRangeHypSharp 19 79)
    (h23 : WitnessRangeHypSharp 23 229)
    (h29 : WitnessRangeHypSharp 29 503)
    (h31 : WitnessRangeHypSharp 31 599) :
    ∀ q ∈ ({17, 19, 23, 29, 31} : Finset ℕ),
      (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q :=
  CaraianiSemigroup.theorem5_further_primes_of_witnesses hWeil h17 h19 h23 h29 h31

/-! ### Compared Pure-Kernel Certificates (discharged via `CaraianiSemigroup`) -/

theorem baseCert_q3 :
    (1 : ℚ) ∈ Wq 3 ∧
      ∀ r : ℕ, r ≤ 31 → r.Prime → r ≠ 3 → r ∈ Aset 3 ∧ r ∈ Bset 3 :=
  CaraianiSemigroup.baseCert_q3

theorem baseCert_q5 :
    (1 : ℚ) ∈ Wq 5 ∧
      ∀ r : ℕ, r ≤ 29 → r.Prime → r ≠ 5 → r ∈ Aset 5 ∧ r ∈ Bset 5 :=
  CaraianiSemigroup.baseCert_q5

theorem baseCert_q7 :
    (1 : ℚ) ∈ Wq 7 ∧
      ∀ r : ℕ, r ≤ 61 → r.Prime → r ≠ 7 → r ∈ Aset 7 ∧ r ∈ Bset 7 :=
  CaraianiSemigroup.baseCert_q7

theorem baseCert_q11 :
    (1 : ℚ) ∈ Wq 11 ∧
      ∀ r : ℕ, r ≤ 43 → r.Prime → r ≠ 11 → r ∈ Aset 11 ∧ r ∈ Bset 11 :=
  CaraianiSemigroup.baseCert_q11

theorem baseCert_q13 :
    (1 : ℚ) ∈ Wq 13 ∧
      ∀ r : ℕ, r ≤ 71 → r.Prime → r ≠ 13 → r ∈ Aset 13 ∧ r ∈ Bset 13 :=
  CaraianiSemigroup.baseCert_q13

theorem baseCert_q17 :
    (1 : ℚ) ∈ Wq 17 ∧
      ∀ r : ℕ, r ≤ 89 → r.Prime → r ≠ 17 → r ∈ Aset 17 ∧ r ∈ Bset 17 :=
  CaraianiSemigroup.baseCert_q17

theorem baseCert_q19 :
    (1 : ℚ) ∈ Wq 19 ∧
      ∀ r : ℕ, r ≤ 79 → r.Prime → r ≠ 19 → r ∈ Aset 19 ∧ r ∈ Bset 19 :=
  CaraianiSemigroup.baseCert_q19

theorem baseCert_q23 :
    (1 : ℚ) ∈ Wq 23 ∧
      ∀ r : ℕ, r ≤ 229 → r.Prime → r ≠ 23 → r ∈ Aset 23 ∧ r ∈ Bset 23 :=
  CaraianiSemigroup.baseCert_q23

theorem baseCert_q29 :
    (1 : ℚ) ∈ Wq 29 ∧
      ∀ r : ℕ, r ≤ 503 → r.Prime → r ≠ 29 → r ∈ Aset 29 ∧ r ∈ Bset 29 :=
  CaraianiSemigroup.baseCert_q29

theorem baseCert_q31 :
    (1 : ℚ) ∈ Wq 31 ∧
      ∀ r : ℕ, r ≤ 599 → r.Prime → r ≠ 31 → r ∈ Aset 31 ∧ r ∈ Bset 31 :=
  CaraianiSemigroup.baseCert_q31

theorem witnessRange_q3_sharp : WitnessRangeHypSharp 3 31 :=
  CaraianiSemigroup.witnessRange_q3_sharp

theorem witnessRange_q5_sharp : WitnessRangeHypSharp 5 29 :=
  CaraianiSemigroup.witnessRange_q5_sharp

theorem witnessRange_q7_sharp : WitnessRangeHypSharp 7 61 :=
  CaraianiSemigroup.witnessRange_q7_sharp

theorem witnessRange_q11_sharp : WitnessRangeHypSharp 11 43 :=
  CaraianiSemigroup.witnessRange_q11_sharp

theorem witnessRange_q13_sharp : WitnessRangeHypSharp 13 71 :=
  CaraianiSemigroup.witnessRange_q13_sharp

/-! ### Duality and Group-Generation Definitions & Theorems (identical to `Challenge.lean`) -/

def GPrimeSet (q : ℕ) : Set ℚ :=
  {x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num ∧ ¬ q ∣ x.den}

def IsStateFn (q : ℕ) (f : ℚ → ℝ) : Prop :=
  (∀ x ∈ GPrimeSet q, ∀ y ∈ GPrimeSet q, f (x * y) = f x + f y) ∧
  f 2 ≤ 0 ∧
  ∀ m : ℕ, Odd m → ¬ q ∣ m → f ((2 * m : ℕ) : ℚ) ≤ f ((q * m + 1 : ℕ) : ℚ)

def ElliottKishThm2 : Prop :=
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

theorem proposition9_group_generated (hEK : ElliottKishThm2) {q : ℕ}
    (hq : q.Prime) (hqodd : Odd q) :
    (∀ u : ℚˣ, (u : ℚ) ∈ GPrimeSet q ↔
      u ∈ Subgroup.closure
        {v : ℚˣ | (v : ℚ) = hGen ∨ ∃ m : ℕ, Odd m ∧ ¬ q ∣ m ∧ (v : ℚ) = gGen q m}) ∧
    (∀ u : ℚˣ, (0 : ℚ) < (u : ℚ) ↔
      u ∈ Subgroup.closure {v : ℚˣ | (v : ℚ) ∈ WqGenSet q}) := by
  have h := CaraianiSemigroup.proposition9_group_generated hEK hq hqodd
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have hmem : u ∈ CaraianiSemigroup.GammaPrime q ↔ u ∈ CaraianiSemigroup.GPrime q hq := by
      rw [h.1]
    exact hmem.symm
  · have hmem : u ∈ CaraianiSemigroup.GammaFull q ↔ u ∈ CaraianiSemigroup.QPos := by
      rw [h.2]
    exact hmem.symm

theorem theorem10_duality (hWeil : WeilKloostermanBound) (hEK : ElliottKishThm2)
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    (WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔
      ∀ f : ℚ → ℝ, IsStateFn q f → ∀ x ∈ GPrimeSet q, f x = 0 := by
  have hmain := CaraianiSemigroup.theorem10_duality hWeil hEK hq hqodd
  refine hmain.trans ⟨fun hzero f hf x hx => ?_, fun hzero f hf x => ?_⟩
  · have hone_mem : (1 : ℚ) ∈ GPrimeSet q :=
      (CaraianiSemigroup.GPrime q hq).one_mem
    have hf1 : f 1 = 0 := by
      have h11 := hf.1 1 hone_mem 1 hone_mem
      rw [one_mul] at h11
      have h0 : f 1 + f 1 = 0 + f 1 := by rw [zero_add]; exact h11.symm
      exact add_right_cancel h0
    let g : CaraianiSemigroup.GPrime q hq →* Multiplicative ℝ :=
      { toFun := fun u => Multiplicative.ofAdd (f ((u : ℚˣ) : ℚ))
        map_one' := by
          change Multiplicative.ofAdd (f 1) = Multiplicative.ofAdd 0
          rw [hf1]
        map_mul' := fun a b => by
          change Multiplicative.ofAdd (f (((a : ℚˣ) : ℚ) * ((b : ℚˣ) : ℚ))) =
            Multiplicative.ofAdd (f ((a : ℚˣ) : ℚ) + f ((b : ℚˣ) : ℚ))
          rw [hf.1 _ a.2 _ b.2] }
    have hgState : CaraianiSemigroup.IsState q hq hqodd g := by
      rw [CaraianiSemigroup.isState_iff_ineq hq hqodd g]
      refine ⟨?_, fun m hm hmq => ?_⟩
      · simpa [g, CaraianiSemigroup.qPosUnit] using hf.2.1
      · simpa [g, CaraianiSemigroup.qPosUnit] using hf.2.2 m hm hmq
    let u : CaraianiSemigroup.GPrime q hq := ⟨Units.mk0 x (ne_of_gt hx.1), hx⟩
    have hgu := hzero g hgState u
    simpa [g, u] using hgu
  · classical
    let f' : ℚ → ℝ := fun y =>
      if hy : y ∈ GPrimeSet q then
        Multiplicative.toAdd (f ⟨Units.mk0 y (ne_of_gt hy.1), hy⟩)
      else 0
    have hf_eval : ∀ (u : CaraianiSemigroup.GPrime q hq),
        f' ((u : ℚˣ) : ℚ) = Multiplicative.toAdd (f u) := by
      intro u
      have hu : ((u : ℚˣ) : ℚ) ∈ GPrimeSet q := u.2
      simp only [f', hu, ↓reduceDIte]
      have heq : (⟨Units.mk0 ((u : ℚˣ) : ℚ) (ne_of_gt hu.1), hu⟩ : CaraianiSemigroup.GPrime q hq) = u :=
        Subtype.ext (Units.ext rfl)
      rw [heq]
    have hf'State : IsStateFn q f' := by
      have hineq := (CaraianiSemigroup.isState_iff_ineq hq hqodd f).mp hf
      refine ⟨fun a ha b hb => ?_, ?_, fun m hm hmq => ?_⟩
      · let ua : CaraianiSemigroup.GPrime q hq := ⟨Units.mk0 a (ne_of_gt ha.1), ha⟩
        let ub : CaraianiSemigroup.GPrime q hq := ⟨Units.mk0 b (ne_of_gt hb.1), hb⟩
        have hmul_val : (((ua * ub : CaraianiSemigroup.GPrime q hq) : ℚˣ) : ℚ) = a * b := rfl
        rw [← hmul_val, hf_eval (ua * ub), map_mul, toAdd_mul, ← hf_eval ua, ← hf_eval ub]
        rfl
      · let u2 : CaraianiSemigroup.GPrime q hq :=
          ⟨CaraianiSemigroup.qPosUnit (by positivity : (0 : ℚ) < (2 : ℕ)),
            CaraianiSemigroup.nat_mem_GPrime hq (by decide) (by
              intro h; have := Nat.le_of_dvd (by decide) h
              have := CaraianiSemigroup.odd_prime_ge_three hq hqodd; omega)⟩
        have hu2 : ((u2 : ℚˣ) : ℚ) = (2 : ℚ) := by
          change ((2 : ℕ) : ℚ) = (2 : ℚ)
          exact Nat.cast_ofNat
        rw [← hu2, hf_eval u2]
        exact hineq.1
      · let u2m : CaraianiSemigroup.GPrime q hq :=
          ⟨CaraianiSemigroup.qPosUnit (by have := CaraianiSemigroup.odd_pos hm; positivity : (0 : ℚ) < ((2 * m : ℕ) : ℚ)),
            CaraianiSemigroup.nat_mem_GPrime hq (by have := CaraianiSemigroup.odd_pos hm; positivity) (fun h => by
              rcases hq.dvd_mul.mp h with h2 | h'
              · have := Nat.le_of_dvd (by decide) h2
                have := CaraianiSemigroup.odd_prime_ge_three hq hqodd; omega
              · exact hmq h')⟩
        let uqm : CaraianiSemigroup.GPrime q hq :=
          ⟨CaraianiSemigroup.qPosUnit (by positivity : (0 : ℚ) < ((q * m + 1 : ℕ) : ℚ)),
            CaraianiSemigroup.nat_mem_GPrime hq (by positivity) (fun h =>
              hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q m)).mp h))⟩
        have hu2m : ((u2m : ℚˣ) : ℚ) = ((2 * m : ℕ) : ℚ) := rfl
        have huqm : ((uqm : ℚˣ) : ℚ) = ((q * m + 1 : ℕ) : ℚ) := rfl
        rw [← hu2m, ← huqm, hf_eval u2m, hf_eval uqm]
        exact hineq.2 m hm hmq
    have hfx := hzero f' hf'State ((x : ℚˣ) : ℚ) x.2
    rw [hf_eval x] at hfx
    exact hfx

end CaraianiSemigroupChallenge
