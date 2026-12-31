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

/-!
# Caraiani's Weak `qx + 1` Multiplicative Semigroup (`caraiani-multiplicative-large-wq`)

Self-contained Palomar challenge specification for all 40 compared theorems,
core lemmas, and pure-kernel certificates of `CaraianiSemigroup`.
All definitions use library imports only (zero `by` blocks inside definitions or theorem types).
Generated and checked by AI systems.
-/

@[expose] public section

namespace CaraianiSemigroupChallenge

open Finset

/-! ### Core definitions -/

/-- The halving generator `h = 1/2 ∈ ℚ`. -/
def hGen : ℚ := 1 / 2

/-- The one-step ratio generator `g_q(m) = (q * m + 1) / (2 * m) ∈ ℚ`. -/
def gGen (q m : ℕ) : ℚ := ((q : ℚ) * (m : ℚ) + 1) / (2 * (m : ℚ))

/-- The generating set `{1/2} ∪ {g_q(m) | m odd}` of Caraiani's weak `qx + 1` semigroup `W_q`. -/
def WqGenSet (q : ℕ) : Set ℚ :=
  {hGen} ∪ {x : ℚ | ∃ m : ℕ, Odd m ∧ x = gGen q m}

/-- Caraiani's weak `qx + 1` multiplicative semigroup `W_q ⊆ ℚ`. -/
def Wq (q : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqGenSet q)

/-- The positive integer subset `A_q = {n > 0 | n ∈ W_q}`. -/
def Aset (q : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ (n : ℚ) ∈ Wq q}

/-- The unit-fraction denominator subset `B_q = {n > 0 | 1/n ∈ W_q}`. -/
def Bset (q : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ((n : ℚ)⁻¹) ∈ Wq q}

/-- Caraiani's Conjecture 2.1 (Weak `qx + 1` Conjecture): `1/n ∈ W_q` for all `n ≥ 1`. -/
def WeakQxPlusOneConj21 (q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ((n : ℚ)⁻¹) ∈ Wq q

/-- Caraiani's Conjecture 2.2: for all `n ≥ 1`, `n ∈ W_q ↔ ¬ q ∣ n`. -/
def WeakQxPlusOneConj22 (q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ((n : ℚ) ∈ Wq q ↔ ¬ q ∣ n)

/-- The conjectured carrier `{x ∈ ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num}` of `W_q`. -/
def WqTargetSet (q : ℕ) : Set ℚ :=
  {x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num}

/-- A P-witness for a prime `p` with respect to `q`. -/
def IsPWitness (q p s1 s2 : ℕ) : Prop :=
  1 ≤ s1 ∧ s1 < p ∧ 1 ≤ s2 ∧ s2 < p ∧
  Odd s1 ∧ Odd s2 ∧
  ¬ q ∣ s1 ∧ ¬ q ∣ s2 ∧
  (2 * p) ∣ (q * s1 * s2 + 1) ∧
  (q * s1 * s2 + 1) / (2 * p) < p

/-- Existence of a P-witness for `p` with respect to `q`. -/
def HasPWitness (q p : ℕ) : Prop :=
  ∃ s1 s2 : ℕ, IsPWitness q p s1 s2

/-- An I-witness for a prime `p` with respect to `q`. -/
def IsIWitness (q p D m : ℕ) : Prop :=
  1 ≤ D ∧ D < p ∧ 1 ≤ m ∧ m < p ∧
  (p * q) ∣ (2 * D * m - 1) ∧
  ¬ q ∣ ((2 * D * m - 1) / (p * q))

/-- Existence of an I-witness for `p` with respect to `q`. -/
def HasIWitness (q p : ℕ) : Prop :=
  ∃ D m : ℕ, IsIWitness q p D m

/-- Standard additive character `e(x) = exp(2 π i x)`. -/
noncomputable def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- The Fejér weight `w_L(t) = max(0, L - |t|)`. -/
def fejerWeight (L : ℕ) (t : ℤ) : ℕ :=
  if t.natAbs < L then L - t.natAbs else 0

/-- The Dirichlet exponential sum `F_L(θ) = ∑_{a=0}^{L-1} e(a θ)`. -/
noncomputable def fejerDirichlet (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ Finset.range L, eAdd ((a : ℝ) * θ)

/-- The classical Kloosterman sum `K(u, v; p) = ∑_{x ∈ (ZMod p)ˣ} e((u x + v x⁻¹) / p)`. -/
noncomputable def kloostermanSum (p : ℕ) [NeZero p] (u v : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ,
    eAdd (((u * (x : ZMod p) + v * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)).val : ℝ) / (p : ℝ))

/-- Error envelope `E(f₁, f₂)` in the twisted hyperbola lemma. -/
noncomputable def hyperbolaErr (p L₁ L₂ : ℕ) (f₁ f₂ : ℝ) : ℝ :=
  (f₁ * ((p : ℝ) * (L₂ : ℝ) - f₂) + f₂ * ((p : ℝ) * (L₁ : ℝ) - f₁) +
    2 * Real.sqrt (p : ℝ) * ((p : ℝ) * (L₁ : ℝ) - f₁) * ((p : ℝ) * (L₂ : ℝ) - f₂)) /
    (p : ℝ) ^ 2

/-- The sharpened I-step root threshold `R_I^*(q) = ⌊√(32 q⁴)⌋ + ⌊√(64 q³)⌋ + 2`. -/
def R_I_sharp (q : ℕ) : ℕ :=
  Nat.sqrt (32 * q ^ 4) + Nat.sqrt (64 * q ^ 3) + 2

/-- The sharpened Step Theorem threshold `P^*(q) = max((64q + 1)², (R_I^*(q))²)`. -/
def P_sharp (q : ℕ) : ℕ :=
  max ((64 * q + 1) ^ 2) ((R_I_sharp q) ^ 2)

/-- Generating set of Caraiani's augmented semigroup `W_q[B]`. -/
def WqAugGenSet (q B : ℕ) : Set ℚ :=
  WqGenSet q ∪ {((q : ℚ)⁻¹)} ∪
    {x : ℚ | ∃ r : ℕ, r ≤ B ∧ r.Prime ∧ r ≠ q ∧ (x = (r : ℚ) ∨ x = ((r : ℚ)⁻¹))}

/-- Caraiani's augmented multiplicative semigroup `W_q[B] ⊆ ℚ`. -/
def WqAug (q B : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqAugGenSet q B)

/-- `W_q[B]` with `q` adjoined. -/
def WqAugFull (q B : ℕ) : Subsemigroup ℚ :=
  Subsemigroup.closure (WqAugGenSet q B ∪ {(q : ℚ)})

/-- Explicit sharpened witness-range hypothesis on primes `p` with `y < p < P_sharp q`, `p ≠ q`. -/
def WitnessRangeHypSharp (q y : ℕ) : Prop :=
  ∀ p : ℕ, y < p → p < P_sharp q → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p

/-- Explicit sharpened witness-range hypothesis for `q = 17` covering all 336,888 primes in
`(89, 4,822,416)`. The repository's 128-bit C program `paper/certificates/check_witnesses_full.c`
verified this range outside Lean. Lean does not check the computation. -/
def WitnessRangeHypSharp_q17 : Prop := WitnessRangeHypSharp 17 89

/-- Explicit sharpened witness-range hypothesis for `q = 19` covering all 497,058 primes in
`(79, 7,322,436)`. The repository's 128-bit C program `paper/certificates/check_witnesses_full.c`
verified this range outside Lean. Lean does not check the computation. -/
def WitnessRangeHypSharp_q19 : Prop := WitnessRangeHypSharp 19 79

/-- Explicit sharpened witness-range hypothesis for `q = 23` covering all 972,065 primes in
`(229, 15,023,376)`. The repository's 128-bit C program `paper/certificates/check_witnesses_full.c`
verified this range outside Lean. Lean does not check the computation. -/
def WitnessRangeHypSharp_q23 : Prop := WitnessRangeHypSharp 23 229

/-- Explicit sharpened witness-range hypothesis for `q = 29` covering all 2,209,699 primes in
`(503, 36,096,064)`. The repository's 128-bit C program `paper/certificates/check_witnesses_full.c`
verified this range outside Lean. Lean does not check the computation. -/
def WitnessRangeHypSharp_q29 : Prop := WitnessRangeHypSharp 29 503

/-- Explicit sharpened witness-range hypothesis for `q = 31` covering all 2,802,366 primes in
`(599, 46,485,124)`. The repository's 128-bit C program `paper/certificates/check_witnesses_full.c`
verified this range outside Lean. Lean does not check the computation. -/
def WitnessRangeHypSharp_q31 : Prop := WitnessRangeHypSharp 31 599

/-- `ExactExceptionsBelow q Y E`: for every prime `p < Y` with `p ≠ 2` and `p ≠ q`, `p` lacks a
P-witness or an I-witness with respect to `q` exactly when `p ∈ E`. -/
def ExactExceptionsBelow (q Y : ℕ) (E : Finset ℕ) : Prop :=
  ∀ p : ℕ, p < Y → p.Prime → p ≠ 2 → p ≠ q →
    ((¬ HasPWitness q p ∨ ¬ HasIWitness q p) ↔ p ∈ E)

/-! ### Compared Lemmas -/

/-- Lemma 8 (Numerator coprimality): every `x ∈ W_q` is positive and satisfies `q ∤ x.num`. -/
theorem lemma0_numerator_coprime {q : ℕ} (hq : q.Prime) {x : ℚ} (hx : x ∈ Wq q) :
    0 < x ∧ ¬ (q : ℤ) ∣ x.num := by
  sorry

/-- Lemma 9 (P-step and I-step algebraic identities and closure implications). -/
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
  sorry

/-- Lemma 10 (Induction with no look-ahead): for every odd prime `q` and every `y : ℕ`, if `1 ∈ W_q`,
if `r` and `1/r` lie in `W_q` for every prime `r ≤ y` with `r ≠ q`, and if every prime `p > y` with
`p ≠ q` has both a P-witness and an I-witness, then `W_q = WqTargetSet q` and Conjectures 2.1 and
2.2 hold for `q`. -/
theorem lemmaC_induction {q y : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (h1 : (1 : ℚ) ∈ Wq q)
    (hbase : ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q)
    (hstep : ∀ p : ℕ, y < p → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p) :
    (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  sorry

/-- Lemma 11 (Fejér weights, Fourier expansion, Parseval identity, and congruence-class bounds for every modulus `q ≥ 2`). -/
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
          ‖fejerDirichlet L (((c * (j : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ^ 2 ≤ (q : ℝ) ^ 2 / 4)) := by
  sorry

/-- Lemma 12 (Twisted hyperbola count, by Weil's bound for Kloosterman sums, Weil 1948). -/
theorem lemma2_twisted_hyperbola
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
  sorry

/-- Lemma 13 (Elementary composite-modulus Kloosterman identities and `L¹` bounds modulo `q` and `q²`, requiring no external hypothesis). -/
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
        (q : ℝ) ^ 2 * ((q : ℝ) - 1) / Real.sqrt 2) := by
  sorry

/-- Lemma 15 (Abstract order-unit state existence lemma on torsion-free abelian groups). -/
theorem lemmaS_order_unit_state {G : Type*} [CommGroup G]
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (M : Submonoid G) {u : G} (huM : u ∈ M)
    (hunit : ∀ x : G, ∃ N : ℕ, u ^ N * x ∈ M ∧ u ^ N * x⁻¹ ∈ M)
    (hneg : ∀ j : ℕ, 0 < j → u⁻¹ ^ j ∉ M) :
    ∃ f : G →* Multiplicative ℝ,
      (∀ m ∈ M, (0 : ℝ) ≤ Multiplicative.toAdd (f m)) ∧ Multiplicative.toAdd (f u) = 1 := by
  sorry

/-! ### Compared Main Theorems -/

/-- Theorem 1 (Sharpened Step Theorem): for every odd prime `q` and every prime `p ≥ P^*(q)`,
`p` admits both a P-witness and an I-witness (by Weil's bound for Kloosterman sums, Weil 1948). -/
theorem theorem1_step_sharp
    {q p : ℕ} (hq : q.Prime) (hqodd : Odd q) (hp : p.Prime)
    (hp_ge : P_sharp q ≤ p) :
    HasPWitness q p ∧ HasIWitness q p := by
  sorry

/-- Theorem 2 (Sharpened Finite Reduction): for every odd prime `q`, Conjectures 2.1–2.2,
`W_q = WqTargetSet q`, and membership of `1` and `r, 1/r` for primes `r < P^*(q)` (`r ≠ q`)
are equivalent (by Weil's bound for Kloosterman sums, Weil 1948). -/
theorem theorem2_finite_reduction_sharp
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    ((WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔ (Wq q : Set ℚ) = WqTargetSet q) ∧
    ((Wq q : Set ℚ) = WqTargetSet q ↔
      (1 : ℚ) ∈ Wq q ∧
        ∀ r : ℕ, r < P_sharp q → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q) := by
  sorry

/-- Theorem 3 (Caraiani's largeness conjecture at sharpened threshold): for every odd prime `q`
and every `B ≥ P^*(q) - 1`, `W_q[B] = WqTargetSet q` (Caraiani 2010; Weil 1948). -/
theorem theorem3_caraiani_large_Wq_sharp
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_sharp q - 1 ≤ B) :
    (WqAug q B : Set ℚ) = WqTargetSet q := by
  sorry

/-- Theorem 3 companion: adjoining `q` to `W_q[B]` for `B ≥ P^*(q) - 1` generates all positive
rationals `ℚ_{>0}` (Caraiani 2010; Weil 1948). -/
theorem theorem3_caraiani_adjoin_q_sharp
    {q B : ℕ} (hq : q.Prime) (hqodd : Odd q) (hB : P_sharp q - 1 ≤ B) :
    (WqAugFull q B : Set ℚ) = {x : ℚ | 0 < x} := by
  sorry

/-- Theorem 4 (Pure-kernel settlement for `q ∈ {3, 5, 7, 11, 13}`): full characterization
`W_q = WqTargetSet q` and Conjectures 2.1–2.2 for all five odd primes `q ∈ {3, 5, 7, 11, 13}`,
with kernel-verified base and sharpened witness-range certificates covering 240,339 primes
(Applegate–Lagarias 2006; Caraiani 2010; Weil 1948). -/
theorem theorem4_pure_kernel_primes :
    ∀ q ∈ ({3, 5, 7, 11, 13} : Finset ℕ),
      (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  sorry

/-- Theorem 5 (Kernel base-certificate discharge for `q ∈ {17, 19, 23, 29, 31}`): given
the five sharpened witness-range hypotheses below `P^*(q)`,
`W_q = WqTargetSet q` and Conjectures 2.1–2.2 hold for every `q ∈ {17, 19, 23, 29, 31}`
(Caraiani 2010; Weil 1948). -/
theorem theorem5_further_primes_of_witnesses
    (h17 : WitnessRangeHypSharp_q17)
    (h19 : WitnessRangeHypSharp_q19)
    (h23 : WitnessRangeHypSharp_q23)
    (h29 : WitnessRangeHypSharp_q29)
    (h31 : WitnessRangeHypSharp_q31) :
    ∀ q ∈ ({17, 19, 23, 29, 31} : Finset ℕ),
      (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  sorry

/-! ### Compared Pure-Kernel Certificates (`baseCert_q3..q31` and `witnessRange_q3..q13_sharp`) -/

/-- Pure-kernel base certificate for `q = 3` covering `1 ∈ W_3` and primes `r ≤ 31`, `r ≠ 3`. -/
theorem baseCert_q3 :
    (1 : ℚ) ∈ Wq 3 ∧
      ∀ r : ℕ, r ≤ 31 → r.Prime → r ≠ 3 → r ∈ Aset 3 ∧ r ∈ Bset 3 := by
  sorry

/-- Pure-kernel base certificate for `q = 5` covering `1 ∈ W_5` and primes `r ≤ 29`, `r ≠ 5`. -/
theorem baseCert_q5 :
    (1 : ℚ) ∈ Wq 5 ∧
      ∀ r : ℕ, r ≤ 29 → r.Prime → r ≠ 5 → r ∈ Aset 5 ∧ r ∈ Bset 5 := by
  sorry

/-- Pure-kernel base certificate for `q = 7` covering `1 ∈ W_7` and primes `r ≤ 61`, `r ≠ 7`. -/
theorem baseCert_q7 :
    (1 : ℚ) ∈ Wq 7 ∧
      ∀ r : ℕ, r ≤ 61 → r.Prime → r ≠ 7 → r ∈ Aset 7 ∧ r ∈ Bset 7 := by
  sorry

/-- Pure-kernel base certificate for `q = 11` covering `1 ∈ W_11` and primes `r ≤ 43`, `r ≠ 11`. -/
theorem baseCert_q11 :
    (1 : ℚ) ∈ Wq 11 ∧
      ∀ r : ℕ, r ≤ 43 → r.Prime → r ≠ 11 → r ∈ Aset 11 ∧ r ∈ Bset 11 := by
  sorry

/-- Pure-kernel base certificate for `q = 13` covering `1 ∈ W_13` and primes `r ≤ 71`, `r ≠ 13`. -/
theorem baseCert_q13 :
    (1 : ℚ) ∈ Wq 13 ∧
      ∀ r : ℕ, r ≤ 71 → r.Prime → r ≠ 13 → r ∈ Aset 13 ∧ r ∈ Bset 13 := by
  sorry

/-- Pure-kernel base certificate for `q = 17` covering `1 ∈ W_17` and primes `r ≤ 89`, `r ≠ 17`. -/
theorem baseCert_q17 :
    (1 : ℚ) ∈ Wq 17 ∧
      ∀ r : ℕ, r ≤ 89 → r.Prime → r ≠ 17 → r ∈ Aset 17 ∧ r ∈ Bset 17 := by
  sorry

/-- Pure-kernel base certificate for `q = 19` covering `1 ∈ W_19` and primes `r ≤ 79`, `r ≠ 19`. -/
theorem baseCert_q19 :
    (1 : ℚ) ∈ Wq 19 ∧
      ∀ r : ℕ, r ≤ 79 → r.Prime → r ≠ 19 → r ∈ Aset 19 ∧ r ∈ Bset 19 := by
  sorry

/-- Pure-kernel base certificate for `q = 23` covering `1 ∈ W_23` and primes `r ≤ 229`, `r ≠ 23`. -/
theorem baseCert_q23 :
    (1 : ℚ) ∈ Wq 23 ∧
      ∀ r : ℕ, r ≤ 229 → r.Prime → r ≠ 23 → r ∈ Aset 23 ∧ r ∈ Bset 23 := by
  sorry

/-- Pure-kernel base certificate for `q = 29` covering `1 ∈ W_29` and primes `r ≤ 503`, `r ≠ 29`. -/
theorem baseCert_q29 :
    (1 : ℚ) ∈ Wq 29 ∧
      ∀ r : ℕ, r ≤ 503 → r.Prime → r ≠ 29 → r ∈ Aset 29 ∧ r ∈ Bset 29 := by
  sorry

/-- Pure-kernel base certificate for `q = 31` covering `1 ∈ W_31` and primes `r ≤ 599`, `r ≠ 31`. -/
theorem baseCert_q31 :
    (1 : ℚ) ∈ Wq 31 ∧
      ∀ r : ℕ, r ≤ 599 → r.Prime → r ≠ 31 → r ∈ Aset 31 ∧ r ∈ Bset 31 := by
  sorry

/-- Pure-kernel witness-range certificate for `q = 3` covering all 3,934 primes in `(31, 37249)`. -/
theorem witnessRange_q3_sharp : WitnessRangeHypSharp 3 31 := by
  sorry

/-- Pure-kernel witness-range certificate for `q = 5` covering all 9,845 primes in `(29, 103041)`. -/
theorem witnessRange_q5_sharp : WitnessRangeHypSharp 5 29 := by
  sorry

/-- Pure-kernel witness-range certificate for `q = 7` covering all 18,090 primes in `(61, 201601)`. -/
theorem witnessRange_q7_sharp : WitnessRangeHypSharp 7 61 := by
  sorry

/-- Pure-kernel witness-range certificate for `q = 11` covering all 75,222 primes in `(43, 954529)`. -/
theorem witnessRange_q11_sharp : WitnessRangeHypSharp 11 43 := by
  sorry

/-- Pure-kernel witness-range certificate for `q = 13` covering all 133,248 primes in `(71, 1774224)`. -/
theorem witnessRange_q13_sharp : WitnessRangeHypSharp 13 71 := by
  sorry

/-! ### Compared Exception Lists (Table 1) -/

/-- Proposition 16(b) for `q = 3` (Table 1): the primes `p < P^*(3) = 37,249` with `p ≠ 2` and
`p ≠ 3` that lack a P-witness or an I-witness are exactly 5, 7, 11, 13, 23 and 31. -/
theorem table1_q3 :
    ExactExceptionsBelow 3 (P_sharp 3)
      {5, 7, 11, 13, 23, 31} := by
  sorry

/-- Proposition 16(b) for `q = 5` (Table 1): the primes `p < P^*(5) = 103,041` with `p ≠ 2` and
`p ≠ 5` that lack a P-witness or an I-witness are exactly 3, 7, 11, 13, 23 and 29. -/
theorem table1_q5 :
    ExactExceptionsBelow 5 (P_sharp 5)
      {3, 7, 11, 13, 23, 29} := by
  sorry

/-- Proposition 16(b) for `q = 7` (Table 1): the primes `p < P^*(7) = 201,601` with `p ≠ 2` and
`p ≠ 7` that lack a P-witness or an I-witness are exactly 3, 5, 11, 13, 17, 19, 31, 43, 59 and 61.
-/
theorem table1_q7 :
    ExactExceptionsBelow 7 (P_sharp 7)
      {3, 5, 11, 13, 17, 19, 31, 43, 59, 61} := by
  sorry

/-- Proposition 16(b) for `q = 11` (Table 1): the primes `p < P^*(11) = 954,529` with `p ≠ 2` and
`p ≠ 11` that lack a P-witness or an I-witness are exactly 3, 5, 7, 17, 19, 41 and 43. -/
theorem table1_q11 :
    ExactExceptionsBelow 11 (P_sharp 11)
      {3, 5, 7, 17, 19, 41, 43} := by
  sorry

/-- Proposition 16(b) for `q = 13` (Table 1): the primes `p < P^*(13) = 1,774,224` with `p ≠ 2` and
`p ≠ 13` that lack a P-witness or an I-witness are exactly 3, 5, 7, 17, 19, 31, 37 and 71. -/
theorem table1_q13 :
    ExactExceptionsBelow 13 (P_sharp 13)
      {3, 5, 7, 17, 19, 31, 37, 71} := by
  sorry

/-- Table 1 for `q = 17`, below the witness range: the primes `p ≤ 89` with `p ≠ 2` and `p ≠ 17`
that lack a P-witness or an I-witness are exactly 3, 5, 7, 11, 13, 19, 31, 41, 43, 61, 73 and 89.
That no prime `p` with `89 < p < P^*(17)` lacks one is the hypothesis `WitnessRangeHypSharp_q17`,
not this theorem. -/
theorem table1_q17 :
    ExactExceptionsBelow 17 90
      {3, 5, 7, 11, 13, 19, 31, 41, 43, 61, 73, 89} := by
  sorry

/-- Table 1 for `q = 19`, below the witness range: the primes `p ≤ 79` with `p ≠ 2` and `p ≠ 19`
that lack a P-witness or an I-witness are exactly 3, 5, 7, 11, 13, 17, 23, 31, 43, 47, 71 and 79.
That no prime `p` with `79 < p < P^*(19)` lacks one is the hypothesis `WitnessRangeHypSharp_q19`,
not this theorem. -/
theorem table1_q19 :
    ExactExceptionsBelow 19 80
      {3, 5, 7, 11, 13, 17, 23, 31, 43, 47, 71, 79} := by
  sorry

/-- Table 1 for `q = 23`, below the witness range: the primes `p ≤ 229` with `p ≠ 2` and `p ≠ 23`
that lack a P-witness or an I-witness are exactly 3, 5, 7, 11, 13, 17, 19, 29, 37, 41, 43, 47, 53,
59, 67, 83, 109, 151 and 229. That no prime `p` with `229 < p < P^*(23)` lacks one is the hypothesis
`WitnessRangeHypSharp_q23`, not this theorem. -/
theorem table1_q23 :
    ExactExceptionsBelow 23 230
      {3, 5, 7, 11, 13, 17, 19, 29, 37, 41, 43, 47, 53, 59, 67, 83, 109, 151, 229} := by
  sorry

/-- Table 1 for `q = 29`, below the witness range: the primes `p ≤ 503` with `p ≠ 2` and `p ≠ 29`
that lack a P-witness or an I-witness are exactly 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 43, 53, 59,
71, 73, 79, 83, 101, 113, 149, 163, 167, 191, 193, 197 and 503. That no prime `p` with
`503 < p < P^*(29)` lacks one is the hypothesis `WitnessRangeHypSharp_q29`, not this theorem. -/
theorem table1_q29 :
    ExactExceptionsBelow 29 504
      {3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 43, 53, 59, 71, 73, 79, 83, 101, 113, 149, 163, 167,
        191, 193, 197, 503} := by
  sorry

/-- Table 1 for `q = 31`, below the witness range: the primes `p ≤ 599` with `p ≠ 2` and `p ≠ 31`
that lack a P-witness or an I-witness are exactly 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 53,
67, 71, 73, 103, 127, 131 and 599. That no prime `p` with `599 < p < P^*(31)` lacks one is the
hypothesis `WitnessRangeHypSharp_q31`, not this theorem. -/
theorem table1_q31 :
    ExactExceptionsBelow 31 600
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 53, 67, 71, 73, 103, 127, 131, 599} := by
  sorry

/-! ### Duality and Group-Generation Definitions & Theorems (Proposition 14 and Theorem 6) -/

/-- The set `G'_q` of positive rationals with neither reduced numerator nor reduced denominator
divisible by `q`. -/
def GPrimeSet (q : ℕ) : Set ℚ :=
  {x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num ∧ ¬ q ∣ x.den}

/-- A state on `G'_q` represented as a function `f : ℚ → ℝ` that is additive on `G'_q`
with `f(2) ≤ 0` and `f(2m) ≤ f(qm + 1)` for every positive odd `m` with `q ∤ m`. -/
def IsStateFn (q : ℕ) (f : ℚ → ℝ) : Prop :=
  (∀ x ∈ GPrimeSet q, ∀ y ∈ GPrimeSet q, f (x * y) = f x + f y) ∧
  f 2 ≤ 0 ∧
  ∀ m : ℕ, Odd m → ¬ q ∣ m → f ((2 * m : ℕ) : ℚ) ≤ f ((q * m + 1 : ℕ) : ℚ)

/-- Published literature hypothesis `(EK)`: Theorem 2 of P. D. T. A. Elliott and J. Kish,
*Harmonic analysis on the positive rationals. Determination of the group generated by the ratios
`(an+b)/(An+B)`*, Mathematika 63 (2017), no. 3, 919–943 (as restated in arXiv:1906.10060v2, p. 1,
published in Ramanujan J. 61 (2023), 237–250), restricted to unit-circle completely multiplicative functions. -/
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

/-- Proposition 14 (The group generated): assuming `(EK)`, for every odd prime `q`, the
generators of `W_q` prime to `q` generate `G'_q`, and all generators of `W_q` generate `ℚ_{>0}`. -/
theorem proposition9_group_generated (hEK : ElliottKishThm2) {q : ℕ}
    (hq : q.Prime) (hqodd : Odd q) :
    (∀ u : ℚˣ, (u : ℚ) ∈ GPrimeSet q ↔
      u ∈ Subgroup.closure
        {v : ℚˣ | (v : ℚ) = hGen ∨ ∃ m : ℕ, Odd m ∧ ¬ q ∣ m ∧ (v : ℚ) = gGen q m}) ∧
    (∀ u : ℚˣ, (0 : ℚ) < (u : ℚ) ↔
      u ∈ Subgroup.closure {v : ℚˣ | (v : ℚ) ∈ WqGenSet q}) := by
  sorry

/-- Theorem 6 (Duality): assuming `(EK)`, for every odd prime `q`, Conjectures 2.1
and 2.2 hold for `q` if and only if every state on `G'_q` vanishes identically. -/
theorem theorem10_duality (hEK : ElliottKishThm2)
    {q : ℕ} (hq : q.Prime) (hqodd : Odd q) :
    (WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔
      ∀ f : ℚ → ℝ, IsStateFn q f → ∀ x ∈ GPrimeSet q, f x = 0 := by
  sorry

end CaraianiSemigroupChallenge
