/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.ConcreteCases

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-!
# Exact Small-Prime Exception Lists (Table 1, Proposition 16(b))

For each `q ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}` this module proves in the pure kernel which
primes `p ≤ y(q)` with `p ≠ 2` and `p ≠ q` lack a P-witness or an I-witness. These are the lists of
Table 1 of the written proof. For `q ≤ 13` they are combined with `witnessRange_q*_sharp`, so the
lists are exact for all primes `p < P^*(q)` with `p ≠ 2` and `p ≠ q`.

The check needs no stored data. For a prime `p` and each odd `s₁ < p` with `q ∤ s₁`, at most one
`s₂ < 2p` satisfies `2p ∣ q s₁ s₂ + 1`. The check computes a candidate for it with an extended
Euclidean algorithm, confirms the congruence for that candidate, and then tests the remaining
conditions. The I-step is handled the same way for `1 ≤ D < p` with `q ∤ D` and the modulus
`p q`. For `q ∣ D` and `q > 1` no `m` works. The candidate function itself is not proved correct:
each use confirms its congruence, and the check fails if the congruence does not hold.
-/

@[expose] public section

namespace CaraianiSemigroup

/-- `ExactExceptionsBelow q Y E`: for every prime `p < Y` with `p ≠ 2` and `p ≠ q`, `p` lacks a
P-witness or an I-witness with respect to `q` exactly when `p ∈ E`. -/
def _root_.CaraianiSemigroupChallenge.ExactExceptionsBelow (q Y : ℕ) (E : Finset ℕ) : Prop :=
  ∀ p : ℕ, p < Y → p.Prime → p ≠ 2 → p ≠ q →
    ((¬ HasPWitness q p ∨ ¬ HasIWitness q p) ↔ p ∈ E)

export CaraianiSemigroupChallenge (ExactExceptionsBelow)

/-! ### The search -/

/-- Extended Euclidean algorithm on `(r₀, r₁)` that keeps the coefficients of `a` modulo `n`.
Its value is used only as a candidate inverse, whose congruence every check confirms. -/
def invModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s0, _, _ => s0
  | f + 1, r0, r1, s0, s1, n =>
      if r1 = 0 then s0
      else invModAux f r1 (r0 % r1) s1 ((s0 + n - r0 / r1 * s1 % n) % n) n

/-- Candidate inverse of `a` modulo `n`, reduced modulo `n`. -/
def invMod (a n : ℕ) : ℕ := invModAux 64 a n 1 0 n % n

/-- Candidate second coordinate `s₂`, reduced modulo `2p`, of a P-witness with first coordinate
`s₁`. -/
def pCand (q p s1 : ℕ) : ℕ := (2 * p - invMod (q * s1) (2 * p)) % (2 * p)

/-- Candidate second coordinate `m`, reduced modulo `p q`, of an I-witness with first coordinate
`D`. -/
def iCand (q p D : ℕ) : ℕ := invMod (2 * D) (p * q)

/-- Boolean form of `IsPWitness q p s1 s2`. -/
def pWitB (q p s1 s2 : ℕ) : Bool :=
  (1 ≤ s1) && (s1 < p) && (1 ≤ s2) && (s2 < p) && (s1 % 2 == 1) && (s2 % 2 == 1) &&
    (s1 % q != 0) && (s2 % q != 0) && ((q * s1 * s2 + 1) % (2 * p) == 0) &&
    ((q * s1 * s2 + 1) / (2 * p) < p)

/-- Boolean form of `IsIWitness q p D m`. -/
def iWitB (q p D m : ℕ) : Bool :=
  (1 ≤ D) && (D < p) && (1 ≤ m) && (m < p) && ((2 * D * m - 1) % (p * q) == 0) &&
    ((2 * D * m - 1) / (p * q) % q != 0)

/-- Some `s₁ < p` with its candidate `s₂` is a P-witness. -/
def yesP (q p : ℕ) : Bool := (List.range p).any fun s1 => pWitB q p s1 (pCand q p s1)

/-- Some `D < p` with its candidate `m` is an I-witness. -/
def yesI (q p : ℕ) : Bool := (List.range p).any fun D => iWitB q p D (iCand q p D)

/-- Every odd `s₁ < p` with `q ∤ s₁` has a confirmed candidate `s₂`, which is not a P-witness. -/
def noP (q p : ℕ) : Bool :=
  (List.range p).all fun s1 =>
    (s1 % 2 == 0) || (s1 % q == 0) ||
      (((q * s1 * pCand q p s1 + 1) % (2 * p) == 0) && !pWitB q p s1 (pCand q p s1))

/-- Every `D < p` with `D ≠ 0` and `q ∤ D` has a confirmed candidate `m`, which is not an
I-witness. -/
def noI (q p : ℕ) : Bool :=
  (List.range p).all fun D =>
    (D == 0) || (D % q == 0) ||
      ((2 * D * iCand q p D % (p * q) == 1) && !iWitB q p D (iCand q p D))

/-- Some `d` with `2 ≤ d < p` divides `p`. -/
def hasFactorB (p : ℕ) : Bool := (List.range p).any fun d => (2 ≤ d) && (p % d == 0)

/-- The test for one `p`: if `p ∈ E`, one of the two witnesses is absent, and otherwise both are
present. -/
def tableEntry (q p : ℕ) (E : List ℕ) : Bool :=
  if p ∈ E then noP q p || noI q p else yesP q p && yesI q p

/-- The test for all `p < Y`, skipping `p < 3`, even `p`, `p = q` and `p` with a factor. -/
def tableCheck (q Y : ℕ) (E : List ℕ) : Bool :=
  (List.range Y).all fun p =>
    (p < 3) || (p % 2 == 0) || (p == q) || hasFactorB p || tableEntry q p E

/-! ### Soundness -/

private theorem pWitB_iff {q p s1 s2 : ℕ} : pWitB q p s1 s2 = true ↔ IsPWitness q p s1 s2 := by
  simp only [pWitB, IsPWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ne_eq, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero, and_assoc]

private theorem iWitB_iff {q p D m : ℕ} : iWitB q p D m = true ↔ IsIWitness q p D m := by
  simp only [iWitB, IsIWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ne_eq, Nat.dvd_iff_mod_eq_zero, and_assoc]

private theorem yesP_sound {q p : ℕ} (h : yesP q p = true) : HasPWitness q p := by
  simp only [yesP, List.any_eq_true] at h
  obtain ⟨s1, -, hs⟩ := h
  exact ⟨s1, _, pWitB_iff.mp hs⟩

private theorem yesI_sound {q p : ℕ} (h : yesI q p = true) : HasIWitness q p := by
  simp only [yesI, List.any_eq_true] at h
  obtain ⟨D, -, hs⟩ := h
  exact ⟨D, _, iWitB_iff.mp hs⟩

/-- Step "the parity fixes `t`" of the exhaustive search (Section 4): for fixed `s₁` a P-witness
has to be the candidate, so a rejected candidate rules out every `s₂`. -/
private theorem noP_sound {q p : ℕ} (hp : 0 < p) (h : noP q p = true) : ¬ HasPWitness q p := by
  rintro ⟨s1, s2, hw⟩
  have hw' := hw
  obtain ⟨_, hs1p, _, hs2p, hodd1, _, hq1, _, hdvd, _⟩ := hw
  simp only [noP, List.all_eq_true, List.mem_range] at h
  have h1 := h s1 hs1p
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
  rcases h1 with (h1 | h1) | ⟨hc, hnw⟩
  · rw [Nat.odd_iff] at hodd1
    omega
  · exact hq1 (Nat.dvd_of_mod_eq_zero h1)
  · have h2p : 0 < 2 * p := by omega
    have hc_lt : pCand q p s1 < 2 * p := Nat.mod_lt _ h2p
    have e1 : q * s1 * s2 + 1 ≡ 0 [MOD 2 * p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have e2 : q * s1 * pCand q p s1 + 1 ≡ 0 [MOD 2 * p] := by
      unfold Nat.ModEq
      rw [hc, Nat.zero_mod]
    have e3 : q * s1 * s2 ≡ q * s1 * pCand q p s1 [MOD 2 * p] :=
      Nat.ModEq.add_right_cancel' 1 (e1.trans e2.symm)
    have hcop : Nat.gcd (2 * p) (q * s1) = 1 := by
      have hd : 2 * p ∣ q * s1 * pCand q p s1 + 1 := Nat.dvd_of_mod_eq_zero hc
      have g1 : Nat.gcd (2 * p) (q * s1) ∣ q * s1 * pCand q p s1 + 1 :=
        (Nat.gcd_dvd_left _ _).trans hd
      have g2 : Nat.gcd (2 * p) (q * s1) ∣ q * s1 * pCand q p s1 :=
        (Nat.gcd_dvd_right _ _).trans (Dvd.intro _ rfl)
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right g2).mp g1)
    have e4 : s2 ≡ pCand q p s1 [MOD 2 * p] := Nat.ModEq.cancel_left_of_coprime hcop e3
    have heq : s2 = pCand q p s1 := Nat.ModEq.eq_of_lt_of_lt e4 (by omega) hc_lt
    rw [← heq] at hnw
    have := pWitB_iff.mpr hw'
    rw [hnw] at this
    exact Bool.false_ne_true this

/-- Step "`m` is fixed modulo `p q`" of the exhaustive search (Section 4): for fixed `D` an
I-witness has to be the candidate, and for `q ∣ D` there is none. -/
private theorem noI_sound {q p : ℕ} (hq : 1 < q) (hp : 0 < p) (h : noI q p = true) :
    ¬ HasIWitness q p := by
  rintro ⟨D, m, hw⟩
  have hw' := hw
  obtain ⟨hD1, hDp, hm1, hmp, hdvd, _⟩ := hw
  simp only [noI, List.all_eq_true, List.mem_range] at h
  have h1 := h D hDp
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
  have h2Dm : 1 ≤ 2 * D * m := by
    have : 1 ≤ D * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    calc 1 ≤ D * m := this
      _ ≤ 2 * D * m := by rw [Nat.mul_assoc]; omega
  rcases h1 with (h1 | h1) | ⟨hc, hnw⟩
  · omega
  · have hqD : q ∣ 2 * D * m := Dvd.dvd.mul_right (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h1) 2) m
    have hq1 : q ∣ 2 * D * m - 1 := (Dvd.intro_left p rfl).trans hdvd
    have : q ∣ 1 := by
      have := Nat.dvd_sub hqD hq1
      rwa [Nat.sub_sub_self h2Dm] at this
    have := Nat.le_of_dvd Nat.one_pos this
    omega
  · have hpq : 1 < p * q := by nlinarith
    have hc_lt : iCand q p D < p * q := by
      unfold iCand invMod
      exact Nat.mod_lt _ (by omega)
    have e1 : 2 * D * m ≡ 1 [MOD p * q] := ((Nat.modEq_iff_dvd' h2Dm).mpr hdvd).symm
    have e2 : 2 * D * iCand q p D ≡ 1 [MOD p * q] := by
      unfold Nat.ModEq
      rw [hc, Nat.mod_eq_of_lt hpq]
    have hcop : Nat.gcd (p * q) (2 * D) = 1 :=
      Nat.Coprime.gcd_eq_one (Nat.coprime_of_mul_modEq_one _ e2).symm
    have e4 : m ≡ iCand q p D [MOD p * q] :=
      Nat.ModEq.cancel_left_of_coprime hcop (e1.trans e2.symm)
    have heq : m = iCand q p D := Nat.ModEq.eq_of_lt_of_lt e4 (by nlinarith) hc_lt
    rw [← heq] at hnw
    have := iWitB_iff.mpr hw'
    rw [hnw] at this
    exact Bool.false_ne_true this

private theorem hasFactorB_sound {p : ℕ} (h : hasFactorB p = true) : ¬ p.Prime := by
  intro hp
  simp only [hasFactorB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨d, hdp, h2d, hmod⟩ := h
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

/-- Soundness of `tableCheck`: a passing check settles every prime `p < Y` with `p ≠ 2` and
`p ≠ q`. -/
theorem tableCheck_sound {q Y : ℕ} {E : List ℕ} (hq : 1 < q) (h : tableCheck q Y E = true) :
    ∀ p : ℕ, p < Y → p.Prime → p ≠ 2 → p ≠ q →
      ((¬ HasPWitness q p ∨ ¬ HasIWitness q p) ↔ p ∈ E) := by
  intro p hpY hp h2 hpq
  simp only [tableCheck, List.all_eq_true, List.mem_range] at h
  have h1 := h p hpY
  have hp3 : ¬ p < 3 := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have hf : hasFactorB p = false := by
    cases hb : hasFactorB p
    · rfl
    · exact absurd hp (hasFactorB_sound hb)
  have hte : tableEntry q p E = true := by
    simpa [hf, hp3, hodd, hpq] using h1
  unfold tableEntry at hte
  by_cases hm : p ∈ E
  · simp only [hm, ↓reduceIte] at hte
    simp only [Bool.or_eq_true] at hte
    refine ⟨fun _ => hm, fun _ => ?_⟩
    rcases hte with h' | h'
    · exact Or.inl (noP_sound hp.pos h')
    · exact Or.inr (noI_sound hq hp.pos h')
  · simp only [hm, ↓reduceIte] at hte
    simp only [Bool.and_eq_true] at hte
    refine ⟨fun hn => ?_, fun h' => absurd h' hm⟩
    rcases hn with hn | hn
    · exact absurd (yesP_sound hte.1) hn
    · exact absurd (yesI_sound hte.2) hn

/-- A passing `tableCheck` with a list `L` that has the same members as `E` gives
`ExactExceptionsBelow q Y E`. -/
theorem exactExceptions_of_check {q Y : ℕ} {E : Finset ℕ} {L : List ℕ} (hq : 1 < q)
    (hEL : ∀ p : ℕ, p ∈ L ↔ p ∈ E) (h : tableCheck q Y L = true) :
    ExactExceptionsBelow q Y E := by
  intro p hpY hp h2 hpq
  rw [tableCheck_sound hq h p hpY hp h2 hpq, hEL]

/-- The lists up to `y` together with the witness range `(y, P^*(q))` give the lists below
`P^*(q)`, provided every member of `E` is at most `y`. -/
theorem exactExceptions_of_parts {q y : ℕ} {E : Finset ℕ}
    (hsmall : ExactExceptionsBelow q (y + 1) E) (hEy : ∀ p ∈ E, p ≤ y)
    (hrange : WitnessRangeHypSharp q y) : ExactExceptionsBelow q (P_sharp q) E := by
  intro p hpY hp h2 hpq
  by_cases hy : p ≤ y
  · exact hsmall p (by omega) hp h2 hpq
  · have hw := hrange p (by omega) hpY hp hpq
    have hE : p ∉ E := fun hm => hy (hEy p hm)
    simp only [hE, iff_false, not_or, not_not]
    exact hw

/-! ### Table 1 -/

private theorem small_q3 : ExactExceptionsBelow 3 32 {5, 7, 11, 13, 23, 31} :=
  exactExceptions_of_check (L := [5, 7, 11, 13, 23, 31]) (by norm_num) (by intro p; simp)
    (by decide +kernel)

private theorem small_q5 : ExactExceptionsBelow 5 30 {3, 7, 11, 13, 23, 29} :=
  exactExceptions_of_check (L := [3, 7, 11, 13, 23, 29]) (by norm_num) (by intro p; simp)
    (by decide +kernel)

private theorem small_q7 : ExactExceptionsBelow 7 62 {3, 5, 11, 13, 17, 19, 31, 43, 59, 61} :=
  exactExceptions_of_check (L := [3, 5, 11, 13, 17, 19, 31, 43, 59, 61]) (by norm_num)
    (by intro p; simp) (by decide +kernel)

private theorem small_q11 : ExactExceptionsBelow 11 44 {3, 5, 7, 17, 19, 41, 43} :=
  exactExceptions_of_check (L := [3, 5, 7, 17, 19, 41, 43]) (by norm_num) (by intro p; simp)
    (by decide +kernel)

private theorem small_q13 : ExactExceptionsBelow 13 72 {3, 5, 7, 17, 19, 31, 37, 71} :=
  exactExceptions_of_check (L := [3, 5, 7, 17, 19, 31, 37, 71]) (by norm_num) (by intro p; simp)
    (by decide +kernel)

/-- Proposition 16(b) for `q = 3`. -/
theorem table1_q3 : ExactExceptionsBelow 3 (P_sharp 3) {5, 7, 11, 13, 23, 31} :=
  exactExceptions_of_parts small_q3 (by decide) witnessRange_q3_sharp

/-- Proposition 16(b) for `q = 5`. -/
theorem table1_q5 : ExactExceptionsBelow 5 (P_sharp 5) {3, 7, 11, 13, 23, 29} :=
  exactExceptions_of_parts small_q5 (by decide) witnessRange_q5_sharp

/-- Proposition 16(b) for `q = 7`. -/
theorem table1_q7 :
    ExactExceptionsBelow 7 (P_sharp 7) {3, 5, 11, 13, 17, 19, 31, 43, 59, 61} :=
  exactExceptions_of_parts small_q7 (by decide) witnessRange_q7_sharp

/-- Proposition 16(b) for `q = 11`. -/
theorem table1_q11 : ExactExceptionsBelow 11 (P_sharp 11) {3, 5, 7, 17, 19, 41, 43} :=
  exactExceptions_of_parts small_q11 (by decide) witnessRange_q11_sharp

/-- Proposition 16(b) for `q = 13`. -/
theorem table1_q13 : ExactExceptionsBelow 13 (P_sharp 13) {3, 5, 7, 17, 19, 31, 37, 71} :=
  exactExceptions_of_parts small_q13 (by decide) witnessRange_q13_sharp

/-- Table 1 for `q = 17`, for the primes `p ≤ 89`. -/
theorem table1_q17 :
    ExactExceptionsBelow 17 90 {3, 5, 7, 11, 13, 19, 31, 41, 43, 61, 73, 89} :=
  exactExceptions_of_check (L := [3, 5, 7, 11, 13, 19, 31, 41, 43, 61, 73, 89]) (by norm_num)
    (by intro p; simp) (by decide +kernel)

/-- Table 1 for `q = 19`, for the primes `p ≤ 79`. -/
theorem table1_q19 :
    ExactExceptionsBelow 19 80 {3, 5, 7, 11, 13, 17, 23, 31, 43, 47, 71, 79} :=
  exactExceptions_of_check (L := [3, 5, 7, 11, 13, 17, 23, 31, 43, 47, 71, 79]) (by norm_num)
    (by intro p; simp) (by decide +kernel)

/-- Table 1 for `q = 23`, for the primes `p ≤ 229`. -/
theorem table1_q23 :
    ExactExceptionsBelow 23 230
      {3, 5, 7, 11, 13, 17, 19, 29, 37, 41, 43, 47, 53, 59, 67, 83, 109, 151, 229} :=
  exactExceptions_of_check
    (L := [3, 5, 7, 11, 13, 17, 19, 29, 37, 41, 43, 47, 53, 59, 67, 83, 109, 151, 229])
    (by norm_num) (by intro p; simp) (by decide +kernel)

/-- Table 1 for `q = 29`, for the primes `p ≤ 503`. -/
theorem table1_q29 :
    ExactExceptionsBelow 29 504
      {3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 43, 53, 59, 71, 73, 79, 83, 101, 113, 149, 163, 167,
        191, 193, 197, 503} :=
  exactExceptions_of_check
    (L := [3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 43, 53, 59, 71, 73, 79, 83, 101, 113, 149, 163,
      167, 191, 193, 197, 503])
    (by norm_num) (by intro p; simp) (by decide +kernel)

/-- Table 1 for `q = 31`, for the primes `p ≤ 599`. -/
theorem table1_q31 :
    ExactExceptionsBelow 31 600
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 53, 67, 71, 73, 103, 127, 131, 599} :=
  exactExceptions_of_check
    (L := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 53, 67, 71, 73, 103, 127, 131, 599])
    (by norm_num) (by intro p; simp) (by decide +kernel)

end CaraianiSemigroup
