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
public import CaraianiSemigroup.StepTheoremSharp
public import CaraianiSemigroup.ReductionAndLargeness
public import CaraianiSemigroup.Duality
public import CaraianiSemigroup.BaseCerts
public import CaraianiSemigroup.BaseCertsQ3_7
public import CaraianiSemigroup.BaseCertsQ11_19
public import CaraianiSemigroup.BaseCertsQ23
public import CaraianiSemigroup.BaseCertsQ29
public import CaraianiSemigroup.BaseCertsQ31
public import CaraianiSemigroup.WitnessCerts
public import CaraianiSemigroup.WitnessQ3
public import CaraianiSemigroup.WitnessQ5_0
public import CaraianiSemigroup.WitnessQ5_1
public import CaraianiSemigroup.WitnessQ7_0
public import CaraianiSemigroup.WitnessQ7_1
public import CaraianiSemigroup.WitnessQ7_2
public import CaraianiSemigroup.WitnessQ11_0
public import CaraianiSemigroup.WitnessQ11_1
public import CaraianiSemigroup.WitnessQ11_2
public import CaraianiSemigroup.WitnessQ11_3
public import CaraianiSemigroup.WitnessQ11_4
public import CaraianiSemigroup.WitnessQ11_5
public import CaraianiSemigroup.WitnessQ11_6
public import CaraianiSemigroup.WitnessQ11_7
public import CaraianiSemigroup.WitnessQ11_8
public import CaraianiSemigroup.WitnessQ11_9
public import CaraianiSemigroup.WitnessQ11_10
public import CaraianiSemigroup.WitnessQ11_11
public import CaraianiSemigroup.WitnessQ13_0
public import CaraianiSemigroup.WitnessQ13_1
public import CaraianiSemigroup.WitnessQ13_2
public import CaraianiSemigroup.WitnessQ13_3
public import CaraianiSemigroup.WitnessQ13_4
public import CaraianiSemigroup.WitnessQ13_5
public import CaraianiSemigroup.WitnessQ13_6
public import CaraianiSemigroup.WitnessQ13_7
public import CaraianiSemigroup.WitnessQ13_8
public import CaraianiSemigroup.WitnessQ13_9
public import CaraianiSemigroup.WitnessQ13_10
public import CaraianiSemigroup.WitnessQ13_11
public import CaraianiSemigroup.WitnessQ13_12
public import CaraianiSemigroup.WitnessQ13_13
public import CaraianiSemigroup.WitnessQ13_14
public import CaraianiSemigroup.WitnessQ13_15
public import CaraianiSemigroup.WitnessQ13_16
public import CaraianiSemigroup.WitnessQ13_17
public import CaraianiSemigroup.WitnessQ13_18
public import CaraianiSemigroup.WitnessQ13_19

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Prime Cases: Theorems 4 and 5, and Zero-State Corollaries

Combines the sharpened Step Theorem (`StepTheoremSharp.lean`, `P_sharp q = 32 q^4 + O(q^{7/2})`),
sharpened Finite Reduction (`ReductionAndLargeness.lean`), ALL TEN unconditional pure-kernel base
certificates (`BaseCertsQ3_7.lean`, `BaseCertsQ11_19.lean`, `BaseCertsQ23.lean`, `BaseCertsQ29.lean`,
`BaseCertsQ31.lean`), and the pure-kernel packed witness-range certificates for ALL FIVE primes
`q ∈ {3, 5, 7, 11, 13}` (`WitnessQ3.lean`, `WitnessQ5_0..1.lean`, `WitnessQ7_0..2.lean`,
`WitnessQ11_0..11.lean`, `WitnessQ13_0..19.lean`) to establish:

* **Theorem 4 (`theorem4_pure_kernel_primes`, plus `theorem5_q3`, `theorem5_q5`, `theorem4_q7`,
  `theorem5_q11`, `theorem5_q13`):** Full characterization `W_q = {x ∈ ℚ_{>0} | q ∤ x.num}` and
  Caraiani Conjectures 2.1 & 2.2 for all five primes `q ∈ {3, 5, 7, 11, 13}`, **100% pure-kernel
  proved modulo ONLY `WeilKloostermanBound`** (all 5 base certificates and all `240,339` primes in
  `(y(q), P^*(q))` discharged inside Lean 4's pure kernel with zero `native_decide` and zero
  `set_option`).
* **Theorem 5 (`theorem5_q17`, `theorem5_q19`, `theorem5_q23`, `theorem5_q29`, `theorem5_q31`,
  bundled in `theorem5_further_primes_of_witnesses`):** ALL FIVE base certificates unconditionally
  proved in Lean's pure kernel (`baseCert_q17` .. `baseCert_q31`); parameterized explicitly ONLY
  by `WeilKloostermanBound` and `WitnessRangeHypSharp q y(q)` for `y(q) < p < P^*(q)`.
  The repository's 128-bit C program `paper/certificates/check_witnesses_full.c` verified
  these five ranges outside Lean. Lean does not check the computation and takes the ranges
  as explicit hypotheses (see `CaraianiSemigroup/BARRIERS.md`).
* **Zero-state corollaries:** For an odd prime `q`, if `W_q = WqTargetSet q`, then the only state on
  `G'_q` is identically zero (`Wq_eq_target_implies_only_zero_state`). Assuming
  `WeilKloostermanBound`, the same conclusion holds for `q ∈ {3, 5, 7, 11, 13}`
  (`theorem10_only_zero_state_q3` .. `theorem10_only_zero_state_q13`), and for every odd prime `q`
  and `y : ℕ` that satisfy `BaseCertHyp q y` and `WitnessRangeHypSharp q y`
  (`theorem10_only_zero_state_of_certs_sharp`). None of them needs **`ElliottKishThm2`**.
-/

@[expose] public section

namespace CaraianiSemigroup

/-! ### Explicit Certificate Hypotheses and Threshold Values -/

/-- Explicit base-certificate hypothesis for `(q, y)`: `1 ∈ W_q` and `r, r⁻¹ ∈ W_q` for every
prime `r ≤ y` with `r ≠ q`. Unconditionally proved in Lean's pure kernel for the ten pairs
`(q, y)` = `(3, 31)`, `(5, 29)`, `(7, 61)`, `(11, 43)`, `(13, 71)`, `(17, 89)`, `(19, 79)`,
`(23, 229)`, `(29, 503)`, `(31, 599)` via `baseCert_q3` .. `baseCert_q31`. -/
def BaseCertHyp (q y : ℕ) : Prop :=
  (1 : ℚ) ∈ Wq q ∧ ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q

/-- Explicit single-residue witness-range hypothesis below `P_bound q`. -/
def WitnessRangeHyp (q y : ℕ) : Prop :=
  ∀ p : ℕ, y < p → p < P_bound q → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p

/-- Explicit sharpened witness-range hypothesis for `(q, y)`: every prime `p` with
`y < p < P_sharp q` and `p ≠ q` admits both a P-witness and an I-witness. Unconditionally proved
in Lean's pure kernel for the five pairs `(q, y)` = `(3, 31)`, `(5, 29)`, `(7, 61)`, `(11, 43)`,
`(13, 71)`. -/
def _root_.CaraianiSemigroupChallenge.WitnessRangeHypSharp (q y : ℕ) : Prop :=
  ∀ p : ℕ, y < p → p < P_sharp q → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p

export CaraianiSemigroupChallenge (WitnessRangeHypSharp)

theorem P_bound_eq_11 : P_bound 11 = 3751969 := by decide
theorem P_bound_eq_13 : P_bound 13 = 7317025 := by decide
theorem P_bound_eq_17 : P_bound 17 = 21390625 := by decide
theorem P_bound_eq_19 : P_bound 19 = 33373729 := by decide
theorem P_bound_eq_23 : P_bound 23 = 71656225 := by decide
theorem P_bound_eq_29 : P_bound 29 = 181090849 := by decide
theorem P_bound_eq_31 : P_bound 31 = 236452129 := by decide

/-! ### Pure-Kernel Stitched Sharpened Witness Ranges for `q = 3, 5, 7, 11, 13` -/

private lemma odd_prime_ge_of_gt_odd {p y : ℕ} (hp : p.Prime) (hy : 2 ≤ y) (hyodd : y % 2 = 1)
    (hgt : y < p) : y + 2 ≤ p := by
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

/-- Pure-kernel proof of `WitnessRangeHypSharp 3 31`: every prime `p` with `31 < p < P^*(3) = 37249`
admits both a P-witness and an I-witness for `q = 3` (`3,934` primes). -/
theorem witnessRange_q3_sharp : WitnessRangeHypSharp 3 31 := by
  intro p hgt hlt hpp _
  rw [P_sharp_eq_3] at hlt
  have hlo : 33 ≤ p := odd_prime_ge_of_gt_odd hpp (by decide) (by decide) hgt
  exact witnessCert_q3 p hlo hlt hpp

/-- Pure-kernel proof of `WitnessRangeHypSharp 5 29`: every prime `p` with `29 < p < P^*(5) = 103041`
admits both a P-witness and an I-witness for `q = 5` (`9,845` primes). -/
theorem witnessRange_q5_sharp : WitnessRangeHypSharp 5 29 := by
  intro p hgt hlt hpp _
  rw [P_sharp_eq_5] at hlt
  have hlo : 31 ≤ p := odd_prime_ge_of_gt_odd hpp (by decide) (by decide) hgt
  by_cases h1 : p < 47857
  · exact witnessCert_q5_part0 p hlo h1 hpp
  · exact witnessCert_q5_part1 p (by omega) hlt hpp

/-- Pure-kernel proof of `WitnessRangeHypSharp 7 61`: every prime `p` with `61 < p < P^*(7) = 201601`
admits both a P-witness and an I-witness for `q = 7` (`18,090` primes). -/
theorem witnessRange_q7_sharp : WitnessRangeHypSharp 7 61 := by
  intro p hgt hlt hpp _
  rw [P_sharp_eq_7] at hlt
  have hlo : 63 ≤ p := odd_prime_ge_of_gt_odd hpp (by decide) (by decide) hgt
  by_cases h1 : p < 59879
  · exact witnessCert_q7_part0 p hlo h1 hpp
  · by_cases h2 : p < 129023
    · exact witnessCert_q7_part1 p (by omega) h2 hpp
    · exact witnessCert_q7_part2 p (by omega) hlt hpp

/-- Pure-kernel proof of `WitnessRangeHypSharp 11 43`: every prime `p` with `43 < p < P^*(11) = 954529`
admits both a P-witness and an I-witness for `q = 11` (`75,222` primes). -/
theorem witnessRange_q11_sharp : WitnessRangeHypSharp 11 43 := by
  intro p hgt hlt hpp _
  rw [P_sharp_eq_11] at hlt
  have hlo : 45 ≤ p := odd_prime_ge_of_gt_odd hpp (by decide) (by decide) hgt
  if h0 : p < 62591 then exact witnessCert_q11_part0 p hlo h0 hpp
  else if h1 : p < 134681 then exact witnessCert_q11_part1 p (by omega) h1 hpp
  else if h2 : p < 210139 then exact witnessCert_q11_part2 p (by omega) h2 hpp
  else if h3 : p < 288361 then exact witnessCert_q11_part3 p (by omega) h3 hpp
  else if h4 : p < 367663 then exact witnessCert_q11_part4 p (by omega) h4 hpp
  else if h5 : p < 448999 then exact witnessCert_q11_part5 p (by omega) h5 hpp
  else if h6 : p < 530843 then exact witnessCert_q11_part6 p (by omega) h6 hpp
  else if h7 : p < 614063 then exact witnessCert_q11_part7 p (by omega) h7 hpp
  else if h8 : p < 698339 then exact witnessCert_q11_part8 p (by omega) h8 hpp
  else if h9 : p < 783143 then exact witnessCert_q11_part9 p (by omega) h9 hpp
  else if h10 : p < 868331 then exact witnessCert_q11_part10 p (by omega) h10 hpp
  else exact witnessCert_q11_part11 p (by omega) hlt hpp

/-- Pure-kernel proof of `WitnessRangeHypSharp 13 71`: every prime `p` with `71 < p < P^*(13) = 1774224`
admits both a P-witness and an I-witness for `q = 13` (`133,248` primes). -/
theorem witnessRange_q13_sharp : WitnessRangeHypSharp 13 71 := by
  intro p hgt hlt hpp _
  rw [P_sharp_eq_13] at hlt
  have hlo : 73 ≤ p := odd_prime_ge_of_gt_odd hpp (by decide) (by decide) hgt
  if h0 : p < 67073 then exact witnessCert_q13_part0 p hlo h0 hpp
  else if h1 : p < 144031 then exact witnessCert_q13_part1 p (by omega) h1 hpp
  else if h2 : p < 224869 then exact witnessCert_q13_part2 p (by omega) h2 hpp
  else if h3 : p < 308323 then exact witnessCert_q13_part3 p (by omega) h3 hpp
  else if h4 : p < 393191 then exact witnessCert_q13_part4 p (by omega) h4 hpp
  else if h5 : p < 479861 then exact witnessCert_q13_part5 p (by omega) h5 hpp
  else if h6 : p < 567877 then exact witnessCert_q13_part6 p (by omega) h6 hpp
  else if h7 : p < 656687 then exact witnessCert_q13_part7 p (by omega) h7 hpp
  else if h8 : p < 746497 then exact witnessCert_q13_part8 p (by omega) h8 hpp
  else if h9 : p < 836569 then exact witnessCert_q13_part9 p (by omega) h9 hpp
  else if h10 : p < 927709 then exact witnessCert_q13_part10 p (by omega) h10 hpp
  else if h11 : p < 1019927 then exact witnessCert_q13_part11 p (by omega) h11 hpp
  else if h12 : p < 1112381 then exact witnessCert_q13_part12 p (by omega) h12 hpp
  else if h13 : p < 1205287 then exact witnessCert_q13_part13 p (by omega) h13 hpp
  else if h14 : p < 1299097 then exact witnessCert_q13_part14 p (by omega) h14 hpp
  else if h15 : p < 1393387 then exact witnessCert_q13_part15 p (by omega) h15 hpp
  else if h16 : p < 1487557 then exact witnessCert_q13_part16 p (by omega) h16 hpp
  else if h17 : p < 1582729 then exact witnessCert_q13_part17 p (by omega) h17 hpp
  else if h18 : p < 1678067 then exact witnessCert_q13_part18 p (by omega) h18 hpp
  else exact witnessCert_q13_part19 p (by omega) hlt hpp

/-! ### Theorem 4 (`q ∈ {3, 5, 7, 11, 13}`, 100% Pure Kernel Modulo `(W)`) -/

/-- Pure-kernel settlement for `q = 3` (reproves Applegate–Lagarias 2006) modulo ONLY `(W)`. -/
theorem theorem5_q3 (hWeil : WeilKloostermanBound) :
    (Wq 3 : Set ℚ) = WqTargetSet 3 ∧ WeakQxPlusOneConj21 3 ∧ WeakQxPlusOneConj22 3 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 3) ⟨1, rfl⟩
    baseCert_q3.1 baseCert_q3.2 witnessRange_q3_sharp

/-- Pure-kernel settlement for `q = 5` (reproves Caraiani 2010 Theorem 3.1) modulo ONLY `(W)`. -/
theorem theorem5_q5 (hWeil : WeilKloostermanBound) :
    (Wq 5 : Set ℚ) = WqTargetSet 5 ∧ WeakQxPlusOneConj21 5 ∧ WeakQxPlusOneConj22 5 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 5) ⟨2, rfl⟩
    baseCert_q5.1 baseCert_q5.2 witnessRange_q5_sharp

/-- Pure-kernel settlement for `q = 7` modulo ONLY `(W)`. -/
theorem theorem4_q7 (hWeil : WeilKloostermanBound) :
    (Wq 7 : Set ℚ) = WqTargetSet 7 ∧ WeakQxPlusOneConj21 7 ∧ WeakQxPlusOneConj22 7 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 7) ⟨3, rfl⟩
    baseCert_q7.1 baseCert_q7.2 witnessRange_q7_sharp

/-- Pure-kernel settlement for `q = 11` modulo ONLY `(W)` (all `75,222` witnesses in Lean kernel). -/
theorem theorem5_q11 (hWeil : WeilKloostermanBound) :
    (Wq 11 : Set ℚ) = WqTargetSet 11 ∧ WeakQxPlusOneConj21 11 ∧ WeakQxPlusOneConj22 11 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 11) ⟨5, rfl⟩
    baseCert_q11.1 baseCert_q11.2 witnessRange_q11_sharp

/-- Pure-kernel settlement for `q = 13` modulo ONLY `(W)` (all `133,248` witnesses in Lean kernel). -/
theorem theorem5_q13 (hWeil : WeilKloostermanBound) :
    (Wq 13 : Set ℚ) = WqTargetSet 13 ∧ WeakQxPlusOneConj21 13 ∧ WeakQxPlusOneConj22 13 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 13) ⟨6, rfl⟩
    baseCert_q13.1 baseCert_q13.2 witnessRange_q13_sharp

/-- **Theorem 4 (bundled pure-kernel settlement for `q ∈ {3, 5, 7, 11, 13}`):**
For every prime `q ∈ {3, 5, 7, 11, 13}`, `W_q = {x ∈ ℚ_{>0} | q ∤ x.num}` (`WqTargetSet q`) and
Caraiani Conjectures 2.1 and 2.2 hold.
Both the base certificates and all `240,339` prime witnesses in `(y(q), P^*(q))` are verified
inside Lean 4's pure kernel; the ONLY external hypothesis is `WeilKloostermanBound`. -/
theorem theorem4_pure_kernel_primes (hWeil : WeilKloostermanBound) :
    ∀ q ∈ ({3, 5, 7, 11, 13} : Finset ℕ),
      (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact theorem5_q3 hWeil
  · exact theorem5_q5 hWeil
  · exact theorem4_q7 hWeil
  · exact theorem5_q11 hWeil
  · exact theorem5_q13 hWeil

/-! ### Theorem 5 (`q ∈ {17, 19, 23, 29, 31}`, Pure-Kernel Bases + Sharpened Witness Ranges) -/

/-- **Theorem 5 (`q = 17`)**: Base certificate `y = 89` unconditionally proved in Lean's pure
kernel (`baseCert_q17`); parameterized ONLY by `WeilKloostermanBound` and
`WitnessRangeHypSharp 17 89` (`89 < p < P^*(17) = 4,822,416`). -/
theorem theorem5_q17 (hWeil : WeilKloostermanBound) (hwit : WitnessRangeHypSharp 17 89) :
    (Wq 17 : Set ℚ) = WqTargetSet 17 ∧ WeakQxPlusOneConj21 17 ∧ WeakQxPlusOneConj22 17 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 17) ⟨8, rfl⟩
    baseCert_q17.1 baseCert_q17.2 hwit

/-- **Theorem 5 (`q = 19`)**: Base certificate `y = 79` unconditionally proved in Lean's pure
kernel (`baseCert_q19`); parameterized ONLY by `WeilKloostermanBound` and
`WitnessRangeHypSharp 19 79` (`79 < p < P^*(19) = 7,322,436`). -/
theorem theorem5_q19 (hWeil : WeilKloostermanBound) (hwit : WitnessRangeHypSharp 19 79) :
    (Wq 19 : Set ℚ) = WqTargetSet 19 ∧ WeakQxPlusOneConj21 19 ∧ WeakQxPlusOneConj22 19 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 19) ⟨9, rfl⟩
    baseCert_q19.1 baseCert_q19.2 hwit

/-- **Theorem 5 (`q = 23`)**: Base certificate `y = 229` unconditionally proved in Lean's pure
kernel (`baseCert_q23`); parameterized ONLY by `WeilKloostermanBound` and
`WitnessRangeHypSharp 23 229` (`229 < p < P^*(23) = 15,023,376`). -/
theorem theorem5_q23 (hWeil : WeilKloostermanBound) (hwit : WitnessRangeHypSharp 23 229) :
    (Wq 23 : Set ℚ) = WqTargetSet 23 ∧ WeakQxPlusOneConj21 23 ∧ WeakQxPlusOneConj22 23 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 23) ⟨11, rfl⟩
    baseCert_q23.1 baseCert_q23.2 hwit

/-- **Theorem 5 (`q = 29`)**: Base certificate `y = 503` unconditionally proved in Lean's pure
kernel (`baseCert_q29`); parameterized ONLY by `WeilKloostermanBound` and
`WitnessRangeHypSharp 29 503` (`503 < p < P^*(29) = 36,096,064`). -/
theorem theorem5_q29 (hWeil : WeilKloostermanBound) (hwit : WitnessRangeHypSharp 29 503) :
    (Wq 29 : Set ℚ) = WqTargetSet 29 ∧ WeakQxPlusOneConj21 29 ∧ WeakQxPlusOneConj22 29 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 29) ⟨14, rfl⟩
    baseCert_q29.1 baseCert_q29.2 hwit

/-- **Theorem 5 (`q = 31`)**: Base certificate `y = 599` unconditionally proved in Lean's pure
kernel (`baseCert_q31`); parameterized ONLY by `WeilKloostermanBound` and
`WitnessRangeHypSharp 31 599` (`599 < p < P^*(31) = 46,485,124`). -/
theorem theorem5_q31 (hWeil : WeilKloostermanBound) (hwit : WitnessRangeHypSharp 31 599) :
    (Wq 31 : Set ℚ) = WqTargetSet 31 ∧ WeakQxPlusOneConj21 31 ∧ WeakQxPlusOneConj22 31 :=
  theorem2_y_reduction_sharp hWeil (by decide : Nat.Prime 31) ⟨15, rfl⟩
    baseCert_q31.1 baseCert_q31.2 hwit

/-- Bundled reduction for `q ∈ {17, 19, 23, 29, 31}`: all five base certificates are discharged
unconditionally inside Lean's pure kernel; only `WeilKloostermanBound` and the five sharpened
witness ranges below `P^*(q)` remain as hypotheses. -/
theorem theorem5_further_primes_of_witnesses (hWeil : WeilKloostermanBound)
    (h17 : WitnessRangeHypSharp 17 89)
    (h19 : WitnessRangeHypSharp 19 79)
    (h23 : WitnessRangeHypSharp 23 229)
    (h29 : WitnessRangeHypSharp 29 503)
    (h31 : WitnessRangeHypSharp 31 599) :
    ∀ q ∈ ({17, 19, 23, 29, 31} : Finset ℕ),
      (Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact theorem5_q17 hWeil h17
  · exact theorem5_q19 hWeil h19
  · exact theorem5_q23 hWeil h23
  · exact theorem5_q29 hWeil h29
  · exact theorem5_q31 hWeil h31

/-! ### Theorem 6 Zero-State Corollaries (Independent of `ElliottKishThm2`) -/

/-- Unconditional easy direction of Theorem 6 (needing neither `WeilKloostermanBound` nor
`ElliottKishThm2`): if `W_q = WqTargetSet q`, then every state on `G'_q` is identically zero. -/
theorem Wq_eq_target_implies_only_zero_state {q : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hW : (Wq q : Set ℚ) = WqTargetSet q) :
    ∀ f : GPrime q hq →* Multiplicative ℝ, IsState q hq hqodd f →
      ∀ x : GPrime q hq, Multiplicative.toAdd (f x) = 0 := by
  intro f hf x
  have hnonneg : ∀ y : GPrime q hq, (0 : ℝ) ≤ Multiplicative.toAdd (f y) := by
    intro y
    have hyW : ((y : ℚˣ) : ℚ) ∈ Wq q := by
      have hmem : ((y : ℚˣ) : ℚ) ∈ WqTargetSet q := ⟨y.2.1, y.2.2.1⟩
      rwa [← hW] at hmem
    have hyM : y ∈ MMonoid q hq := by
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
              have hcross : z.num * ((2 * m : ℕ) : ℤ) = ((q * m + 1 : ℕ) : ℤ) * (z.den : ℤ) := by
                have hq' : (z.num : ℚ) / (z.den : ℚ) = ((q * m + 1 : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ) := by
                  rw [Rat.num_div_den, hz, gGen]; push_cast; rfl
                have hd1 : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
                have hd2 : ((2 * m : ℕ) : ℚ) ≠ 0 := by positivity
                exact_mod_cast (div_eq_div_iff hd1 hd2).mp hq'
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
          have haden : ¬ q ∣ a.den := by
            intro hq_da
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

/-- Zero-state corollary for `q = 3` (modulo ONLY `WeilKloostermanBound`). -/
theorem theorem10_only_zero_state_q3 (hWeil : WeilKloostermanBound) :
    ∀ f : GPrime 3 (by decide) →* Multiplicative ℝ, IsState 3 (by decide) ⟨1, rfl⟩ f →
      ∀ x : GPrime 3 (by decide), Multiplicative.toAdd (f x) = 0 :=
  Wq_eq_target_implies_only_zero_state (by decide) ⟨1, rfl⟩ (theorem5_q3 hWeil).1

/-- Zero-state corollary for `q = 5` (modulo ONLY `WeilKloostermanBound`). -/
theorem theorem10_only_zero_state_q5 (hWeil : WeilKloostermanBound) :
    ∀ f : GPrime 5 (by decide) →* Multiplicative ℝ, IsState 5 (by decide) ⟨2, rfl⟩ f →
      ∀ x : GPrime 5 (by decide), Multiplicative.toAdd (f x) = 0 :=
  Wq_eq_target_implies_only_zero_state (by decide) ⟨2, rfl⟩ (theorem5_q5 hWeil).1

/-- Zero-state corollary for `q = 7` (modulo ONLY `WeilKloostermanBound`). -/
theorem theorem10_only_zero_state_q7 (hWeil : WeilKloostermanBound) :
    ∀ f : GPrime 7 (by decide) →* Multiplicative ℝ, IsState 7 (by decide) ⟨3, rfl⟩ f →
      ∀ x : GPrime 7 (by decide), Multiplicative.toAdd (f x) = 0 :=
  Wq_eq_target_implies_only_zero_state (by decide) ⟨3, rfl⟩ (theorem4_q7 hWeil).1

/-- Zero-state corollary for `q = 11` (modulo ONLY `WeilKloostermanBound`). -/
theorem theorem10_only_zero_state_q11 (hWeil : WeilKloostermanBound) :
    ∀ f : GPrime 11 (by decide) →* Multiplicative ℝ, IsState 11 (by decide) ⟨5, rfl⟩ f →
      ∀ x : GPrime 11 (by decide), Multiplicative.toAdd (f x) = 0 :=
  Wq_eq_target_implies_only_zero_state (by decide) ⟨5, rfl⟩ (theorem5_q11 hWeil).1

/-- Zero-state corollary for `q = 13` (modulo ONLY `WeilKloostermanBound`). -/
theorem theorem10_only_zero_state_q13 (hWeil : WeilKloostermanBound) :
    ∀ f : GPrime 13 (by decide) →* Multiplicative ℝ, IsState 13 (by decide) ⟨6, rfl⟩ f →
      ∀ x : GPrime 13 (by decide), Multiplicative.toAdd (f x) = 0 :=
  Wq_eq_target_implies_only_zero_state (by decide) ⟨6, rfl⟩ (theorem5_q13 hWeil).1

/-- Zero-state corollary for any odd prime `q` with base & single-residue witness certificates
(assuming `WeilKloostermanBound`; needs NO `ElliottKishThm2`). -/
theorem theorem10_only_zero_state_of_certs (hWeil : WeilKloostermanBound)
    {q y : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hbase : BaseCertHyp q y) (hwit : WitnessRangeHyp q y) :
    ∀ f : GPrime q hq →* Multiplicative ℝ, IsState q hq hqodd f →
      ∀ x : GPrime q hq, Multiplicative.toAdd (f x) = 0 :=
  Wq_eq_target_implies_only_zero_state hq hqodd
    (theorem2_y_reduction hWeil hq hqodd hbase.1 hbase.2 hwit).1

/-- Zero-state corollary for any odd prime `q` with base & sharpened witness certificates
(assuming `WeilKloostermanBound`; needs NO `ElliottKishThm2`). -/
theorem theorem10_only_zero_state_of_certs_sharp (hWeil : WeilKloostermanBound)
    {q y : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hbase : BaseCertHyp q y) (hwit : WitnessRangeHypSharp q y) :
    ∀ f : GPrime q hq →* Multiplicative ℝ, IsState q hq hqodd f →
      ∀ x : GPrime q hq, Multiplicative.toAdd (f x) = 0 :=
  Wq_eq_target_implies_only_zero_state hq hqodd
    (theorem2_y_reduction_sharp hWeil hq hqodd hbase.1 hbase.2 hwit).1

end CaraianiSemigroup
