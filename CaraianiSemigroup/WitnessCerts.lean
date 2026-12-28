/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.Defs

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Pure-Kernel Packed Witness-Range Verifier

This module provides a pure-kernel (natural-number arithmetic on lists and trees, zero
`native_decide`) verifier for finite witness ranges proving:
`∀ p : ℕ, lo ≤ p → p < hi → p.Prime → HasPWitness q p ∧ HasIWitness q p`.

Key compression and speed ingredients (all 100% kernel-checked):
1. **Primorial composite filter:** Given any list `smalls : List ℕ` of positive integers `≤ B`
   whose product is `M`, every `n > B` with `Nat.gcd n M ≠ 1` is mathematically guaranteed to
   be composite (`not_prime_of_gcd_ne_one`). No primality certificates and no per-composite
   witnesses are needed.
2. **Bit-packed witness blocks:** Each prime `p` in `[lo, hi)` is represented by a 5-tuple
   `(gap, s1, kP, D, kI)` with each field `< 1024` (10 bits, 50 bits per prime), packed into
   multi-prime `Nat` blocks (base `2^50 = 1125899906842624`). The kernel unpacks and checks all
   witnesses using GMP-backed `Nat` arithmetic (`div`, `mod`, `gcd`).
-/

@[expose] public section

namespace CaraianiSemigroup

/-- Base `2^50` for packing 5 ten-bit fields `(gap, s1, kP, D, kI)` per prime. -/
def packBase : ℕ := 1125899906842624

/-- Check that `M` is the product of a list `smalls` of positive integers all `≤ B`. -/
def checkPrimorial (B : ℕ) (smalls : List ℕ) (M : ℕ) : Bool :=
  smalls.all (fun r => 0 < r && r ≤ B) && (smalls.prod == M)

/-- Check that every odd integer `cur + 2 * k` (`0 ≤ k < g`) shares a nontrivial factor with `M`. -/
def checkOddComposites (M : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | cur, g + 1 => (Nat.gcd cur M != 1) && checkOddComposites M (cur + 2) g

/-- Check both a P-witness `(s1, s2)` (with `s2 = (2*p*kP - 1)/(q*s1)`) and an I-witness `(D, m)`
(with `m = (kI*p*q + 1)/(2*D)`) for `p` with respect to `q`. -/
def checkWitness (q p s1 kP D kI : ℕ) : Bool :=
  let numP := 2 * p * kP
  let denP := q * s1
  let s2 := (numP - 1) / denP
  let numI := kI * p * q + 1
  let denI := 2 * D
  let m := numI / denI
  (1 ≤ s1) && (s1 < p) && (s1 % 2 == 1) && (s1 % q != 0) &&
  (0 < kP) && (kP < p) &&
  (1 ≤ s2) && (s2 < p) && (s2 % 2 == 1) && (s2 % q != 0) &&
  (denP * s2 + 1 == numP) &&
  (1 ≤ D) && (D < p) &&
  (1 ≤ m) && (m < p) &&
  (kI % q != 0) &&
  (denI * m == numI)

/-- Unpack `count` witness records from the packed `Nat` block `blk` and advance `cur`. At each
selected position the check tests both witnesses, and at each skipped odd position it tests that
the number shares a factor with `M`. It does not test that a selected position is prime. -/
def checkBlock (q M : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | cur, 0, _ => some cur
  | cur, n + 1, blk =>
      let w := blk % packBase
      let gap := w % 1024
      let w1 := w / 1024
      let s1 := w1 % 1024
      let w2 := w1 / 1024
      let kP := w2 % 1024
      let w3 := w2 / 1024
      let D := w3 % 1024
      let kI := w3 / 1024
      let p := cur + 2 * gap
      if checkOddComposites M cur gap && checkWitness q p s1 kP D kI then
        checkBlock q M (p + 2) n (blk / packBase)
      else
        none

/-- Sequentially check a list of `(count, blk)` packed witness blocks starting from `cur`. -/
def checkBlocks (q M : ℕ) : ℕ → List (ℕ × ℕ) → Option ℕ
  | cur, [] => some cur
  | cur, (cnt, blk) :: rest =>
      match checkBlock q M cur cnt blk with
      | none => none
      | some nextCur => checkBlocks q M nextCur rest

/-- Complete decidable pure-kernel check certifying that every prime `p ∈ [lo, hi)` satisfies
`HasPWitness q p ∧ HasIWitness q p`. -/
def checkRange (q B : ℕ) (smalls : List ℕ) (M lo hi : ℕ) (blocks : List (ℕ × ℕ)) : Bool :=
  (0 < q) &&
  (2 ≤ B) &&
  (B < lo) &&
  (lo % 2 == 1) &&
  checkPrimorial B smalls M &&
  match checkBlocks q M lo blocks with
  | none => false
  | some finCur =>
      (finCur ≤ hi + 1) &&
      checkOddComposites M finCur ((hi + 1 - finCur) / 2)

/-- Balanced binary tree of packed witness blocks for `O(log N)` elaboration and kernel-reduction
depth (handling tens of thousands of primes with zero `set_option`). -/
inductive WitnessTree where
  | leaf (cnt blk : ℕ)
  | node (mid : ℕ) (left right : WitnessTree)
  deriving Repr, DecidableEq

/-- Recursively check a `WitnessTree` covering every prime in `[lo, hi)`. -/
def checkTree (q M : ℕ) (lo hi : ℕ) : WitnessTree → Bool
  | .leaf cnt blk =>
      match checkBlock q M lo cnt blk with
      | none => false
      | some finCur =>
          (finCur ≤ hi + 1) &&
          checkOddComposites M finCur ((hi + 1 - finCur) / 2)
  | .node mid left right =>
      (lo ≤ mid) && (mid ≤ hi) && (mid % 2 == 1) &&
      checkTree q M lo mid left &&
      checkTree q M mid hi right

/-- Complete decidable pure-kernel check for a tree-structured witness range `[lo, hi)`. -/
def checkTreeRange (q B : ℕ) (smalls : List ℕ) (M lo hi : ℕ) (tree : WitnessTree) : Bool :=
  (0 < q) &&
  (2 ≤ B) &&
  (B < lo) &&
  (lo % 2 == 1) &&
  checkPrimorial B smalls M &&
  checkTree q M lo hi tree

/-! ### Soundness Proofs -/

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) {l : List ℕ} (hdvd : p ∣ l.prod) :
    ∃ r ∈ l, p ∣ r := by
  induction l with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | cons a l ih =>
    simp only [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · rcases ih h with ⟨r, hr, hpr⟩
      exact ⟨r, List.mem_cons_of_mem a hr, hpr⟩

/-- If `M` is the product of positive integers all `≤ B`, then any integer `n > B` with
`Nat.gcd n M ≠ 1` cannot be prime. -/
theorem not_prime_of_gcd_ne_one {B : ℕ} {smalls : List ℕ} {M n : ℕ}
    (hprim : checkPrimorial B smalls M = true) (hn : B < n) (hgcd : Nat.gcd n M ≠ 1) :
    ¬ n.Prime := by
  intro hnp
  unfold checkPrimorial at hprim
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hprim
  rcases hprim with ⟨hsmall, hprod⟩
  have hdvd : n ∣ M := by
    by_contra hndvd
    exact hgcd (hnp.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one
  rw [← hprod] at hdvd
  rcases prime_dvd_list_prod hnp hdvd with ⟨r, hr, hnr⟩
  have hr_bounds := hsmall r hr
  have hle : n ≤ r := Nat.le_of_dvd hr_bounds.1 hnr
  omega

private lemma checkOddComposites_sound {M cur g : ℕ}
    (hchk : checkOddComposites M cur g = true) :
    ∀ k : ℕ, k < g → Nat.gcd (cur + 2 * k) M ≠ 1 := by
  induction g generalizing cur with
  | zero => intro k hk; omega
  | succ g ih =>
    simp only [checkOddComposites, Bool.and_eq_true, bne_iff_ne] at hchk
    intro k hk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have heq : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by ring
      rw [heq]
      exact ih hchk.2 k' (Nat.lt_of_succ_lt_succ hk)

private lemma checkOddComposites_no_prime {B : ℕ} {smalls : List ℕ} {M cur g : ℕ}
    (hB2 : 2 ≤ B) (hprim : checkPrimorial B smalls M = true)
    (hB : B < cur) (hodd : cur % 2 = 1)
    (hchk : checkOddComposites M cur g = true) :
    ∀ p : ℕ, cur ≤ p → p < cur + 2 * g → ¬ p.Prime := by
  intro p hlo hhi hpp
  have hp_odd : p % 2 = 1 := by
    by_cases hp2 : p = 2
    · omega
    · exact Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  have hp_eq : p = cur + 2 * ((p - cur) / 2) := by omega
  have hk_lt : (p - cur) / 2 < g := by omega
  have hgcd : Nat.gcd p M ≠ 1 := by
    rw [hp_eq]
    exact checkOddComposites_sound hchk ((p - cur) / 2) hk_lt
  exact not_prime_of_gcd_ne_one hprim (by omega) hgcd hpp

/-- Soundness of the single-prime witness checker `checkWitness`. -/
theorem checkWitness_sound {q p s1 kP D kI : ℕ} (hq : 0 < q) (hp : 0 < p)
    (hchk : checkWitness q p s1 kP D kI = true) :
    HasPWitness q p ∧ HasIWitness q p := by
  unfold checkWitness at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1_ge, hs1_lt⟩, hs1_odd⟩, hs1_q⟩, hkP_pos⟩, hkP_lt⟩,
    hs2_ge⟩, hs2_lt⟩, hs2_odd⟩, hs2_q⟩, hP_eq⟩, hD_ge⟩, hD_lt⟩, hm_ge⟩, hm_lt⟩, hkI_q⟩, hI_eq⟩
  set s2 := (2 * p * kP - 1) / (q * s1)
  set m := (kI * p * q + 1) / (2 * D)
  constructor
  · -- P-witness `(s1, s2)`
    have hP_mul : q * s1 * s2 + 1 = 2 * p * kP := by
      simpa [mul_assoc] using hP_eq
    have hdvd : (2 * p) ∣ (q * s1 * s2 + 1) := ⟨kP, hP_mul⟩
    have hdiv : (q * s1 * s2 + 1) / (2 * p) = kP := by
      rw [hP_mul, Nat.mul_div_cancel_left kP (by omega)]
    refine ⟨s1, s2, hs1_ge, hs1_lt, hs2_ge, hs2_lt, Nat.odd_iff.mpr hs1_odd,
      Nat.odd_iff.mpr hs2_odd, ?_, ?_, hdvd, by rw [hdiv]; exact hkP_lt⟩
    · intro h; exact hs1_q (Nat.mod_eq_zero_of_dvd h)
    · intro h; exact hs2_q (Nat.mod_eq_zero_of_dvd h)
  · -- I-witness `(D, m)`
    have hI_sub : 2 * D * m - 1 = p * q * kI := by
      have : 2 * D * m = kI * p * q + 1 := hI_eq
      have hcomm : kI * p * q = p * q * kI := by ring
      omega
    have hdvd : (p * q) ∣ (2 * D * m - 1) := ⟨kI, hI_sub⟩
    have hdiv : (2 * D * m - 1) / (p * q) = kI := by
      rw [hI_sub, Nat.mul_div_cancel_left kI (Nat.mul_pos hp hq)]
    refine ⟨D, m, hD_ge, hD_lt, hm_ge, hm_lt, hdvd, ?_⟩
    rw [hdiv]
    intro h; exact hkI_q (Nat.mod_eq_zero_of_dvd h)

private lemma checkBlock_sound {q B : ℕ} {smalls : List ℕ} {M : ℕ}
    (hq : 0 < q) (hB2 : 2 ≤ B) (hprim : checkPrimorial B smalls M = true) :
    ∀ (cnt cur blk finCur : ℕ),
      B < cur → cur % 2 = 1 →
      checkBlock q M cur cnt blk = some finCur →
      cur ≤ finCur ∧ finCur % 2 = 1 ∧
      ∀ p : ℕ, cur ≤ p → p < finCur → p.Prime → HasPWitness q p ∧ HasIWitness q p := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur blk finCur _ hodd hblk
    simp only [checkBlock, Option.some.injEq] at hblk
    subst hblk
    exact ⟨le_rfl, hodd, fun _ h1 h2 _ => by omega⟩
  | succ n ih =>
    intro cur blk finCur hB hodd hblk
    simp only [checkBlock] at hblk
    set w := blk % packBase
    set gap := w % 1024
    set w1 := w / 1024
    set s1 := w1 % 1024
    set w2 := w1 / 1024
    set kP := w2 % 1024
    set w3 := w2 / 1024
    set D := w3 % 1024
    set kI := w3 / 1024
    set p := cur + 2 * gap
    split_ifs at hblk with hcond
    · simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨hcomp, hwit⟩
      have hp_B : B < p + 2 := by omega
      have hp_odd : (p + 2) % 2 = 1 := by omega
      obtain ⟨hle, hfodd, htail⟩ := ih (p + 2) (blk / packBase) finCur hp_B hp_odd hblk
      refine ⟨by omega, hfodd, fun r hlo hhi hrp => ?_⟩
      by_cases hlt : r < p
      · exact absurd hrp (checkOddComposites_no_prime hB2 hprim hB hodd hcomp r hlo hlt)
      · by_cases heq : r = p
        · subst heq
          exact checkWitness_sound hq hrp.pos hwit
        · have hr_odd : r % 2 = 1 := by
            by_cases hr2 : r = 2
            · omega
            · exact Nat.odd_iff.mp (hrp.odd_of_ne_two hr2)
          exact htail r (by omega) hhi hrp

private lemma checkBlocks_sound {q B : ℕ} {smalls : List ℕ} {M : ℕ}
    (hq : 0 < q) (hB2 : 2 ≤ B) (hprim : checkPrimorial B smalls M = true) :
    ∀ (blocks : List (ℕ × ℕ)) (cur finCur : ℕ),
      B < cur → cur % 2 = 1 →
      checkBlocks q M cur blocks = some finCur →
      cur ≤ finCur ∧ finCur % 2 = 1 ∧
      ∀ p : ℕ, cur ≤ p → p < finCur → p.Prime → HasPWitness q p ∧ HasIWitness q p := by
  intro blocks
  induction blocks with
  | nil =>
    intro cur finCur _ hodd hblk
    simp only [checkBlocks, Option.some.injEq] at hblk
    subst hblk
    exact ⟨le_rfl, hodd, fun _ h1 h2 _ => by omega⟩
  | cons hd rest ih =>
    rcases hd with ⟨cnt, blk⟩
    intro cur finCur hB hodd hblk
    simp only [checkBlocks] at hblk
    cases h1 : checkBlock q M cur cnt blk with
    | none => rw [h1] at hblk; simp at hblk
    | some mid =>
      rw [h1] at hblk
      obtain ⟨hle1, hodd1, hcov1⟩ := checkBlock_sound hq hB2 hprim cnt cur blk mid hB hodd h1
      obtain ⟨hle2, hodd2, hcov2⟩ := ih mid finCur (by omega) hodd1 hblk
      refine ⟨le_trans hle1 hle2, hodd2, fun p hlo hhi hp => ?_⟩
      by_cases hmid : p < mid
      · exact hcov1 p hlo hmid hp
      · exact hcov2 p (by omega) hhi hp

/-- **Soundness of the packed pure-kernel witness-range checker:**
If `checkRange q B smalls M lo hi blocks = true`, then EVERY prime `p` with `lo ≤ p < hi`
has both a P-witness and an I-witness with respect to `q`. -/
theorem checkRange_sound {q B : ℕ} {smalls : List ℕ} {M lo hi : ℕ}
    {blocks : List (ℕ × ℕ)}
    (hchk : checkRange q B smalls M lo hi blocks = true) :
    ∀ p : ℕ, lo ≤ p → p < hi → p.Prime → HasPWitness q p ∧ HasIWitness q p := by
  unfold checkRange at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hq, hB2⟩, hBlo⟩, hloodd⟩, hprim⟩, hmatch⟩
  cases hblk : checkBlocks q M lo blocks with
  | none => rw [hblk] at hmatch; simp at hmatch
  | some finCur =>
    rw [hblk] at hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨hfin_le, htail⟩
    obtain ⟨hle, hfodd, hcov⟩ := checkBlocks_sound hq hB2 hprim blocks lo finCur hBlo hloodd hblk
    intro p hlo hhi hp
    by_cases hlt : p < finCur
    · exact hcov p hlo hlt hp
    · have hp_odd : p % 2 = 1 := by
        by_cases hp2 : p = 2
        · omega
        · exact Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have hp_lt_end : p < finCur + 2 * ((hi + 1 - finCur) / 2) := by omega
      exact absurd hp (checkOddComposites_no_prime hB2 hprim (by omega) hfodd htail p (by omega) hp_lt_end)

private lemma checkTree_sound {q B : ℕ} {smalls : List ℕ} {M : ℕ}
    (hq : 0 < q) (hB2 : 2 ≤ B) (hprim : checkPrimorial B smalls M = true) :
    ∀ (tree : WitnessTree) (lo hi : ℕ),
      B < lo → lo % 2 = 1 →
      checkTree q M lo hi tree = true →
      ∀ p : ℕ, lo ≤ p → p < hi → p.Prime → HasPWitness q p ∧ HasIWitness q p := by
  intro tree
  induction tree with
  | leaf cnt blk =>
    intro lo hi hBlo hloodd hchk
    simp only [checkTree] at hchk
    cases hblk : checkBlock q M lo cnt blk with
    | none => rw [hblk] at hchk; simp at hchk
    | some finCur =>
      rw [hblk] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hfin_le, htail⟩
      obtain ⟨hle, hfodd, hcov⟩ := checkBlock_sound hq hB2 hprim cnt lo blk finCur hBlo hloodd hblk
      intro p hlo hhi hp
      by_cases hlt : p < finCur
      · exact hcov p hlo hlt hp
      · have hp_odd : p % 2 = 1 := by
          by_cases hp2 : p = 2
          · omega
          · exact Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
        have hp_lt_end : p < finCur + 2 * ((hi + 1 - finCur) / 2) := by omega
        exact absurd hp (checkOddComposites_no_prime hB2 hprim (by omega) hfodd htail p (by omega) hp_lt_end)
  | node mid left right ihl ihr =>
    intro lo hi hBlo hloodd hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hlo_mid, hmid_hi⟩, hmid_odd⟩, hl⟩, hr⟩
    intro p hlo hhi hp
    by_cases hlt : p < mid
    · exact ihl lo mid hBlo hloodd hl p hlo hlt hp
    · exact ihr mid hi (by omega) hmid_odd hr p (by omega) hhi hp

/-- **Soundness of the balanced-tree pure-kernel witness-range checker:**
If `checkTreeRange q B smalls M lo hi tree = true`, then EVERY prime `p` with `lo ≤ p < hi`
has both a P-witness and an I-witness with respect to `q`. -/
theorem checkTreeRange_sound {q B : ℕ} {smalls : List ℕ} {M lo hi : ℕ}
    {tree : WitnessTree}
    (hchk : checkTreeRange q B smalls M lo hi tree = true) :
    ∀ p : ℕ, lo ≤ p → p < hi → p.Prime → HasPWitness q p ∧ HasIWitness q p := by
  unfold checkTreeRange at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hq, hB2⟩, hBlo⟩, hloodd⟩, hprim⟩, htree⟩
  exact checkTree_sound hq hB2 hprim tree lo hi hBlo hloodd htree

/-! ### Balanced Product-Tree Primorial Checker (`O(log B)` Kernel Depth) -/

/-- Balanced binary tree of small primes for `O(log k)` pure-kernel primorial evaluation. -/
inductive NatTree where
  | leaf (n : ℕ)
  | node (left right : NatTree)
  deriving Repr, DecidableEq

def NatTree.toList : NatTree → List ℕ
  | .leaf n => [n]
  | .node l r => l.toList ++ r.toList

def NatTree.allBounded (B : ℕ) : NatTree → Bool
  | .leaf n => 0 < n && n ≤ B
  | .node l r => l.allBounded B && r.allBounded B

def NatTree.prod : NatTree → ℕ
  | .leaf n => n
  | .node l r => l.prod * r.prod

/-- Check that `M` equals the product of the balanced `NatTree` `smalls` of integers in `(0, B]`. -/
def checkPrimorialTree (B : ℕ) (smalls : NatTree) (M : ℕ) : Bool :=
  smalls.allBounded B && (smalls.prod == M)

/-- Complete `O(log N)`-depth pure-kernel witness-range checker using a balanced `NatTree` primorial. -/
def checkTreeRangeFast (q B : ℕ) (smalls : NatTree) (M lo hi : ℕ) (tree : WitnessTree) : Bool :=
  (0 < q) &&
  (2 ≤ B) &&
  (B < lo) &&
  (lo % 2 == 1) &&
  checkPrimorialTree B smalls M &&
  checkTree q M lo hi tree

private lemma NatTree.allBounded_eq (B : ℕ) :
    ∀ t : NatTree, t.allBounded B = t.toList.all (fun r => 0 < r && r ≤ B)
  | .leaf n => by simp [NatTree.allBounded, NatTree.toList]
  | .node l r => by
      simp [NatTree.allBounded, NatTree.toList, List.all_append,
        NatTree.allBounded_eq B l, NatTree.allBounded_eq B r]

private lemma NatTree.prod_eq :
    ∀ t : NatTree, t.prod = t.toList.prod
  | .leaf n => by simp [NatTree.prod, NatTree.toList]
  | .node l r => by
      simp [NatTree.prod, NatTree.toList, List.prod_append,
        NatTree.prod_eq l, NatTree.prod_eq r]

private lemma checkPrimorialTree_sound {B : ℕ} {smalls : NatTree} {M : ℕ}
    (h : checkPrimorialTree B smalls M = true) : checkPrimorial B smalls.toList M = true := by
  unfold checkPrimorialTree at h
  unfold checkPrimorial
  rwa [NatTree.allBounded_eq, NatTree.prod_eq] at h

/-- **Soundness of `checkTreeRangeFast`:** if `checkTreeRangeFast q B smalls M lo hi tree = true`,
then EVERY prime `p` with `lo ≤ p < hi` has both a P-witness and an I-witness with respect to `q`. -/
theorem checkTreeRangeFast_sound {q B : ℕ} {smalls : NatTree} {M lo hi : ℕ}
    {tree : WitnessTree}
    (hchk : checkTreeRangeFast q B smalls M lo hi tree = true) :
    ∀ p : ℕ, lo ≤ p → p < hi → p.Prime → HasPWitness q p ∧ HasIWitness q p := by
  unfold checkTreeRangeFast at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hq, hB2⟩, hBlo⟩, hloodd⟩, hprimT⟩, htree⟩
  exact checkTree_sound hq hB2 (checkPrimorialTree_sound hprimT) tree lo hi hBlo hloodd htree

end CaraianiSemigroup
