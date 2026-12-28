/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Pure-Kernel Valuation-Based Base Certificate Verifier

This module provides a pure-kernel (natural-number arithmetic on lists and trees, zero
`native_decide`) verifier for the finite base certificates (`certs/base2_q*.json`) proving
hypotheses (i) and (ii) of Lemma C:
`1 ∈ W_q` and `r ∈ Aset q ∧ r ∈ Bset q` for every prime `r ≤ y` with `r ≠ q`.

Instead of materializing huge rational powers `g_i^{c_i}` (where `c_i` can reach `10^{12}`),
each generator `g_i` (`h = 1/2` or `g_q(m) = (qm + 1)/(2m)`) is certified once in `ℕ` by
multiplying out its sparse prime factorization over the smooth basis `ps`. For `q ≤ 19` each word
is checked prime-by-prime by summing only the nonzero exponent contributions `c_i * e_{i,j}` in
`ℕ`. For `q = 23, 29, 31` the exponent equations of a signed word at all basis primes are checked
at once, as one equation between packed exponent vectors with bounds on their entries
(keeping kernel reduction depth small with zero `set_option`). **Lemma G**
(`lemmaG_positive_relation_group`) is applied to the positive relation word for `1`, immediately
yielding inverses `r⁻¹ ∈ W_q` for free once `r ∈ W_q` is verified for each basis prime `r`.
-/

@[expose] public section

namespace CaraianiSemigroup

/-- A generator entry in a base certificate: `key = 0` represents `h = 1/2`, and odd `key = m ≥ 1`
represents `g_q(m) = (q * m + 1) / (2 * m)`. `numF` and `denF` are sparse factorizations
`(primeIndex, exponent)` indexing into the basis list `ps`. -/
structure GenFactor where
  key : ℕ
  numF : List (ℕ × ℕ)
  denF : List (ℕ × ℕ)
  deriving Repr, DecidableEq

/-- The rational value of a generator key (`0` for `hGen`, `m ≥ 1` for `gGen q m`). -/
def genVal (q key : ℕ) : ℚ :=
  if key = 0 then hGen else gGen q key

/-- Multiply out a sparse factorization `(idx, exp)` over a basis list `ps` in `ℕ`. -/
def evalFactorsNat (ps : List ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  fs.foldl (fun acc p => acc * (ps.getD p.1 0) ^ p.2) 1

/-- Total exponent assigned to index `j` in a sparse factorization list `fs`. -/
def countIdx (fs : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  fs.foldl (fun acc p => if p.1 == j then acc + p.2 else acc) 0

/-- Total numerator (`isNum = true`) or denominator (`isNum = false`) exponent of prime index `j`
across a generator word `w` over `gens`. Only adds terms with nonzero multiplicity. -/
def sumExpAt (isNum : Bool) (j : ℕ) : List GenFactor → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | g :: gs, c :: cs =>
      let e := countIdx (if isNum then g.numF else g.denF) j
      if e == 0 || c == 0 then sumExpAt isNum j gs cs
      else c * e + sumExpAt isNum j gs cs

/-- Check that a generator entry has in-bounds factorization indices, valid parity, and
cross-multiplies identically to `h = 1/2` or `(qm + 1)/(2m)` in `ℕ`. -/
def checkGen (q : ℕ) (ps : List ℕ) (g : GenFactor) : Bool :=
  let n := ps.length
  g.numF.all (fun p => p.1 < n) &&
  g.denF.all (fun p => p.1 < n) &&
  if g.key == 0 then
    evalFactorsNat ps g.numF * 2 == evalFactorsNat ps g.denF
  else
    (g.key % 2 == 1) &&
    (evalFactorsNat ps g.numF * (2 * g.key) == evalFactorsNat ps g.denF * (q * g.key + 1))

/-- Check that a word `w` over `gens` has exact valuation target `1` (`none`) or `ps[idx]`
(`some idx`) at every prime index `j < n`. -/
def checkWordEq (n : ℕ) (gens : List GenFactor) (w : List ℕ) (targetIdx : Option ℕ) : Bool :=
  (w.length == gens.length) &&
  (List.range n).all (fun j =>
    let pos := sumExpAt true j gens w
    let neg := sumExpAt false j gens w
    match targetIdx with
    | none => pos == neg
    | some idx => pos == neg + (if j == idx then 1 else 0))

/-- Check that `pwords[j]` evaluates to `ps[j]` for every `j`. -/
def checkPrimeWordsAux (n : ℕ) (gens : List GenFactor) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, w :: ws => checkWordEq n gens w (some j) && checkPrimeWordsAux n gens (j + 1) ws

/-- Check that `r` has a divisor `d` with `2 ≤ d` and `d * d ≤ r` (depth `≤ √r`). -/
def hasSmallDivisorAux (r d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
      if d * d > r then false
      else if r % d == 0 then true
      else hasSmallDivisorAux r (d + 1) fuel'

/-- Check that every prime `r` with `lo ≤ r < lo + len` and `r ≠ q` appears in `ps`
(structurally recursive on `fuel`). The interval splits have depth `O(log len)`. Each leaf
adds a trial division and, if that finds no divisor, a search in the list `ps`. -/
def checkPrimesInterval (q : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len =>
      if len == 0 then true
      else if len == 1 then
        if lo ≤ 1 || lo == q || hasSmallDivisorAux lo 2 lo then true
        else ps.contains lo
      else false
  | fuel + 1, lo, len =>
      if len == 0 then true
      else if len == 1 then
        if lo ≤ 1 || lo == q || hasSmallDivisorAux lo 2 lo then true
        else ps.contains lo
      else
        let half := len / 2
        checkPrimesInterval q ps fuel lo half &&
        checkPrimesInterval q ps fuel (lo + half) (len - half)

/-- Check that every prime `r ≤ y` with `r ≠ q` appears in `ps`. -/
def checkPrimesCovered (q y : ℕ) (ps : List ℕ) : Bool :=
  checkPrimesInterval q ps (y + 1) 0 (y + 1)

/-- Sum exponents across chunked generator/word lists (keeps kernel depth `O(nChunks + chunkSize)`). -/
def sumExpChunks (isNum : Bool) (j : ℕ) : List (List GenFactor) → List (List ℕ) → ℕ
  | [], _ => 0
  | _, [] => 0
  | gs :: gss, cs :: css => sumExpAt isNum j gs cs + sumExpChunks isNum j gss css

/-- Check that a chunked word `wss` has matching chunk lengths with `gss`. -/
def checkChunkLens : List (List GenFactor) → List (List ℕ) → Bool
  | [], [] => true
  | gs :: gss, cs :: css => (cs.length == gs.length) && checkChunkLens gss css
  | _, _ => false

/-- Check a chunked word `wss` over chunked generators `gss` at every prime index `j < n`. -/
def checkWordEqChunks (n : ℕ) (gss : List (List GenFactor)) (wss : List (List ℕ))
    (targetIdx : Option ℕ) : Bool :=
  checkChunkLens gss wss &&
  (List.range n).all (fun j =>
    let pos := sumExpChunks true j gss wss
    let neg := sumExpChunks false j gss wss
    match targetIdx with
    | none => pos == neg
    | some idx => pos == neg + (if j == idx then 1 else 0))

/-- Check that `pwords[j]` evaluates to `ps[j]` for every `j` (chunked representation). -/
def checkPrimeWordsChunksAux (n : ℕ) (gss : List (List GenFactor)) : ℕ → List (List (List ℕ)) → Bool
  | _, [] => true
  | j, w :: ws => checkWordEqChunks n gss w (some j) && checkPrimeWordsChunksAux n gss (j + 1) ws

/-- Complete low-depth decidable pure-kernel check for a chunked base certificate. -/
def checkBaseCertChunks (q y : ℕ) (ps : List ℕ) (gss : List (List GenFactor))
    (relChunks : List (List ℕ)) (pwordChunks : List (List (List ℕ))) : Bool :=
  gss.any (fun gs => 0 < gs.length) &&
  ps.all (fun p => 0 < p) &&
  gss.all (fun gs => gs.all (checkGen q ps)) &&
  relChunks.all (fun cs => cs.all (fun c => 0 < c)) &&
  checkWordEqChunks ps.length gss relChunks none &&
  (pwordChunks.length == ps.length) &&
  checkPrimeWordsChunksAux ps.length gss 0 pwordChunks &&
  checkPrimesCovered q y ps

/-- Complete decidable pure-kernel check for a base certificate `(q, y, ps, gens, relWord, pwords)`. -/
def checkBaseCert (q y : ℕ) (ps : List ℕ) (gens : List GenFactor)
    (relWord : List ℕ) (pwords : List (List ℕ)) : Bool :=
  (0 < gens.length) &&
  ps.all (fun p => 0 < p) &&
  gens.all (checkGen q ps) &&
  relWord.all (fun c => 0 < c) &&
  checkWordEq ps.length gens relWord none &&
  (pwords.length == ps.length) &&
  checkPrimeWordsAux ps.length gens 0 pwords &&
  checkPrimesCovered q y ps

/-- Product of `genVal q g.key ^ c` along parallel lists `gens` and `w`. -/
def wordProd (q : ℕ) : List GenFactor → List ℕ → ℚ
  | [], _ => 1
  | _, [] => 1
  | g :: gs, c :: cs => (genVal q g.key) ^ c * wordProd q gs cs

/-! ### Soundness Lemmas -/

private lemma countIdx_foldl_shift (fs : List (ℕ × ℕ)) (j a : ℕ) :
    fs.foldl (fun acc p => if p.1 == j then acc + p.2 else acc) a =
    a + countIdx fs j := by
  induction fs generalizing a with
  | nil => simp [countIdx]
  | cons p fs ih =>
    simp only [countIdx, List.foldl_cons] at ih ⊢
    by_cases h : p.1 == j
    · simp only [h, ↓reduceIte, zero_add]
      rw [ih (a + p.2), ih p.2]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih a

private lemma evalFactorsNat_foldl_shift (ps : List ℕ) (fs : List (ℕ × ℕ)) (a : ℕ) :
    fs.foldl (fun acc p => acc * (ps.getD p.1 0) ^ p.2) a = a * evalFactorsNat ps fs := by
  induction fs generalizing a with
  | nil => simp [evalFactorsNat]
  | cons p fs ih =>
    simp only [evalFactorsNat, List.foldl_cons, one_mul] at ih ⊢
    rw [ih (a * (ps.getD p.1 0) ^ p.2), ih ((ps.getD p.1 0) ^ p.2), mul_assoc]

private lemma evalFactorsNat_eq_prod (ps : List ℕ) (fs : List (ℕ × ℕ))
    (hbounds : ∀ p ∈ fs, p.1 < ps.length) :
    evalFactorsNat ps fs = ∏ j ∈ Finset.range ps.length, (ps.getD j 0) ^ (countIdx fs j) := by
  induction fs with
  | nil => simp [evalFactorsNat, countIdx]
  | cons p fs ih =>
    have hp : p.1 < ps.length := hbounds p List.mem_cons_self
    have hfs : ∀ x ∈ fs, x.1 < ps.length := fun x hx => hbounds x (List.mem_cons_of_mem p hx)
    simp only [evalFactorsNat, List.foldl_cons, one_mul]
    rw [evalFactorsNat_foldl_shift, ih hfs]
    have hcnt : ∀ j ∈ Finset.range ps.length,
        (ps.getD j 0) ^ (countIdx (p :: fs) j) =
        (if p.1 = j then (ps.getD j 0) ^ p.2 else 1) *
        (ps.getD j 0) ^ (countIdx fs j) := by
      intro j _
      simp only [countIdx, List.foldl_cons]
      by_cases h : p.1 = j
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte, zero_add]
        rw [countIdx_foldl_shift fs p.1 0, countIdx_foldl_shift fs p.1 p.2, zero_add, pow_add]
      · have hb : (p.1 == j) = false := beq_false_of_ne h
        simp only [h, ↓reduceIte, hb, Bool.false_eq_true, one_mul]
    rw [Finset.prod_congr rfl hcnt, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq (Finset.range ps.length) p.1 (fun j => (ps.getD j 0) ^ p.2)]
    simp [Finset.mem_range.mpr hp]

private lemma basis_prod_pos_fn (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) (f : ℕ → ℕ) :
    (0 : ℚ) < ∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (f j) := by
  refine Finset.prod_pos fun j hj => ?_
  have hjlt : j < ps.length := Finset.mem_range.mp hj
  have hmem : ps.getD j 0 ∈ ps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
    exact List.getElem_mem hjlt
  have hp : 0 < ps.getD j 0 := hpos _ hmem
  positivity

private lemma sumExpAt_cons (isNum : Bool) (j : ℕ) (g : GenFactor) (gs : List GenFactor)
    (c : ℕ) (cs : List ℕ) :
    sumExpAt isNum j (g :: gs) (c :: cs) =
      c * countIdx (if isNum then g.numF else g.denF) j + sumExpAt isNum j gs cs := by
  conv_lhs => unfold sumExpAt
  dsimp only
  by_cases h : (countIdx (if isNum then g.numF else g.denF) j == 0 || c == 0) = true
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with he | hc
    · rw [he, mul_zero, zero_add]
    · rw [hc, zero_mul, zero_add]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]

private lemma checkGen_sound {q : ℕ} (_hq : 0 < q) {ps : List ℕ}
    (hpos : ∀ p ∈ ps, 0 < p) {g : GenFactor} (hg : checkGen q ps g = true) :
    genVal q g.key ∈ Wq q ∧
    genVal q g.key =
      (∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (countIdx g.numF j)) /
      (∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (countIdx g.denF j)) := by
  unfold checkGen at hg
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  rcases hg with ⟨⟨hnb, hdb⟩, hchk⟩
  have hnum_eq : (evalFactorsNat ps g.numF : ℚ) =
      ∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (countIdx g.numF j) := by
    rw [evalFactorsNat_eq_prod ps g.numF hnb]
    push_cast; rfl
  have hden_eq : (evalFactorsNat ps g.denF : ℚ) =
      ∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (countIdx g.denF j) := by
    rw [evalFactorsNat_eq_prod ps g.denF hdb]
    push_cast; rfl
  have hden_pos : (0 : ℚ) < (evalFactorsNat ps g.denF : ℚ) := by
    rw [hden_eq]
    exact basis_prod_pos_fn ps hpos (countIdx g.denF)
  by_cases h0 : g.key = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
    refine ⟨by simp [genVal, h0, hGen_mem_Wq], ?_⟩
    rw [← hnum_eq, ← hden_eq]
    simp only [genVal, h0, ↓reduceIte, hGen]
    rw [div_eq_div_iff (by norm_num) (ne_of_gt hden_pos)]
    have hQ : (evalFactorsNat ps g.numF : ℚ) * 2 = (evalFactorsNat ps g.denF : ℚ) := by
      exact_mod_cast hchk
    linarith
  · have hb0 : (g.key == 0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
    have hodd : Odd g.key := Nat.odd_iff.mpr hchk.1
    have hkey_pos : 0 < g.key := by rcases hodd with ⟨k, hk⟩; omega
    refine ⟨by simp [genVal, h0, gGen_mem_Wq hodd], ?_⟩
    rw [← hnum_eq, ← hden_eq]
    simp only [genVal, h0, ↓reduceIte, gGen]
    rw [div_eq_div_iff (by positivity) (ne_of_gt hden_pos)]
    have hQ : (evalFactorsNat ps g.numF : ℚ) * (2 * (g.key : ℚ)) =
        (evalFactorsNat ps g.denF : ℚ) * ((q : ℚ) * (g.key : ℚ) + 1) := by
      exact_mod_cast hchk.2
    linarith

private lemma wordProd_eq_sumExpAt {q : ℕ} (hq : 0 < q) {ps : List ℕ}
    (hpos : ∀ p ∈ ps, 0 < p) (gs : List GenFactor) (cs : List ℕ)
    (hlen : cs.length = gs.length)
    (hgens : ∀ g ∈ gs, checkGen q ps g = true) :
    wordProd q gs cs =
      (∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j gs cs)) /
      (∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j gs cs)) := by
  induction gs generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [wordProd, sumExpAt]
    | cons _ _ => simp at hlen
  | cons g gs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hlen' : cs.length = gs.length := Nat.succ.inj hlen
      have hg := (checkGen_sound hq hpos (hgens g List.mem_cons_self)).2
      have htail := ih cs hlen' (fun g' hg' => hgens g' (List.mem_cons_of_mem g hg'))
      simp only [wordProd]
      rw [hg, htail, div_pow, div_mul_div_comm]
      congr 1
      · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [sumExpAt_cons true j g gs c cs]
        simp only [↓reduceIte, pow_add, ← pow_mul, mul_comm (countIdx g.numF j) c]
      · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [sumExpAt_cons false j g gs c cs]
        simp only [Bool.false_eq_true, ↓reduceIte, pow_add, ← pow_mul, mul_comm (countIdx g.denF j) c]

private lemma checkWordEq_none_sound {q : ℕ} (hq : 0 < q) {ps : List ℕ}
    (hpos : ∀ p ∈ ps, 0 < p) {gens : List GenFactor}
    (hgens : ∀ g ∈ gens, checkGen q ps g = true) {w : List ℕ}
    (hw : checkWordEq ps.length gens w none = true) :
    w.length = gens.length ∧ wordProd q gens w = 1 := by
  unfold checkWordEq at hw
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw
  rcases hw with ⟨hlen, hall⟩
  refine ⟨hlen, ?_⟩
  rw [wordProd_eq_sumExpAt hq hpos gens w hlen hgens]
  have hnum_eq :
      ∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j gens w) =
      ∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j gens w) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hall j (Finset.mem_range.mp hj)]
  rw [hnum_eq, div_self (ne_of_gt (basis_prod_pos_fn ps hpos (fun j => sumExpAt false j gens w)))]

private lemma checkWordEq_some_sound {q : ℕ} (hq : 0 < q) {ps : List ℕ}
    (hpos : ∀ p ∈ ps, 0 < p) {gens : List GenFactor}
    (hgens : ∀ g ∈ gens, checkGen q ps g = true) {w : List ℕ} {idx : ℕ}
    (hidx : idx < ps.length)
    (hw : checkWordEq ps.length gens w (some idx) = true) :
    wordProd q gens w = (ps.getD idx 0 : ℚ) := by
  unfold checkWordEq at hw
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw
  rcases hw with ⟨hlen, hall⟩
  rw [wordProd_eq_sumExpAt hq hpos gens w hlen hgens]
  have hden_pos := basis_prod_pos_fn ps hpos (fun j => sumExpAt false j gens w)
  have hnum_eq :
      ∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j gens w) =
      (ps.getD idx 0 : ℚ) *
      ∏ j ∈ Finset.range ps.length, ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j gens w) := by
    have hsplit : ∀ j ∈ Finset.range ps.length,
        ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j gens w) =
        (if idx = j then (ps.getD j 0 : ℚ) else 1) *
        ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j gens w) := by
      intro j hj
      rw [hall j (Finset.mem_range.mp hj)]
      by_cases h : idx = j
      · subst h; simp [pow_add, mul_comm]
      · simp [h, Ne.symm h]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq (Finset.range ps.length) idx (fun j => (ps.getD j 0 : ℚ))]
    simp [Finset.mem_range.mpr hidx]
  rw [hnum_eq, mul_div_cancel_right₀ _ (ne_of_gt hden_pos)]

private lemma wordProd_eq_fin_prod (q : ℕ) (gens : List GenFactor) (w : List ℕ)
    (hlen : w.length = gens.length) :
    wordProd q gens w =
      ∏ i : Fin gens.length, (genVal q (gens.get i).key) ^ (w.getD i.1 0) := by
  induction gens generalizing w with
  | nil =>
    cases w with
    | nil => simp [wordProd]
    | cons _ _ => simp at hlen
  | cons g gs ih =>
    cases w with
    | nil => simp at hlen
    | cons c cs =>
      simp only [wordProd, List.length_cons, Fin.prod_univ_succ]
      congr 1
      exact ih cs (Nat.succ.inj hlen)

private lemma wordProd_mem_subsemigroup {q : ℕ} (S : Subsemigroup ℚ)
    (h1 : (1 : ℚ) ∈ S) (gs : List GenFactor) (w : List ℕ)
    (hgs : ∀ g ∈ gs, genVal q g.key ∈ S) :
    wordProd q gs w ∈ S := by
  induction gs generalizing w with
  | nil => simpa [wordProd] using h1
  | cons g gs ih =>
    cases w with
    | nil => simpa [wordProd] using h1
    | cons c cs =>
      simp only [wordProd]
      have htail : wordProd q gs cs ∈ S :=
        ih cs (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
      cases c with
      | zero => simpa using htail
      | succ c' =>
        exact S.mul_mem
          (subsemigroup_pow_mem (hgs g List.mem_cons_self) (Nat.succ_pos c')) htail

private lemma checkPrimeWordsAux_sound {n : ℕ} {gens : List GenFactor}
    {j0 : ℕ} {pwords : List (List ℕ)}
    (hchk : checkPrimeWordsAux n gens j0 pwords = true)
    {k : ℕ} (hk : k < pwords.length) :
    checkWordEq n gens (pwords.getD k []) (some (j0 + k)) = true := by
  induction pwords generalizing j0 k with
  | nil => simp at hk
  | cons w ws ih =>
    simp only [checkPrimeWordsAux, Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have hk' : k' < ws.length := Nat.lt_of_succ_lt_succ hk
      have h := ih hchk.2 hk'
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h

private lemma hasSmallDivisorAux_false_of_prime {r : ℕ} (hrp : r.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → hasSmallDivisorAux r d fuel = false := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel' ih =>
    intro d hd
    simp only [hasSmallDivisorAux]
    split_ifs with hgt hdvd
    · rfl
    · exfalso
      have hdiv : d ∣ r := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
      rcases hrp.eq_one_or_self_of_dvd d hdiv with h1 | hself
      · omega
      · rw [hself] at hgt
        have : 2 * r ≤ r * r := Nat.mul_le_mul_right r hrp.two_le
        omega
    · exact ih (d + 1) (by omega)

private lemma checkPrimesInterval_sound {q : ℕ} {ps : List ℕ} :
    ∀ (fuel lo len : ℕ), checkPrimesInterval q ps fuel lo len = true →
      ∀ r : ℕ, lo ≤ r → r < lo + len → r.Prime → r ≠ q → r ∈ ps := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hchk r hlo hhi hrp hrq
    unfold checkPrimesInterval at hchk
    by_cases h0 : len = 0
    · omega
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases h1 : len = 1
      · have h1b : (len == 1) = true := beq_iff_eq.mpr h1
        simp only [h1b, ↓reduceIte] at hchk
        have hreq : r = lo := by omega
        subst hreq
        have hle1 : decide (r ≤ 1) = false := decide_eq_false (by have := hrp.two_le; omega)
        have hne : (r == q) = false := beq_false_of_ne hrq
        have hnd := hasSmallDivisorAux_false_of_prime hrp r 2 le_rfl
        simp only [hle1, hne, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          List.contains_iff_mem] at hchk
        exact hchk
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hchk
  | succ fuel ih =>
    intro lo len hchk r hlo hhi hrp hrq
    unfold checkPrimesInterval at hchk
    by_cases h0 : len = 0
    · omega
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases h1 : len = 1
      · have h1b : (len == 1) = true := beq_iff_eq.mpr h1
        simp only [h1b, ↓reduceIte] at hchk
        have hreq : r = lo := by omega
        subst hreq
        have hle1 : decide (r ≤ 1) = false := decide_eq_false (by have := hrp.two_le; omega)
        have hne : (r == q) = false := beq_false_of_ne hrq
        have hnd := hasSmallDivisorAux_false_of_prime hrp r 2 le_rfl
        simp only [hle1, hne, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          List.contains_iff_mem] at hchk
        exact hchk
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        set half := len / 2
        by_cases hlt : r < lo + half
        · exact ih lo half hchk.1 r hlo hlt hrp hrq
        · exact ih (lo + half) (len - half) hchk.2 r (by omega) (by omega) hrp hrq

private lemma checkPrimesCovered_sound {q y : ℕ} {ps : List ℕ}
    (hchk : checkPrimesCovered q y ps = true)
    {r : ℕ} (hry : r ≤ y) (hrp : r.Prime) (hrq : r ≠ q) :
    r ∈ ps :=
  checkPrimesInterval_sound (y + 1) 0 (y + 1) hchk r (Nat.zero_le r) (by omega) hrp hrq

/-- **Soundness of the pure-kernel base certificate verifier:**
If `checkBaseCert q y ps gens relWord pwords = true` for `q > 0`, then `1 ∈ W_q` and every
prime `r ≤ y` with `r ≠ q` satisfies `r ∈ Aset q ∧ r ∈ Bset q` (i.e. `r, r⁻¹ ∈ W_q`). -/
theorem baseCert_sound {q y : ℕ} (hq : 0 < q) {ps : List ℕ} {gens : List GenFactor}
    {relWord : List ℕ} {pwords : List (List ℕ)}
    (hcert : checkBaseCert q y ps gens relWord pwords = true) :
    (1 : ℚ) ∈ Wq q ∧
      ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q := by
  unfold checkBaseCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hglen, hps_pos⟩, hgens_chk⟩, hrel_pos⟩, hrel_eq⟩, hpw_len⟩, hpw_chk⟩, hcov⟩
  rw [List.all_eq_true] at hps_pos hgens_chk hrel_pos
  have hpos : ∀ p ∈ ps, 0 < p := fun p hp => by simpa using hps_pos p hp
  have hgens : ∀ g ∈ gens, checkGen q ps g = true := hgens_chk
  obtain ⟨hrel_len, hrel_prod⟩ := checkWordEq_none_sound hq hpos hgens hrel_eq
  -- Apply Lemma G to the generator family `gens` with positive exponents `relWord`.
  let gFun : Fin gens.length → ℚ := fun i => genVal q (gens.get i).key
  let eFun : Fin gens.length → ℕ := fun i => relWord.getD i.1 0
  have hg_ne : ∀ i : Fin gens.length, gFun i ≠ 0 := by
    intro i
    have hgi := hgens (gens.get i) (List.get_mem gens i)
    have hval := (checkGen_sound hq hpos hgi).2
    have hnum_pos := basis_prod_pos_fn ps hpos (countIdx (gens.get i).numF)
    have hden_pos := basis_prod_pos_fn ps hpos (countIdx (gens.get i).denF)
    dsimp only [gFun]
    rw [hval]
    exact div_ne_zero (ne_of_gt hnum_pos) (ne_of_gt hden_pos)
  have he_pos : ∀ i : Fin gens.length, 0 < eFun i := by
    intro i
    have hi_lt : i.1 < relWord.length := by rw [hrel_len]; exact i.2
    have hmem : relWord.getD i.1 0 ∈ relWord := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
      exact List.getElem_mem hi_lt
    have h := hrel_pos _ hmem
    simpa [eFun] using h
  have hprod1 : ∏ i : Fin gens.length, gFun i ^ eFun i = 1 := by
    rw [← wordProd_eq_fin_prod q gens relWord hrel_len]
    exact hrel_prod
  classical
  let Sfin : Finset ℚ := Finset.univ.image gFun
  let cFun : ℚ → ℕ := fun x => ∑ i ∈ Finset.univ.filter (fun i => gFun i = x), eFun i
  have hSfin_ne : Sfin.Nonempty := by
    refine ⟨gFun ⟨0, hglen⟩, Finset.mem_image.mpr ⟨⟨0, hglen⟩, Finset.mem_univ _, rfl⟩⟩
  have hS0 : ∀ s ∈ Sfin, s ≠ 0 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact hg_ne i
  have hc1 : ∀ s ∈ Sfin, 1 ≤ cFun s := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    have hi_mem : i ∈ Finset.univ.filter (fun j => gFun j = gFun i) := by simp
    have hle := Finset.single_le_sum (f := eFun) (fun _ _ => Nat.zero_le _) hi_mem
    have := he_pos i
    dsimp only [cFun]
    omega
  have hrel_fin : ∏ s ∈ Sfin, s ^ cFun s = 1 := by
    have h1 : ∏ s ∈ Sfin, s ^ cFun s =
        ∏ s ∈ Sfin, ∏ i ∈ Finset.univ.filter (fun i => gFun i = s), gFun i ^ eFun i := by
      refine Finset.prod_congr rfl fun s _ => ?_
      dsimp only [cFun]
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h1, Finset.prod_fiberwise_of_maps_to (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
    exact hprod1
  obtain ⟨h1S_imp, hinvS⟩ := lemmaG_positive_relation_group hS0 hc1 hrel_fin
  have h1S : (1 : ℚ) ∈ Subsemigroup.closure (Sfin : Set ℚ) := h1S_imp hSfin_ne
  set S := Subsemigroup.closure (Sfin : Set ℚ)
  have hS_le : S ≤ Wq q := by
    rw [Subsemigroup.closure_le]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (checkGen_sound hq hpos (hgens (gens.get i) (List.get_mem gens i))).1
  have hg_in_S : ∀ g ∈ gens, genVal q g.key ∈ S := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact Subsemigroup.subset_closure (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨hS_le h1S, fun r hry hrp hrq => ?_⟩
  have hr_mem : r ∈ ps := checkPrimesCovered_sound hcov hry hrp hrq
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hr_mem
  have hidx_lt : idx.1 < pwords.length := by rw [hpw_len]; exact idx.2
  have hw_chk : checkWordEq ps.length gens (pwords.getD idx.1 []) (some idx.1) = true := by
    simpa using checkPrimeWordsAux_sound hpw_chk hidx_lt
  have hw_val : wordProd q gens (pwords.getD idx.1 []) = (ps.getD idx.1 0 : ℚ) :=
    checkWordEq_some_sound hq hpos hgens idx.2 hw_chk
  have hps_eq : ps.getD idx.1 0 = r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2]
    simpa using hidx
  have hrS : (r : ℚ) ∈ S := by
    rw [← hps_eq, ← hw_val]
    exact wordProd_mem_subsemigroup S h1S gens _ hg_in_S
  have hriS : ((r : ℚ)⁻¹) ∈ S := hinvS (r : ℚ) hrS
  exact ⟨⟨hrp.pos, hS_le hrS⟩, ⟨hrp.pos, hS_le hriS⟩⟩

private lemma sumExpAt_append (isNum : Bool) (j : ℕ) (gs₁ gs₂ : List GenFactor) (cs₁ cs₂ : List ℕ)
    (hlen : cs₁.length = gs₁.length) :
    sumExpAt isNum j (gs₁ ++ gs₂) (cs₁ ++ cs₂) =
      sumExpAt isNum j gs₁ cs₁ + sumExpAt isNum j gs₂ cs₂ := by
  induction gs₁ generalizing cs₁ with
  | nil =>
    cases cs₁ with
    | nil => simp [sumExpAt]
    | cons _ _ => simp at hlen
  | cons g gs₁ ih =>
    cases cs₁ with
    | nil => simp at hlen
    | cons c cs₁ =>
      simp only [List.cons_append]
      rw [sumExpAt_cons, sumExpAt_cons, ih cs₁ (Nat.succ.inj hlen), Nat.add_assoc]

private lemma checkChunkLens_sound {gss : List (List GenFactor)} {wss : List (List ℕ)}
    (h : checkChunkLens gss wss = true) :
    wss.flatten.length = gss.flatten.length ∧
    ∀ (isNum : Bool) (j : ℕ), sumExpChunks isNum j gss wss = sumExpAt isNum j gss.flatten wss.flatten := by
  induction gss generalizing wss with
  | nil =>
    cases wss with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | cons _ _ => simp [checkChunkLens] at h
  | cons gs gss ih =>
    cases wss with
    | nil => simp [checkChunkLens] at h
    | cons cs wss =>
      simp only [checkChunkLens, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hlen_tail, hsum_tail⟩ := ih h.2
      refine ⟨by simp [h.1, hlen_tail], fun isNum j => ?_⟩
      simp only [sumExpChunks, List.flatten_cons]
      rw [sumExpAt_append isNum j gs gss.flatten cs wss.flatten h.1, hsum_tail]

private lemma checkWordEqChunks_sound {n : ℕ} {gss : List (List GenFactor)} {wss : List (List ℕ)}
    {t : Option ℕ} (h : checkWordEqChunks n gss wss t = true) :
    checkWordEq n gss.flatten wss.flatten t = true := by
  unfold checkWordEqChunks at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hlen, hsum⟩ := checkChunkLens_sound h.1
  unfold checkWordEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨hlen, fun j hj => ?_⟩
  have h1 := h.2 j hj
  rw [hsum true j, hsum false j] at h1
  cases t with
  | none => exact h1
  | some idx => simpa only [beq_iff_eq] using h1

private lemma checkPrimeWordsChunksAux_sound {n : ℕ} {gss : List (List GenFactor)} :
    ∀ (j0 : ℕ) (pwc : List (List (List ℕ))),
      checkPrimeWordsChunksAux n gss j0 pwc = true →
      checkPrimeWordsAux n gss.flatten j0 (pwc.map List.flatten) = true := by
  intro j0 pwc
  induction pwc generalizing j0 with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro h
    simp only [checkPrimeWordsChunksAux, Bool.and_eq_true] at h
    simp only [List.map_cons, checkPrimeWordsAux, Bool.and_eq_true]
    exact ⟨checkWordEqChunks_sound h.1, ih (j0 + 1) h.2⟩

/-- **Soundness of the chunked low-depth pure-kernel base certificate verifier:**
If `checkBaseCertChunks q y ps gss relChunks pwordChunks = true` for `q > 0`, then `1 ∈ W_q`
and every prime `r ≤ y` with `r ≠ q` satisfies `r ∈ Aset q ∧ r ∈ Bset q`. -/
theorem baseCertChunks_sound {q y : ℕ} (hq : 0 < q) {ps : List ℕ}
    {gss : List (List GenFactor)} {relChunks : List (List ℕ)}
    {pwordChunks : List (List (List ℕ))}
    (hcert : checkBaseCertChunks q y ps gss relChunks pwordChunks = true) :
    (1 : ℚ) ∈ Wq q ∧
      ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q := by
  unfold checkBaseCertChunks at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hany, hps_pos⟩, hgens_chk⟩, hrel_pos⟩, hrel_eq⟩, hpw_len⟩, hpw_chk⟩, hcov⟩
  apply baseCert_sound hq (ps := ps) (gens := gss.flatten)
    (relWord := relChunks.flatten) (pwords := pwordChunks.map List.flatten)
  unfold checkBaseCert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_map]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, hps_pos⟩, ?_⟩, ?_⟩, checkWordEqChunks_sound hrel_eq⟩, hpw_len⟩,
    checkPrimeWordsChunksAux_sound 0 pwordChunks hpw_chk⟩, hcov⟩
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨gs, hgs_mem, hgs_pos⟩
    have hpos : 0 < gs.length := decide_eq_true_eq.mp hgs_pos
    have hne : gs ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil gs hne
    exact List.length_pos_of_mem (List.mem_flatten.mpr ⟨gs, hgs_mem, hg⟩)
  · rw [List.all_eq_true] at hgens_chk ⊢
    intro g hg
    rcases List.mem_flatten.mp hg with ⟨gs, hgs_mem, hg_mem⟩
    exact (List.all_eq_true.mp (hgens_chk gs hgs_mem)) g hg_mem
  · rw [List.all_eq_true] at hrel_pos ⊢
    intro c hc
    rcases List.mem_flatten.mp hc with ⟨cs, hcs_mem, hc_mem⟩
    exact (List.all_eq_true.mp (hrel_pos cs hcs_mem)) c hc_mem

/-! ### Sparse Signed-Word Base Certificate Verifier (Pure-Kernel) -/

/-- Balanced binary tree of certified generators for `O(log m)` pure-kernel lookup. -/
inductive GenTree where
  | leaf (g : GenFactor)
  | node (lsize : ℕ) (left right : GenTree)
  deriving Repr, DecidableEq

/-- Parallel positive-exponent tree for the single group-closure relation `∏ g_i^{c_i} = 1`. -/
inductive RelTree where
  | leaf (c : ℕ)
  | node (left right : RelTree)
  deriving Repr, DecidableEq

/-- A sparse signed integer word `posW / negW` over generator indices into a `GenTree`. -/
structure SignedWord where
  posW : List (ℕ × ℕ)
  negW : List (ℕ × ℕ)
  deriving Repr, DecidableEq

def GenTree.get? : GenTree → ℕ → Option GenFactor
  | .leaf g, 0 => some g
  | .leaf _, _ + 1 => none
  | .node lsz l r, i => if i < lsz then l.get? i else r.get? (i - lsz)

def GenTree.toList : GenTree → List GenFactor
  | .leaf g => [g]
  | .node _ l r => l.toList ++ r.toList

def RelTree.toList : RelTree → List ℕ
  | .leaf c => [c]
  | .node l r => l.toList ++ r.toList

def GenTree.allGen (p : GenFactor → Bool) : GenTree → Bool
  | .leaf g => p g
  | .node _ l r => l.allGen p && r.allGen p

def checkRelShape : GenTree → RelTree → Bool
  | .leaf _, .leaf c => 0 < c
  | .node _ l r, .node rl rr => checkRelShape l rl && checkRelShape r rr
  | _, _ => false

def sumRelAt (isNum : Bool) (j : ℕ) : GenTree → RelTree → ℕ
  | .leaf g, .leaf c =>
      let e := countIdx (if isNum then g.numF else g.denF) j
      if e == 0 || c == 0 then 0 else c * e
  | .node _ l r, .node rl rr => sumRelAt isNum j l rl + sumRelAt isNum j r rr
  | _, _ => 0

def checkRelEq (n : ℕ) (gt : GenTree) (rt : RelTree) : Bool :=
  checkRelShape gt rt &&
  (List.range n).all (fun j => sumRelAt true j gt rt == sumRelAt false j gt rt)

def resolveList (gt : GenTree) : List (ℕ × ℕ) → Option (List (GenFactor × ℕ))
  | [] => some []
  | (idx, c) :: rest =>
      match gt.get? idx, resolveList gt rest with
      | some g, some gs => some ((g, c) :: gs)
      | _, _ => none

def sumResolved (isNum : Bool) (j : ℕ) : List (GenFactor × ℕ) → ℕ
  | [] => 0
  | (g, c) :: rest =>
      let e := countIdx (if isNum then g.numF else g.denF) j
      if e == 0 || c == 0 then sumResolved isNum j rest
      else c * e + sumResolved isNum j rest

def checkSignedWord (n : ℕ) (gt : GenTree) (sw : SignedWord) (idx : ℕ) : Bool :=
  match resolveList gt sw.posW, resolveList gt sw.negW with
  | some pL, some nL =>
      (List.range n).all (fun j =>
        let pos := sumResolved true j pL + sumResolved false j nL
        let neg := sumResolved false j pL + sumResolved true j nL
        pos == neg + (if j == idx then 1 else 0))
  | _, _ => false

def checkSignedWordsAux (n : ℕ) (gt : GenTree) : ℕ → List SignedWord → Bool
  | _, [] => true
  | j, sw :: rest => checkSignedWord n gt sw j && checkSignedWordsAux n gt (j + 1) rest

/-- Balanced binary tree of sparse signed prime words for `O(log n)` elaboration depth. -/
inductive SignedWordTree where
  | leaf (sw : SignedWord)
  | node (left right : SignedWordTree)
  deriving Repr, DecidableEq

def SignedWordTree.toList : SignedWordTree → List SignedWord
  | .leaf sw => [sw]
  | .node l r => l.toList ++ r.toList

def checkSignedWordTreeAux (n : ℕ) (gt : GenTree) : ℕ → SignedWordTree → Option ℕ
  | j, .leaf sw => if checkSignedWord n gt sw j then some (j + 1) else none
  | j, .node l r =>
      match checkSignedWordTreeAux n gt j l with
      | none => none
      | some mid => checkSignedWordTreeAux n gt mid r

/-- Complete low-depth pure-kernel verifier for a sparse signed-word base certificate
`(q, y, ps, gt, rt, swt)`: checks one positive relation `rt` over `gt` (triggering Lemma G)
and one sparse signed word `posW / negW` per basis prime in `ps`. -/
def checkBaseCertSigned (q y : ℕ) (ps : List ℕ) (gt : GenTree) (rt : RelTree)
    (swt : SignedWordTree) : Bool :=
  ps.all (fun p => 0 < p) &&
  gt.allGen (checkGen q ps) &&
  checkRelEq ps.length gt rt &&
  (match checkSignedWordTreeAux ps.length gt 0 swt with
   | some cnt => cnt == ps.length
   | none => false) &&
  checkPrimesCovered q y ps

private lemma GenTree.toList_ne_nil (gt : GenTree) : 0 < gt.toList.length := by
  induction gt with
  | leaf _ => simp [GenTree.toList]
  | node _ l r ihl _ => simp [GenTree.toList]; omega

private lemma GenTree.mem_toList_of_get? :
    ∀ (gt : GenTree) (i : ℕ) (g : GenFactor), gt.get? i = some g → g ∈ gt.toList
  | .leaf g', 0, g, h => by simp [GenTree.get?] at h; subst h; simp [GenTree.toList]
  | .leaf _, _ + 1, _, h => by simp [GenTree.get?] at h
  | .node lsz l r, i, g, h => by
    simp only [GenTree.get?] at h
    split_ifs at h with hi
    · exact List.mem_append_left _ (GenTree.mem_toList_of_get? l i g h)
    · exact List.mem_append_right _ (GenTree.mem_toList_of_get? r (i - lsz) g h)

private lemma GenTree.allGen_sound {p : GenFactor → Bool} :
    ∀ (gt : GenTree), gt.allGen p = true → ∀ g ∈ gt.toList, p g = true
  | .leaf g', h, g, hg => by simp [GenTree.toList] at hg; subst hg; exact h
  | .node _ l r, h, g, hg => by
    simp only [GenTree.allGen, Bool.and_eq_true] at h
    simp only [GenTree.toList, List.mem_append] at hg
    rcases hg with hl | hr
    · exact GenTree.allGen_sound l h.1 g hl
    · exact GenTree.allGen_sound r h.2 g hr

private lemma checkRelShape_sound :
    ∀ (gt : GenTree) (rt : RelTree), checkRelShape gt rt = true →
      rt.toList.length = gt.toList.length ∧
      (∀ c ∈ rt.toList, 0 < c) ∧
      (∀ (isNum : Bool) (j : ℕ), sumRelAt isNum j gt rt = sumExpAt isNum j gt.toList rt.toList)
  | .leaf g, .leaf c, h => by
    simp only [checkRelShape, decide_eq_true_eq] at h
    refine ⟨rfl, fun c' hc' => by simp [RelTree.toList] at hc'; subst hc'; exact h, fun isNum j => ?_⟩
    simp only [GenTree.toList, RelTree.toList, sumRelAt, sumExpAt]
    split_ifs <;> omega
  | .node _ l r, .node rl rr, h => by
    simp only [checkRelShape, Bool.and_eq_true] at h
    obtain ⟨hl_len, hl_pos, hl_sum⟩ := checkRelShape_sound l rl h.1
    obtain ⟨hr_len, hr_pos, hr_sum⟩ := checkRelShape_sound r rr h.2
    refine ⟨by simp [GenTree.toList, RelTree.toList, hl_len, hr_len], ?_, fun isNum j => ?_⟩
    · intro c hc
      simp only [RelTree.toList, List.mem_append] at hc
      rcases hc with h1 | h2
      · exact hl_pos c h1
      · exact hr_pos c h2
    · simp only [sumRelAt, GenTree.toList, RelTree.toList]
      rw [sumExpAt_append isNum j l.toList r.toList rl.toList rr.toList hl_len, hl_sum, hr_sum]
  | .leaf _, .node _ _, h => by simp [checkRelShape] at h
  | .node _ _ _, .leaf _, h => by simp [checkRelShape] at h

private lemma resolveList_sound {gt : GenTree} :
    ∀ (w : List (ℕ × ℕ)) (res : List (GenFactor × ℕ)),
      resolveList gt w = some res → ∀ p ∈ res, p.1 ∈ gt.toList
  | [], res, h => by simp [resolveList] at h; subst h; simp
  | (idx, c) :: rest, res, h => by
    simp only [resolveList] at h
    cases hg : gt.get? idx with
    | none => rw [hg] at h; simp at h
    | some g =>
      rw [hg] at h
      cases hrest : resolveList gt rest with
      | none => rw [hrest] at h; simp at h
      | some gs =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | htail
        · exact GenTree.mem_toList_of_get? gt idx g hg
        · exact resolveList_sound rest gs hrest p htail

private lemma sumResolved_eq_sumExpAt (isNum : Bool) (j : ℕ) (res : List (GenFactor × ℕ)) :
    sumResolved isNum j res = sumExpAt isNum j (res.map Prod.fst) (res.map Prod.snd) := by
  induction res with
  | nil => simp [sumResolved, sumExpAt]
  | cons p rest ih =>
    rcases p with ⟨g, c⟩
    simp only [List.map_cons, sumResolved, sumExpAt, ih]

private lemma checkSignedWord_sound {q : ℕ} (hq : 0 < q) {ps : List ℕ}
    (hpos : ∀ p ∈ ps, 0 < p) {gt : GenTree}
    (hgens : ∀ g ∈ gt.toList, checkGen q ps g = true)
    {S : Subsemigroup ℚ} (h1S : (1 : ℚ) ∈ S)
    (hinvS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hgS : ∀ g ∈ gt.toList, genVal q g.key ∈ S)
    {sw : SignedWord} {idx : ℕ} (hidx : idx < ps.length)
    (hchk : checkSignedWord ps.length gt sw idx = true) :
    ((ps.getD idx 0 : ℕ) : ℚ) ∈ S := by
  unfold checkSignedWord at hchk
  cases hpL : resolveList gt sw.posW with
  | none => rw [hpL] at hchk; simp at hchk
  | some pL =>
    rw [hpL] at hchk
    cases hnL : resolveList gt sw.negW with
    | none => rw [hnL] at hchk; simp at hchk
    | some nL =>
      rw [hnL] at hchk
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
      have hpL_mem : ∀ p ∈ pL, p.1 ∈ gt.toList := resolveList_sound sw.posW pL hpL
      have hnL_mem : ∀ p ∈ nL, p.1 ∈ gt.toList := resolveList_sound sw.negW nL hnL
      have hp_gens : ∀ g ∈ pL.map Prod.fst, checkGen q ps g = true := by
        intro g hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact hgens p.1 (hpL_mem p hp)
      have hn_gens : ∀ g ∈ nL.map Prod.fst, checkGen q ps g = true := by
        intro g hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact hgens p.1 (hnL_mem p hp)
      have hp_val := wordProd_eq_sumExpAt hq hpos (pL.map Prod.fst) (pL.map Prod.snd)
        (by simp) hp_gens
      have hn_val := wordProd_eq_sumExpAt hq hpos (nL.map Prod.fst) (nL.map Prod.snd)
        (by simp) hn_gens
      have hp_in_S : wordProd q (pL.map Prod.fst) (pL.map Prod.snd) ∈ S :=
        wordProd_mem_subsemigroup S h1S _ _ (fun g hg => by
          rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact hgS p.1 (hpL_mem p hp))
      have hn_in_S : wordProd q (nL.map Prod.fst) (nL.map Prod.snd) ∈ S :=
        wordProd_mem_subsemigroup S h1S _ _ (fun g hg => by
          rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact hgS p.1 (hnL_mem p hp))
      have hquot_in_S :
          wordProd q (pL.map Prod.fst) (pL.map Prod.snd) *
          (wordProd q (nL.map Prod.fst) (nL.map Prod.snd))⁻¹ ∈ S :=
        S.mul_mem hp_in_S (hinvS _ hn_in_S)
      have hquot_eq :
          wordProd q (pL.map Prod.fst) (pL.map Prod.snd) *
          (wordProd q (nL.map Prod.fst) (nL.map Prod.snd))⁻¹ = ((ps.getD idx 0 : ℕ) : ℚ) := by
        rw [hp_val, hn_val, inv_div, div_mul_div_comm]
        have hden_pos :
            (0 : ℚ) < (∏ j ∈ Finset.range ps.length,
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j (pL.map Prod.fst) (pL.map Prod.snd))) *
              (∏ j ∈ Finset.range ps.length,
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j (nL.map Prod.fst) (nL.map Prod.snd))) :=
          mul_pos (basis_prod_pos_fn ps hpos _) (basis_prod_pos_fn ps hpos _)
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        have hnum_eq :
            ∏ j ∈ Finset.range ps.length,
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j (pL.map Prod.fst) (pL.map Prod.snd)) *
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j (nL.map Prod.fst) (nL.map Prod.snd)) =
            ((ps.getD idx 0 : ℕ) : ℚ) *
            ∏ j ∈ Finset.range ps.length,
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j (pL.map Prod.fst) (pL.map Prod.snd)) *
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j (nL.map Prod.fst) (nL.map Prod.snd)) := by
          have hsplit : ∀ j ∈ Finset.range ps.length,
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j (pL.map Prod.fst) (pL.map Prod.snd)) *
              ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j (nL.map Prod.fst) (nL.map Prod.snd)) =
              (if idx = j then ((ps.getD j 0 : ℕ) : ℚ) else 1) *
              (((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt false j (pL.map Prod.fst) (pL.map Prod.snd)) *
               ((ps.getD j 0 : ℕ) : ℚ) ^ (sumExpAt true j (nL.map Prod.fst) (nL.map Prod.snd))) := by
            intro j hj
            have hjeq := hchk j (Finset.mem_range.mp hj)
            rw [sumResolved_eq_sumExpAt, sumResolved_eq_sumExpAt, sumResolved_eq_sumExpAt,
              sumResolved_eq_sumExpAt] at hjeq
            rw [← pow_add, ← pow_add, hjeq]
            by_cases h : idx = j
            · subst h; simp [pow_add, mul_comm]
            · simp [h, Ne.symm h]
          rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite_eq (Finset.range ps.length) idx (fun j => ((ps.getD j 0 : ℕ) : ℚ))]
          simp [Finset.mem_range.mpr hidx]
        rw [hnum_eq, mul_div_cancel_right₀ _ (ne_of_gt (by rwa [Finset.prod_mul_distrib]))]
      rwa [hquot_eq] at hquot_in_S

private lemma checkSignedWordTreeAux_sound {n : ℕ} {gt : GenTree} :
    ∀ (swt : SignedWordTree) (j0 fin : ℕ),
      checkSignedWordTreeAux n gt j0 swt = some fin →
      j0 ≤ fin ∧ ∀ idx : ℕ, j0 ≤ idx → idx < fin →
        ∃ sw : SignedWord, checkSignedWord n gt sw idx = true
  | .leaf sw, j0, fin, h => by
    simp only [checkSignedWordTreeAux] at h
    split_ifs at h with hsw
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨Nat.le_succ j0, fun idx h1 h2 => ⟨sw, ?_⟩⟩
      have hidx : idx = j0 := by omega
      rwa [hidx]
  | .node l r, j0, fin, h => by
    simp only [checkSignedWordTreeAux] at h
    cases hl : checkSignedWordTreeAux n gt j0 l with
    | none => rw [hl] at h; simp at h
    | some mid =>
      rw [hl] at h
      obtain ⟨hle1, hc1⟩ := checkSignedWordTreeAux_sound l j0 mid hl
      obtain ⟨hle2, hc2⟩ := checkSignedWordTreeAux_sound r mid fin h
      refine ⟨le_trans hle1 hle2, fun idx h1 h2 => ?_⟩
      by_cases hlt : idx < mid
      · exact hc1 idx h1 hlt
      · exact hc2 idx (by omega) h2

/-- **Soundness of the sparse signed-word pure-kernel base certificate verifier:**
If `checkBaseCertSigned q y ps gt rt swt = true` for `q > 0`, then `1 ∈ W_q` and every prime
`r ≤ y` with `r ≠ q` satisfies `r ∈ Aset q ∧ r ∈ Bset q`. -/
theorem baseCertSigned_sound {q y : ℕ} (hq : 0 < q) {ps : List ℕ}
    {gt : GenTree} {rt : RelTree} {swt : SignedWordTree}
    (hcert : checkBaseCertSigned q y ps gt rt swt = true) :
    (1 : ℚ) ∈ Wq q ∧
      ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q := by
  unfold checkBaseCertSigned at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨hps_pos, hgens_all⟩, hrel_chk⟩, hswt_chk⟩, hcov⟩
  rw [List.all_eq_true] at hps_pos
  have hpos : ∀ p ∈ ps, 0 < p := fun p hp => by simpa using hps_pos p hp
  have hgens : ∀ g ∈ gt.toList, checkGen q ps g = true := GenTree.allGen_sound gt hgens_all
  unfold checkRelEq at hrel_chk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hrel_chk
  obtain ⟨hrel_len, hrel_pos, hrel_sum⟩ := checkRelShape_sound gt rt hrel_chk.1
  have hword_rel : checkWordEq ps.length gt.toList rt.toList none = true := by
    unfold checkWordEq
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨hrel_len, fun j hj => ?_⟩
    have := hrel_chk.2 j hj
    rwa [hrel_sum true j, hrel_sum false j] at this
  obtain ⟨_, hrel_prod⟩ := checkWordEq_none_sound hq hpos hgens hword_rel
  -- Apply Lemma G to `gt.toList` with positive exponents `rt.toList`.
  let gens := gt.toList
  let relWord := rt.toList
  have hglen : 0 < gens.length := GenTree.toList_ne_nil gt
  let gFun : Fin gens.length → ℚ := fun i => genVal q (gens.get i).key
  let eFun : Fin gens.length → ℕ := fun i => relWord.getD i.1 0
  have hg_ne : ∀ i : Fin gens.length, gFun i ≠ 0 := by
    intro i
    have hval := (checkGen_sound hq hpos (hgens (gens.get i) (List.get_mem gens i))).2
    dsimp only [gFun]; rw [hval]
    exact div_ne_zero (ne_of_gt (basis_prod_pos_fn ps hpos _)) (ne_of_gt (basis_prod_pos_fn ps hpos _))
  have he_pos : ∀ i : Fin gens.length, 0 < eFun i := by
    intro i
    have hi_lt : i.1 < relWord.length := by rw [hrel_len]; exact i.2
    have hmem : relWord.getD i.1 0 ∈ relWord := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; exact List.getElem_mem hi_lt
    exact hrel_pos _ hmem
  have hprod1 : ∏ i : Fin gens.length, gFun i ^ eFun i = 1 := by
    rw [← wordProd_eq_fin_prod q gens relWord hrel_len]; exact hrel_prod
  classical
  let Sfin : Finset ℚ := Finset.univ.image gFun
  let cFun : ℚ → ℕ := fun x => ∑ i ∈ Finset.univ.filter (fun i => gFun i = x), eFun i
  have hSfin_ne : Sfin.Nonempty :=
    ⟨gFun ⟨0, hglen⟩, Finset.mem_image.mpr ⟨⟨0, hglen⟩, Finset.mem_univ _, rfl⟩⟩
  have hS0 : ∀ s ∈ Sfin, s ≠ 0 := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩; exact hg_ne i
  have hc1 : ∀ s ∈ Sfin, 1 ≤ cFun s := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    have hi_mem : i ∈ Finset.univ.filter (fun j => gFun j = gFun i) := by simp
    have hle := Finset.single_le_sum (f := eFun) (fun _ _ => Nat.zero_le _) hi_mem
    have := he_pos i; dsimp only [cFun]; omega
  have hrel_fin : ∏ s ∈ Sfin, s ^ cFun s = 1 := by
    have h1 : ∏ s ∈ Sfin, s ^ cFun s =
        ∏ s ∈ Sfin, ∏ i ∈ Finset.univ.filter (fun i => gFun i = s), gFun i ^ eFun i := by
      refine Finset.prod_congr rfl fun s _ => ?_
      dsimp only [cFun]; rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [h1, Finset.prod_fiberwise_of_maps_to (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
    exact hprod1
  obtain ⟨h1S_imp, hinvS⟩ := lemmaG_positive_relation_group hS0 hc1 hrel_fin
  have h1S : (1 : ℚ) ∈ Subsemigroup.closure (Sfin : Set ℚ) := h1S_imp hSfin_ne
  set S := Subsemigroup.closure (Sfin : Set ℚ)
  have hS_le : S ≤ Wq q := by
    rw [Subsemigroup.closure_le]
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (checkGen_sound hq hpos (hgens (gens.get i) (List.get_mem gens i))).1
  have hgS : ∀ g ∈ gt.toList, genVal q g.key ∈ S := by
    intro g hg; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact Subsemigroup.subset_closure (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  cases hsw_res : checkSignedWordTreeAux ps.length gt 0 swt with
  | none => rw [hsw_res] at hswt_chk; simp at hswt_chk
  | some cnt =>
    rw [hsw_res] at hswt_chk
    have hcnt : cnt = ps.length := beq_iff_eq.mp hswt_chk
    subst hcnt
    obtain ⟨_, hsw_cov⟩ := checkSignedWordTreeAux_sound swt 0 ps.length hsw_res
    refine ⟨hS_le h1S, fun r hry hrp hrq => ?_⟩
    have hr_mem : r ∈ ps := checkPrimesCovered_sound hcov hry hrp hrq
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hr_mem
    obtain ⟨sw, hsw⟩ := hsw_cov idx.1 (Nat.zero_le _) idx.2
    have hps_eq : ps.getD idx.1 0 = r := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2]; simpa using hidx
    have hrS : (r : ℚ) ∈ S := by
      rw [← hps_eq]
      exact checkSignedWord_sound hq hpos hgens h1S hinvS hgS idx.2 hsw
    exact ⟨⟨hrp.pos, hS_le hrS⟩, ⟨hrp.pos, hS_le (hinvS (r : ℚ) hrS)⟩⟩

/-! ### Low-Depth Divide-and-Conquer Verifier for Large Pure-Kernel Base Certificates (`q = 23, 29, 31`) -/

/-- Balanced binary tree of sparse `(generatorIndex, multiplicity)` pairs for `O(log m)`
pure-kernel word resolution and summation (zero sequential accumulator thunks). -/
inductive SparseTree where
  | empty
  | leaf (gIdx c : ℕ)
  | node (left right : SparseTree)
  deriving Repr, DecidableEq

/-- Resolved balanced binary tree of `(GenFactor, multiplicity)` pairs. -/
inductive ResolvedTree where
  | empty
  | leaf (g : GenFactor) (c : ℕ)
  | node (left right : ResolvedTree)
  deriving Repr, DecidableEq

/-- A sparse signed integer word stored as two balanced binary trees `posT / negT`. -/
structure SignedWordTreePair where
  posT : SparseTree
  negT : SparseTree
  deriving Repr, DecidableEq

def SparseTree.toList : SparseTree → List (ℕ × ℕ)
  | .empty => []
  | .leaf i c => [(i, c)]
  | .node l r => l.toList ++ r.toList

def ResolvedTree.toList : ResolvedTree → List (GenFactor × ℕ)
  | .empty => []
  | .leaf g c => [(g, c)]
  | .node l r => l.toList ++ r.toList

def resolveSparseTree (gt : GenTree) : SparseTree → Option ResolvedTree
  | .empty => some .empty
  | .leaf idx c =>
      match gt.get? idx with
      | some g => some (.leaf g c)
      | none => none
  | .node l r =>
      match resolveSparseTree gt l, resolveSparseTree gt r with
      | some rl, some rr => some (.node rl rr)
      | _, _ => none

def sumResolvedTree (isNum : Bool) (j : ℕ) : ResolvedTree → ℕ
  | .empty => 0
  | .leaf g c =>
      let e := countIdx (if isNum then g.numF else g.denF) j
      if e == 0 || c == 0 then 0 else c * e
  | .node l r => sumResolvedTree isNum j l + sumResolvedTree isNum j r

/-- Binary-split interval check of the positive relation `rt` over `gt` on prime indices
`j ∈ [lo, lo + len)`. Kernel reduction depth is `O(log len + log |gt|)`. -/
def checkRelInterval (gt : GenTree) (rt : RelTree) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len =>
      if len == 0 then true
      else if len == 1 then sumRelAt true lo gt rt == sumRelAt false lo gt rt
      else false
  | fuel + 1, lo, len =>
      if len == 0 then true
      else if len == 1 then sumRelAt true lo gt rt == sumRelAt false lo gt rt
      else
        let half := len / 2
        checkRelInterval gt rt fuel lo half &&
        checkRelInterval gt rt fuel (lo + half) (len - half)

/-- The odd base `2^64 + 13` for packing a vector of prime exponents into one natural number. -/
def valBase : ℕ := 18446744073709551629

/-- Packed exponent vector `∑ e * valBase ^ i` of a sparse factorization list `(i, e)`. -/
def packFactors : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: fs => p.2 * valBase ^ p.1 + packFactors fs

/-- Sum of all exponents of a sparse factorization list. -/
def degFactors : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: fs => p.2 + degFactors fs

/-- Packed numerator (`isNum = true`) or denominator (`isNum = false`) exponent vector of a
resolved word. -/
def packTree (isNum : Bool) : ResolvedTree → ℕ
  | .empty => 0
  | .leaf g c => c * packFactors (if isNum then g.numF else g.denF)
  | .node l r => packTree isNum l + packTree isNum r

/-- Sum of all numerator or denominator exponents of a resolved word. It bounds each entry of the
vector that `packTree` packs. -/
def degTree (isNum : Bool) : ResolvedTree → ℕ
  | .empty => 0
  | .leaf g c => c * degFactors (if isNum then g.numF else g.denF)
  | .node l r => degTree isNum l + degTree isNum r

/-- Pure-kernel check of one balanced-tree sparse signed word `sw` for basis prime index `idx`:
the valuation equations at all prime indices are compared at once, as one equation between packed
exponent vectors whose entries stay below `valBase`. The basis size `_n` is not needed. -/
def checkSignedWordTree (_n : ℕ) (gt : GenTree) (sw : SignedWordTreePair) (idx : ℕ) : Bool :=
  match resolveSparseTree gt sw.posT, resolveSparseTree gt sw.negT with
  | some pT, some nT =>
      (packTree true pT + packTree false nT ==
        packTree false pT + packTree true nT + valBase ^ idx) &&
      decide (degTree true pT + degTree false nT < valBase) &&
      decide (degTree false pT + degTree true nT + 1 < valBase)
  | _, _ => false

/-- Check a contiguous slice of `SignedWordTreePair`s starting at index `j0`. -/
def checkWordBatch (n : ℕ) (gt : GenTree) : ℕ → List SignedWordTreePair → Bool
  | _, [] => true
  | j, sw :: rest => checkSignedWordTree n gt sw j && checkWordBatch n gt (j + 1) rest

/-- Structural setup check (positivity of `ps`, generator checks, positive relation shape). -/
def checkBaseSetupCore (q : ℕ) (ps : List ℕ) (gt : GenTree) (rt : RelTree) : Bool :=
  ps.all (fun p => 0 < p) &&
  gt.allGen (checkGen q ps) &&
  checkRelShape gt rt

private lemma resolveList_append (gt : GenTree) :
    ∀ (a b : List (ℕ × ℕ)) (ra rb : List (GenFactor × ℕ)),
      resolveList gt a = some ra → resolveList gt b = some rb →
      resolveList gt (a ++ b) = some (ra ++ rb)
  | [], b, ra, rb, ha, hb => by
      simp [resolveList] at ha; subst ha; simpa using hb
  | (idx, c) :: rest, b, ra, rb, ha, hb => by
      simp only [resolveList] at ha
      cases hg : gt.get? idx with
      | none => rw [hg] at ha; simp at ha
      | some g =>
        rw [hg] at ha
        cases hr : resolveList gt rest with
        | none => rw [hr] at ha; simp at ha
        | some gs =>
          rw [hr] at ha
          simp only [Option.some.injEq] at ha; subst ha
          simp only [List.cons_append, resolveList, hg, resolveList_append gt rest b gs rb hr hb]

private lemma resolveSparseTree_sound (gt : GenTree) :
    ∀ (st : SparseTree) (rt : ResolvedTree),
      resolveSparseTree gt st = some rt → resolveList gt st.toList = some rt.toList
  | .empty, rt, h => by
      simp [resolveSparseTree] at h; subst h; rfl
  | .leaf idx c, rt, h => by
      simp only [resolveSparseTree] at h
      cases hg : gt.get? idx with
      | none => rw [hg] at h; simp at h
      | some g =>
        rw [hg] at h; simp only [Option.some.injEq] at h; subst h
        simp [SparseTree.toList, ResolvedTree.toList, resolveList, hg]
  | .node l r, rt, h => by
      simp only [resolveSparseTree] at h
      cases hl : resolveSparseTree gt l with
      | none => rw [hl] at h; simp at h
      | some rl =>
        rw [hl] at h
        cases hr : resolveSparseTree gt r with
        | none => rw [hr] at h; simp at h
        | some rr =>
          rw [hr] at h; simp only [Option.some.injEq] at h; subst h
          simp only [SparseTree.toList, ResolvedTree.toList]
          exact resolveList_append gt l.toList r.toList rl.toList rr.toList
            (resolveSparseTree_sound gt l rl hl) (resolveSparseTree_sound gt r rr hr)

private lemma sumResolved_append (isNum : Bool) (j : ℕ) :
    ∀ (a b : List (GenFactor × ℕ)),
      sumResolved isNum j (a ++ b) = sumResolved isNum j a + sumResolved isNum j b
  | [], b => by simp [sumResolved]
  | (g, c) :: rest, b => by
      simp only [List.cons_append, sumResolved, sumResolved_append isNum j rest b]
      split_ifs <;> omega

private lemma sumResolvedTree_eq (isNum : Bool) (j : ℕ) :
    ∀ (rt : ResolvedTree), sumResolvedTree isNum j rt = sumResolved isNum j rt.toList
  | .empty => rfl
  | .leaf g c => by
      simp only [sumResolvedTree, ResolvedTree.toList, sumResolved]
      split_ifs <;> omega
  | .node l r => by
      simp only [sumResolvedTree, ResolvedTree.toList, sumResolved_append,
        sumResolvedTree_eq isNum j l, sumResolvedTree_eq isNum j r]

private lemma checkRelInterval_sound (gt : GenTree) (rt : RelTree) :
    ∀ (fuel lo len : ℕ), checkRelInterval gt rt fuel lo len = true →
      ∀ j, lo ≤ j → j < lo + len → sumRelAt true j gt rt = sumRelAt false j gt rt
  | 0, lo, len, h, j, h1, h2 => by
      simp only [checkRelInterval] at h
      by_cases h0 : len = 0
      · omega
      · have h0b : (len == 0) = false := beq_false_of_ne h0
        rw [h0b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1l : len = 1
        · subst h1l
          have hj : j = lo := by omega
          subst hj; simpa using h
        · have h1b : (len == 1) = false := beq_false_of_ne h1l
          rw [h1b] at h; simp at h
  | fuel + 1, lo, len, h, j, h1, h2 => by
      simp only [checkRelInterval] at h
      by_cases h0 : len = 0
      · omega
      · have h0b : (len == 0) = false := beq_false_of_ne h0
        rw [h0b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1l : len = 1
        · subst h1l
          have hj : j = lo := by omega
          subst hj; simpa using h
        · have h1b : (len == 1) = false := beq_false_of_ne h1l
          rw [h1b] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          by_cases hj : j < lo + len / 2
          · exact checkRelInterval_sound gt rt fuel lo (len / 2) h.1 j h1 hj
          · exact checkRelInterval_sound gt rt fuel (lo + len / 2) (len - len / 2) h.2 j
              (by omega) (by omega)

/-- Uniqueness of digits in base `valBase`: it separates the packed equation of
`checkSignedWordTree` into one equation per prime index. -/
private lemma packed_digits_unique :
    ∀ (N : ℕ) (a b : ℕ → ℕ), (∀ j, a j < valBase) → (∀ j, b j < valBase) →
      ∑ j ∈ Finset.range N, a j * valBase ^ j = ∑ j ∈ Finset.range N, b j * valBase ^ j →
      ∀ j < N, a j = b j
  | 0, _, _, _, _, _, j, hj => by omega
  | N + 1, a, b, ha, hb, h, j, hj => by
    have hshift : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range (N + 1), f i * valBase ^ i =
        f 0 + valBase * ∑ i ∈ Finset.range N, f (i + 1) * valBase ^ i := by
      intro f
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hshift a, hshift b] at h
    have h0 : a 0 = b 0 := by
      have hm := congrArg (· % valBase) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] using hm
    have hpos : 0 < valBase := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have hrest : ∑ i ∈ Finset.range N, a (i + 1) * valBase ^ i =
        ∑ i ∈ Finset.range N, b (i + 1) * valBase ^ i := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel h)
    cases j with
    | zero => exact h0
    | succ i =>
      exact packed_digits_unique N (fun i => a (i + 1)) (fun i => b (i + 1))
        (fun i => ha (i + 1)) (fun i => hb (i + 1)) hrest i (by omega)

private lemma countIdx_cons (p : ℕ × ℕ) (fs : List (ℕ × ℕ)) (j : ℕ) :
    countIdx (p :: fs) j = (if j = p.1 then p.2 else 0) + countIdx fs j := by
  have hstep : countIdx (p :: fs) j =
      fs.foldl (fun acc p => if p.1 == j then acc + p.2 else acc)
        (if p.1 == j then 0 + p.2 else 0) := rfl
  rw [hstep, countIdx_foldl_shift]
  by_cases h : j = p.1
  · simp [h]
  · simp [h, Ne.symm h]

private lemma sum_single_pow {M i : ℕ} (e : ℕ) (hi : i < M) :
    ∑ j ∈ Finset.range M, (if j = i then e else 0) * valBase ^ j = e * valBase ^ i := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
    (fun j _ hj => by rw [ite_eq_right hj, zero_mul]), ite_eq_left rfl]

private lemma countIdx_le_degFactors (j : ℕ) :
    ∀ fs : List (ℕ × ℕ), countIdx fs j ≤ degFactors fs
  | [] => Nat.zero_le _
  | p :: fs => by
    have ih := countIdx_le_degFactors j fs
    rw [countIdx_cons, degFactors]
    split_ifs <;> omega

private lemma packFactors_eq_sum :
    ∀ fs : List (ℕ × ℕ), ∃ N, ∀ M, N ≤ M →
      packFactors fs = ∑ j ∈ Finset.range M, countIdx fs j * valBase ^ j
  | [] => ⟨0, fun M _ => by simp [packFactors, countIdx]⟩
  | p :: fs => by
    obtain ⟨N, hN⟩ := packFactors_eq_sum fs
    refine ⟨max N (p.1 + 1), fun M hM => ?_⟩
    have h1 : N ≤ M := le_trans (le_max_left _ _) hM
    have h2 : p.1 < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hM)
    simp only [countIdx_cons, add_mul, Finset.sum_add_distrib]
    rw [sum_single_pow p.2 h2, ← hN M h1, packFactors]

private lemma sumResolvedTree_leaf (isNum : Bool) (j : ℕ) (g : GenFactor) (c : ℕ) :
    sumResolvedTree isNum j (.leaf g c) =
      c * countIdx (if isNum then g.numF else g.denF) j := by
  simp only [sumResolvedTree, Bool.or_eq_true, beq_iff_eq]
  split_ifs with h₁ h₂ h₂
  all_goals first
    | rfl
    | (rcases h₂ with h | h <;> rw [h] <;> simp)

private lemma sumResolvedTree_le_degTree (isNum : Bool) (j : ℕ) :
    ∀ t : ResolvedTree, sumResolvedTree isNum j t ≤ degTree isNum t
  | .empty => Nat.zero_le _
  | .leaf g c => by
    rw [sumResolvedTree_leaf, degTree]
    exact Nat.mul_le_mul_left c (countIdx_le_degFactors j _)
  | .node l r => by
    simp only [sumResolvedTree, degTree]
    exact Nat.add_le_add (sumResolvedTree_le_degTree isNum j l)
      (sumResolvedTree_le_degTree isNum j r)

private lemma packTree_eq_sum (isNum : Bool) :
    ∀ t : ResolvedTree, ∃ N, ∀ M, N ≤ M →
      packTree isNum t = ∑ j ∈ Finset.range M, sumResolvedTree isNum j t * valBase ^ j
  | .empty => ⟨0, fun M _ => by simp [packTree, sumResolvedTree]⟩
  | .leaf g c => by
    obtain ⟨N, hN⟩ := packFactors_eq_sum (if isNum then g.numF else g.denF)
    refine ⟨N, fun M hM => ?_⟩
    simp only [sumResolvedTree_leaf, mul_assoc]
    rw [← Finset.mul_sum, ← hN M hM, packTree]
  | .node l r => by
    obtain ⟨N₁, h₁⟩ := packTree_eq_sum isNum l
    obtain ⟨N₂, h₂⟩ := packTree_eq_sum isNum r
    refine ⟨max N₁ N₂, fun M hM => ?_⟩
    simp only [sumResolvedTree, add_mul, Finset.sum_add_distrib]
    rw [← h₁ M (le_trans (le_max_left _ _) hM), ← h₂ M (le_trans (le_max_right _ _) hM), packTree]

/-- The packed comparison in `checkSignedWordTree` gives the valuation equation at every prime
index. -/
private lemma packed_word_sound {pT nT : ResolvedTree} {idx : ℕ}
    (heq : packTree true pT + packTree false nT =
      packTree false pT + packTree true nT + valBase ^ idx)
    (h₁ : degTree true pT + degTree false nT < valBase)
    (h₂ : degTree false pT + degTree true nT + 1 < valBase) (j : ℕ) :
    sumResolvedTree true j pT + sumResolvedTree false j nT =
      sumResolvedTree false j pT + sumResolvedTree true j nT + (if j = idx then 1 else 0) := by
  obtain ⟨N₁, e₁⟩ := packTree_eq_sum true pT
  obtain ⟨N₂, e₂⟩ := packTree_eq_sum false nT
  obtain ⟨N₃, e₃⟩ := packTree_eq_sum false pT
  obtain ⟨N₄, e₄⟩ := packTree_eq_sum true nT
  have hidx := sum_single_pow (M := N₁ + N₂ + N₃ + N₄ + idx + j + 1) (i := idx) 1 (by omega)
  rw [one_mul] at hidx
  rw [e₁ (N₁ + N₂ + N₃ + N₄ + idx + j + 1) (by omega),
    e₂ (N₁ + N₂ + N₃ + N₄ + idx + j + 1) (by omega),
    e₃ (N₁ + N₂ + N₃ + N₄ + idx + j + 1) (by omega),
    e₄ (N₁ + N₂ + N₃ + N₄ + idx + j + 1) (by omega), ← hidx] at heq
  simp only [← Finset.sum_add_distrib, ← add_mul] at heq
  refine packed_digits_unique _
    (fun j => sumResolvedTree true j pT + sumResolvedTree false j nT)
    (fun j => sumResolvedTree false j pT + sumResolvedTree true j nT + (if j = idx then 1 else 0))
    (fun j => ?_) (fun j => ?_) heq j (by omega)
  · have a₁ := sumResolvedTree_le_degTree true j pT
    have a₂ := sumResolvedTree_le_degTree false j nT
    omega
  · have a₁ := sumResolvedTree_le_degTree false j pT
    have a₂ := sumResolvedTree_le_degTree true j nT
    split_ifs <;> omega

private lemma checkSignedWordTree_sound {n : ℕ} {gt : GenTree} {sw : SignedWordTreePair} {idx : ℕ}
    (h : checkSignedWordTree n gt sw idx = true) :
    checkSignedWord n gt ⟨sw.posT.toList, sw.negT.toList⟩ idx = true := by
  unfold checkSignedWordTree at h
  cases hp : resolveSparseTree gt sw.posT with
  | none => rw [hp] at h; simp at h
  | some pT =>
    rw [hp] at h
    cases hn : resolveSparseTree gt sw.negT with
    | none => rw [hn] at h; simp at h
    | some nT =>
      rw [hn] at h
      have hpL := resolveSparseTree_sound gt sw.posT pT hp
      have hnL := resolveSparseTree_sound gt sw.negT nT hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hint := packed_word_sound h.1.1 h.1.2 h.2
      unfold checkSignedWord
      simp only [hpL, hnL, List.all_eq_true, List.mem_range, beq_iff_eq]
      intro j _
      simpa [sumResolvedTree_eq] using hint j

/-- Soundness of `checkWordBatch`: every index `idx ∈ [j0, j0 + sws.length)` has a verified
sparse signed word. -/
theorem checkWordBatch_sound {n : ℕ} {gt : GenTree} :
    ∀ (j0 : ℕ) (sws : List SignedWordTreePair),
      checkWordBatch n gt j0 sws = true →
      ∀ idx : ℕ, j0 ≤ idx → idx < j0 + sws.length →
        ∃ sw : SignedWord, checkSignedWord n gt sw idx = true
  | _, [], _, idx, h1, h2 => by simp at h2; omega
  | j0, sw :: rest, h, idx, h1, h2 => by
    simp only [checkWordBatch, Bool.and_eq_true] at h
    by_cases hcur : idx = j0
    · subst hcur; exact ⟨⟨sw.posT.toList, sw.negT.toList⟩, checkSignedWordTree_sound h.1⟩
    · exact checkWordBatch_sound (j0 + 1) rest h.2 idx (by omega) (by simp at h2; omega)

/-- **Chunked pure-kernel soundness theorem for large sparse signed-word base certificates**
(`q = 23, 29, 31`): separates core setup (`checkBaseSetupCore`), binary-interval positive-relation
checks (`checkRelInterval`), prime coverage (`checkPrimesCovered`), and per-batch tree-word checks
(`checkWordBatch`), keeping every `decide` call well below Lean 4's default heartbeat and
recursion-depth limits with zero `set_option` and zero `native_decide`. -/
theorem baseCertSigned_of_words {q y : ℕ} (hq : 0 < q) {ps : List ℕ}
    {gt : GenTree} {rt : RelTree}
    (hcore : checkBaseSetupCore q ps gt rt = true)
    (hrel : checkRelInterval gt rt ps.length 0 ps.length = true)
    (hcov : checkPrimesCovered q y ps = true)
    (hwords : ∀ idx : ℕ, idx < ps.length →
      ∃ sw : SignedWord, checkSignedWord ps.length gt sw idx = true) :
    (1 : ℚ) ∈ Wq q ∧
      ∀ r : ℕ, r ≤ y → r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q := by
  unfold checkBaseSetupCore at hcore
  simp only [Bool.and_eq_true] at hcore
  rcases hcore with ⟨⟨hps_pos, hgens_all⟩, hrel_shape⟩
  rw [List.all_eq_true] at hps_pos
  have hpos : ∀ p ∈ ps, 0 < p := fun p hp => by simpa using hps_pos p hp
  have hgens : ∀ g ∈ gt.toList, checkGen q ps g = true := GenTree.allGen_sound gt hgens_all
  obtain ⟨hrel_len, hrel_pos, hrel_sum⟩ := checkRelShape_sound gt rt hrel_shape
  have hrel_eq := checkRelInterval_sound gt rt ps.length 0 ps.length hrel
  have hword_rel : checkWordEq ps.length gt.toList rt.toList none = true := by
    unfold checkWordEq
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨hrel_len, fun j hj => ?_⟩
    have := hrel_eq j (Nat.zero_le j) (by omega)
    rwa [hrel_sum true j, hrel_sum false j] at this
  obtain ⟨_, hrel_prod⟩ := checkWordEq_none_sound hq hpos hgens hword_rel
  let gens := gt.toList
  let relWord := rt.toList
  have hglen : 0 < gens.length := GenTree.toList_ne_nil gt
  let gFun : Fin gens.length → ℚ := fun i => genVal q (gens.get i).key
  let eFun : Fin gens.length → ℕ := fun i => relWord.getD i.1 0
  have hg_ne : ∀ i : Fin gens.length, gFun i ≠ 0 := by
    intro i
    have hval := (checkGen_sound hq hpos (hgens (gens.get i) (List.get_mem gens i))).2
    dsimp only [gFun]; rw [hval]
    exact div_ne_zero (ne_of_gt (basis_prod_pos_fn ps hpos _)) (ne_of_gt (basis_prod_pos_fn ps hpos _))
  have he_pos : ∀ i : Fin gens.length, 0 < eFun i := by
    intro i
    have hi_lt : i.1 < relWord.length := by rw [hrel_len]; exact i.2
    have hmem : relWord.getD i.1 0 ∈ relWord := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; exact List.getElem_mem hi_lt
    exact hrel_pos _ hmem
  have hprod1 : ∏ i : Fin gens.length, gFun i ^ eFun i = 1 := by
    rw [← wordProd_eq_fin_prod q gens relWord hrel_len]; exact hrel_prod
  classical
  let Sfin : Finset ℚ := Finset.univ.image gFun
  let cFun : ℚ → ℕ := fun x => ∑ i ∈ Finset.univ.filter (fun i => gFun i = x), eFun i
  have hSfin_ne : Sfin.Nonempty :=
    ⟨gFun ⟨0, hglen⟩, Finset.mem_image.mpr ⟨⟨0, hglen⟩, Finset.mem_univ _, rfl⟩⟩
  have hS0 : ∀ s ∈ Sfin, s ≠ 0 := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩; exact hg_ne i
  have hc1 : ∀ s ∈ Sfin, 1 ≤ cFun s := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    have hi_mem : i ∈ Finset.univ.filter (fun j => gFun j = gFun i) := by simp
    have hle := Finset.single_le_sum (f := eFun) (fun _ _ => Nat.zero_le _) hi_mem
    have := he_pos i; dsimp only [cFun]; omega
  have hrel_fin : ∏ s ∈ Sfin, s ^ cFun s = 1 := by
    have h1 : ∏ s ∈ Sfin, s ^ cFun s =
        ∏ s ∈ Sfin, ∏ i ∈ Finset.univ.filter (fun i => gFun i = s), gFun i ^ eFun i := by
      refine Finset.prod_congr rfl fun s _ => ?_
      dsimp only [cFun]; rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [h1, Finset.prod_fiberwise_of_maps_to (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
    exact hprod1
  obtain ⟨h1S_imp, hinvS⟩ := lemmaG_positive_relation_group hS0 hc1 hrel_fin
  have h1S : (1 : ℚ) ∈ Subsemigroup.closure (Sfin : Set ℚ) := h1S_imp hSfin_ne
  set S := Subsemigroup.closure (Sfin : Set ℚ)
  have hS_le : S ≤ Wq q := by
    rw [Subsemigroup.closure_le]
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (checkGen_sound hq hpos (hgens (gens.get i) (List.get_mem gens i))).1
  have hgS : ∀ g ∈ gt.toList, genVal q g.key ∈ S := by
    intro g hg; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact Subsemigroup.subset_closure (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨hS_le h1S, fun r hry hrp hrq => ?_⟩
  have hr_mem : r ∈ ps := checkPrimesCovered_sound hcov hry hrp hrq
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hr_mem
  obtain ⟨sw, hsw⟩ := hwords idx.1 idx.2
  have hps_eq : ps.getD idx.1 0 = r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2]; simpa using hidx
  have hrS : (r : ℚ) ∈ S := by
    rw [← hps_eq]
    exact checkSignedWord_sound hq hpos hgens h1S hinvS hgS idx.2 hsw
  exact ⟨⟨hrp.pos, hS_le hrS⟩, ⟨hrp.pos, hS_le (hinvS (r : ℚ) hrS)⟩⟩

end CaraianiSemigroup
