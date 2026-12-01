# Canonical Claim Ledger (`caraiani-multiplicative-large-wq`)

Exact scope of all mathematical results proved in pure-kernel Lean 4 (`CaraianiSemigroup`, 29 compared theorems in `Challenge.lean` / `comparator.json`, 291 public declarations verified in `CaraianiSemigroup/Verify.lean`, zero `sorry`, zero `native_decide`, standard Lean 4 axioms only) together with the external literature hypotheses and compute-scale barriers documented in `CaraianiSemigroup/BARRIERS.md`.

## Notation & Trusted Definition Surface

- **Core semigroup generators and sets (`Challenge.lean`):**
  - `hGen := 1 / 2 : ℚ` and `gGen q m := ((q : ℚ) * (m : ℚ) + 1) / (2 * (m : ℚ))` for `q, m : ℕ`.
  - `WqGenSet q := {hGen} ∪ {x : ℚ | ∃ m : ℕ, Odd m ∧ x = gGen q m}` and `Wq q := Subsemigroup.closure (WqGenSet q)` (Caraiani's weak `qx + 1` multiplicative semigroup $W_q \subseteq \mathbb{Q}$).
  - `Aset q := {n : ℕ | 0 < n ∧ (n : ℚ) ∈ Wq q}` and `Bset q := {n : ℕ | 0 < n ∧ ((n : ℚ)⁻¹) ∈ Wq q}`.
  - `WeakQxPlusOneConj21 q` (Caraiani Conjecture 2.1): `∀ n : ℕ, 0 < n → ((n : ℚ)⁻¹) ∈ Wq q`.
  - `WeakQxPlusOneConj22 q` (Caraiani Conjecture 2.2): `∀ n : ℕ, 0 < n → ((n : ℚ) ∈ Wq q ↔ ¬ q ∣ n)`.
  - `WqTargetSet q := {x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num}` (conjectured carrier $\mathcal{T}_q$).
- **Witness predicates:**
  - `IsPWitness q p s1 s2`: `1 ≤ s1 ∧ s1 < p ∧ 1 ≤ s2 ∧ s2 < p ∧ Odd s1 ∧ Odd s2 ∧ ¬ q ∣ s1 ∧ ¬ q ∣ s2 ∧ (2 * p) ∣ (q * s1 * s2 + 1) ∧ (q * s1 * s2 + 1) / (2 * p) < p`; `HasPWitness q p := ∃ s1 s2, IsPWitness q p s1 s2`.
  - `IsIWitness q p D m`: `1 ≤ D ∧ D < p ∧ 1 ≤ m ∧ m < p ∧ (p * q) ∣ (2 * D * m - 1) ∧ ¬ q ∣ ((2 * D * m - 1) / (p * q))`; `HasIWitness q p := ∃ D m, IsIWitness q p D m`.
- **Fejér, Kloosterman, and sharpened-threshold definitions:**
  - `eAdd x := Complex.exp (2 * Real.pi * Complex.I * x)`, `fejerWeight L t := if t.natAbs < L then L - t.natAbs else 0`, `fejerDirichlet L θ := ∑ a ∈ Finset.range L, eAdd ((a : ℝ) * θ)`.
  - `kloostermanSum p u v := ∑ x : (ZMod p)ˣ, eAdd (((u * x + v * x⁻¹).val : ℝ) / p)` for `[NeZero p]`.
  - `hyperbolaErr p L₁ L₂ f₁ f₂ := (f₁ * (p * L₂ - f₂) + f₂ * (p * L₁ - f₁) + 2 * √p * (p * L₁ - f₁) * (p * L₂ - f₂)) / p²`.
  - `R_I_sharp q := Nat.sqrt (32 * q ^ 4) + Nat.sqrt (64 * q ^ 3) + 2` and `P_sharp q := max ((64 * q + 1) ^ 2) ((R_I_sharp q) ^ 2)` ($P^*(q) = 32q^4 + O(q^{7/2})$).
- **Augmented semigroups and duality definitions:**
  - `WqAugGenSet q B := WqGenSet q ∪ {q⁻¹} ∪ {r, r⁻¹ | r ≤ B, r.Prime, r ≠ q}`, `WqAug q B := Subsemigroup.closure (WqAugGenSet q B)` ($W_q[B]$), and `WqAugFull q B := Subsemigroup.closure (WqAugGenSet q B ∪ {q})`.
  - `WitnessRangeHypSharp q y := ∀ p : ℕ, y < p → p < P_sharp q → p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p`.
  - `GPrimeSet q := {x : ℚ | 0 < x ∧ ¬ (q : ℤ) ∣ x.num ∧ ¬ q ∣ x.den}` ($G'_q$) and `IsStateFn q f` (`f : ℚ → ℝ` additive on `GPrimeSet q`, `f 2 ≤ 0`, and `f (2m) ≤ f (qm + 1)` for every odd `m` with `¬ q ∣ m`).
- **Explicit cited `Prop` hypotheses (7 parameterless definitions in `Challenge.lean`, never declared as axioms):**
  - `WeilKloostermanBound` (`(W)`, Weil 1948, *Proc. Natl. Acad. Sci. USA* 34:204–207, `external_literature_not_in_mathlib`): for every odd prime `p` and nonzero `u, v : ZMod p`, `‖kloostermanSum p u v‖ ≤ 2 * Real.sqrt p`.
  - `ElliottKishThm2` (`(EK)`, Elliott and Kish 2017, *Mathematika* 63:919–943, restated with explicit modulus `δ = |6 * gcd(a, A) * (a * A)² * (a * B - A * b)³|` in *Ramanujan J.* 61 (2023):237–250, `external_literature_not_in_mathlib`): unit-circle completely multiplicative character-agreement theorem for affine ratios `(a*n + b)/(A*n + B)`.
  - `WitnessRangeHypSharp_q17 := WitnessRangeHypSharp 17 89`, `WitnessRangeHypSharp_q19 := WitnessRangeHypSharp 19 79`, `WitnessRangeHypSharp_q23 := WitnessRangeHypSharp 23 229`, `WitnessRangeHypSharp_q29 := WitnessRangeHypSharp 29 503`, `WitnessRangeHypSharp_q31 := WitnessRangeHypSharp 31 599` (`external_compute_scale`, exhaustively verified by archived deterministic 128-bit C replay `certificates/check_witnesses_full.c`).

---

## Pure-Kernel Lean 4 Compared Claims (29 of 29 Proved in `CaraianiSemigroup`)

### Group 1: Core Algebraic, Analytic, and Order-Unit Lemmas (`C01`–`C06`, 6 theorems)

- **C01 (`lemma0_numerator_coprime`):** Lemma 8 (Numerator coprimality): unconditionally, for every prime `q : ℕ` and every `x : ℚ` with `x ∈ Wq q`, `0 < x` and `¬ (q : ℤ) ∣ x.num`.
- **C02 (`lemmaB_steps_full`):** Lemma 9 (P-step and I-step algebraic identities and closure implications): unconditionally, for every odd prime `q : ℕ` and every prime `p : ℕ` with `p ≠ q`, (P) for all `s1, s2 : ℕ` with `1 ≤ s1`, `1 ≤ s2`, `Odd s1`, `Odd s2`, and `(2 * p) ∣ (q * s1 * s2 + 1)`, setting `k := (q * s1 * s2 + 1) / (2 * p)` gives `(p : ℚ) = gGen q (s1 * s2) * s1 * s2 * k⁻¹`, `0 < k`, `¬ q ∣ k`, and `(s1 ∈ Aset q → s2 ∈ Aset q → k ∈ Bset q → p ∈ Aset q)`; and (I) for all `D, m : ℕ` with `1 ≤ D`, `1 ≤ m`, and `(p * q) ∣ (2 * D * m - 1)`, setting `k := (2 * D * m - 1) / (p * q)` gives `Odd (k * p)`, `(p : ℚ)⁻¹ = gGen q (k * p) * k * D⁻¹ * m⁻¹`, `0 < k`, `¬ q ∣ D`, `¬ q ∣ m`, `(D < p → m < p → k < p)`, and `(k ∈ Aset q → D ∈ Bset q → m ∈ Bset q → p ∈ Bset q)`.
- **C03 (`lemma1_fejer_all`):** Lemma 11 (Fejér weights, Fourier expansion, Parseval identity, and congruence-class bounds): unconditionally, for every `L : ℕ`, (i) for all `t : ℤ`, `fejerWeight L t = |{(a, b) ∈ [0, L - 1]² : (a : ℤ) - (b : ℤ) = t}|` and `∑_{t ∈ [-L, L]} fejerWeight L t = L²`; (ii) for all `θ : ℝ`, `∑_{t ∈ [-L, L]} (fejerWeight L t : ℂ) * eAdd (t * θ) = (‖fejerDirichlet L θ‖² : ℂ)`; (iii) for all `p : ℕ` with `0 < p` and `L ≤ p` and all `α : ℝ`, `∑_{h ∈ [0, p - 1]} ‖fejerDirichlet L (α + h / p)‖² = p * L`; and (iv) for every `q : ℕ` with `2 ≤ q`, every `r : ZMod q` satisfies `∑_{t ∈ [-L, L], (t : ZMod q) = r} (fejerWeight L t : ℝ) ≤ L² / q + q / 4`, and every `c : ℤ` with `IsUnit (c : ZMod q)` satisfies `∑_{j ∈ [1, q - 1]} ‖fejerDirichlet L ((c * j : ℤ) / q)‖² ≤ q² / 4`.
- **C04 (`lemma2_twisted_hyperbola`):** Lemma 12 (Twisted hyperbola count): assuming `WeilKloostermanBound`, for all `p, L₁, L₂ : ℕ` with `p.Prime`, `p ≠ 2`, `L₁ ≤ p`, `L₂ ≤ p`, every nonzero `c : ZMod p`, all `a₁, a₂, b₁, b₂, τ₁, τ₂ : ℤ` with `(a₁ : ZMod p) ≠ 0` and `(a₂ : ZMod p) ≠ 0`, and all `α₁, α₂ : ℝ`, putting `Sᵢ := Icc (τᵢ - Lᵢ) (τᵢ + Lᵢ)`, `wᵢ(t) := (fejerWeight Lᵢ (t - τᵢ) : ℂ) * eAdd (αᵢ * t)`, `zᵢ := ∑_{t ∈ Sᵢ} wᵢ(t)`, and `N := ∑_{t₁ ∈ S₁} ∑_{t₂ ∈ S₂} (if ((a₁ * t₁ + b₁ : ℤ) : ZMod p) * ((a₂ * t₂ + b₂ : ℤ) : ZMod p) = c then w₁(t₁) * w₂(t₂) else 0)`, we have `‖N - ((p - 1 : ℕ) : ℂ) * z₁ * z₂ / (p : ℂ)²‖ ≤ hyperbolaErr p L₁ L₂ ‖z₁‖ ‖z₂‖`.
- **C05 (`lemma_composite_kloosterman_l1`):** Lemma 13 (Elementary composite-modulus Kloosterman identities and `L¹` bounds modulo `q` and `q²`): unconditionally (zero external hypotheses), for every odd prime `q : ℕ` (`[NeZero q] [NeZero (q²)]`), (i) for all `a : ZMod q`, `∑_{b ∈ (ZMod q) \ {0}} ‖kloostermanSum q a b‖ ≤ (q - 1) * √q`; (ii) for all `a', b' : ZMod q`, `kloostermanSum (q²) (q * a'.val) (q * b'.val) = q * kloostermanSum q a' b'`; (iii) for all `a, b : ZMod (q²)`, if `a ≡ 0 (mod q)` and `b ≢ 0 (mod q)`, or if `a ≢ 0 (mod q)` and `b ≡ 0 (mod q)` under `ZMod.castHom` to `ZMod q`, then `kloostermanSum (q²) a b = 0`; and (iv) for all `a : ZMod (q²)` with `a ≢ 0 (mod q)`, `∑_{b : ZMod (q²), b ≢ 0 (mod q)} ‖kloostermanSum (q²) a b‖ ≤ q² * (q - 1) / √2`.
- **C06 (`lemmaS_order_unit_state`):** Lemma 15 (Abstract order-unit state extension lemma): unconditionally, for every torsion-free commutative group `G` (`∀ g : G, ∀ n > 0, g ^ n = 1 → g = 1`), submonoid `M : Submonoid G`, and element `u ∈ M` such that `∀ x : G, ∃ N : ℕ, u ^ N * x ∈ M ∧ u ^ N * x⁻¹ ∈ M` and `∀ j > 0, u⁻¹ ^ j ∉ M`, there exists a group homomorphism `f : G →* Multiplicative ℝ` with `0 ≤ Multiplicative.toAdd (f m)` for all `m ∈ M` and `Multiplicative.toAdd (f u) = 1` (strictly generalizing the companion paper's Lemma 15 specialization to `G = G'_q`).

### Group 2: Sharpened Step Theorem, Finite Reduction, Largeness Conjecture, and Concrete Settlements (`C07`–`C12`, 6 theorems)

- **C07 (`theorem1_step_sharp`):** Theorem 1 (Sharpened Step Theorem): assuming `WeilKloostermanBound`, for every odd prime `q` and every prime `p ≥ P_sharp q`, `p` admits both a P-witness and an I-witness (`HasPWitness q p ∧ HasIWitness q p`).
- **C08 (`theorem2_finite_reduction_sharp`):** Theorem 2 (Sharpened Finite Reduction): assuming `WeilKloostermanBound`, for every odd prime `q`, `(WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔ (Wq q : Set ℚ) = WqTargetSet q`, and `(Wq q : Set ℚ) = WqTargetSet q ↔ (1 : ℚ) ∈ Wq q ∧ ∀ r < P_sharp q, r.Prime → r ≠ q → r ∈ Aset q ∧ r ∈ Bset q`.
- **C09 (`theorem3_caraiani_large_Wq_sharp`):** Theorem 3 (Caraiani's largeness conjecture at sharpened threshold): assuming `WeilKloostermanBound`, for every odd prime `q` and every `B : ℕ` with `P_sharp q - 1 ≤ B`, `(WqAug q B : Set ℚ) = WqTargetSet q`.
- **C10 (`theorem3_caraiani_adjoin_q_sharp`):** Theorem 3 companion (adjoining `q`): assuming `WeilKloostermanBound`, for every odd prime `q` and every `B : ℕ` with `P_sharp q - 1 ≤ B`, `(WqAugFull q B : Set ℚ) = {x : ℚ | 0 < x}` (adjoining `-1` yields all of `ℚˣ`).
- **C11 (`theorem4_pure_kernel_primes`):** Theorem 4 (Pure-kernel settlement for `q ∈ {3, 5, 7, 11, 13}`): assuming `WeilKloostermanBound`, for every `q ∈ ({3, 5, 7, 11, 13} : Finset ℕ)`, `(Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q`, with all five base certificates and all 240,339 sharpened witness primes discharged inside Lean 4's pure kernel.
- **C12 (`theorem5_further_primes_of_witnesses`):** Theorem 5 (Kernel base-certificate discharge for `q ∈ {17, 19, 23, 29, 31}`): assuming `WeilKloostermanBound` together with the five explicit sharpened witness-range hypotheses `WitnessRangeHypSharp_q17`, `WitnessRangeHypSharp_q19`, `WitnessRangeHypSharp_q23`, `WitnessRangeHypSharp_q29`, and `WitnessRangeHypSharp_q31`, for every `q ∈ ({17, 19, 23, 29, 31} : Finset ℕ)`, `(Wq q : Set ℚ) = WqTargetSet q ∧ WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q` (discharging all five base certificates `baseCert_q17..q31` and the induction reduction inside Lean 4's pure kernel).

### Group 3: Unconditional Pure-Kernel Base Certificates (`C13`–`C22`, 10 closed theorems, 0 binders)

- **C13 (`baseCert_q3`):** Pure-kernel base certificate for `q = 3`: unconditionally, `(1 : ℚ) ∈ Wq 3 ∧ ∀ r ≤ 31, r.Prime → r ≠ 3 → r ∈ Aset 3 ∧ r ∈ Bset 3`.
- **C14 (`baseCert_q5`):** Pure-kernel base certificate for `q = 5`: unconditionally, `(1 : ℚ) ∈ Wq 5 ∧ ∀ r ≤ 29, r.Prime → r ≠ 5 → r ∈ Aset 5 ∧ r ∈ Bset 5`.
- **C15 (`baseCert_q7`):** Pure-kernel base certificate for `q = 7`: unconditionally, `(1 : ℚ) ∈ Wq 7 ∧ ∀ r ≤ 61, r.Prime → r ≠ 7 → r ∈ Aset 7 ∧ r ∈ Bset 7`.
- **C16 (`baseCert_q11`):** Pure-kernel base certificate for `q = 11`: unconditionally, `(1 : ℚ) ∈ Wq 11 ∧ ∀ r ≤ 43, r.Prime → r ≠ 11 → r ∈ Aset 11 ∧ r ∈ Bset 11`.
- **C17 (`baseCert_q13`):** Pure-kernel base certificate for `q = 13`: unconditionally, `(1 : ℚ) ∈ Wq 13 ∧ ∀ r ≤ 71, r.Prime → r ≠ 13 → r ∈ Aset 13 ∧ r ∈ Bset 13`.
- **C18 (`baseCert_q17`):** Pure-kernel base certificate for `q = 17`: unconditionally, `(1 : ℚ) ∈ Wq 17 ∧ ∀ r ≤ 89, r.Prime → r ≠ 17 → r ∈ Aset 17 ∧ r ∈ Bset 17`.
- **C19 (`baseCert_q19`):** Pure-kernel base certificate for `q = 19`: unconditionally, `(1 : ℚ) ∈ Wq 19 ∧ ∀ r ≤ 79, r.Prime → r ≠ 19 → r ∈ Aset 19 ∧ r ∈ Bset 19`.
- **C20 (`baseCert_q23`):** Pure-kernel base certificate for `q = 23`: unconditionally, `(1 : ℚ) ∈ Wq 23 ∧ ∀ r ≤ 229, r.Prime → r ≠ 23 → r ∈ Aset 23 ∧ r ∈ Bset 23`.
- **C21 (`baseCert_q29`):** Pure-kernel base certificate for `q = 29`: unconditionally, `(1 : ℚ) ∈ Wq 29 ∧ ∀ r ≤ 503, r.Prime → r ≠ 29 → r ∈ Aset 29 ∧ r ∈ Bset 29`.
- **C22 (`baseCert_q31`):** Pure-kernel base certificate for `q = 31`: unconditionally, `(1 : ℚ) ∈ Wq 31 ∧ ∀ r ≤ 599, r.Prime → r ≠ 31 → r ∈ Aset 31 ∧ r ∈ Bset 31`.

### Group 4: Unconditional Pure-Kernel Sharpened Witness-Range Certificates (`C23`–`C27`, 5 theorems)

- **C23 (`witnessRange_q3_sharp`):** Pure-kernel sharpened witness-range certificate for `q = 3`: unconditionally, `WitnessRangeHypSharp 3 31` holds, certifying both a P-witness and an I-witness for all 3,934 primes `p` in `(31, 37,249)` (`P_sharp 3 = 37,249`).
- **C24 (`witnessRange_q5_sharp`):** Pure-kernel sharpened witness-range certificate for `q = 5`: unconditionally, `WitnessRangeHypSharp 5 29` holds, certifying both a P-witness and an I-witness for all 9,845 primes `p` in `(29, 103,041)` (`P_sharp 5 = 103,041`).
- **C25 (`witnessRange_q7_sharp`):** Pure-kernel sharpened witness-range certificate for `q = 7`: unconditionally, `WitnessRangeHypSharp 7 61` holds, certifying both a P-witness and an I-witness for all 18,090 primes `p` in `(61, 201,601)` (`P_sharp 7 = 201,601`).
- **C26 (`witnessRange_q11_sharp`):** Pure-kernel sharpened witness-range certificate for `q = 11`: unconditionally, `WitnessRangeHypSharp 11 43` holds, certifying both a P-witness and an I-witness for all 75,222 primes `p` in `(43, 954,529)` (`P_sharp 11 = 954,529`).
- **C27 (`witnessRange_q13_sharp`):** Pure-kernel sharpened witness-range certificate for `q = 13`: unconditionally, `WitnessRangeHypSharp 13 71` holds, certifying both a P-witness and an I-witness for all 133,248 primes `p` in `(71, 1,774,224)` (`P_sharp 13 = 1,774,224`).

### Group 5: Group Generation and State Duality (`C28`–`C29`, 2 theorems)

- **C28 (`proposition9_group_generated`):** Proposition 14 (The group generated): assuming `ElliottKishThm2`, for every odd prime `q`, (i) for all `u : ℚˣ`, `(u : ℚ) ∈ GPrimeSet q ↔ u ∈ Subgroup.closure {v : ℚˣ | (v : ℚ) = hGen ∨ ∃ m : ℕ, Odd m ∧ ¬ q ∣ m ∧ (v : ℚ) = gGen q m}`, and (ii) for all `u : ℚˣ`, `0 < (u : ℚ) ↔ u ∈ Subgroup.closure {v : ℚˣ | (v : ℚ) ∈ WqGenSet q}`.
- **C29 (`theorem10_duality`):** Theorem 6 (Duality): assuming `WeilKloostermanBound` and `ElliottKishThm2`, for every odd prime `q`, `(WeakQxPlusOneConj21 q ∧ WeakQxPlusOneConj22 q) ↔ ∀ f : ℚ → ℝ, IsStateFn q f → ∀ x ∈ GPrimeSet q, f x = 0`.

---

## Claims Outside the Lean Kernel (Irreducible Barriers; see `CaraianiSemigroup/BARRIERS.md`)

- **E1 (Theorem 5 external witness ranges for `q ∈ {17, 19, 23, 29, 31}` and companion Proposition 16 `prop_certs` small-prime exception non-existence):** Exhaustive certification of `WitnessRangeHypSharp_q17` (336,888 primes in `(89, 4,822,416)`), `WitnessRangeHypSharp_q19` (497,058 primes in `(79, 7,322,436)`), `WitnessRangeHypSharp_q23` (972,065 primes in `(229, 15,023,376)`), `WitnessRangeHypSharp_q29` (2,209,699 primes in `(503, 36,096,064)`), and `WitnessRangeHypSharp_q31` (2,802,366 primes in `(599, 46,485,124)`) — totaling 6,818,076 primes and 48,055,880 odd composites — together with exact non-existence of P- or I-witnesses for the companion paper's listed small exception primes `p ≤ y(q)` in Proposition 16 (`prop_certs`), is verified externally by the archived deterministic 128-bit C verifier `certificates/check_witnesses_full.c` (`external_compute_scale`, 28.37× more primes than Theorem 4's 240,339 kernel-checked primes and requiring a 2,914-decimal-digit primorial up to `⌊√46,485,124⌋ = 6818`, exceeding practical pure-kernel Lean 4 reduction without `native_decide`).

## Proved Inside `CaraianiSemigroup` Outside `Challenge.lean`

- **Lemma 10 (`CaraianiSemigroup.lemmaC_induction`):** Proved unconditionally in pure-kernel Lean 4 (`CaraianiSemigroup/Defs.lean`) and axiom-audited in `CaraianiSemigroup/Verify.lean` (standard axioms only), and invoked internally by `theorem2_finite_reduction_sharp`, `theorem4_pure_kernel_primes`, and `theorem5_further_primes_of_witnesses`. Omitted from `Challenge.lean` solely because its standalone universal step hypothesis `∀ p > y, p.Prime → p ≠ q → HasPWitness q p ∧ HasIWitness q p` does not take `WeilKloostermanBound` (so a standalone kernel non-vacuity witness in `Sanity.lean` without `hWeil` would require proving `W_3 = T_3` unconditionally inside `Sanity.lean`).

## Not Claimed / Open Problem

- Caraiani's Conjectures 2.1 and 2.2 (`W_q = WqTargetSet q` for every odd prime `q`, Conjecture 7 in the companion paper) remain open in general.
- Generated and checked by AI systems. No human mathematician has yet refereed the proof.
