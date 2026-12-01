# Largeness and finite reduction for Caraiani's multiplicative semigroups

Lean 4 + Mathlib formalization of the hypothesis-free composite-modulus Kloosterman bounds modulo $q$ and $q^2$, pure-kernel base certificates for all ten odd primes $q \le 31$, and pure-kernel sharpened witness-range certificates for $q \in \{3, 5, 7, 11, 13\}$ covering 240,339 primes; assuming Weil's Kloosterman bound as an explicit `Prop` hypothesis, of the sharpened Step Theorem (threshold $P^*(q) = \max((64q+1)^2, (\lfloor\sqrt{32q^4}\rfloor + \lfloor\sqrt{64q^3}\rfloor + 2)^2) = 32q^4 + O(q^{7/2})$), finite reduction, Caraiani's Section 1 largeness conjecture for every odd prime $q$, and pure-kernel characterizations of $W_q$ for $q \in \{3, 5, 7, 11, 13\}$; and, assuming also Elliott–Kish Theorem 2 as an explicit `Prop` hypothesis, of Proposition 14 and the state-duality criterion (Theorem 6) (55 submodules in `CaraianiSemigroup`, 262 of 262 public declarations verified in `CaraianiSemigroup/Verify.lean`; zero `sorry`, zero `native_decide`, standard Lean 4 axioms `propext`, `Quot.sound`, and `Classical.choice` only).

- **Companion paper:** https://mathdiscoveries.org/results/caraiani-multiplicative-large-wq
- **Coverage in companion paper:** Main results: 5 of 6 compared in Lean (`Challenge.lean`, 83%: Theorems 1–4 and Theorem 6) plus partial kernel base-certificate discharge for Theorem 5 (`theorem5_further_primes_of_witnesses`); 13 of 15 non-open numbered statements compared in Lean (87%, including Proposition 14 and all seven lemmas), with Theorem 5's witness ranges for $q \in \{17, 19, 23, 29, 31\}$ checked by external C replay below $P^*(q)$.
- **Explicit classical hypotheses:** Weil's 1948 Kloosterman sum bound (`WeilKloostermanBound`) and Elliott–Kish (2017) Theorem 2 (`ElliottKishThm2`) are not in Mathlib and are passed as explicit `Prop` hypotheses rather than declared as axioms.
- **Authorship and review disclosure:** AI-assisted formalization: AI systems generated and checked this work. No human mathematician has yet refereed the proof. Palomar provides mechanical Lean checking plus automated editorial review, not human peer review.

## Build & Check

```bash
lake build
```

All 30 compared statements in `Challenge.lean` (`namespace CaraianiSemigroupChallenge`) are discharged by `Solution.lean` via `CaraianiSemigroup`, with `comparator.json` configuring kernel `Expr` comparison. Lean names keep the library's historical labels; `alignment` in `formalization.yaml` gives the companion paper's numbering.
