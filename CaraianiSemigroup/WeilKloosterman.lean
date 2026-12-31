/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup.FejerKloosterman

import LeanPool.KloostermanWeil.Weil.PrimeKloosterman

/-!
# Weil's bound for Kloosterman sums, proved

Library theorems such as `lemma2_twisted_hyperbola` take the proposition `WeilKloostermanBound` as
a hypothesis. It is proved here from
`KloostermanWeil.weil1948_bound` of LeanPool/lean-pool (Apache-2.0; Charlie Dorsey's Weil Bounds
Toolkit, Stepanov–Carlitz route), whose files are vendored under `LeanPool/` with their licence.

The two sums are the same sum written two ways: this package sums `e((u x + v x⁻¹).val / p)` over
the units of `ZMod p`, and LeanPool sums `ZMod.stdAddChar (u x + v x⁻¹)` over the nonzero residues.
-/

@[expose] public section

namespace CaraianiSemigroup

open Finset

/-- The package's Kloosterman sum equals LeanPool's `weilKloostermanPrime` for every prime. -/
private theorem kloostermanSum_eq_weilKloostermanPrime {p : ℕ} [NeZero p] [Fact p.Prime]
    (u v : ZMod p) :
    kloostermanSum p u v = KloostermanWeil.weilKloostermanPrime p u v := by
  rw [kloostermanSum_eq_stdAddChar]
  unfold KloostermanWeil.weilKloostermanPrime
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p)) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ne_zero x⟩
  · intro x₁ _ x₂ _ heq
    exact Units.ext heq
  · intro y hy
    exact ⟨Units.mk0 y (Finset.mem_filter.mp hy).2, Finset.mem_univ _, rfl⟩
  · intro x _
    rw [Units.val_inv_eq_inv_val]

/-- **Weil's bound for Kloosterman sums** (A. Weil, *PNAS* 34 (1948), 204–207), proved from
LeanPool's `KloostermanWeil.weil1948_bound`. -/
theorem weilKloostermanBound : WeilKloostermanBound := by
  intro p _ hp _ u v hu hv
  have : Fact p.Prime := ⟨hp⟩
  rw [kloostermanSum_eq_weilKloostermanPrime]
  exact KloostermanWeil.weil1948_bound p u v hu hv

end CaraianiSemigroup
