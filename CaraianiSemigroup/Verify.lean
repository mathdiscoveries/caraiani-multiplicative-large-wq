/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CaraianiSemigroup

/-!
# Axiom Verification Audit for `CaraianiSemigroup`

Prints the Lean 4 kernel axioms used by each declaration explicitly listed below (316 declarations,
all of them in modules of `CaraianiSemigroup`). A clean
audit must show ONLY Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) —
NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Defs.lean (34 public theorems and lemmas)
#print axioms CaraianiSemigroup.subsemigroup_pow_mem
#print axioms CaraianiSemigroup.two_mul_Tq
#print axioms CaraianiSemigroup.gGen_eq_Tq_div
#print axioms CaraianiSemigroup.gGen_two_mul_add_one
#print axioms CaraianiSemigroup.WqGenSet_eq_caraiani
#print axioms CaraianiSemigroup.hGen_pos
#print axioms CaraianiSemigroup.gGen_pos
#print axioms CaraianiSemigroup.hGen_mem_Wq
#print axioms CaraianiSemigroup.gGen_mem_Wq
#print axioms CaraianiSemigroup.Aset_mul_mem
#print axioms CaraianiSemigroup.Bset_mul_mem
#print axioms CaraianiSemigroup.one_mem_Aset_iff
#print axioms CaraianiSemigroup.one_mem_Bset_iff
#print axioms CaraianiSemigroup.rat_num_dvd_of_eq_div
#print axioms CaraianiSemigroup.hGen_num_eq_one
#print axioms CaraianiSemigroup.rat_mul_num_dvd
#print axioms CaraianiSemigroup.Wq_le_targetSubsemigroup
#print axioms CaraianiSemigroup.lemma0_numerator_coprime
#print axioms CaraianiSemigroup.lemma0_Aset_not_dvd
#print axioms CaraianiSemigroup.Wq_eq_target_implies_conj21_22
#print axioms CaraianiSemigroup.P_witness_k_bounds
#print axioms CaraianiSemigroup.I_witness_k_bounds
#print axioms CaraianiSemigroup.lemmaB_P_identity
#print axioms CaraianiSemigroup.lemmaB_I_identity
#print axioms CaraianiSemigroup.lemmaB_P_step_of_le
#print axioms CaraianiSemigroup.lemmaB_P_step
#print axioms CaraianiSemigroup.lemmaB_I_step_of_le
#print axioms CaraianiSemigroup.lemmaB_I_step
#print axioms CaraianiSemigroup.lemmaB_steps_full
#print axioms CaraianiSemigroup.nat_and_inv_mem_of_lt_primes
#print axioms CaraianiSemigroup.lemmaC_induction_subsemigroup
#print axioms CaraianiSemigroup.lemmaC_induction
#print axioms CaraianiSemigroup.prod_pow_mem_subsemigroup
#print axioms CaraianiSemigroup.lemmaG_positive_relation_group

-- FejerKloosterman.lean (41 public theorems and lemmas)
#print axioms CaraianiSemigroup.eAdd_zero
#print axioms CaraianiSemigroup.eAdd_add
#print axioms CaraianiSemigroup.eAdd_sub
#print axioms CaraianiSemigroup.eAdd_neg
#print axioms CaraianiSemigroup.eAdd_int
#print axioms CaraianiSemigroup.eAdd_add_int
#print axioms CaraianiSemigroup.norm_eAdd
#print axioms CaraianiSemigroup.star_eAdd
#print axioms CaraianiSemigroup.eAdd_int_div_eq_stdAddChar
#print axioms CaraianiSemigroup.eAdd_zmod_val_div_eq_stdAddChar
#print axioms CaraianiSemigroup.norm_stdAddChar
#print axioms CaraianiSemigroup.sum_zmod_eq_sum_range
#print axioms CaraianiSemigroup.sum_stdAddChar_mul
#print axioms CaraianiSemigroup.sum_eAdd_range_div
#print axioms CaraianiSemigroup.fejerDirichlet_zero
#print axioms CaraianiSemigroup.fejerDirichlet_add_int
#print axioms CaraianiSemigroup.fejerDirichlet_zmod_eq
#print axioms CaraianiSemigroup.fejerWeight_eq_zero_of_ge
#print axioms CaraianiSemigroup.fejerWeight_pos_iff
#print axioms CaraianiSemigroup.lemma1_i_count
#print axioms CaraianiSemigroup.lemma1_i_sum
#print axioms CaraianiSemigroup.lemma1_ii_fourier
#print axioms CaraianiSemigroup.lemma1_iii_parseval
#print axioms CaraianiSemigroup.lemma1_iii_parseval_zmod
#print axioms CaraianiSemigroup.resCount_eq
#print axioms CaraianiSemigroup.sum_resCount_sq
#print axioms CaraianiSemigroup.sum_resCount_sq_le
#print axioms CaraianiSemigroup.lemma1_iv_congruence
#print axioms CaraianiSemigroup.lemma1_iv_gauss_sum
#print axioms CaraianiSemigroup.lemma1_iv_gauss_sum_Ico
#print axioms CaraianiSemigroup.kloostermanSum_eq_stdAddChar
#print axioms CaraianiSemigroup.kloostermanSum_zero_zero
#print axioms CaraianiSemigroup.kloostermanSum_zero_right
#print axioms CaraianiSemigroup.kloostermanSum_zero_left
#print axioms CaraianiSemigroup.zmod_fourier_inversion
#print axioms CaraianiSemigroup.lemma2_twisted_hyperbola
#print axioms CaraianiSemigroup.hyperbolaErr_LL_eq
#print axioms CaraianiSemigroup.hyperbolaErr_fL_le
#print axioms CaraianiSemigroup.hyperbolaErr_Lf_le
#print axioms CaraianiSemigroup.hyperbolaErr_ff_le
#print axioms CaraianiSemigroup.lemma1_fejer_all

-- WeilKloosterman.lean (1 public theorem; proved from LeanPool KloostermanWeil.weil1948_bound)
#print axioms CaraianiSemigroup.weilKloostermanBound

-- CompositeKloosterman.lean (21 public theorems and lemmas)
#print axioms CaraianiSemigroup.R_I_sharp_gt_real
#print axioms CaraianiSemigroup.P_sharp_eq_3
#print axioms CaraianiSemigroup.P_sharp_eq_5
#print axioms CaraianiSemigroup.P_sharp_eq_7
#print axioms CaraianiSemigroup.P_sharp_eq_11
#print axioms CaraianiSemigroup.P_sharp_eq_13
#print axioms CaraianiSemigroup.P_sharp_eq_17
#print axioms CaraianiSemigroup.P_sharp_eq_19
#print axioms CaraianiSemigroup.P_sharp_eq_23
#print axioms CaraianiSemigroup.P_sharp_eq_29
#print axioms CaraianiSemigroup.P_sharp_eq_31
#print axioms CaraianiSemigroup.kloostermanSum_indicator_mod
#print axioms CaraianiSemigroup.kloostermanSum_l2_sum_right
#print axioms CaraianiSemigroup.kloostermanSum_comm
#print axioms CaraianiSemigroup.kloostermanSum_prime_l1_bound
#print axioms CaraianiSemigroup.kloostermanSum_sq_mul_q
#print axioms CaraianiSemigroup.kloostermanSum_sq_eq_zero_of_dvd_left
#print axioms CaraianiSemigroup.kloostermanSum_sq_eq_zero_of_dvd_right
#print axioms CaraianiSemigroup.kloostermanSum_sq_eq_zero_of_not_square
#print axioms CaraianiSemigroup.kloostermanSum_sq_l1_bound
#print axioms CaraianiSemigroup.lemma_composite_kloosterman_l1

-- StepBounds.lean (23 public theorems and lemmas)
#print axioms CaraianiSemigroup.P_bound_eq_P_three
#print axioms CaraianiSemigroup.P_bound_eq_P_five
#print axioms CaraianiSemigroup.P_bound_eq_P_seven
#print axioms CaraianiSemigroup.P_bound_eq_I_of_ge_five
#print axioms CaraianiSemigroup.inv_one_sub_sq_le
#print axioms CaraianiSemigroup.kappa_le
#print axioms CaraianiSemigroup.kappa_pos
#print axioms CaraianiSemigroup.sqrt_two_ge
#print axioms CaraianiSemigroup.sqrt_two_le
#print axioms CaraianiSemigroup.sqrt_three_ge
#print axioms CaraianiSemigroup.cube_div_quad_sq_anti
#print axioms CaraianiSemigroup.phiP_eq_mul_psiP
#print axioms CaraianiSemigroup.psiP_mono_L
#print axioms CaraianiSemigroup.Lm0_ge_bound
#print axioms CaraianiSemigroup.psiP_lower_mono
#print axioms CaraianiSemigroup.psiP_at_p0_pos
#print axioms CaraianiSemigroup.psiP_lower_pos
#print axioms CaraianiSemigroup.phiI_eq_mul_psiI
#print axioms CaraianiSemigroup.psiI_mono_l
#print axioms CaraianiSemigroup.q_pow_bounds
#print axioms CaraianiSemigroup.psiI_lower_mono
#print axioms CaraianiSemigroup.psiI_at_p0_pos
#print axioms CaraianiSemigroup.psiI_lower_pos

-- StepTheorem.lean (12 public theorems and lemmas)
#print axioms CaraianiSemigroup.betaChar_zero
#print axioms CaraianiSemigroup.betaChar_ne_zero
#print axioms CaraianiSemigroup.abs_betaChar_zero
#print axioms CaraianiSemigroup.abs_betaChar_ne_zero
#print axioms CaraianiSemigroup.ind_not_dvd_eq_sum_betaChar
#print axioms CaraianiSemigroup.norm_sum_fejer_shift
#print axioms CaraianiSemigroup.sum_fejer_shift_real
#print axioms CaraianiSemigroup.G_P_ge_phiP
#print axioms CaraianiSemigroup.theorem1_P_step
#print axioms CaraianiSemigroup.G_I_ge_phiI
#print axioms CaraianiSemigroup.theorem1_I_step
#print axioms CaraianiSemigroup.theorem1_step

-- StepTheoremSharp.lean (6 public theorems and lemmas)
#print axioms CaraianiSemigroup.indicator_q_not_q2_fourier
#print axioms CaraianiSemigroup.G_I_sharp_ge
#print axioms CaraianiSemigroup.phiISharp_pos
#print axioms CaraianiSemigroup.theorem1_I_step_sharp
#print axioms CaraianiSemigroup.theorem1_step_sharp
#print axioms CaraianiSemigroup.P_sharp_le_P_bound

-- ReductionAndLargeness.lean (11 public theorems and lemmas)
#print axioms CaraianiSemigroup.theorem2_finite_reduction
#print axioms CaraianiSemigroup.theorem2_y_reduction
#print axioms CaraianiSemigroup.Wq_le_WqAug
#print axioms CaraianiSemigroup.WqAug_le_WqAugFull
#print axioms CaraianiSemigroup.WqAug_le_targetSubsemigroup
#print axioms CaraianiSemigroup.theorem3_caraiani_large_Wq
#print axioms CaraianiSemigroup.theorem3_caraiani_adjoin_q
#print axioms CaraianiSemigroup.theorem2_finite_reduction_sharp
#print axioms CaraianiSemigroup.theorem2_y_reduction_sharp
#print axioms CaraianiSemigroup.theorem3_caraiani_large_Wq_sharp
#print axioms CaraianiSemigroup.theorem3_caraiani_adjoin_q_sharp

-- Duality.lean (24 public theorems and lemmas)
#print axioms CaraianiSemigroup.odd_prime_ge_three
#print axioms CaraianiSemigroup.odd_pos
#print axioms CaraianiSemigroup.mem_QPos_iff
#print axioms CaraianiSemigroup.qPosUnit_val
#print axioms CaraianiSemigroup.qPosUnit_mem_QPos
#print axioms CaraianiSemigroup.rat_mul_den_dvd
#print axioms CaraianiSemigroup.rat_inv_num_den_dvd
#print axioms CaraianiSemigroup.GPrime_le_QPos
#print axioms CaraianiSemigroup.nat_mem_GPrime
#print axioms CaraianiSemigroup.hGen_mem_GPrime
#print axioms CaraianiSemigroup.gGen_mem_GPrime
#print axioms CaraianiSemigroup.GammaPrime_le_GPrime
#print axioms CaraianiSemigroup.GammaPrime_le_GammaFull
#print axioms CaraianiSemigroup.GammaFull_le_QPos
#print axioms CaraianiSemigroup.MMonoid_eq_one_or_mem_Wq
#print axioms CaraianiSemigroup.isState_iff_nonneg_on_MMonoid
#print axioms CaraianiSemigroup.isState_iff_ineq
#print axioms CaraianiSemigroup.exists_circle_hom_ne_one
#print axioms CaraianiSemigroup.dirichlet_factor
#print axioms CaraianiSemigroup.proposition9_group_generated
#print axioms CaraianiSemigroup.lemmaS_order_unit_state
#print axioms CaraianiSemigroup.GPrime_torsion_free
#print axioms CaraianiSemigroup.GammaPrime_eq_quotient_MMonoid
#print axioms CaraianiSemigroup.theorem10_duality

-- BaseCerts.lean (5 public theorems and lemmas)
#print axioms CaraianiSemigroup.baseCert_sound
#print axioms CaraianiSemigroup.baseCertChunks_sound
#print axioms CaraianiSemigroup.baseCertSigned_sound
#print axioms CaraianiSemigroup.checkWordBatch_sound
#print axioms CaraianiSemigroup.baseCertSigned_of_words

-- BaseCertsQ3_7.lean (3 public theorems and lemmas)
#print axioms CaraianiSemigroup.baseCert_q3
#print axioms CaraianiSemigroup.baseCert_q5
#print axioms CaraianiSemigroup.baseCert_q7

-- BaseCertsQ11_19.lean (4 public theorems and lemmas)
#print axioms CaraianiSemigroup.baseCert_q11
#print axioms CaraianiSemigroup.baseCert_q13
#print axioms CaraianiSemigroup.baseCert_q17
#print axioms CaraianiSemigroup.baseCert_q19

-- BaseCertsQ23.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.baseCert_q23

-- BaseCertsQ29.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.baseCert_q29

-- BaseCertsQ31.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.baseCert_q31

-- WitnessCerts.lean (5 public theorems and lemmas)
#print axioms CaraianiSemigroup.not_prime_of_gcd_ne_one
#print axioms CaraianiSemigroup.checkWitness_sound
#print axioms CaraianiSemigroup.checkRange_sound
#print axioms CaraianiSemigroup.checkTreeRange_sound
#print axioms CaraianiSemigroup.checkTreeRangeFast_sound

-- WitnessQ11_0.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part0

-- WitnessQ11_1.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part1

-- WitnessQ11_10.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part10

-- WitnessQ11_11.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part11

-- WitnessQ11_2.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part2

-- WitnessQ11_3.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part3

-- WitnessQ11_4.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part4

-- WitnessQ11_5.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part5

-- WitnessQ11_6.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part6

-- WitnessQ11_7.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part7

-- WitnessQ11_8.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part8

-- WitnessQ11_9.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q11_part9

-- WitnessQ13_0.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part0

-- WitnessQ13_1.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part1

-- WitnessQ13_10.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part10

-- WitnessQ13_11.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part11

-- WitnessQ13_12.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part12

-- WitnessQ13_13.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part13

-- WitnessQ13_14.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part14

-- WitnessQ13_15.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part15

-- WitnessQ13_16.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part16

-- WitnessQ13_17.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part17

-- WitnessQ13_18.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part18

-- WitnessQ13_19.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part19

-- WitnessQ13_2.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part2

-- WitnessQ13_3.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part3

-- WitnessQ13_4.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part4

-- WitnessQ13_5.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part5

-- WitnessQ13_6.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part6

-- WitnessQ13_7.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part7

-- WitnessQ13_8.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part8

-- WitnessQ13_9.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q13_part9

-- WitnessQ3.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q3

-- WitnessQ5_0.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q5_part0

-- WitnessQ5_1.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q5_part1

-- WitnessQ7_0.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q7_part0

-- WitnessQ7_1.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q7_part1

-- WitnessQ7_2.lean (1 public theorems and lemmas)
#print axioms CaraianiSemigroup.witnessCert_q7_part2

-- ConcreteCases.lean (32 public theorems and lemmas)
#print axioms CaraianiSemigroup.P_bound_eq_11
#print axioms CaraianiSemigroup.P_bound_eq_13
#print axioms CaraianiSemigroup.P_bound_eq_17
#print axioms CaraianiSemigroup.P_bound_eq_19
#print axioms CaraianiSemigroup.P_bound_eq_23
#print axioms CaraianiSemigroup.P_bound_eq_29
#print axioms CaraianiSemigroup.P_bound_eq_31
#print axioms CaraianiSemigroup.witnessRange_q3_sharp
#print axioms CaraianiSemigroup.witnessRange_q5_sharp
#print axioms CaraianiSemigroup.witnessRange_q7_sharp
#print axioms CaraianiSemigroup.witnessRange_q11_sharp
#print axioms CaraianiSemigroup.witnessRange_q13_sharp
#print axioms CaraianiSemigroup.theorem5_q3
#print axioms CaraianiSemigroup.theorem5_q5
#print axioms CaraianiSemigroup.theorem4_q7
#print axioms CaraianiSemigroup.theorem5_q11
#print axioms CaraianiSemigroup.theorem5_q13
#print axioms CaraianiSemigroup.theorem4_pure_kernel_primes
#print axioms CaraianiSemigroup.theorem5_q17
#print axioms CaraianiSemigroup.theorem5_q19
#print axioms CaraianiSemigroup.theorem5_q23
#print axioms CaraianiSemigroup.theorem5_q29
#print axioms CaraianiSemigroup.theorem5_q31
#print axioms CaraianiSemigroup.theorem5_further_primes_of_witnesses
#print axioms CaraianiSemigroup.Wq_eq_target_implies_only_zero_state
#print axioms CaraianiSemigroup.theorem10_only_zero_state_q3
#print axioms CaraianiSemigroup.theorem10_only_zero_state_q5
#print axioms CaraianiSemigroup.theorem10_only_zero_state_q7
#print axioms CaraianiSemigroup.theorem10_only_zero_state_q11
#print axioms CaraianiSemigroup.theorem10_only_zero_state_q13
#print axioms CaraianiSemigroup.theorem10_only_zero_state_of_certs
#print axioms CaraianiSemigroup.theorem10_only_zero_state_of_certs_sharp

-- Exceptions.lean (13 public theorems and lemmas)
#print axioms CaraianiSemigroup.tableCheck_sound
#print axioms CaraianiSemigroup.exactExceptions_of_check
#print axioms CaraianiSemigroup.exactExceptions_of_parts
#print axioms CaraianiSemigroup.table1_q3
#print axioms CaraianiSemigroup.table1_q5
#print axioms CaraianiSemigroup.table1_q7
#print axioms CaraianiSemigroup.table1_q11
#print axioms CaraianiSemigroup.table1_q13
#print axioms CaraianiSemigroup.table1_q17
#print axioms CaraianiSemigroup.table1_q19
#print axioms CaraianiSemigroup.table1_q23
#print axioms CaraianiSemigroup.table1_q29
#print axioms CaraianiSemigroup.table1_q31

-- ChallengeBridge.lean (40 public theorems and lemmas)
#print axioms CaraianiSemigroupChallenge.lemma0_numerator_coprime
#print axioms CaraianiSemigroupChallenge.lemmaB_steps_full
#print axioms CaraianiSemigroupChallenge.lemmaC_induction
#print axioms CaraianiSemigroupChallenge.lemma1_fejer_all
#print axioms CaraianiSemigroupChallenge.lemma2_twisted_hyperbola
#print axioms CaraianiSemigroupChallenge.lemma_composite_kloosterman_l1
#print axioms CaraianiSemigroupChallenge.lemmaS_order_unit_state
#print axioms CaraianiSemigroupChallenge.theorem1_step_sharp
#print axioms CaraianiSemigroupChallenge.theorem2_finite_reduction_sharp
#print axioms CaraianiSemigroupChallenge.theorem3_caraiani_large_Wq_sharp
#print axioms CaraianiSemigroupChallenge.theorem3_caraiani_adjoin_q_sharp
#print axioms CaraianiSemigroupChallenge.theorem4_pure_kernel_primes
#print axioms CaraianiSemigroupChallenge.theorem5_further_primes_of_witnesses
#print axioms CaraianiSemigroupChallenge.baseCert_q3
#print axioms CaraianiSemigroupChallenge.baseCert_q5
#print axioms CaraianiSemigroupChallenge.baseCert_q7
#print axioms CaraianiSemigroupChallenge.baseCert_q11
#print axioms CaraianiSemigroupChallenge.baseCert_q13
#print axioms CaraianiSemigroupChallenge.baseCert_q17
#print axioms CaraianiSemigroupChallenge.baseCert_q19
#print axioms CaraianiSemigroupChallenge.baseCert_q23
#print axioms CaraianiSemigroupChallenge.baseCert_q29
#print axioms CaraianiSemigroupChallenge.baseCert_q31
#print axioms CaraianiSemigroupChallenge.witnessRange_q3_sharp
#print axioms CaraianiSemigroupChallenge.witnessRange_q5_sharp
#print axioms CaraianiSemigroupChallenge.witnessRange_q7_sharp
#print axioms CaraianiSemigroupChallenge.witnessRange_q11_sharp
#print axioms CaraianiSemigroupChallenge.witnessRange_q13_sharp
#print axioms CaraianiSemigroupChallenge.table1_q3
#print axioms CaraianiSemigroupChallenge.table1_q5
#print axioms CaraianiSemigroupChallenge.table1_q7
#print axioms CaraianiSemigroupChallenge.table1_q11
#print axioms CaraianiSemigroupChallenge.table1_q13
#print axioms CaraianiSemigroupChallenge.table1_q17
#print axioms CaraianiSemigroupChallenge.table1_q19
#print axioms CaraianiSemigroupChallenge.table1_q23
#print axioms CaraianiSemigroupChallenge.table1_q29
#print axioms CaraianiSemigroupChallenge.table1_q31
#print axioms CaraianiSemigroupChallenge.proposition9_group_generated
#print axioms CaraianiSemigroupChallenge.theorem10_duality
