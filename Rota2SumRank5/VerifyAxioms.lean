module

public import Rota2SumRank5.Matroid2SumCore
public import Rota2SumRank5.Rank2And3PinnedBands
public import Rota2SumRank5.Rank4PinnedAndRank5

public section

/-!
# Module 4: Complete `#print axioms` Audit for `rota-2sum-rank5`

Audits EVERY exported headline theorem across Modules 1–3 to verify that all proofs depend
strictly on `⊆ [propext, Classical.choice, Quot.sound]` — with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, and ZERO custom axioms!
-/

-- Module 1: Matroid2SumCore
#print axioms Rota2Sum.twoSum_ground_eq
#print axioms Rota2Sum.twoSum_isBase_iff
#print axioms Rota2Sum.eRank_twoSum
#print axioms Rota2Sum.two_sum_arbitrary_pinned_packing
#print axioms Rota2Sum.two_sum_pinned_cyclic_band_packing
#print axioms Rota2Sum.twoSum_hasCyclicBand_of_contiguous_arc
#print axioms Rota2Sum.twoSum_hasCyclicBand_of_arbitrary_pinned
#print axioms Rota2Sum.twoSum_hasCyclicBandUpToPerm
#print axioms Rota2Sum.twoSum_satisfiesRota
#print axioms Rota2Sum.sigma_hasCyclicBand_of_components
#print axioms Rota2Sum.sigma_satisfiesRota_of_components
#print axioms Rota2Sum.disjointSum_satisfiesRota_of_components
#print axioms Rota2Sum.rota_directSum_one_twoSum
#print axioms Rota2Sum.rota_directSum_two_twoSums

-- Module 2: Rank2And3PinnedBands (100% Purely Analytic, ZERO SAT!)
#print axioms Rota2Sum.all_pinned_of_contract_cyclic_band
#print axioms Rota2Sum.rank1_arbitrary_pinned_cyclic_band
#print axioms Rota2Sum.rank2_arbitrary_pinned_cyclic_band
#print axioms Rota2Sum.rank2_pinned_cyclic_band
#print axioms Rota2Sum.rank3_hall_three_lines_insertion
#print axioms Rota2Sum.rank3_basis_insertion
#print axioms Rota2Sum.rank3_cyclic_band
#print axioms Rota2Sum.rota_rank3
#print axioms Rota2Sum.rank3_pinned_cyclic_band
#print axioms Rota2Sum.rank_le_three_pinned_cyclic_band
#print axioms Rota2Sum.corollary_B2a_twoSum_rank_le_three_cyclicBandUpToPerm
#print axioms Rota2Sum.corollary_B2a_twoSum_rank_le_three_rota
#print axioms Rota2Sum.corollary_B2b_twoSum_rank_le_two_cyclicBand
#print axioms Rota2Sum.corollary_B2b_sigma_rank_le_three_rota
#print axioms Rota2Sum.corollary_B2b_directSum_one_twoSum_rank_le_three_rota
#print axioms Rota2Sum.corollary_B2b_directSum_two_twoSums_rank_le_three_rota

-- Module 3: Rank4PinnedAndRank5
#print axioms Rota2Sum.comap_satisfies_looplessRank4Axioms
#print axioms Rota2Sum.rank4_p1_of_unsat
#print axioms Rota2Sum.rank4_p2_of_unsat
#print axioms Rota2Sum.rank4_p3_of_unsat
#print axioms Rota2Sum.rank4_insertion_of_unsat
#print axioms Rota2Sum.rank4_cyclic3_of_unsat
#print axioms Rota2Sum.rank4_cyclic_band
#print axioms Rota2Sum.rank4_pinned_cyclic_band
#print axioms Rota2Sum.rank_le_four_pinned_cyclic_band
#print axioms Rota2Sum.corollary_B3a_twoSum_rank_le_four_cyclicBandUpToPerm
#print axioms Rota2Sum.corollary_B3a_twoSum_rank_le_four_rota
#print axioms Rota2Sum.corollary_B3a_sigma_rank_le_four_rota
#print axioms Rota2Sum.corollary_B3a_directSum_one_twoSum_rank_le_four_rota
#print axioms Rota2Sum.corollary_B3a_directSum_two_twoSums_rank_le_four_rota
#print axioms Rota2Sum.satisfiesRota_of_simplification
#print axioms Rota2Sum.finite_restriction_preserves_not_3connected
#print axioms Rota2Sum.simple_twoSum_eRank_ge_two
#print axioms Rota2Sum.finite_simple_rank5_non3connected_rota
#print axioms Rota2Sum.corollary_B3b_rank5_non3connected_rota
