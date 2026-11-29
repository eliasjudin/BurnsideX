import BurnsideX.PeriodicGluing

/-!
Transitive trust audit for the periodic-gluing contribution and all public
proof declarations of its seven newly included prerequisite modules. Each
assertion checks the recorded axiom set, so an unexpected axiom fails the build.

The native successor extension laws assume gluing only at earlier ranks.
The actual label/table/gap adapters concern the existing fifteen-nesting
construction. This audit does not assert a native-fourteen canonical
winner-family realization or a lower infinitude cutoff.
-/

/-! ## Newly included prerequisites -/

-- BurnsideX/Proof/Word/FourteenPeriodWindow.lean
/-- info: 'BurnsideX.Proof.fourteen_period_phase_placement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BurnsideX.Proof.fourteen_period_phase_placement
/-- info: 'BurnsideX.Proof.positive_period_phase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BurnsideX.Proof.positive_period_phase
/-- info: 'BurnsideX.Proof.occurrence_between_powers_with_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.occurrence_between_powers_with_neighbors
/-- info: 'BurnsideX.Proof.exists_fourteen_period_window_with_neighbors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.exists_fourteen_period_window_with_neighbors
/-- info: 'BurnsideX.Proof.exists_paired_fourteen_period_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.exists_paired_fourteen_period_windows

-- BurnsideX/Proof/Word/InitialPeriodicScan.lean
/-- info: 'BurnsideX.Proof.initial_periodic_scan_length_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.initial_periodic_scan_length_le_two
/-- info: 'BurnsideX.Proof.initial_low_of_overlap_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.initial_low_of_overlap_free

-- BurnsideX/Proof/Semicanonical/InitialPeriodicScanWords.lean
/-- info: 'BurnsideX.Proof.InitialScan.firstHighSequence_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.firstHighSequence_one
/-- info: 'BurnsideX.Proof.InitialScan.firstHighSequence_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.firstHighSequence_ne
/-- info: 'BurnsideX.Proof.InitialScan.firstHighSequence_overlap_free' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.firstHighSequence_overlap_free
/-- info: 'BurnsideX.Proof.InitialScan.rectangle_minimum_all_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.rectangle_minimum_all_columns
/-- info: 'BurnsideX.Proof.InitialScan.choice_mask_update_toggle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.choice_mask_update_toggle
/-- info: 'BurnsideX.Proof.InitialScan.measure_of_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.measure_of_choice
/-- info: 'BurnsideX.Proof.InitialScan.measure_after_next_choice_toggle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.measure_after_next_choice_toggle
/-- info: 'BurnsideX.Proof.InitialScan.measure_after_previous_choice_toggle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.InitialScan.measure_after_previous_choice_toggle
/-- info: 'BurnsideX.Proof.rank_scan_length_le_two_of_initial_matching_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.rank_scan_length_le_two_of_initial_matching_tables

-- BurnsideX/Proof/Rank/NestingParameter.lean
/-- info: 'BurnsideX.Proof.Nesting.length_repetition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.length_repetition
/-- info: 'BurnsideX.Proof.Nesting.two_copies_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.two_copies_prefix
/-- info: 'BurnsideX.Proof.Nesting.CyclicPowerSubword.length_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicPowerSubword.length_lt
/-- info: 'BurnsideX.Proof.Nesting.CyclicPowerSubword.power_in_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicPowerSubword.power_in_double
/-- info: 'BurnsideX.Proof.Nesting.CyclicPowerSubword.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicPowerSubword.transfer
/-- info: 'BurnsideX.Proof.Nesting.CyclicPowerSubword.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicPowerSubword.trans
/-- info: 'BurnsideX.Proof.Nesting.CyclicPowerSubword.of_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicPowerSubword.of_pow
/-- info: 'BurnsideX.Proof.Nesting.CyclicPowerSubword.primitive_subperiod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicPowerSubword.primitive_subperiod
/-- info: 'BurnsideX.Proof.Nesting.cyclicCanonical_of_occurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.cyclicCanonical_of_occurrence
/-- info: 'BurnsideX.Proof.Nesting.CyclicCanonical.subperiod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicCanonical.subperiod
/-- info: 'BurnsideX.Proof.Nesting.exists_canonical_with_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.exists_canonical_with_power
/-- info: 'BurnsideX.Proof.Nesting.CyclicCanonical.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicCanonical.pow
/-- info: 'BurnsideX.Proof.Nesting.exists_next_relator_cyclicPowerSubword' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.exists_next_relator_cyclicPowerSubword
/-- info: 'BurnsideX.Proof.Nesting.exists_next_relator_cyclicPowerSubword_fourteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.exists_next_relator_cyclicPowerSubword_fourteen
/-- info: 'BurnsideX.Proof.Nesting.primitive_power_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.primitive_power_ne_one
/-- info: 'BurnsideX.Proof.Nesting.exists_second_relator_cyclicPowerSubword' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.exists_second_relator_cyclicPowerSubword
/-- info: 'BurnsideX.Proof.Nesting.CyclicCanonical.primitive_power_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicCanonical.primitive_power_absent
/-- info: 'BurnsideX.Proof.Nesting.next_relator_absent_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relator_absent_previous
/-- info: 'BurnsideX.Proof.Nesting.next_relators_disjoint_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relators_disjoint_previous
/-- info: 'BurnsideX.Proof.Nesting.pow_mem_nextRelators_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.pow_mem_nextRelators_iff
/-- info: 'BurnsideX.Proof.Nesting.next_relator_roots_do_not_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relator_roots_do_not_nest
/-- info: 'BurnsideX.Proof.Nesting.smallCancellation_of_no_nesting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.smallCancellation_of_no_nesting
/-- info: 'BurnsideX.Proof.Nesting.next_relators_same_rank_smallCancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relators_same_rank_smallCancellation
/-- info: 'BurnsideX.Proof.Nesting.pow_mem_secondRelators_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.pow_mem_secondRelators_iff
/-- info: 'BurnsideX.Proof.Nesting.second_relator_absent_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.second_relator_absent_previous
/-- info: 'BurnsideX.Proof.Nesting.second_relators_same_rank_smallCancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.second_relators_same_rank_smallCancellation
/-- info: 'BurnsideX.Proof.Nesting.exists_second_relator_cyclicPowerSubword_fourteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.exists_second_relator_cyclicPowerSubword_fourteen
/-- info: 'BurnsideX.Proof.Nesting.next_relators_same_rank_smallCancellation_fourteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relators_same_rank_smallCancellation_fourteen

-- BurnsideX/Proof/Rank/NestingRankOne.lean
/-- info: 'BurnsideX.Proof.Nesting.reduced_glue_repetition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.reduced_glue_repetition
/-- info: 'BurnsideX.Proof.Nesting.toWord_mul_pow_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.toWord_mul_pow_reduced
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_boundedWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_boundedWords
/-- info: 'BurnsideX.Proof.Nesting.rank_two_nesting_fourteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.rank_two_nesting_fourteen

-- BurnsideX/Proof/Rank/NestingRelators.lean
/-- info: 'BurnsideX.Proof.Nesting.relators_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.relators_zero
/-- info: 'BurnsideX.Proof.Nesting.relators_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.relators_one
/-- info: 'BurnsideX.Proof.Nesting.relators_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.relators_two
/-- info: 'BurnsideX.Proof.Nesting.relators_three_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.relators_three_add
/-- info: 'BurnsideX.Proof.Nesting.history_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.history_one
/-- info: 'BurnsideX.Proof.Nesting.history_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.history_succ
/-- info: 'BurnsideX.Proof.Nesting.history_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.history_eq
/-- info: 'BurnsideX.Proof.Nesting.relators_succ_disjoint_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.relators_succ_disjoint_history
/-- info: 'BurnsideX.Proof.Nesting.relators_disjoint_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.relators_disjoint_of_lt
/-- info: 'BurnsideX.Proof.Nesting.exists_rank_relator_cyclicPowerSubword' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.exists_rank_relator_cyclicPowerSubword
/-- info: 'BurnsideX.Proof.Nesting.exists_rank_two_relator_cyclicPowerSubword' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.exists_rank_two_relator_cyclicPowerSubword

-- BurnsideX/Proof/Rank/StabilizationWithoutCoherence.lean
/-- info: 'BurnsideX.Proof.RankStabilization.fractional_length_le_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.fractional_length_le_append
/-- info: 'BurnsideX.Proof.RankStabilization.fractional_length_lt_of_free_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.fractional_length_lt_of_free_middle
/-- info: 'BurnsideX.Proof.RankStabilization.exists_rank_above_short_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.exists_rank_above_short_roots
/-- info: 'BurnsideX.Proof.RankStabilization.native_relators_eventually_have_long_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.native_relators_eventually_have_long_roots
/-- info: 'BurnsideX.Proof.RankStabilization.future_free_middle_fractionalBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.future_free_middle_fractionalBound
/-- info: 'BurnsideX.Proof.RankStabilization.fractionalBound_of_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.fractionalBound_of_length_le
/-- info: 'BurnsideX.Proof.RankStabilization.canonical_all_ranks_of_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.canonical_all_ranks_of_length_le
/-- info: 'BurnsideX.Proof.RankStabilization.stabilizes_persistent_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.stabilizes_persistent_product
/-- info: 'BurnsideX.Proof.RankStabilization.persistent_of_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.persistent_of_stable
/-- info: 'BurnsideX.Proof.RankStabilization.canonical_maps_stabilize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.RankStabilization.canonical_maps_stabilize

/-! ## Native semicanonical gluing and literal current-root markers -/

/-- info: 'BurnsideX.Proof.Nesting.CyclicPowerSubword.of_rotate_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicPowerSubword.of_rotate_ambient
/-- info: 'BurnsideX.Proof.Nesting.cyclicPowerSubword_of_infix_repetitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.cyclicPowerSubword_of_infix_repetitions
/-- info: 'BurnsideX.Proof.Nesting.CyclicCanonical.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.CyclicCanonical.rotate
/-- info: 'BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_oneHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_oneHistory
/-- info: 'BurnsideX.Proof.Nesting.second_relator_root_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.second_relator_root_rotate
/-- info: 'BurnsideX.Proof.Nesting.not_two_periods_in_second_relator_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.not_two_periods_in_second_relator_power
/-- info: 'BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_rankTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_rankTwo
/-- info: 'BurnsideX.Proof.Nesting.second_relator_overlap_lt_two_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.second_relator_overlap_lt_two_periods
/-- info: 'BurnsideX.Proof.Nesting.second_relator_fraction_in_three_period_windows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.second_relator_fraction_in_three_period_windows
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_rankTwoSemicanonicalWords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_rankTwoSemicanonicalWords
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_rankTwoSemicanonicalWords_fourteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_rankTwoSemicanonicalWords_fourteen
/-- info: 'BurnsideX.Proof.Nesting.next_relator_root_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relator_root_rotate
/-- info: 'BurnsideX.Proof.Nesting.not_two_periods_in_next_relator_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.not_two_periods_in_next_relator_power
/-- info: 'BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_nextHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_nextHistory
/-- info: 'BurnsideX.Proof.Nesting.next_relator_overlap_lt_two_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relator_overlap_lt_two_periods
/-- info: 'BurnsideX.Proof.Nesting.next_relator_fraction_in_three_period_windows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.next_relator_fraction_in_three_period_windows
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_nextSemicanonicalWords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_nextSemicanonicalWords
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_actual_rankTwo_semicanonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_actual_rankTwo_semicanonical
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_actual_successor_semicanonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_actual_successor_semicanonical
/-- info: 'BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_actual_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.rotated_primitive_pow_not_mem_actual_history
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_actual_successor_semicanonical_of_previous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_actual_successor_semicanonical_of_previous
/-- info: 'BurnsideX.Proof.Nesting.actual_rankTwo_literal_marker_of_tall_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.actual_rankTwo_literal_marker_of_tall_fraction
/-- info: 'BurnsideX.Proof.Nesting.actual_successor_literal_marker_of_tall_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.actual_successor_literal_marker_of_tall_fraction
/-- info: 'BurnsideX.Proof.Nesting.actual_rankTwo_double_marker_fourteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.actual_rankTwo_double_marker_fourteen
/-- info: 'BurnsideX.Proof.Nesting.actual_successor_double_marker_fourteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.actual_successor_double_marker_fourteen
/-- info: 'BurnsideX.Proof.Nesting.rationalFractionalBound_iff_not_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.rationalFractionalBound_iff_not_large
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_actual_rankTwo_rational_semicanonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_actual_rankTwo_rational_semicanonical
/-- info: 'BurnsideX.Proof.Nesting.periodicExtension_actual_successor_rational_semicanonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.Nesting.periodicExtension_actual_successor_rational_semicanonical

/-! ## Successful scans and actual periodic winner transport -/

/-- info: 'BurnsideX.Proof.SuccessfulScan.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.SuccessfulScan.transport
/-- info: 'BurnsideX.Proof.SuccessfulScan.right_allowed_of_successful_length_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.SuccessfulScan.right_allowed_of_successful_length_le_two
/-- info: 'BurnsideX.Proof.SuccessfulScan.right_allowed_of_initial_three_matching_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.SuccessfulScan.right_allowed_of_initial_three_matching_tables
/-- info: 'BurnsideX.Proof.SuccessfulScan.right_allowed_iff_of_three_matching_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.SuccessfulScan.right_allowed_iff_of_three_matching_rows
/-- info: 'BurnsideX.Proof.SuccessfulScan.right_allowed_of_matching_prefix_and_successful_stopping_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.SuccessfulScan.right_allowed_of_matching_prefix_and_successful_stopping_cut
/-- info: 'BurnsideX.Proof.body_ge_period_of_long_phase' does not depend on any axioms -/
#guard_msgs in
#print axioms BurnsideX.Proof.body_ge_period_of_long_phase
/-- info: 'BurnsideX.Proof.original_labels_consecutive_of_touching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.original_labels_consecutive_of_touching
/-- info: 'BurnsideX.Proof.original_labels_consecutive_of_long_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.original_labels_consecutive_of_long_translate
/-- info: 'BurnsideX.Proof.original_labels_consecutive_of_long_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.original_labels_consecutive_of_long_phase
/-- info: 'BurnsideX.Proof.translated_long_labels_are_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.translated_long_labels_are_consecutive
/-- info: 'BurnsideX.Proof.first_three_tables_eq_of_five_consecutive_translates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.first_three_tables_eq_of_five_consecutive_translates
/-- info: 'BurnsideX.Proof.first_three_tables_eq_of_five_long_translates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.first_three_tables_eq_of_five_long_translates
/-- info: 'BurnsideX.Proof.exists_actual_labels_in_fourteen_period_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.exists_actual_labels_in_fourteen_period_window
/-- info: 'BurnsideX.Proof.rank_left_faces_isolated_across_fourteen_periodic_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.rank_left_faces_isolated_across_fourteen_periodic_gap
/-- info: 'BurnsideX.Proof.rank_right_faces_isolated_across_fourteen_periodic_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.rank_right_faces_isolated_across_fourteen_periodic_gap
/-- info: 'BurnsideX.Proof.rank_no_essential_interaction_across_fourteen_periodic_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.rank_no_essential_interaction_across_fourteen_periodic_gap
/-- info: 'BurnsideX.Proof.successful_scan_before_fourth_physical_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.successful_scan_before_fourth_physical_translate
/-- info: 'BurnsideX.Proof.exists_original_after_successful_scan_in_eleven_period_end_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.Proof.exists_original_after_successful_scan_in_eleven_period_end_window
