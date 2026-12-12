import Fuglede

-- Fuglede/AllPowers.lean
#print axioms Fuglede.all_powers_common
#print axioms Fuglede.all_powers_unitary
#print axioms Fuglede.all_powers_fourier
#print axioms Fuglede.all_powers_tiles

-- Fuglede/Atoms.lean
#print axioms Independent.step_order

-- Fuglede/Baseline.lean
#print axioms Independent.lift_common

-- Fuglede/Classify.lean
#print axioms Short.factor_coprime
#print axioms Short.even_square
#print axioms Short.even
#print axioms Short.odd
#print axioms Short.classify

-- Fuglede/CofAll.lean
#print axioms Cofactor.no_star_aux
#print axioms Cofactor.no_star
#print axioms Cofactor.must_meet
#print axioms Cofactor.no_extra
#print axioms Cofactor.exclude_cofactor

-- Fuglede/CofAxes.lean
#print axioms Cofactor.erase
#print axioms Cofactor.collision
#print axioms Cofactor.covers_one
#print axioms Cofactor.Axes.rot
#print axioms Cofactor.Axes.swap
#print axioms Cofactor.Meets.rot
#print axioms Cofactor.axes_aux
#print axioms Cofactor.axes

-- Fuglede/CofBase.lean
#print axioms Cofactor.Data.swap
#print axioms Cofactor.Data.rot
#print axioms Cofactor.Data.rev
#print axioms Cofactor.Data.eq
#print axioms Cofactor.Data.rc
#print axioms Cofactor.Data.rd
#print axioms Cofactor.Data.rd1
#print axioms Cofactor.Data.pos
#print axioms Cofactor.Data.params
#print axioms Cofactor.Data.ne
#print axioms Cofactor.Data.not_dvd
#print axioms Cofactor.Data.crt
#print axioms Cofactor.red_of
#print axioms Cofactor.red_mult
#print axioms Cofactor.fix_drop
#print axioms Cofactor.no_fixed
#print axioms Cofactor.not_two_low
#print axioms Cofactor.whole_excluded

-- Fuglede/CofCapacity.lean
#print axioms Cofactor.capacity
#print axioms Cofactor.axis_cap
#print axioms Cofactor.slice_cap
#print axioms Cofactor.Axes.outside
#print axioms Cofactor.cover
#print axioms Cofactor.same_height
#print axioms Cofactor.diff_height
#print axioms Cofactor.notlow_dominant

-- Fuglede/CofCube.lean
#print axioms Cofactor.zero_same
#print axioms Cofactor.full
#print axioms Cofactor.proper
#print axioms Cofactor.neg_shift
#print axioms Cofactor.cube
#print axioms Cofactor.thin
#print axioms Cofactor.cube_period
#print axioms Cofactor.full_both

-- Fuglede/CofDominance.lean
#print axioms Cofactor.arm_card
#print axioms Cofactor.arm_nonempty
#print axioms Cofactor.order_pair
#print axioms Cofactor.rectangle_counts
#print axioms Cofactor.sparse_label
#print axioms Cofactor.no_pq
#print axioms Cofactor.low_small
#print axioms Cofactor.Axes.disjoint
#print axioms Cofactor.Axes.bound
#print axioms Cofactor.dominant_inj

-- Fuglede/CofProjection.lean
#print axioms Cofactor.heights_zero
#print axioms Cofactor.no_cross_count
#print axioms Cofactor.one_high

-- Fuglede/Counts.lean
#print axioms Independent.fiber_le
#print axioms Independent.by_boxes

-- Fuglede/CubicCut.lean
#print axioms Cofactor.Cubic.pow_dvd
#print axioms Cofactor.Cubic.split_equal
#print axioms Cofactor.Cubic.Link.full
#print axioms Cofactor.Cubic.parent_cut
#print axioms Cofactor.Cubic.child_congr
#print axioms Cofactor.Cubic.child_cut

-- Fuglede/CubicDigit.lean
#print axioms Cofactor.Cubic.digit_eq
#print axioms Cofactor.Cubic.digit_ne
#print axioms Cofactor.Cubic.first_split
#print axioms Cofactor.Cubic.exact_zero
#print axioms Cofactor.Cubic.group_zero
#print axioms Cofactor.Cubic.equal_digit_sums
#print axioms Cofactor.Cubic.split_zero
#print axioms Cofactor.Cubic.strip_to_digit

-- Fuglede/CubicEncode.lean
#print axioms Cofactor.Cubic.indexed_pair
#print axioms Cofactor.Cubic.encoder
#print axioms Cofactor.Cubic.encoded_char
#print axioms Cofactor.Cubic.cancel_red
#print axioms Cofactor.Cubic.collapse

-- Fuglede/CubicLift.lean
#print axioms Cofactor.Cubic.pull
#print axioms Cofactor.Cubic.at_cut

-- Fuglede/CubicMain.lean
#print axioms Cofactor.Cubic.flexible_common
#print axioms Cofactor.Cubic.larger_exponents

-- Fuglede/CubicPosition.lean
#print axioms Cofactor.Cubic.filter_dvd
#print axioms Cofactor.Cubic.tile_low
#print axioms Cofactor.Cubic.lost
#print axioms Cofactor.Cubic.position
#print axioms Cofactor.Cubic.transfer_test
#print axioms Cofactor.Cubic.transfer_small
#print axioms Cofactor.Cubic.transfer_common

-- Fuglede/CubicTrace.lean
#print axioms Cofactor.Cubic.subred
#print axioms Cofactor.Cubic.gram_piece
#print axioms Cofactor.Cubic.gram_star
#print axioms Cofactor.Cubic.energy_swap
#print axioms Cofactor.Cubic.same_energy
#print axioms Cofactor.Cubic.energy_split
#print axioms Cofactor.Cubic.Link.flip

-- Fuglede/CubicUnique.lean
#print axioms Cofactor.Cubic.SmallTest.lt
#print axioms Cofactor.Cubic.small_coprime
#print axioms Cofactor.Cubic.prefix_dvd_of_children
#print axioms Cofactor.Cubic.Link.packed
#print axioms Cofactor.Cubic.Link.not_fixed
#print axioms Cofactor.Cubic.Link.no_later
#print axioms Cofactor.Cubic.single_cut

-- Fuglede/GeneralLift.lean
#print axioms Independent.Common.tiles
#print axioms Independent.common_saturated
#print axioms Independent.common_square
#print axioms Independent.common_from_projection
#print axioms Independent.common_missing_odd
#print axioms Independent.common_large
#print axioms Independent.common_two_saturated
#print axioms Independent.three_fourth
#print axioms Independent.project_three

-- Fuglede/Inputs.lean
#print axioms Independent.character_formula
#print axioms Independent.normalized_pair
#print axioms Independent.proj_one_side

-- Fuglede/Main.lean
#print axioms Fuglede.common
#print axioms Fuglede.common_complement
#print axioms Fuglede.common_unitary
#print axioms Fuglede.common_fourier
#print axioms Fuglede.pair_tiles
#print axioms Fuglede.spectral_tiles
#print axioms Fuglede.spectral_bijective
#print axioms Fuglede.spectral_divides
#print axioms Fuglede.unitary_tiles
#print axioms Fuglede.transfer
#print axioms Fuglede.powers_unitary

-- Fuglede/MiddleCap.lean
#print axioms Fuglede.Middle.capacity
#print axioms Fuglede.Middle.first_forbidden

-- Fuglede/MiddleCount.lean
#print axioms Fuglede.Middle.mem_part
#print axioms Fuglede.Middle.parts_sum
#print axioms Fuglede.Middle.part_sum
#print axioms Fuglede.Middle.part_dvd
#print axioms Fuglede.Middle.part_mod
#print axioms Fuglede.Middle.part_mod_dvd
#print axioms Fuglede.Middle.empty_part_dvd
#print axioms Fuglede.Middle.part_must_miss
#print axioms Fuglede.Middle.part_nonempty
#print axioms Fuglede.Middle.prefix_divides

-- Fuglede/MiddleGap.lean
#print axioms Fuglede.Middle.Setup.pq
#print axioms Fuglede.Middle.Setup.pr
#print axioms Fuglede.Middle.Setup.qr
#print axioms Fuglede.Middle.Setup.qh
#print axioms Fuglede.Middle.Setup.q2
#print axioms Fuglede.Middle.deep
#print axioms Fuglede.Middle.gap

-- Fuglede/MiddleOrth.lean
#print axioms Fuglede.Middle.count_from_equal
#print axioms Fuglede.Middle.pure_difference
#print axioms Fuglede.Middle.gram_coeff
#print axioms Fuglede.Middle.selected_orth

-- Fuglede/MiddleUnique.lean
#print axioms Fuglede.Middle.unique_place
#print axioms Fuglede.Middle.transfer_middle

-- Fuglede/OddOrders.lean
#print axioms Independent.OddReduction.red_zero
#print axioms Independent.OddReduction.square_order
#print axioms Independent.OddReduction.red_sub_eq
#print axioms Independent.OddReduction.lesser
#print axioms Independent.OddReduction.capacity
#print axioms Independent.OddReduction.unique_color
#print axioms Independent.OddReduction.red_mul_iff

-- Fuglede/OddPowerCommon.lean
#print axioms Cofactor.Cubic.OddPower.projected_common
#print axioms Cofactor.Cubic.OddPower.odd_saturated

-- Fuglede/OddPowerOrders.lean
#print axioms Cofactor.Cubic.split_order
#print axioms Cofactor.Cubic.OddPower.outer_step
#print axioms Cofactor.Cubic.OddPower.inner_step
#print axioms Cofactor.Cubic.OddPower.power_match
#print axioms Cofactor.Cubic.OddPower.outer_power
#print axioms Cofactor.Cubic.OddPower.inner_power

-- Fuglede/Period.lean
#print axioms Independent.coeff_inverse
#print axioms Independent.eq_char_of_red
#print axioms Independent.PeriodDiff.sdiff_dvd
#print axioms Independent.box_size

-- Fuglede/Prime.lean
#print axioms Independent.pair_red_inj
#print axioms Independent.exact_inj
#print axioms Independent.low_inj
#print axioms Independent.low_card
#print axioms Independent.uniform_zero
#print axioms Independent.high_of_slices
#print axioms Independent.piece_coeff
#print axioms Independent.top_zero

-- Fuglede/Reduction.lean
#print axioms Independent.OddReduction.crt_exists
#print axioms Independent.OddReduction.crt_unique
#print axioms Independent.OddReduction.order_decomp
#print axioms Independent.OddReduction.order_same
#print axioms Independent.OddReduction.covered
#print axioms Independent.OddReduction.whole_of_covered
#print axioms Independent.OddReduction.inj_of_covered

-- Fuglede/Selected.lean
#print axioms Independent.cross_same_low
#print axioms Independent.compress_entry
#print axioms Independent.slice_phase
#print axioms Independent.Sizes.size_low
#print axioms Independent.Sizes.low_unique
#print axioms Independent.Sizes.orth_layer_of_match
#print axioms Independent.Sizes.layer_project_of_match

-- Fuglede/ShortCases.lean
#print axioms Short.one_qr
#print axioms Short.powers_qr
#print axioms Short.powers_three
#print axioms Short.no_three
#print axioms Short.root

-- Fuglede/Sparse.lean
#print axioms Independent.Avoid.inj
#print axioms Independent.proper_order
#print axioms Independent.spare_shift
#print axioms Independent.full_order
#print axioms Independent.unphase_exact
#print axioms Independent.scaled_order

-- Fuglede/Trace.lean
#print axioms Independent.kill_smaller
#print axioms Independent.anti_kill
#print axioms Independent.integral_trace
#print axioms Independent.cubic_trace
#print axioms Independent.defect_congr

-- Fuglede/TwoSquares.lean
#print axioms Independent.common_pair_square
#print axioms Independent.miss_third
#print axioms Independent.saturated_third
#print axioms Independent.large_remaining
