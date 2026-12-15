# Axiom audit

280 declarations. The [unconditional theorem](logs/Solution.log) and its [restatement](logs/statement-live.log) use only propext, Classical.choice and Quot.sound. The table below audits the auxiliary library.

| Declaration | Dependencies |
|---|---|
| `Erdos364.endpoints` | Classical.choice, Quot.sound, propext |
| `Erdos364.powerful_iff` | Classical.choice, Quot.sound, propext |
| `Erdos364.Triple.four` | Classical.choice, Quot.sound, propext |
| `Erdos364.centered` | Classical.choice, Quot.sound, propext |
| `Erdos364.decompose` | Classical.choice, Quot.sound, propext |
| `Erdos364.Rep.unique` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lucas.certify` | Classical.choice, Quot.sound, propext |
| `Erdos364.prime370385962041286630031` | Classical.choice, Quot.sound, propext |
| `Erdos364.count` | none |
| `Erdos364.distinct` | none |
| `Erdos364.candidate_exclusion` | Classical.choice, Quot.sound, propext |
| `Erdos364.Cone.sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.known_complete` | Classical.choice, Quot.sound, propext |
| `Erdos364.mem_iff_listed` | Classical.choice, Quot.sound, propext |
| `Erdos364.known_exclusion` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.reduce` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.integral_vectors` | Quot.sound, propext |
| `Erdos364.Lattice.vectors` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.layers` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.prim` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.mem_power` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.membership` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.multilinear` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.primitive_vectors` | Classical.choice, Quot.sound, propext |
| `Erdos364.toVectorCase` | Classical.choice, Quot.sound, propext |
| `Erdos364.Cone.rectangle` | Classical.choice, Quot.sound, propext |
| `Erdos364.bounded` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.partition` | Classical.choice, Quot.sound, propext |
| `Erdos364.Search.productCap` | propext |
| `Erdos364.height_of_estimate` | Classical.choice, Quot.sound, propext |
| `Erdos364.Score.local_bound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Score.height` | Classical.choice, Quot.sound, propext |
| `Erdos364.noTriple_of_bounds` | Classical.choice, Quot.sound, propext |
| `Erdos364.enumeration_of_remaining` | Classical.choice, Quot.sound, propext |
| `Erdos364.noTriple_of_frame_and_remaining` | Classical.choice, Quot.sound, propext |
| `Erdos364.Score.theta_upper` | Classical.choice, Quot.sound, propext |
| `Erdos364.Score.split_bound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Score.error_bound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Score.height_of_comparison` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.complete` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.quadratic_case` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.cubic_case` | Classical.choice, Quot.sound, propext |
| `Erdos364.noTriple_of_comparison_and_search` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.detDiv` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.IsBasis.span` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.layer_sound` | Quot.sound, propext |
| `Erdos364.Lattice.index_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.quadratic_form` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.cubic_form` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.sectors` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.Gram.value` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.cover_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.quad_cover` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.cube_cover` | Classical.choice, Quot.sound, propext |
| `Erdos364.Order1022.classify` | Classical.choice, Quot.sound, propext |
| `Erdos364.Order1022.attained` | propext |
| `Erdos364.Directions.all_targets` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.simple_root` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.slope` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.difference` | Quot.sound, propext |
| `Erdos364.Long.short_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Long.pair_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.FullForm.impossible` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lattice.normalize` | Classical.choice, Quot.sound, propext |
| `Erdos364.row_cert` | Classical.choice, Quot.sound, propext |
| `Erdos364.row524147` | Classical.choice, Quot.sound, propext |
| `Erdos364.remaining_of_census` | Classical.choice, Quot.sound, propext |
| `Erdos364.noTriple_of_comparison_and_census` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.closest` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.cover_unit` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.active_distance` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.local_flag` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.scaled_eq` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.scaled_derivative` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.active_bound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Directions.active_polynomial` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.tracks_poly` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.good_root` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.good_scaled` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.good_zeta` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.active_shift` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.active_ratio` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.scalar_two` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.scalar_three` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.scalar_large` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.active_estimate` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.square_loss` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.eta_three` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.wild` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.inactive_ratio` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.inactive_z` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.inactive_estimate` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.product_log` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.modulus` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.arch_wedge` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.wedge` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.mass_bounds` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.mass_direction` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.chosen` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.any_line` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.layer_integral` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.optimal_gain` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.local_score` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.inactive_score` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.inactive_three` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.prime_unique` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.active_above` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.mass_eq` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.total_places` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.earnings_eq` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.stable_weight` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.modulus` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.norm_ne_one` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.log_norm` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.frame_bound` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.full_diagonal` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.full_frame_zero` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.no_cube` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.stronger_cap` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.local_sieve` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.lower_sieve` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.budget` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.mod_nine` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.window` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.exclude` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.conditional` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.rough_powers` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.rough_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.edge_exclusion` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.cap17` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.conditional17` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.full_frame` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.frame_metric` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.exists_complex` | Classical.choice, Quot.sound, propext |
| `Erdos364.Quadratic.active` | Classical.choice, Quot.sound, propext |
| `Erdos364.Orbit.orbit_mem` | Classical.choice, Quot.sound, propext |
| `Erdos364.Orbit.conjugate_mem` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.inactive_place` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.choose_active` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.ready` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.band_valid` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.filtered_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.grid_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.grids_ok` | propext |
| `Erdos364.Sieve.cap16` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.conditional16` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.tight` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.fine_cert` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.fine_exclude` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.conditionalFine` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.size_formula` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.height_identity` | Classical.choice, Quot.sound, propext |
| `Erdos364.Jet.relative_good_root` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.point_complex` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.point_galois` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.point_lower` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.point_degree` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.base_totally_real` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.base_degree` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.complement_bound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Low.band_valid` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Low.grids_ok` | Quot.sound, propext |
| `Erdos364.Sieve.Low.grid_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.cap15` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.conditional15` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Batch.recover` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Batch.scan_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Batch.certified` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Batch.endRows` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Batch.restore` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Weighted.sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Weighted.rows` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.off_le` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.allowance_bound` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.allowance_cost` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.comparison_of_index` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.scaled_outer` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.frame_proj` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.graph_lower` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.graph_trace` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.det_upper` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.dual_upper` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.graph_positive` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.trace_scale` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.lower_scale` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.graph_cost` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.weak_logs` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.integral_logs` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.integral_cover` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.form_eq` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.form_unit` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.finite_form` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.row_delta` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.row_identity` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.balanced_mean` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.balanced_row` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.charge_le` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.row_support` | Classical.choice, Quot.sound, propext |
| `Erdos364.Stability.row_limit` | Classical.choice, Quot.sound, propext |
| `Erdos364.Quadratic.flag_form` | Quot.sound, propext |
| `Erdos364.Quadratic.plus_arch` | Classical.choice, Quot.sound, propext |
| `Erdos364.Quadratic.mean_flagLog` | Classical.choice, Quot.sound, propext |
| `Erdos364.Quadratic.flag_norm` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.fibre_card` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.generator_injective` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.fibreRoot_star` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.fibreRoot_injective` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.fibreRoot_equation` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.fibre_diagonal` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.fibre_full_frame` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.fibre_metric_allowance` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.generator_form` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.row_split` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.dualFlag_cost` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.local_metric` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.point_metric` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.near_iff` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.place_map` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.place_order` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.mass_below` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.below_surjective` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.sum_localDegree_filter` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.projected_fit` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.projected_estimate` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.projected_inactive` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.inactive_descends` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.descend_mass` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.descended_stability` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.projected_ready` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.index_of_relative` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.conditional` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.projected_row` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.change_xi` | Classical.choice, Quot.sound, propext |
| `Erdos364.ArchRoot.fee_change` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.check_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.head64` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.noSquare` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.conditional` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.rank_row` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.complexSlots_apply` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.raw_costs` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.head128` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.tail409600` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.block_join` | Quot.sound, propext |
| `Erdos364.Sieve.Square.tail_of_lot` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.reject_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.CoverField.avg_eq_expect_of_embedding` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.cap14` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.cap13` | Classical.choice, Quot.sound, propext |
| `Erdos364.Sieve.Square.Complete.squares` | Classical.choice, Quot.sound, propext |
| `Erdos364.Finite.case257` | Classical.choice, Quot.sound, propext |
| `Erdos364.Finite.block258` | Classical.choice, Quot.sound, propext |
| `Erdos364.Finite.block270` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.height_two` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.height_three` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.gate_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.gate3_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.tail` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.test_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.sector_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.step_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.B3.checked` | Classical.choice, Quot.sound, propext |
| `Erdos364.Finite.case3` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.finish_two` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.finish_three` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.tight` | Classical.choice, Quot.sound, propext |
| `Erdos364.Three.Mask.sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.orient` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.sweep_sound` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.Plan.impossible` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.Plan.cone` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.Plan.last_cone` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.Task.tail` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lift.Job.unpack` | Classical.choice, Quot.sound, propext |
| `Erdos364.Lift.Sift.hit` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.B2.checked` | Classical.choice, Quot.sound, propext |
| `Erdos364.Finite.block2` | Classical.choice, Quot.sound, propext |
| `Erdos364.Finite.block300` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.FormB15.checked` | Classical.choice, Quot.sound, propext |
| `Erdos364.Fraction.FormB21.checked` | Classical.choice, Quot.sound, propext |

[Raw audit](logs/axioms-live.log) · [Checks](tests/Audit.lean)

## Additional direct checks

These checks concern the uniform spectral estimate, height bounds and finite subcases. PartitionForms32 and the proved budget discharge the last hypothesis of Relative.remaining64. The final audit includes Erdos364.erdos_364.

| Declaration | Axioms | Raw log |
|---|---|---|
| `Erdos364.Relative.available_fixed` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `Erdos364.Relative.Flag.coords` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `Erdos364.Relative.Input.slot_coords` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `Erdos364.Relative.Input.priced` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `OAI.NumberTheory.Beal.Jets.Frame.rel_cap_mark` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `OAI.NumberTheory.Beal.Jets.rel_eventually_leaf` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `OAI.NumberTheory.Beal.Jets.RelOverlap.eventually_gain` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `OAI.NumberTheory.Beal.Jets.RelOverlap.descend` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `OAI.NumberTheory.Beal.Jets.RelOverlap.by_marker` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `OAI.NumberTheory.Beal.Jets.rel_flagOverlap` | Classical.choice, Quot.sound, propext | [RelativeJetsAudit](logs/RelativeJetsAudit.log) |
| `Erdos364.Relative.local_jets` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `Erdos364.Relative.frob_root` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Input.exists_slot` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.denLog_limit` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.admits_one` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.hasBasis_often` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.simultaneous` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.auxiliary` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.orbit_covers` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.increment` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.selection` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.cooled` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.gap` | Classical.choice, Quot.sound, propext | [NeutralAudit](logs/NeutralAudit.log) |
| `Erdos364.Relative.Neutral.rule` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `Erdos364.Relative.AP12.L_zero_free` | Classical.choice, Quot.sound, propext | [PrimeAudit](logs/PrimeAudit.log) |
| `Erdos364.Relative.AP12.T_uniform` | Classical.choice, Quot.sound, propext | [PrimeAudit](logs/PrimeAudit.log) |
| `Erdos364.Relative.AP12.twist_estimate` | Classical.choice, Quot.sound, propext | [PrimeAudit](logs/PrimeAudit.log) |
| `Erdos364.Relative.AP12.doubled_pnt` | Classical.choice, Quot.sound, propext | [PrimeAudit](logs/PrimeAudit.log) |
| `Erdos364.Relative.split12_result` | Classical.choice, Quot.sound, propext | [HeightAudit](logs/HeightAudit.log) |
| `Erdos364.Relative.inert12_result` | Classical.choice, Quot.sound, propext | [HeightAudit](logs/HeightAudit.log) |
| `OAI.NumberTheory.Beal.RelativeCalibration.calibrate` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `OAI.NumberTheory.Beal.RelativeBound.bound` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `OAI.NumberTheory.Beal.RelativeBound.source` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `Erdos364.Relative.uniform_of_primes` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `Erdos364.Relative.uniform_conditional` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `Erdos364.Relative.conditional_of_primes` | Classical.choice, Quot.sound, propext | [UniformAudit](logs/UniformAudit.log) |
| `Erdos364.Relative.uniform` | Classical.choice, Quot.sound, propext | [HeightAudit](logs/HeightAudit.log) |
| `Erdos364.Relative.comparison` | Classical.choice, Quot.sound, propext | [HeightAudit](logs/HeightAudit.log) |
| `Erdos364.Relative.frame` | Classical.choice, Quot.sound, propext | [HeightAudit](logs/HeightAudit.log) |
| `Erdos364.Relative.height_bound` | Classical.choice, Quot.sound, propext | [HeightAudit](logs/HeightAudit.log) |
| `Erdos364.Relative.conditional_finite` | Classical.choice, Quot.sound, propext | [HeightAudit](logs/HeightAudit.log) |
| `Erdos364.Relative.target_of_primes` | Classical.choice, Quot.sound, propext | [SharpAudit](logs/SharpAudit.log) |
| `Erdos364.Relative.exact_flat` | Classical.choice, Quot.sound, propext | [SharpAudit](logs/SharpAudit.log) |
| `Erdos364.Relative.sharp_theta` | Classical.choice, Quot.sound, propext | [SharpAudit](logs/SharpAudit.log) |
| `Erdos364.Relative.sharp_index` | Classical.choice, Quot.sound, propext | [SharpAudit](logs/SharpAudit.log) |
| `Erdos364.Relative.sharp` | Classical.choice, Quot.sound, propext | [SharpAudit](logs/SharpAudit.log) |
| `Erdos364.Relative.budget14` | Classical.choice, Quot.sound, propext | [SharpAudit](logs/SharpAudit.log) |
| `Erdos364.Sieve.Mid.tight` | Classical.choice, Quot.sound, propext | [Sieve14Audit](logs/Sieve14Audit.log) |
| `Erdos364.Sieve.Mid.fine_bound` | Classical.choice, Quot.sound, propext | [Sieve14Audit](logs/Sieve14Audit.log) |
| `Erdos364.Sieve.Mid.grids_ok` | Quot.sound, propext | [Sieve14Audit](logs/Sieve14Audit.log) |
| `Erdos364.Sieve.cap14` | Classical.choice, Quot.sound, propext | [Sieve14Audit](logs/Sieve14Audit.log) |
| `Erdos364.Sieve.conditional14` | Classical.choice, Quot.sound, propext | [Sieve14Audit](logs/Sieve14Audit.log) |
| `Erdos364.Sieve.Mid.conditional14` | Classical.choice, Quot.sound, propext | [Sieve14Audit](logs/Sieve14Audit.log) |
| `Erdos364.Sieve.Square.conditional14` | Classical.choice, Quot.sound, propext | [Sieve14Audit](logs/Sieve14Audit.log) |
| `Erdos364.Relative.tightened` | Classical.choice, Quot.sound, propext | [Height14](logs/Height14.log) |
| `Erdos364.Relative.radius109` | Classical.choice, Quot.sound, propext | [Height14](logs/Height14.log) |
| `Erdos364.Relative.small_kernel` | Classical.choice, Quot.sound, propext | [Height14](logs/Height14.log) |
| `Erdos364.Relative.conditional14` | Classical.choice, Quot.sound, propext | [Height14](logs/Height14.log) |
| `Erdos364.Sieve.Square.Complete.tail` | Classical.choice, Quot.sound, propext | [sieveSquareChunk20](logs/sieveSquareChunk20.log) |
| `Erdos364.Sieve.Square.Complete.squares` | Classical.choice, Quot.sound, propext | [sieveSquareChunk20](logs/sieveSquareChunk20.log) |
| `Erdos364.Lift.cubic` | Classical.choice, Quot.sound, propext | [Partition257](logs/Partition257.log) |
| `Erdos364.Lift.tail` | Classical.choice, Quot.sound, propext | [Partition257](logs/Partition257.log) |
| `Erdos364.Finite.case257` | Classical.choice, Quot.sound, propext | [Partition257](logs/Partition257.log) |
| `Erdos364.Relative.no_square` | Classical.choice, Quot.sound, propext | [Finite364](logs/Finite364.log) |
| `Erdos364.Relative.remaining` | Classical.choice, Quot.sound, propext | [Finite364](logs/Finite364.log) |
| `Erdos364.Relative.remaining_split` | Classical.choice, Quot.sound, propext | [Finite364](logs/Finite364.log) |
| `Erdos364.Jet.inactive_three_deep` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.CoverField.three_signed` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Relative.Three.padic` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Relative.Three.admits` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Relative.Three.patch` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Relative.Three.at_bound` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Relative.Three.index` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Relative.Three.budget` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Three.height_two` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Three.height_three` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Three.split_exact` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Three.gate_sound` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Three.gate3_sound` | Classical.choice, Quot.sound, propext | [ThreeAudit](logs/ThreeAudit.log) |
| `Erdos364.Finite.block258` | Classical.choice, Quot.sound, propext | [Partition258](logs/Partition258.log) |
| `Erdos364.Finite.block270` | Classical.choice, Quot.sound, propext | [Partition270](logs/Partition270.log) |
| `Erdos364.Relative.window300` | Classical.choice, Quot.sound, propext | [Window300](logs/Window300.log) |
| `Erdos364.Relative.remaining300` | Classical.choice, Quot.sound, propext | [Window300](logs/Window300.log) |
| `Erdos364.Sieve.Lower.residual_out` | Classical.choice, Quot.sound, propext | [Sieve13Audit](logs/Sieve13Audit.log) |
| `Erdos364.Sieve.Lower.bound_ok` | Classical.choice, Quot.sound, propext | [Sieve13Audit](logs/Sieve13Audit.log) |
| `Erdos364.Sieve.Lower.grids_ok` | Quot.sound, propext | [Sieve13Audit](logs/Sieve13Audit.log) |
| `Erdos364.Sieve.cap13` | Classical.choice, Quot.sound, propext | [Sieve13Audit](logs/Sieve13Audit.log) |
| `Erdos364.Sieve.conditional13` | Classical.choice, Quot.sound, propext | [Sieve13Audit](logs/Sieve13Audit.log) |
| `Erdos364.Sieve.Mid.conditional13` | Classical.choice, Quot.sound, propext | [Sieve13Audit](logs/Sieve13Audit.log) |
| `Erdos364.Sieve.Square.conditional13` | Classical.choice, Quot.sound, propext | [Sieve13Audit](logs/Sieve13Audit.log) |
| `Erdos364.Relative.kernel13` | Classical.choice, Quot.sound, propext | [Window13](logs/Window13.log) |
| `Erdos364.Relative.remaining13` | Classical.choice, Quot.sound, propext | [Window13](logs/Window13.log) |
| `Erdos364.Fraction.step_sound` | Classical.choice, Quot.sound, propext | [FractionPrincipal](logs/FractionPrincipal.log) |
| `Erdos364.Fraction.sweep_sound` | Classical.choice, Quot.sound, propext | [FractionCover](logs/FractionCover.log) |
| `Erdos364.Fraction.Plan.impossible` | Classical.choice, Quot.sound, propext | [FractionScan](logs/FractionScan.log) |
| `Erdos364.Fraction.Task.tail` | Classical.choice, Quot.sound, propext | [FractionRange](logs/FractionRange.log) |
| `Erdos364.Fraction.Plan.cone` | Classical.choice, Quot.sound, propext | [FractionMask](logs/FractionMask.log) |
| `Erdos364.Fraction.Plan.last_cone` | Classical.choice, Quot.sound, propext | [FractionReflect](logs/FractionReflect.log) |
| `Erdos364.Three.Mask.sound` | Classical.choice, Quot.sound, propext | [ThreeMask](logs/ThreeMask.log) |
| `Erdos364.Three.tight` | Classical.choice, Quot.sound, propext | [ThreeTight](logs/ThreeTight.log) |
| `Erdos364.Lift.Sift.hit` | Classical.choice, Quot.sound, propext | [LiftSift](logs/LiftSift.log) |
| `Erdos364.Sieve.Approx.Band.ThreeHead.head2` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Sieve.Approx.Band.ThreeHead.head3` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Three.principal` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Three.Principal.orient` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Three.certified` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Three.Certified.join` | Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Three.tail` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Three.finish_two` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Three.finish_three` | Classical.choice, Quot.sound, propext | [ThreeHeadAudit](logs/ThreeHeadAudit.log) |
| `Erdos364.Fraction.B3.checked` | Classical.choice, Quot.sound, propext | [Fraction3](logs/Fraction3.log) |
| `Erdos364.Finite.case3` | Classical.choice, Quot.sound, propext | [Partition3](logs/Partition3.log) |
| `Erdos364.Relative.three_excluded` | Classical.choice, Quot.sound, propext | [Window3](logs/Window3.log) |
| `Erdos364.Relative.remaining3` | Classical.choice, Quot.sound, propext | [Window3](logs/Window3.log) |
| `Erdos364.Fraction.B2.checked` | Classical.choice, Quot.sound, propext | [Fraction2](logs/Fraction2.log) |
| `Erdos364.Fraction.FormB21A1X0H0.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A1X0H1.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A1X0H2.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A2X1H0.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A2X1H1.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A2X1H2.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A3X0H0.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A3X0H1.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A3X0H2.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A5X2H0.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A5X2H1.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21A5X2H2.verified` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Fraction.FormB21.checked` | Classical.choice, Quot.sound, propext | [FormB21](logs/FormB21.log) |
| `Erdos364.Finite.block2` | Classical.choice, Quot.sound, propext | [PartitionSmall](logs/PartitionSmall.log) |
| `Erdos364.Finite.block300` | Classical.choice, Quot.sound, propext | [Partition300](logs/Partition300.log) |
| `Erdos364.Relative.first_three` | Classical.choice, Quot.sound, propext | [Window5](logs/Window5.log) |
| `Erdos364.Relative.remaining5` | Classical.choice, Quot.sound, propext | [Window5](logs/Window5.log) |
| `Erdos364.Relative.window400` | Classical.choice, Quot.sound, propext | [Window400](logs/Window400.log) |
| `Erdos364.Relative.remaining400` | Classical.choice, Quot.sound, propext | [Window400](logs/Window400.log) |
| `Erdos364.Sieve.Twelve.budget14` | Classical.choice, Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.Twelve.rebate_near` | Classical.choice, Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.Twelve.bound_ok` | Classical.choice, Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.Twelve.grids_ok` | Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.cap12` | Classical.choice, Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.conditional12` | Classical.choice, Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.Mid.conditional12` | Classical.choice, Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.Square.conditional12` | Classical.choice, Quot.sound, propext | [Sieve12Audit](logs/Sieve12Audit.log) |
| `Erdos364.Sieve.Approx.Band.ThreeHead.small` | Classical.choice, Quot.sound, propext | [ThreeHeadSmall](logs/ThreeHeadSmall.log) |
| `Erdos364.Fraction.FormB5A1X0H0.verified` | Classical.choice, Quot.sound, propext | [FormB5](logs/FormB5.log) |
| `Erdos364.Fraction.FormB5A1X0H1.verified` | Classical.choice, Quot.sound, propext | [FormB5](logs/FormB5.log) |
| `Erdos364.Fraction.FormB5A1X0H2.verified` | Classical.choice, Quot.sound, propext | [FormB5](logs/FormB5.log) |
| `Erdos364.Fraction.FormB5A2X1H0.verified` | Classical.choice, Quot.sound, propext | [FormB5](logs/FormB5.log) |
| `Erdos364.Fraction.FormB5A2X1H1.verified` | Classical.choice, Quot.sound, propext | [FormB5](logs/FormB5.log) |
| `Erdos364.Fraction.FormB5A2X1H2.verified` | Classical.choice, Quot.sound, propext | [FormB5](logs/FormB5.log) |
| `Erdos364.Fraction.FormB5.checked` | Classical.choice, Quot.sound, propext | [FormB5](logs/FormB5.log) |
| `Erdos364.Fraction.FormB6A1X0H0.verified` | Classical.choice, Quot.sound, propext | [FormB6](logs/FormB6.log) |
| `Erdos364.Fraction.FormB6A1X0H1.verified` | Classical.choice, Quot.sound, propext | [FormB6](logs/FormB6.log) |
| `Erdos364.Fraction.FormB6A1X0H2.verified` | Classical.choice, Quot.sound, propext | [FormB6](logs/FormB6.log) |
| `Erdos364.Fraction.FormB6A2X0H0.verified` | Classical.choice, Quot.sound, propext | [FormB6](logs/FormB6.log) |
| `Erdos364.Fraction.FormB6A2X0H1.verified` | Classical.choice, Quot.sound, propext | [FormB6](logs/FormB6.log) |
| `Erdos364.Fraction.FormB6A2X0H2.verified` | Classical.choice, Quot.sound, propext | [FormB6](logs/FormB6.log) |
| `Erdos364.Fraction.FormB6.checked` | Classical.choice, Quot.sound, propext | [FormB6](logs/FormB6.log) |
| `Erdos364.Fraction.FormB7A1X0H0.verified` | Classical.choice, Quot.sound, propext | [FormB7](logs/FormB7.log) |
| `Erdos364.Fraction.FormB7A1X0H1.verified` | Classical.choice, Quot.sound, propext | [FormB7](logs/FormB7.log) |
| `Erdos364.Fraction.FormB7A1X0H2.verified` | Classical.choice, Quot.sound, propext | [FormB7](logs/FormB7.log) |
| `Erdos364.Fraction.FormB7.checked` | Classical.choice, Quot.sound, propext | [FormB7](logs/FormB7.log) |
| `Erdos364.Lift.B65.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B66.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B67.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B69.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B70.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B71.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B73.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B74.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B77.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B78.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B79.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B82.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B83.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B85.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B86.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B87.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B89.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B91.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B93.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B94.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B95.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B97.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B101.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B102.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B103.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B105.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B106.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B107.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B109.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B110.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B111.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B113.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B114.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B115.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B118.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B119.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B122.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B123.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Lift.B127.checked` | Classical.choice, Quot.sound, propext | [LiftRun64](logs/LiftRun64.log) |
| `Erdos364.Finite.early` | Classical.choice, Quot.sound, propext | [PartitionEarly](logs/PartitionEarly.log) |
| `Erdos364.Relative.kernel12` | Classical.choice, Quot.sound, propext | [Window12](logs/Window12.log) |
| `Erdos364.Relative.remaining12` | Classical.choice, Quot.sound, propext | [Window12](logs/Window12.log) |
| `Erdos364.Relative.first_ten` | Classical.choice, Quot.sound, propext | [Window10](logs/Window10.log) |
| `Erdos364.Relative.remaining10` | Classical.choice, Quot.sound, propext | [Window10](logs/Window10.log) |
| `Erdos364.Lift.B129.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B130.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B131.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B133.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B134.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B137.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B138.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B139.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B141.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B142.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B143.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B145.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B146.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B149.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B151.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B154.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B155.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B157.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B158.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B159.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B161.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B163.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B165.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B166.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B167.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B170.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B173.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B174.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B177.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B178.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B179.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B181.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B182.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B183.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B185.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B186.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B187.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B190.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B191.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B193.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B194.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B195.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B197.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B199.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B201.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B202.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B203.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B205.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B206.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B209.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B210.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B211.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B213.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B214.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B215.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B217.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B218.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B219.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B221.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B222.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B223.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B226.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B227.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B229.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B230.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B231.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B233.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B235.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B237.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B238.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B239.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B241.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B246.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B247.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B249.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B251.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B253.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B254.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Lift.B255.checked` | Classical.choice, Quot.sound, propext | [LiftRun128](logs/LiftRun128.log) |
| `Erdos364.Finite.forms5` | Classical.choice, Quot.sound, propext | [PartitionForms5](logs/PartitionForms5.log) |
| `Erdos364.Relative.Window32To3200.below` | Classical.choice, Quot.sound, propext | [Window32To3200](logs/Window32To3200.log) |
| `Erdos364.Relative.Window32To3200.above` | Classical.choice, Quot.sound, propext | [Window32To3200](logs/Window32To3200.log) |
| `Erdos364.Relative.Window32To3200.remaining` | Classical.choice, Quot.sound, propext | [Window32To3200](logs/Window32To3200.log) |
| `Erdos364.Finite.block64` | Classical.choice, Quot.sound, propext | [Partition64](logs/Partition64.log) |
| `Erdos364.Finite.block128` | Classical.choice, Quot.sound, propext | [Partition128](logs/Partition128.log) |
| `Erdos364.Finite.lowerRange` | Classical.choice, Quot.sound, propext | [CompleteIntervals](logs/CompleteIntervals.log) |
| `Erdos364.Finite.upperRange` | Classical.choice, Quot.sound, propext | [CompleteIntervals](logs/CompleteIntervals.log) |
| `Erdos364.Relative.remaining64` | Classical.choice, Quot.sound, propext | [Reduce64](logs/Reduce64.log) |
| `Erdos364.Finite.forms32` | Classical.choice, Quot.sound, propext | [PartitionForms32](logs/PartitionForms32.log) |
| `Erdos364.erdos_364` | Classical.choice, Quot.sound, propext | [statement-live](logs/statement-live.log) |
| `StatementCheck.original` | Classical.choice, Quot.sound, propext | [statement-live](logs/statement-live.log) |
| `Erdos364.Finite.block400` | Classical.choice, Quot.sound, propext | [Partition400](logs/Partition400.log) |
| `Erdos364.Finite.block500` | Classical.choice, Quot.sound, propext | [Partition500](logs/Partition500.log) |
| `Erdos364.Finite.block600` | Classical.choice, Quot.sound, propext | [Partition600](logs/Partition600.log) |
| `Erdos364.Finite.block700` | Classical.choice, Quot.sound, propext | [Partition700](logs/Partition700.log) |
| `Erdos364.Finite.block800` | Classical.choice, Quot.sound, propext | [Partition800](logs/Partition800.log) |
| `Erdos364.Finite.block900` | Classical.choice, Quot.sound, propext | [Partition900](logs/Partition900.log) |
| `Erdos364.Finite.block1000` | Classical.choice, Quot.sound, propext | [Partition1000](logs/Partition1000.log) |
| `Erdos364.Finite.block1100` | Classical.choice, Quot.sound, propext | [Partition1100](logs/Partition1100.log) |
| `Erdos364.Finite.block1200` | Classical.choice, Quot.sound, propext | [Partition1200](logs/Partition1200.log) |
| `Erdos364.Finite.block1300` | Classical.choice, Quot.sound, propext | [Partition1300](logs/Partition1300.log) |
| `Erdos364.Finite.block1400` | Classical.choice, Quot.sound, propext | [Partition1400](logs/Partition1400.log) |
| `Erdos364.Finite.block1500` | Classical.choice, Quot.sound, propext | [Partition1500](logs/Partition1500.log) |
| `Erdos364.Finite.block1600` | Classical.choice, Quot.sound, propext | [Partition1600](logs/Partition1600.log) |
| `Erdos364.Finite.block1700` | Classical.choice, Quot.sound, propext | [Partition1700](logs/Partition1700.log) |
| `Erdos364.Finite.block1800` | Classical.choice, Quot.sound, propext | [Partition1800](logs/Partition1800.log) |
| `Erdos364.Finite.block1900` | Classical.choice, Quot.sound, propext | [Partition1900](logs/Partition1900.log) |
| `Erdos364.Finite.block2000` | Classical.choice, Quot.sound, propext | [Partition2000](logs/Partition2000.log) |
| `Erdos364.Finite.block2100` | Classical.choice, Quot.sound, propext | [Partition2100](logs/Partition2100.log) |
| `Erdos364.Finite.block2200` | Classical.choice, Quot.sound, propext | [Partition2200](logs/Partition2200.log) |
| `Erdos364.Finite.block2300` | Classical.choice, Quot.sound, propext | [Partition2300](logs/Partition2300.log) |
| `Erdos364.Finite.block2400` | Classical.choice, Quot.sound, propext | [Partition2400](logs/Partition2400.log) |
| `Erdos364.Finite.block2500` | Classical.choice, Quot.sound, propext | [Partition2500](logs/Partition2500.log) |
| `Erdos364.Finite.block2600` | Classical.choice, Quot.sound, propext | [Partition2600](logs/Partition2600.log) |
| `Erdos364.Finite.block2700` | Classical.choice, Quot.sound, propext | [Partition2700](logs/Partition2700.log) |
| `Erdos364.Finite.block2800` | Classical.choice, Quot.sound, propext | [Partition2800](logs/Partition2800.log) |
| `Erdos364.Finite.block2900` | Classical.choice, Quot.sound, propext | [Partition2900](logs/Partition2900.log) |
| `Erdos364.Finite.block3000` | Classical.choice, Quot.sound, propext | [Partition3000](logs/Partition3000.log) |
| `Erdos364.Finite.block3100` | Classical.choice, Quot.sound, propext | [Partition3100](logs/Partition3100.log) |
| `Erdos364.Finite.block3200` | Classical.choice, Quot.sound, propext | [Partition3200](logs/Partition3200.log) |
| `Erdos364.Finite.block3300` | Classical.choice, Quot.sound, propext | [Partition3300](logs/Partition3300.log) |
| `Erdos364.Finite.block3400` | Classical.choice, Quot.sound, propext | [Partition3400](logs/Partition3400.log) |
| `Erdos364.Finite.block3500` | Classical.choice, Quot.sound, propext | [Partition3500](logs/Partition3500.log) |
| `Erdos364.Finite.block3600` | Classical.choice, Quot.sound, propext | [Partition3600](logs/Partition3600.log) |
| `Erdos364.Finite.block3700` | Classical.choice, Quot.sound, propext | [Partition3700](logs/Partition3700.log) |
| `Erdos364.Finite.block3800` | Classical.choice, Quot.sound, propext | [Partition3800](logs/Partition3800.log) |
| `Erdos364.Finite.block3900` | Classical.choice, Quot.sound, propext | [Partition3900](logs/Partition3900.log) |
| `Erdos364.Finite.block4000` | Classical.choice, Quot.sound, propext | [Partition4000](logs/Partition4000.log) |
