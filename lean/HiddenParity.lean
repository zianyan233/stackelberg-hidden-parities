import HiddenParity.Rate

/-! Kernel dependencies of every theorem in this development. -/

-- Finite
#print axioms Hidden.avg_congr
#print axioms Hidden.avg_mono
#print axioms Hidden.avg_const
#print axioms Hidden.avg_add
#print axioms Hidden.avg_sub
#print axioms Hidden.avg_smul
#print axioms Hidden.avg_sum
#print axioms Hidden.arm_count
#print axioms Hidden.at_least_two
#print axioms Hidden.sign_sq
#print axioms Hidden.sign_cases
#print axioms Hidden.flip_twice
#print axioms Hidden.flip_sign
#print axioms Hidden.cancel_hidden
#print axioms Hidden.balanced
#print axioms Hidden.density_pos
#print axioms Hidden.normalized
#print axioms Hidden.tilted

-- Game
#print axioms Hidden.cutoff_pos
#print axioms Hidden.cutoff_le
#print axioms Hidden.mem_active
#print axioms Hidden.budget
#print axioms Hidden.active_commit
#print axioms Hidden.mem_positions
#print axioms Hidden.positions_view
#print axioms Hidden.view_flip
#print axioms Hidden.score_small
#print axioms Hidden.score_full
#print axioms Hidden.payoff_range
#print axioms Hidden.score_strict
#print axioms Hidden.payoff_view
#print axioms Hidden.leader_mixed
#print axioms Hidden.follower_range
#print axioms Hidden.utility_none
#print axioms Hidden.utility_some
#print axioms Hidden.view_best
#print axioms Hidden.reported
#print axioms Hidden.unique_favorable

-- Observation
#print axioms Hidden.off_arm
#print axioms Hidden.observation
#print axioms Hidden.likelihood_pos
#print axioms Hidden.oracle_mono
#print axioms Hidden.oracle_scale
#print axioms Hidden.value_hit
#print axioms Hidden.value_miss
#print axioms Hidden.gap
#print axioms Hidden.optimal
#print axioms Hidden.mixed_value
#print axioms Hidden.regret_misses
#print axioms Hidden.compression

-- Potential
#print axioms Hidden.pot_nonneg
#print axioms Hidden.pot_miss
#print axioms Hidden.log_lower
#print axioms Hidden.pot_increment
#print axioms Hidden.one_hit
#print axioms Hidden.step_bound
#print axioms Hidden.change_bound
#print axioms Hidden.budget_change

-- Adaptive
#print axioms Hidden.missed_recursion
#print axioms Hidden.weighted
#print axioms Hidden.unweighted
#print axioms Hidden.many_misses
#print axioms Hidden.aggregate
#print axioms Hidden.randomized

-- Rate
#print axioms Hidden.scale_pos
#print axioms Hidden.tilt_bounds
#print axioms Hidden.tilt_budget
#print axioms Hidden.lower_bound
#print axioms Hidden.diagonal
#print axioms Hidden.dominates
#print axioms Hidden.no_polynomial
