import QR01Main
import QR01Compare
import QR01Borrow
import QR01War
import QR01Guarantee
import QR01Closed
import QR01Natural
import QR01Power
import QR01Limit
import QR01Flat
import QR01Stable

/-!
# Q-R01: economic sanctions, oil prices and sovereign default

This file imports the whole development and prints the axioms of the theorems quoted in the report.
-/

open QR01

-- the model: from the oil market to the reduced policy problem
#print axioms World.exports_eq
#print axioms World.price_cont
#print axioms World.play_reduce
#print axioms World.out_iff
#print axioms World.exists_sanction
#print axioms World.damage_antitone
#print axioms war_split
-- the debtor
#print axioms Debtor.best_strict
#print axioms Debtor.best_cheaper
#print axioms Debtor.best_linear
-- exact conditions
#print axioms World.free_repay_exact
#print axioms World.classification
#print axioms Game.ever_iff
#print axioms Game.pass_upper
#print axioms World.no_reversal_primitive
#print axioms Game.no_reversal_iff
#print axioms Game.condition_back
#print axioms World.one_cheaper
#print axioms World.guaranteed_iff
#print axioms World.guaranteed_front
#print axioms World.guaranteed_back
#print axioms Lin.guarantee_examples
-- how often the outcome can change
#print axioms World.bounds
#print axioms endless_changes
#print axioms unbounded
#print axioms answer
#print axioms Game.no_onset
#print axioms World.three_changes_primitive
#print axioms World.finer_primitive
#print axioms World.shape_primitive
#print axioms answer_well_behaved
#print axioms natural_market
#print axioms Game.rising
#print axioms Game.falling
#print axioms World.one_direction
#print axioms mirror_market
#print axioms World.ends_of_the_scale
#print axioms Bent.flat_constant
#print axioms flat_market
#print axioms Lin.pattern_RD_back
-- stability: small changes of the debtor and the claims
#print axioms Game.only_nearby
#print axioms World.only_nearby
#print axioms endless_robust
#print axioms many_changes_off_edge
-- examples with linear demand
#print axioms Lin.pattern_mid
#print axioms Lin.pattern_DRD
#print axioms Lin.pattern_RD
#print axioms Lin.pattern_DR
#print axioms Lin.pattern_RDR
#print axioms Lin.pattern_RDRD
#print axioms Lin.pattern_DRD_back
#print axioms Bent.is_falling
#print axioms lin_rising
#print axioms Bent.pattern_DRDR
#print axioms Bent.pattern_DRD
#print axioms Bent.pattern_RDR
#print axioms Bent.pattern_RD
#print axioms Lin.pattern_RDR_free
#print axioms Lin.pattern_DR_back
#print axioms Lin.Back.repay_iff
#print axioms Lin.Back.default_iff
#print axioms Lin.Front.repay_iff
#print axioms Lin.Front.default_iff
#print axioms Lin.Front.reversal_iff
#print axioms Lin.Front.onset_iff
#print axioms Lin.Front.double_iff
#print axioms Lin.front_double
-- controls and comparisons
#print axioms World.frozen_once
#print axioms World.frozen_never
#print axioms World.limit_raises_revenue
#print axioms World.price_maker
#print axioms revenue_rises
#print axioms Game.no_return_unexposed
#print axioms Game.no_revenue_gain
#print axioms Game.linear_utility
#print axioms Lin.frozen_front
#print axioms Lin.frozen_back3
#print axioms Game.tie_irrelevant
#print axioms Game.tie_no_default
#print axioms Lin.back_tie_no_optimum
-- extension: any reply through revenue, borrowing at prices that depend on the sanction
#print axioms RGame.reply_bounds
#print axioms World.roller_bounds
#print axioms Lin.credit_once
#print axioms Lin.credit_twice
