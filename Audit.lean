import InfiniteCM
import Lean

open Lean

#print InfiniteCM.HasCM
#print InfiniteCM.rees
#print InfiniteCM.reesZero
#print InfiniteCM.Hit
#print InfiniteCM.Solvable
#print InfiniteCM.Room
#print InfiniteCM.flipP
#print InfiniteCM.Criterion
#print InfiniteCM.Factors.ideal
#print InfiniteCM.Factors.factorOp
#print InfiniteCM.Factors.CommInverse
#print InfiniteCM.Factors.MatchedFactors
#print InfiniteCM.Factors.mul
#print InfiniteCM.Factors.shift
#print InfiniteCM.Examples.cross
#print InfiniteCM.Examples.fork

#check InfiniteCM.balanced_sufficient
#print axioms InfiniteCM.balanced_sufficient
#check InfiniteCM.infinite_matching
#print axioms InfiniteCM.infinite_matching
#check InfiniteCM.group_hasCM
#print axioms InfiniteCM.group_hasCM
#check InfiniteCM.room_of_solvable
#print axioms InfiniteCM.room_of_solvable
#check InfiniteCM.full_room
#print axioms InfiniteCM.full_room
#check InfiniteCM.room_countable_iff
#print axioms InfiniteCM.room_countable_iff
#check InfiniteCM.Factors.factor_iff_no_weak_chain
#print axioms InfiniteCM.Factors.factor_iff_no_weak_chain
#check InfiniteCM.Factors.factor_iff_no_strict_chain
#print axioms InfiniteCM.Factors.factor_iff_no_strict_chain
#check InfiniteCM.classification
#print axioms InfiniteCM.classification
#check InfiniteCM.ordinary
#print axioms InfiniteCM.ordinary
#check InfiniteCM.countable
#print axioms InfiniteCM.countable
#check InfiniteCM.Examples.cross_support
#print axioms InfiniteCM.Examples.cross_support
#check InfiniteCM.Examples.cross_iff
#print axioms InfiniteCM.Examples.cross_iff
#check InfiniteCM.Examples.fork_no_injection
#print axioms InfiniteCM.Examples.fork_no_injection
#check InfiniteCM.Examples.fork_hasCM
#print axioms InfiniteCM.Examples.fork_hasCM
#check InfiniteCM.add_row
#print axioms InfiniteCM.add_row
#check InfiniteCM.add_col
#print axioms InfiniteCM.add_col
#check InfiniteCM.add_x
#print axioms InfiniteCM.add_x
#check InfiniteCM.add_y
#print axioms InfiniteCM.add_y
#check InfiniteCM.Factors.of_all_factors
#print axioms InfiniteCM.Factors.of_all_factors
#check InfiniteCM.Factors.zeroXor_noCM
#print axioms InfiniteCM.Factors.zeroXor_noCM
#check InfiniteCM.Factors.comm_inverse
#print axioms InfiniteCM.Factors.comm_inverse
#check InfiniteCM.Factors.mem_ideal
#print axioms InfiniteCM.Factors.mem_ideal
#check InfiniteCM.Factors.same_class
#print axioms InfiniteCM.Factors.same_class
#check InfiniteCM.Factors.factorEquiv_mul
#print axioms InfiniteCM.Factors.factorEquiv_mul
#check InfiniteCM.Factors.all_factors_fail
#print axioms InfiniteCM.Factors.all_factors_fail
#check InfiniteCM.Factors.selected_product
#print axioms InfiniteCM.Factors.selected_product
#check InfiniteCM.Factors.shift_bijective
#print axioms InfiniteCM.Factors.shift_bijective
#check InfiniteCM.Factors.product_bijective
#print axioms InfiniteCM.Factors.product_bijective
#check InfiniteCM.Factors.integer_hasCM
#print axioms InfiniteCM.Factors.integer_hasCM
#check InfiniteCM.Factors.greatest_noCM
#print axioms InfiniteCM.Factors.greatest_noCM
#check InfiniteCM.Factors.twin_noCM
#print axioms InfiniteCM.Factors.twin_noCM
#check InfiniteCM.Factors.match_of_equiv
#print axioms InfiniteCM.Factors.match_of_equiv
#check InfiniteCM.Factors.twins_match
#print axioms InfiniteCM.Factors.twins_match
#check InfiniteCM.Factors.counterexample
#print axioms InfiniteCM.Factors.counterexample
#check InfiniteCM.Factors.same_factors_different_outcomes
#print axioms InfiniteCM.Factors.same_factors_different_outcomes
#check InfiniteCM.Frontier.Covered.mono
#print axioms InfiniteCM.Frontier.Covered.mono
#check InfiniteCM.Frontier.small
#print axioms InfiniteCM.Frontier.small
#check InfiniteCM.Frontier.solution
#print axioms InfiniteCM.Frontier.solution
#check InfiniteCM.Frontier.thin_max
#print axioms InfiniteCM.Frontier.thin_max
#check InfiniteCM.Frontier.square_small
#print axioms InfiniteCM.Frontier.square_small
#check InfiniteCM.Frontier.finish
#print axioms InfiniteCM.Frontier.finish
#check InfiniteCM.rees_assoc
#print axioms InfiniteCM.rees_assoc
#check InfiniteCM.reesZero_assoc
#print axioms InfiniteCM.reesZero_assoc
#check InfiniteCM.zero_iff
#print axioms InfiniteCM.zero_iff
#check InfiniteCM.ordinary_iff
#print axioms InfiniteCM.ordinary_iff
#check InfiniteCM.flip_hit
#print axioms InfiniteCM.flip_hit
#check InfiniteCM.flip_iff
#print axioms InfiniteCM.flip_iff
#check InfiniteCM.regular_of_solvable
#print axioms InfiniteCM.regular_of_solvable
#check InfiniteCM.group_large
#print axioms InfiniteCM.group_large
#check InfiniteCM.wide_iff
#print axioms InfiniteCM.wide_iff

run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`InfiniteCM).isPrefixOf name then
      for n in data.constNames do names := names.insert n
  if names.size == 0 then throwError "No local declarations"
  let visit : CollectAxioms.M Unit := names.toArray.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"PASS transitive axiom audit for {names.size} declarations, union {state.axioms}"
