import Pack
import Lean
open Lean
set_option pp.funBinderTypes true

-- Proofs
-- Basic.lean
#print Pack.Graph
#print Pack.pairs
#print Pack.edges
#print Pack.holes
#print Pack.colors
#print Pack.score
#print Pack.gap
#print Pack.Tri
#print Pack.Packing
#print Pack.Has
#print Pack.Complete
#print Pack.Indep
#check Pack.distinct
#print axioms Pack.distinct
#check Pack.mem_colors
#print axioms Pack.mem_colors
-- Capacity.lean
#check Pack.capacity
#print axioms Pack.capacity
#check Pack.three_rows
#print axioms Pack.three_rows
-- Charge.lean
#check Pack.charge
#print axioms Pack.charge
-- Clique.lean
#print Pack.cliqueGraph
#check Pack.clique_count
#print axioms Pack.clique_count
#check Pack.clique_obstruction
#print axioms Pack.clique_obstruction
-- Columns.lean
#check Pack.columns
#print axioms Pack.columns
#check Pack.columns_strong
#print axioms Pack.columns_strong
#check Pack.columns_max
#print axioms Pack.columns_max
-- Cost.lean
#print Pack.rowLimit
#check Pack.row_limit
#print axioms Pack.row_limit
#check Pack.pivot_cost
#print axioms Pack.pivot_cost
-- Cross.lean
#check Pack.fresh_join
#print axioms Pack.fresh_join
#check Pack.cross
#print axioms Pack.cross
-- Defect.lean
#print Pack.Quiet
#check Pack.quiet_sub
#print axioms Pack.quiet_sub
#check Pack.independent_gap
#print axioms Pack.independent_gap
#check Pack.local_defect
#print axioms Pack.local_defect
#check Pack.single_holes
#print axioms Pack.single_holes
-- Deletion.lean
#check Pack.single
#print axioms Pack.single
#check Pack.triangle_cost
#print axioms Pack.triangle_cost
-- Dense.lean
#check Pack.triple_minimum
#print axioms Pack.triple_minimum
#check Pack.dense_minimum
#print axioms Pack.dense_minimum
#check Pack.dense_triangle
#print axioms Pack.dense_triangle
#check Pack.tiny_bound
#print axioms Pack.tiny_bound
-- Envelope.lean
#print Pack.cut
#print Pack.cap
#check Pack.cap_zero
#print axioms Pack.cap_zero
#check Pack.cap_empty
#print axioms Pack.cap_empty
#check Pack.cap_light
#print axioms Pack.cap_light
#check Pack.cap_drop
#print axioms Pack.cap_drop
#check Pack.cap_triple
#print axioms Pack.cap_triple
#check Pack.cap_large
#print axioms Pack.cap_large
#check Pack.pay_pivot
#print axioms Pack.pay_pivot
-- Exact.lean
#check Pack.complete_bound
#print axioms Pack.complete_bound
#print Pack.optimum
#check Pack.two_lines
#print axioms Pack.two_lines
#check Pack.optimum_upper
#print axioms Pack.optimum_upper
#check Pack.optimum_attained
#print axioms Pack.optimum_attained
-- Exchange.lean
#check Pack.exchange
#print axioms Pack.exchange
-- Four.lean
#check Pack.four_rows
#print axioms Pack.four_rows
-- Holes.lean
#check Pack.total_pairs
#print axioms Pack.total_pairs
#check Pack.no_holes
#print axioms Pack.no_holes
#check Pack.holes_erase
#print axioms Pack.holes_erase
#check Pack.holes_triple
#print axioms Pack.holes_triple
-- Links.lean
#check Pack.links
#print axioms Pack.links
#check Pack.rest_quiet
#print axioms Pack.rest_quiet
#check Pack.two_pair_bound
#print axioms Pack.two_pair_bound
-- Main.lean
#check Pack.remove_three
#print axioms Pack.remove_three
#check Pack.choose_double
#print axioms Pack.choose_double
#check Pack.cheap_triangle
#print axioms Pack.cheap_triangle
#check Pack.quiet_of_no_one
#print axioms Pack.quiet_of_no_one
#check Pack.envelope
#print axioms Pack.envelope
-- Minimum.lean
#check Pack.column_bound
#print axioms Pack.column_bound
#check Pack.threshold_minimum
#print axioms Pack.threshold_minimum
-- Near.lean
#check Pack.holes_mono
#print axioms Pack.holes_mono
#check Pack.near
#print axioms Pack.near
#check Pack.equality
#print axioms Pack.equality
-- Packing.lean
#check Pack.edit_bound
#print axioms Pack.edit_bound
#check Pack.packing
#print axioms Pack.packing
#check Pack.unrestricted
#print axioms Pack.unrestricted
#check Pack.critical
#print axioms Pack.critical
#check Pack.complete_width
#print axioms Pack.complete_width
#check Pack.complete_packing
#print axioms Pack.complete_packing
-- Pairs.lean
#print Pack.inside
#check Pack.inside_erase
#print axioms Pack.inside_erase
#check Pack.one_edge
#print axioms Pack.one_edge
#check Pack.two_edges
#print axioms Pack.two_edges
-- Pivot.lean
#check Pack.active
#print axioms Pack.active
#check Pack.lost_le
#print axioms Pack.lost_le
#check Pack.coarse
#print axioms Pack.coarse
#print Pack.Width
#check Pack.width_sub
#print axioms Pack.width_sub
#check Pack.pivot
#print axioms Pack.pivot
#check Pack.lost_eq
#print axioms Pack.lost_eq
-- Rigidity.lean
#check Pack.complete_edit
#print axioms Pack.complete_edit
#check Pack.complete_threshold
#print axioms Pack.complete_threshold
#check Pack.complete_equality
#print axioms Pack.complete_equality
-- Sharp.lean
#print Pack.sharpGraph
#check Pack.sharp
#print axioms Pack.sharp
-- SingleBlock.lean
#check Pack.single_block
#print axioms Pack.single_block
-- Six.lean
#check Pack.six
#print axioms Pack.six
-- Stability.lean
#print Pack.deficit
#check Pack.deficit_erase
#print axioms Pack.deficit_erase
#check Pack.essential
#print axioms Pack.essential
#check Pack.core
#print axioms Pack.core
-- Stars.lean
#print Pack.fresh
#print Pack.Star
#check Pack.fresh_mem
#print axioms Pack.fresh_mem
#check Pack.star_select
#print axioms Pack.star_select
#check Pack.star_pair
#print axioms Pack.star_pair
#check Pack.score_erase
#print axioms Pack.score_erase
#check Pack.erase_cost
#print axioms Pack.erase_cost
#check Pack.pack_size
#print axioms Pack.pack_size
#check Pack.pack_sub
#print axioms Pack.pack_sub
#check Pack.enlarge
#print axioms Pack.enlarge
-- Tent.lean
#print Pack.turn
#print Pack.tent
#check Pack.tent_zero
#print axioms Pack.tent_zero
#check Pack.tent_empty
#print axioms Pack.tent_empty
#check Pack.tent_light
#print axioms Pack.tent_light
#check Pack.tent_drop
#print axioms Pack.tent_drop
#check Pack.tent_triple
#print axioms Pack.tent_triple
#check Pack.tent_large
#print axioms Pack.tent_large
-- Tight.lean
#check Pack.independent_star
#print axioms Pack.independent_star
#check Pack.tight
#print axioms Pack.tight
-- Total.lean
#check Pack.total_inside
#print axioms Pack.total_inside

#print Pack.optimum_upper
#print Pack.optimum_attained
#print Pack.complete_threshold
#print Pack.complete_equality
#print Pack.packing
#print Pack.critical
#print Pack.unrestricted
#print Pack.core
#print Pack.near
#print Pack.equality
#print Pack.total_inside
#print Pack.four_rows

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Pack).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
