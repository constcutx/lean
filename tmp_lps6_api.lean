/-
# tmp_lps6_api.lean — разведка имён API mathlib для LPS-6 (#check).
-/
import Mathlib

open scoped BigOperators

#check @SimpleGraph.isClique_pair
#check @SimpleGraph.isClique_iff
#check @SimpleGraph.isClique_insert
#check @SimpleGraph.IsClique
#check @SimpleGraph.isNClique_iff
#check @SimpleGraph.is3Clique_iff_exists_cycle_length_three
#check @SimpleGraph.IsNClique.not_cliqueFree
#check @SimpleGraph.CliqueFree.mono
#check @SimpleGraph.CliqueFree.anti
#check @Finset.card_pair
#check @ne_top_of_le_ne_top
#check @ENat.toNat_le_toNat
#check @ENat.toNat_le_of_le_natCast
#check @ENat.natCast_le_natCast
#check @Nat.not_even_iff_odd
#check @Nat.odd_iff
#check @Nat.even_iff
#check @Nat.not_odd_iff_even
#check @List.eq_nil_of_length_eq_zero
#check @List.reverse_cons
#check @List.prod_append
#check @List.map_reverse
#check @List.length_reverse
#check @List.length_append
#check @SimpleGraph.mulCayley_adj_mul_iff_right
#check @SimpleGraph.eccent_le_iff
#check @SimpleGraph.edist_le_eccent
#check @SimpleGraph.ediam_le_iff
#check @SimpleGraph.dist_le_diam
#check @SimpleGraph.Reachable.coe_dist_eq_edist
#check @SimpleGraph.Reachable.exists_walk_length_eq_dist
#check @SimpleGraph.Connected.exists_walk_length_eq_dist
#check @_root_.mul_inv_rev
#check @inv_mul_cancel
#check @SimpleGraph.Walk.getVert_length
#check @SimpleGraph.diam
#check @SimpleGraph.ediam
#check @SimpleGraph.eccent
#check @SimpleGraph.radius
#check @SimpleGraph.isCycle_def
#check @SimpleGraph.Walk.isCycle_cons_iff
#check @SimpleGraph.Walk.cons_isCycle_iff
