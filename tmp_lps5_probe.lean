import Mathlib
import lps_pilot
import lps2
import lps3
import lps4

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot LPS2 LPS3 LPS4

#check @List.getElem_drop
#check @List.getElem_cons_succ
#check @List.length_tail
#check @List.getElem_tail
#check @List.tail_eq_drop
#check @List.getElem_dropLast
#check @List.Nodup.getElem_inj_iff
#check @List.Nodup.injective_get
#check @List.take_length
#check @List.length_drop
#check @SimpleGraph.Walk.length_support
#check @SimpleGraph.Walk.support_getElem_eq_getVert
#check @SimpleGraph.Walk.getVert_eq_support_getElem
#check @SimpleGraph.Walk.IsCycle.nodup_dropLast_support
#check @SimpleGraph.Walk.cons_isCycle_iff
#check @SimpleGraph.Walk.IsCircuit.three_le_length
#check @SimpleGraph.Walk.getVert_cons_succ
#check @SimpleGraph.Walk.adj_getVert_succ
#check @SimpleGraph.le_egirth
#check @SimpleGraph.Walk.IsCycle.egirth_le_length
#check @SimpleGraph.girth
#check @SimpleGraph.egirth
#check @LPS3.pgl13_pow_eq_one_iff
#check @LPS3.nf13_scale_exists
#check @LPS3.map_prod_genGL13_mk
#check @LPS3.key13_eq_of_pgl_eq
#check @LPS3.wordMat13_det
#check @ProjGenLinGroup.mk_eq_mk_iff
#check @Matrix.det_smul

end
