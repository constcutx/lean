import rds_ramanujan

-- Kernel-сертификат: ключевые теоремы rds_ramanujan.lean должны зависеть
-- только от [propext, Classical.choice, Quot.sound].
#print axioms RdsRamanujan.grid_card
#print axioms RdsRamanujan.symm_card
#print axioms RdsRamanujan.char2_neg
#print axioms RdsRamanujan.adjOp2_char2
#print axioms RdsRamanujan.connSum2_symm
#print axioms RdsRamanujan.connSum2_symm_correction
#print axioms RdsRamanujan.connSum2_symm_of_ov_empty
#print axioms RdsRamanujan.norm_connSum2_symm_of_ov_empty
#print axioms RdsRamanujan.norm_connSum2_symm_le
#print axioms RdsRamanujan.connSum2_grid_u_zero
#print axioms RdsRamanujan.connSum2_grid_zero_v_eq_neg_one
#print axioms RdsRamanujan.ov17_eq
#print axioms RdsRamanujan.T17_card
#print axioms RdsRamanujan.lam17_zero_zero
#print axioms RdsRamanujan.T17_generates
#print axioms RdsRamanujan.T7_card
#print axioms RdsRamanujan.ramanujan_arith_ov0
#print axioms RdsRamanujan.ramanujan_arith_ov2
#print axioms RdsRamanujan.showcase17_bound
#print axioms RdsRamanujan.showcase7_bound

-- Тест синтаксиса omit + докстринг (для подавления unusedSectionVars).
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- Докстринг после `omit ... in`. -/
theorem omitTest (x : ZMod q) : x = x := rfl
