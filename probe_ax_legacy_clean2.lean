/-
  probe_ax_legacy_clean2.lean — kernel-сертификат волны LEGACY-CLEAN-2 (14.09.2026, вечер).

  #print axioms по декларациям, чьи доказательства переведены с native_decide на
  decide/norm_num/decide +kernel. Ожидание: зависимости ⊆ [propext, Classical.choice,
  Quot.sound]; ни одной `_native.native_decide.ax_*` / `Lean.ofReduceBool` / sorryAx.
-/
import variance_final
import rank_complement
import x_alt_half_full
import x_alt_half_n2
import maillet_small

-- variance_final (norm_num-рецепт для ℚ-суммы цифр)
#print axioms VarianceFinal.v7_variance_uncond_num

-- rank_complement (decide на ℕ-витринах)
#print axioms RankComplement.rc_witness_7_rank_zero
#print axioms RankComplement.rc_witness_7_rank_three
#print axioms RankComplement.rc_witness_7_complement
#print axioms RankComplement.rc_witness_7_rank_complement

-- x_alt_half_full (decide: Finset-орбита + orderOf в ZMod 13)
#print axioms XAltHalfFull.xf_orbit13_eq
#print axioms XAltHalfFull.xf_ord10_13
#print axioms XAltHalfFull.xf_hord13

-- x_alt_half_n2 (decide на ℤ-витрине X(2/13) = −11)
#print axioms XAltHalfN2.sn2_X2_13
#print axioms XAltHalfN2.sn2_num13

-- maillet_small (decide +kernel на 5×5 детерминантах, ℤ и ℚ)
#print axioms MailletSmall.M11_det
#print axioms MailletSmall.A11_det
#print axioms MailletSmall.D11_det
#print axioms MailletSmall.D11z_det
