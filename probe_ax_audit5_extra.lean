-- ============================================================
-- probe_ax_audit5_extra.lean — доп. kernel-сертификат AUDIT-5:
-- in-flight файл k3p_basis_close.lean (K3pBasisClose, создан параллельным
-- агентом K3P 14.09 ~15:50-15:52 во время аудита; первая ревизия не
-- компилировалась, исправленная — rc=0).
-- import k3p_basis_close; 8 ключевых деклараций §1-§5.
-- Ожидаемые зависимости ядра: подмножество [propext, Classical.choice, Quot.sound].
-- Служебный файл, вне реестра теорем.
-- ============================================================
import k3p_basis_close

-- k3p_basis_close (K3pBasisClose): ℤ-базис (1, ω), дискриминант −12p,
-- норма/след, |𝓞/q𝓞| = q², замыкание пакета k3p_kd
#print axioms K3pBasisClose.ground_obasis_closed
#print axioms K3pBasisClose.linIndep_bvec
#print axioms K3pBasisClose.span_bvec_top
#print axioms K3pBasisClose.discr_obasis
#print axioms K3pBasisClose.discr_K3P
#print axioms K3pBasisClose.norm_omega
#print axioms K3pBasisClose.absNorm_span_intCast
#print axioms K3pBasisClose.kd_next_file_goals_closed
