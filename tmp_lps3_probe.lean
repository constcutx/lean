/-
tmp_lps3_probe.lean — разведка API для LPS-3 (генерация витрин).
Служебный файл (не в §1), можно удалить.
-/
import Mathlib
import lps2

noncomputable section
open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot
open LPS2

namespace LPS3Probe

-- A. Базовые вещи про списки/произведения
#check @List.prod_cons
#check @List.prod_nil
#check @List.map_cons
#check @List.map_map
#check @MonoidHom.map_list_prod
#check @List.Pairwise.nodup
#check @List.nodup_map_iff
#check @List.nodup_map_iff_inj_on
#check @List.nodup_cons
#check @List.mem_map
#check @List.get_map

-- B. GL/PGL API
#check @GeneralLinearGroup.mk''
#check @GeneralLinearGroup.coe_mul
#check @GeneralLinearGroup.coe_scalar
#check @ProjGenLinGroup.mk_eq_mk_iff
#check @ProjGenLinGroup.mk_eq_one
#check @GeneralLinearGroup.center_eq_range_scalar
#check @Matrix.scalar_apply
#check @smul_one_eq_diagonal
#check @Matrix.smul_mul
#check @Matrix.mul_smul
#check @Units.val_pow_eq_pow_val
#check @Units.ne_zero
#check @Units.val_inv_eq_inv_val
#check @Units.val_mk0
#check @Units.mk0

-- C. Порядки/кардинальности
#check @orderOf_eq_iff
#check @orderOf_dvd_card
#check @Subgroup.eq_top_of_le_card
#check @Subgroup.eq_top_of_card_eq
#check @Nat.card_le_card_of_injective
#check @Nat.card_eq_fintype_card
#check @Nat.lcm_dvd
#check @Nat.Coprime.mul_dvd
#check @Subgroup.orderOf_coe
#check @orderOf_coe
#check @Subgroup.orderOf_mk
#check @Nat.card_pos
#check @Nat.card_ne_zero
#check @Subgroup.mem_zpowers_iff
#check @Fintype.card_coe
#check @Nat.card_congr
#check @Subgroup.card_top
#check @Fintype.card_subtype
#check @Subgroup.subset_closure
#check @Subgroup.closure_le
#check @Set.mem_range_self
#check @Finset.mem_image
#check @Finset.coe_image
#check @Set.image_univ
#check @Finset.coe_univ
#check @Nat.card_eq_fintype_card
#check @Finite.of_surjective
#check @Fintype.ofFinite
#check @Subtype.finite
#check @Finite.of_injective

-- D. ZMod
#check @ZMod.val
#check @ZMod.val_lt
#check @ZMod.val_injective
#check @ZMod.ext
#check @ZMod.natCast_zmod_val

-- E. Проверка: coe mk'' = rfl
example (i : Fin 14) :
    ((genGL135 i : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      genMat135 i := rfl

-- F. Проверка: равенство mk'' с разными доказательствами
example (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) (h1 h2 : IsUnit A.det) :
    GeneralLinearGroup.mk'' A h1 = GeneralLinearGroup.mk'' A h2 := by
  apply Units.ext
  rfl

-- G. cinv5 закрытым decide
def cinv5 : ZMod 5 → ZMod 5 := fun x =>
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 2 else 4

example : ∀ x : ZMod 5, x ≠ 0 → cinv5 x * x = 1 := by decide

example : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → cinv5 (a * b) = cinv5 a * cinv5 b := by decide

-- H. Матричное произведение по списку: слово длины 3 в ядре
def wordMat5 (w : List (Fin 14)) : Matrix (Fin 2) (Fin 2) (ZMod 5) := (w.map genMat135).prod

example : (wordMat5 [0, 0, 0]).det = 3 ^ 3 := by decide

-- I. Subgroup.eq_top_of_le_card в деле
example (H : Subgroup (PGL(2, ZMod 5))) (h : 120 ≤ Nat.card H) : H = ⊤ := by
  apply Subgroup.eq_top_of_le_card
  rw [card_PGL_2_5]
  exact h

-- J. Nat.card_le_card_of_injective с подгруппой
example (f : Fin 120 → Subgroup.closure (Set.range genPGL135))
    (hf : Function.Injective f) :
    120 ≤ Nat.card (Subgroup.closure (Set.range genPGL135)) := by
  have h := Nat.card_le_card_of_injective f hf
  simpa using h

-- K. smul-алгебра матриц (черновик nf5_scale)
example (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) (e : ZMod 5) (he : e ≠ 0) :
    (e • M) * (e⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = M := by
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ he, one_smul]

-- L. mk_eq_mk_iff: превращение в матричное соотношение
example (A B : Matrix (Fin 2) (Fin 2) (ZMod 5)) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (h : ProjGenLinGroup.mk (GeneralLinearGroup.mk'' A hA) =
      ProjGenLinGroup.mk (GeneralLinearGroup.mk'' B hB)) :
    ∃ u : (ZMod 5)ˣ, A * ((u : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = B := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  refine ⟨u, ?_⟩
  have h2 := congrArg (fun g : GL (Fin 2) (ZMod 5) =>
    (g : Matrix (Fin 2) (Fin 2) (ZMod 5))) hu
  simpa [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    smul_one_eq_diagonal] using h2

end LPS3Probe
