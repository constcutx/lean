import Mathlib

noncomputable section
open scoped MatrixGroups BigOperators
open Matrix

namespace LPSProbe

-- ============ A. Кардиналы ============

#check @Matrix.card_GL_field
#check ZMod.card
#check ZMod.card_units
#check Subgroup.card_eq_card_quotient_mul_card_subgroup
#check MonoidHom.card_coeSort_range
#check GeneralLinearGroup.center_eq_range_scalar
#check Matrix.GeneralLinearGroup.mk''
#check Matrix.GeneralLinearGroup.mk''_coe
#check Matrix.GeneralLinearGroup.coe_mul
#check Matrix.GeneralLinearGroup.coe_scalar
#check Matrix.ProjGenLinGroup.mk_eq_mk_iff
#check Matrix.ProjGenLinGroup.mk_scalar
#check Matrix.ProjGenLinGroup.mk_one

example : Nat.card (GL (Fin 2) (ZMod 13)) = 26208 := by
  rw [Matrix.card_GL_field]
  simp only [Fin.prod_univ_two, ZMod.card]
  norm_num

example : Nat.card (Subgroup.center (GL (Fin 2) (ZMod 13))) = 12 := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  rw [← Nat.card_eq_fintype_card]
  rw [MonoidHom.card_coeSort_range]
  · haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    rw [ZMod.card_units]
    norm_num
  · intro u v h
    have h00 := congrArg
      (fun g : GL (Fin 2) (ZMod 13) => (g : Matrix (Fin 2) (Fin 2) (ZMod 13)) 0 0) h
    simpa using h00

example : Nat.card (PGL(2, ZMod 13)) = 2184 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (GL (Fin 2) (ZMod 13)))
  have hGL : Nat.card (GL (Fin 2) (ZMod 13)) = 26208 := by
    rw [Matrix.card_GL_field]
    simp only [Fin.prod_univ_two, ZMod.card]
    norm_num
  have hC : Nat.card (Subgroup.center (GL (Fin 2) (ZMod 13))) = 12 := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    rw [← Nat.card_eq_fintype_card]
    rw [MonoidHom.card_coeSort_range]
    · haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
      rw [ZMod.card_units]
      norm_num
    · intro u v h
      have h00 := congrArg
        (fun g : GL (Fin 2) (ZMod 13) => (g : Matrix (Fin 2) (Fin 2) (ZMod 13)) 0 0) h
      simpa using h00
  rw [hGL, hC] at h
  omega

-- ============ B. det = сумма квадратов ============

def ii : ZMod 13 := 5

theorem ii_sq : ii ^ 2 = -1 := by decide

def matOf (a0 a1 a2 a3 : ZMod 13) : Matrix (Fin 2) (Fin 2) (ZMod 13) :=
  !![a0 + ii * a1, a2 + ii * a3; -a2 + ii * a3, a0 - ii * a1]

example (a : ZMod 13) :
    Matrix.scalar (Fin 2) a = a • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  ext i j
  simp [Matrix.scalar_apply]

theorem det_matOf (a0 a1 a2 a3 : ZMod 13) :
    (matOf a0 a1 a2 a3).det = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
  simp only [matOf, Matrix.det_fin_two, Matrix.of_apply]
  ring_nf
  rw [ii_sq]
  ring

theorem mul_matOf_star (a0 a1 a2 a3 : ZMod 13) :
    matOf a0 a1 a2 a3 * matOf a0 (-a1) (-a2) (-a3)
      = (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) •
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [matOf, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> rw [ii_sq] <;> ring

-- ============ C. шесть генераторов ============

def genMat : Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 13)
  | 0 => matOf 1 2 0 0
  | 1 => matOf 1 (-2) 0 0
  | 2 => matOf 1 0 2 0
  | 3 => matOf 1 0 (-2) 0
  | 4 => matOf 1 0 0 2
  | 5 => matOf 1 0 0 (-2)

def starIdx : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

theorem genMat_det (i : Fin 6) : (genMat i).det = 5 := by
  fin_cases i <;> rw [det_matOf] <;> decide

theorem genMat_mul_star (i : Fin 6) :
    genMat i * genMat (starIdx i) = 5 • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  fin_cases i <;>
    simp only [genMat, starIdx] <;>
    rw [mul_matOf_star] <;> decide

theorem genMat_neq_prop (i j : Fin 6) (c : ZMod 13) :
    genMat i * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) = genMat j → i = j := by
  decide

theorem genMat_ne_scalar (i : Fin 6) (c : ZMod 13) :
    genMat i ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  decide

-- ============ D. PGL-мост ============

def u5 : (ZMod 13)ˣ := ⟨5, 8, by decide, by decide⟩

def genGL (i : Fin 6) : GL (Fin 2) (ZMod 13) :=
  GeneralLinearGroup.mk'' (genMat i)
    (by rw [genMat_det]; exact isUnit_iff_ne_zero.mpr (by decide : (5 : ZMod 13) ≠ 0))

def genPGL (i : Fin 6) : PGL(2, ZMod 13) := ProjGenLinGroup.mk (genGL i)

example (i : Fin 6) : (genGL i : Matrix (Fin 2) (Fin 2) (ZMod 13)) = genMat i := by
  simp [genGL]

example (i : Fin 6) : (genGL i * GeneralLinearGroup.scalar (Fin 2) u5 :
    GL (Fin 2) (ZMod 13)) = genGL i * GeneralLinearGroup.scalar (Fin 2) u5 := rfl

example (i : Fin 6) : ((GeneralLinearGroup.scalar (Fin 2) u5 :
    GL (Fin 2) (ZMod 13)) : Matrix (Fin 2) (Fin 2) (ZMod 13)) =
    (5 : ZMod 13) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  simp [u5, Matrix.scalar_apply]

theorem genPGL_injective : Function.Injective genPGL := by
  intro i j hij
  rw [ProjGenLinGroup.mk_eq_mk_iff] at hij
  obtain ⟨u, hu⟩ := hij
  apply genMat_neq_prop i j u.val
  have h : ((genGL i * GeneralLinearGroup.scalar (Fin 2) u :
      GL (Fin 2) (ZMod 13)) : Matrix (Fin 2) (Fin 2) (ZMod 13)) =
      (genGL j : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by rw [hu]
  simpa [genGL, u5, Matrix.scalar_apply] using h

theorem genPGL_ne_one (i : Fin 6) : genPGL i ≠ 1 := by
  intro h
  rw [← ProjGenLinGroup.mk_one] at h
  rw [ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have h3 : genMat i * (u.val • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) = 1 := by
    have := congrArg (fun g : GL (Fin 2) (ZMod 13) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 13))) hu
    simpa [genGL, Matrix.scalar_apply] using this
  have hm : (u.val • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) * ((u.val)⁻¹ • 1) = 1 := by
    rw [smul_mul_assoc, one_mul, smul_smul, Units.mul_inv, one_smul]
  have h4 : genMat i = (u.val)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
    calc genMat i = genMat i * 1 := (mul_one _).symm
      _ = genMat i * ((u.val • 1) * ((u.val)⁻¹ • 1)) := by
            rw [hm, mul_one]
      _ = (genMat i * (u.val • 1)) * ((u.val)⁻¹ • 1) := (mul_assoc _ _ _).symm
      _ = 1 * ((u.val)⁻¹ • 1) := by rw [h3]
      _ = (u.val)⁻¹ • 1 := one_mul _
  exact genMat_ne_scalar i (u.val)⁻¹ h4

def S : Finset (PGL(2, ZMod 13)) := Finset.univ.image genPGL

theorem S_card : S.card = 6 := by
  rw [S, Finset.card_image_of_injective _ genPGL_injective]
  exact Fintype.card_fin 6

theorem genGL_mul_star (i : Fin 6) :
    genGL i * genGL (starIdx i) = GeneralLinearGroup.scalar (Fin 2) u5 := by
  apply Subtype.ext
  simp only [GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar]
  rw [show ((genGL i : GL (Fin 2) (ZMod 13)) : Matrix (Fin 2) (Fin 2) (ZMod 13)) = genMat i
      from by simp [genGL]]
  rw [show ((genGL (starIdx i) : GL (Fin 2) (ZMod 13)) : Matrix (Fin 2) (Fin 2) (ZMod 13)) =
      genMat (starIdx i) from by simp [genGL]]
  rw [genMat_mul_star]
  ext a b
  simp [u5, Matrix.scalar_apply]

theorem genPGL_inv_mem (i : Fin 6) : (genPGL i)⁻¹ ∈ S := by
  refine Finset.mem_image.mpr ⟨starIdx i, Finset.mem_univ _, ?_⟩
  apply eq_inv_of_mul_eq_one_left
  calc genPGL i * genPGL (starIdx i)
      = ProjGenLinGroup.mk (genGL i * genGL (starIdx i)) := by rw [map_mul]
    _ = ProjGenLinGroup.mk (GeneralLinearGroup.scalar (Fin 2) u5) := by rw [genGL_mul_star]
    _ = 1 := ProjGenLinGroup.mk_scalar u5

-- ============ E. граф Кэли: степень ============

#check SimpleGraph.mulCayley
#check SimpleGraph.mulCayley_adj
#check SimpleGraph.degree
#check SimpleGraph.neighborFinset
#check SimpleGraph.mem_neighborFinset
#check Set.ncard_image_of_injective

example (v : PGL(2, ZMod 13)) : (SimpleGraph.mulCayley (S : Set (PGL(2, ZMod 13)))).degree v = 6 := by
  rw [SimpleGraph.degree]
  -- цель: #neighborFinset = 6
  sorry

end LPSProbe
