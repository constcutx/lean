/-
tmp_lps3_probe2.lean — вторая разведка API для LPS-3 (мелкие факты).
-/
import Mathlib
import lps2

noncomputable section
open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot
open LPS2

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

namespace LPS3Probe2

#check @MonoidHom.mem_range
#check @smul_eq_mul
#check @Matrix.det_pow
#check @Matrix.det_smul
#check @Matrix.det_zero
#check @Matrix.det_one
#check @pow_ne_zero
#check @mul_ne_zero
#check @Subgroup.orderOf_mk
#check @Fintype.decidableExistsFintype
#check @instDecidablePredExistsFintype

example : Fintype (ZMod 13) := inferInstance
example : NeZero 13 := inferInstance
example : DecidableEq (Matrix (Fin 2) (Fin 2) (ZMod 13)) := inferInstance
example : Decidable (∃ c : ZMod 13, (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) = c • 1) :=
  inferInstance

example : ∃ c : ZMod 13, ((1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) ^ 2) = c • 1 := by decide

example : ¬ ∃ c : ZMod 13,
    ((genMat 0 : Matrix (Fin 2) (Fin 2) (ZMod 13)) ^ 1) = c • 1 := by decide

example (e : ZMod 5) (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    (e • M) 0 0 = e * M 0 0 := by simp [Matrix.smul_apply, smul_eq_mul]

example (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) :
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 13)).det = 0 := by simp

example (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) (c : ZMod 13) (hc : M = c • 1) (hz : c = 0) :
    M.det = 0 := by
  rw [hc, hz]
  simp

-- Нормальная форма: проверка ключевого шага с smul
example (e : ZMod 5) (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) (i j : Fin 2) :
    (e • M) i j = e * M i j := by simp [Matrix.smul_apply, smul_eq_mul]

-- Scalar13 через isScalar13 (запасной путь)
def isScalar13 (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) : Prop :=
  M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1

example : isScalar13 ((1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) ^ 2) := by decide
example : ¬ isScalar13 ((genMat 0 : Matrix (Fin 2) (Fin 2) (ZMod 13)) ^ 1) := by decide

example (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) :
    (∃ c : ZMod 13, M = c • 1) ↔ isScalar13 M := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, smul_eq_mul]
  · rintro ⟨h01, h10, h00⟩
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.smul_apply, smul_eq_mul]

end LPS3Probe2
