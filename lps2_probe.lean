/-
# lps2_probe.lean — разведка API для LPS-2 (мост матрица ↦ PGL) и X^{13,5}.
Служебный файл; не для §1. Без sorry.
-/

import Mathlib
import lps_pilot

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot

namespace LPS2Probe

/-- 14 решений Якоби для p = 13 (a₀ > 0 нечётное; a₁,a₂,a₃ чётные). -/
def reps13 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 2, 2, 2), (1, 2, 2, -2), (1, 2, -2, 2), (1, 2, -2, -2),
   (1, -2, 2, 2), (1, -2, 2, -2), (1, -2, -2, 2), (1, -2, -2, -2),
   (3, 2, 0, 0), (3, -2, 0, 0), (3, 0, 2, 0), (3, 0, -2, 0), (3, 0, 0, 2), (3, 0, 0, -2)]

theorem reps13_length : reps13.length = 14 := by decide

-- T1: полнота перебора по Icc(-3..3)^4 (2401 четвёрка) — сколько времени займёт decide?
theorem T1_complete : ∀ x0 ∈ Finset.Icc (-3 : ℤ) 3, ∀ x1 ∈ Finset.Icc (-3 : ℤ) 3,
    ∀ x2 ∈ Finset.Icc (-3 : ℤ) 3, ∀ x3 ∈ Finset.Icc (-3 : ℤ) 3,
      x0 % 2 = 1 → x1 % 2 = 0 → x2 % 2 = 0 → x3 % 2 = 0 → 0 < x0 →
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 13 → (x0, x1, x2, x3) ∈ reps13 := by
  decide

/-- 14 матриц над ZMod 5 (i = 2, i² = −1) по решениям Якоби p = 13. -/
def genMats13 : List (Matrix (Fin 2) (Fin 2) (ZMod 5)) :=
  [matOf5 1 2 2 2, matOf5 1 2 2 (-2), matOf5 1 2 (-2) 2, matOf5 1 2 (-2) (-2),
   matOf5 1 (-2) 2 2, matOf5 1 (-2) 2 (-2), matOf5 1 (-2) (-2) 2, matOf5 1 (-2) (-2) (-2),
   matOf5 3 2 0 0, matOf5 3 (-2) 0 0, matOf5 3 0 2 0, matOf5 3 0 (-2) 0,
   matOf5 3 0 0 2, matOf5 3 0 0 (-2)]

theorem genMats13_length : genMats13.length = 14 := by decide

-- T2: детерминанты всех 14 матриц = 3 (mod 5)
theorem T2_det : ∀ M ∈ genMats13, M.det = 3 := by
  intro M hM
  simp only [genMats13, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [det_matOf5] <;> decide

-- E1: закрытое утверждение про ZMod 5 через decide
example : ∀ c : ZMod 5, 3 * c ^ 2 = 3 → c = 1 ∨ c = 4 := by decide

-- E2: fin_cases + simp_all/norm_num
example (c : ZMod 5) (h : 3 * c ^ 2 = 3) : c = 1 ∨ c = 4 := by
  fin_cases c <;> simp_all <;> norm_num

-- T3: попарная непропорциональность (детерминантный трюк: c² = 1 в ZMod 5)
theorem T3_not_prop (M N : Matrix (Fin 2) (Fin 2) (ZMod 5)) (hM : M ∈ genMats13)
    (hN : N ∈ genMats13) (c : ZMod 5)
    (h : M * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = N) : M = N := by
  have hd : (M * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)))).det = N.det := by rw [h]
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    T2_det M hM, T2_det N hN] at hd
  simp only [mul_one] at hd
  have hc : c = 1 ∨ c = 4 :=
    (by decide : ∀ c : ZMod 5, 3 * c ^ 2 = 3 → c = 1 ∨ c = 4) c hd
  rcases hc with rfl | rfl
  · simpa using h
  · simp only [genMats13, List.mem_cons, List.mem_nil_iff, or_false] at hM hN
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (exfalso; revert h; decide)

-- T3-max: прямолинейная версия (980 целей) с поднятым лимитом heartbeats
set_option maxHeartbeats 1500000 in
theorem T3_max (M N : Matrix (Fin 2) (Fin 2) (ZMod 5)) (hM : M ∈ genMats13)
    (hN : N ∈ genMats13) (c : ZMod 5)
    (h : M * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = N) : M = N := by
  simp only [genMats13, List.mem_cons, List.mem_nil_iff, or_false] at hM hN
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c <;> first
      | rfl
      | (exfalso; revert h; decide)
  rcases hc with rfl | rfl
  · simpa using h
  · simp only [genMats13, List.mem_cons, List.mem_nil_iff, or_false] at hM hN
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (exfalso; revert h; decide)

end LPS2Probe
