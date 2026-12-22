/-
  wavelet_haar_invert.lean — machine-checked формализация ОБРАЩЕНИЯ ВЕЙВЛЕТ-ПИРАМИДЫ ХААРА
  (namespace `WaveletHaarInvert`, Lean 4 / mathlib; модуль `WaveletTransform`).

  КОНТЕКСТ: ath/phy.md P32, theorems.md §IV (DFT-3), ath/docs/number_theory.md §14j; модуль
  `WaveletTransform` даёт одноуровневую обратимость, энергию пирамиды (`energy_haarPyramid`)
  и мост §5 (`altSum_eq_pairDiffSum_of_even`).

  СОДЕРЖАНИЕ: §1 инверсия пирамиды (инволюция `haarStepList`; `unstepPyramid` снимает
  `haarPyramid` в обе стороны для всех n и xs ⇒ пирамида — биекция списков);
  §2 сохранение суммы одной ступени (дискретно и на списках, с остатком и нормировкой √2)
  и уровней 1–2; §3 двойной мост DFT-3 (`altSum (pairDiffList xs) = pairDiffSum (pairDiffList xs)`
  при `4 ∣ xs.length`) и развёртка по четвёркам; §4 численные свидетели, включая контрпример
  к «наивной» форме двойного моста.

  Запрещённых конструкций (sorry/axiom/admit/unsafe/native_decide/set_option) нет.
-/
import Mathlib
import wavelet_transform

open WaveletTransform

namespace WaveletHaarInvert

/-! ## §1. Инверсия пирамиды Хаара -/

/-- Обратный шаг Хаара на списке: шаг Хаара — инволюция, поэтому обратный совпадает с прямым. -/
noncomputable def unstepList (ys : List ℝ) : List ℝ := haarStepList ys

/-- ⭐ Шаг Хаара на списке — инволюция: `S (S xs) = xs` (непарный хвост остаётся на месте). -/
theorem haarStepList_haarStepList : ∀ xs : List ℝ, haarStepList (haarStepList xs) = xs
  | [] => rfl
  | [_] => rfl
  | x0 :: x1 :: xs => by
      have ih := haarStepList_haarStepList xs
      simp only [haarStepList, ih]
      rw [haar_reconstruct_lo x0 x1, haar_reconstruct_hi x0 x1]

theorem unstepList_haarStepList (xs : List ℝ) : unstepList (haarStepList xs) = xs :=
  haarStepList_haarStepList xs

/-- Обратная пирамида Хаара: снимает `n` уровней `haarPyramid n xs` (голова длины `len/2`
разворачивается рекурсивно, затем всё вместе снимается шагом Хаара — инволюцией). -/
noncomputable def unstepPyramid : ℕ → List ℝ → List ℝ
  | 0, ys => ys
  | n + 1, ys =>
      haarStepList (unstepPyramid n (ys.take (ys.length / 2)) ++ ys.drop (ys.length / 2))

@[simp] theorem unstepPyramid_zero (ys : List ℝ) : unstepPyramid 0 ys = ys := rfl

/-- Развёртка рекурсивного определения обратной пирамиды. -/
theorem unstepPyramid_succ (n : ℕ) (ys : List ℝ) :
    unstepPyramid (n + 1) ys
      = haarStepList (unstepPyramid n (ys.take (ys.length / 2)) ++ ys.drop (ys.length / 2)) :=
  rfl

/-- Длина обратной пирамиды равна длине входа. -/
theorem length_unstepPyramid (n : ℕ) (ys : List ℝ) : (unstepPyramid n ys).length = ys.length := by
  induction n generalizing ys with
  | zero => rfl
  | succ n ih =>
      rw [unstepPyramid_succ, length_haarStepList, List.length_append, ih,
        List.length_take_of_le (Nat.div_le_self ys.length 2), List.length_drop]
      omega

/-- Техническая лемма: если стык `P ++ B` попадает ровно на `len/2`, обратная пирамида снимает
уровень согласованно (голова разворачивается отдельно от хвоста деталей). -/
theorem unstepPyramid_succ_append {n : ℕ} {P B : List ℝ}
    (hlen : P.length = (P ++ B).length / 2) :
    unstepPyramid (n + 1) (P ++ B) = haarStepList (unstepPyramid n P ++ B) := by
  rw [unstepPyramid_succ, List.take_left' hlen, List.drop_left' hlen]

/-- ⭐ ГЛАВНАЯ ТЕОРЕМА §1: пирамида Хаара полностью обратима — `n` уровней разложения
восстанавливаются `n` уровнями обратной пирамиды, для всех `n` и любых списков. -/
theorem unstepPyramid_haarPyramid (n : ℕ) (xs : List ℝ) :
    unstepPyramid n (haarPyramid n xs) = xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      have hlen : (haarPyramid n ((haarStepList xs).take ((haarStepList xs).length / 2))).length
          = ((haarPyramid n ((haarStepList xs).take ((haarStepList xs).length / 2)))
              ++ (haarStepList xs).drop ((haarStepList xs).length / 2)).length / 2 := by
        rw [List.length_append, length_haarPyramid,
          List.length_take_of_le (Nat.div_le_self (haarStepList xs).length 2), List.length_drop]
        omega
      rw [haarPyramid_succ, unstepPyramid_succ_append hlen, ih, List.take_append_drop,
        haarStepList_haarStepList]

/-- ⭐ Обратное направление: `haarPyramid n` восстанавливает `unstepPyramid n` — для всех `n`.
Вместе с `unstepPyramid_haarPyramid` это биективность пирамиды (обратная — `unstepPyramid n`). -/
theorem haarPyramid_unstepPyramid (n : ℕ) (ys : List ℝ) :
    haarPyramid n (unstepPyramid n ys) = ys := by
  induction n generalizing ys with
  | zero => rfl
  | succ n ih =>
      have hU : (unstepPyramid n (ys.take (ys.length / 2))).length = ys.length / 2 := by
        rw [length_unstepPyramid, List.length_take_of_le (Nat.div_le_self ys.length 2)]
      have hUB :
          (unstepPyramid n (ys.take (ys.length / 2)) ++ ys.drop (ys.length / 2)).length / 2
            = ys.length / 2 := by
        rw [List.length_append, hU, List.length_drop]
        omega
      rw [unstepPyramid_succ, haarPyramid_succ, haarStepList_haarStepList, hUB,
        List.take_left' hU, List.drop_left' hU, ih, List.take_append_drop]

theorem unstepPyramid_leftInverse (n : ℕ) :
    Function.LeftInverse (unstepPyramid n) (haarPyramid n) :=
  fun xs => unstepPyramid_haarPyramid n xs

theorem unstepPyramid_rightInverse (n : ℕ) :
    Function.RightInverse (unstepPyramid n) (haarPyramid n) :=
  fun ys => haarPyramid_unstepPyramid n ys

/-! ## §2. Сохранение суммы -/

/-- `√2 · a = 2a/√2` (эквивалент `2/√2 = √2`). -/
theorem sqrt_two_mul_eq_div (a : ℝ) : Real.sqrt 2 * a = 2 * a / Real.sqrt 2 := by
  rw [mul_div_assoc]
  calc Real.sqrt 2 * a = ((2 : ℝ) * (Real.sqrt 2)⁻¹) * a := by rw [two_mul_inv_sqrt_two]
    _ = 2 * (a * (Real.sqrt 2)⁻¹) := by ring

/-- `√2 · (a/√2) = a`. -/
theorem sqrt_two_mul_div_sqrt_two (a : ℝ) : Real.sqrt 2 * (a / Real.sqrt 2) = a := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

section DiscreteSum

variable {m : ℕ}

/-- Пара Хаара: `A_i + D_i = √2 · x_{i,0}` (в нормировке Хаара сумма пары равна `√2·x₀`). -/
theorem haarA_add_haarD (x : Fin m × Fin 2 → ℝ) (i : Fin m) :
    haarA x i + haarD x i = Real.sqrt 2 * x (i, 0) := by
  simp only [haarA, haarD, ← add_div]
  rw [sqrt_two_mul_eq_div]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- ⭐ Сохранение суммы одной ступени (дискретно, `Fin m × Fin 2`):
`Σ_p (haarStep x) p = √2 · Σ_i x_{i,0}` — точная форма «сумма коэффициентов = сумма входа»
в нормировке Хаара. -/
theorem sum_haarStep (x : Fin m × Fin 2 → ℝ) :
    (∑ p : Fin m × Fin 2, haarStep x p) = Real.sqrt 2 * ∑ i : Fin m, x (i, 0) := by
  rw [Fintype.sum_prod_type (fun p : Fin m × Fin 2 => haarStep x p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two, haarStep_apply_zero, haarStep_apply_one]
  exact haarA_add_haarD x i

/-- Сохранение среднего: сумма усредняющих коэффициентов равна `(Σ_p x_p)/√2`. -/
theorem sum_haarA (x : Fin m × Fin 2 → ℝ) :
    (∑ i : Fin m, haarA x i) = (∑ p : Fin m × Fin 2, x p) / Real.sqrt 2 := by
  rw [Fintype.sum_prod_type (fun p : Fin m × Fin 2 => x p)]
  simp only [haarA]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (Fin.sum_univ_two (fun j => x (i, j))).symm

/-- Сумма деталей одной ступени: `Σ_i D_i = (Σ_i (x_{i,0}−x_{i,1}))/√2`. -/
theorem sum_haarD (x : Fin m × Fin 2 → ℝ) :
    (∑ i : Fin m, haarD x i) = (∑ i : Fin m, (x (i, 0) - x (i, 1))) / Real.sqrt 2 := by
  simp only [haarD]
  rw [← Finset.sum_div]

end DiscreteSum

/-- Сумма («масса») списка: `Σ xᵢ`. -/
def sumL (xs : List ℝ) : ℝ := xs.sum

@[simp] theorem sumL_nil : sumL [] = 0 := rfl

@[simp] theorem sumL_cons (x : ℝ) (xs : List ℝ) : sumL (x :: xs) = x + sumL xs := rfl

theorem sumL_append (xs ys : List ℝ) : sumL (xs ++ ys) = sumL xs + sumL ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, sumL_cons, ih]; ring

/-- Сумма «усредняющих» (A) коэффициентов попарной ступени. -/
noncomputable def sumLow : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | x0 :: x1 :: xs => (x0 + x1) / Real.sqrt 2 + sumLow xs

/-- Сумма «детализирующих» (D) коэффициентов попарной ступени. -/
noncomputable def sumHigh : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | x0 :: x1 :: xs => (x0 - x1) / Real.sqrt 2 + sumHigh xs

/-- Непарный остаток попарной разбивки: последний элемент при нечётной длине, иначе `0`. -/
def leftover : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | _ :: _ :: xs => leftover xs

/-- ⭐ Сумма одной ступени на списке — для ЛЮБОГО списка: `Σ (A_i + D_i) + остаток`. -/
theorem sumL_haarStepList : ∀ xs : List ℝ,
    sumL (haarStepList xs) = sumLow xs + sumHigh xs + leftover xs
  | [] => by simp [haarStepList, sumLow, sumHigh, leftover, sumL]
  | [x] => by simp only [haarStepList, sumLow, sumHigh, leftover, sumL_cons, sumL_nil]; ring
  | x0 :: x1 :: xs => by
      have ih := sumL_haarStepList xs
      simp only [haarStepList, sumL_cons]
      rw [ih]
      simp only [sumLow, sumHigh, leftover]
      ring

/-- ⭐ Сохранение суммы на одной ступени (списки, любая длина):
`√2 · Σ A_i + остаток = Σ x_i`; при чётной длине остаток нулевой. -/
theorem sqrt_two_mul_sumLow_add_leftover : ∀ xs : List ℝ,
    Real.sqrt 2 * sumLow xs + leftover xs = sumL xs
  | [] => by simp [sumLow, leftover, sumL]
  | [x] => by simp only [sumLow, leftover, sumL_cons, sumL_nil]; ring
  | x0 :: x1 :: xs => by
      have ih := sqrt_two_mul_sumLow_add_leftover xs
      rw [sumLow, leftover, mul_add, add_assoc, sqrt_two_mul_div_sqrt_two, ih, sumL_cons,
        sumL_cons]
      ring

/-- ⭐ Сохранение деталей на одной ступени: `√2 · Σ D_i = pairDiffSum xs` («грубейшая деталь»;
непарный хвост отбрасывается и здесь, и там). -/
theorem sqrt_two_mul_sumHigh : ∀ xs : List ℝ, Real.sqrt 2 * sumHigh xs = pairDiffSum xs
  | [] => by simp [sumHigh, pairDiffSum]
  | [_] => by simp [sumHigh, pairDiffSum]
  | x0 :: x1 :: xs => by
      have ih := sqrt_two_mul_sumHigh xs
      rw [sumHigh, mul_add, sqrt_two_mul_div_sqrt_two, ih, pairDiffSum_cons_cons]

/-- Остаток нулевой при чётной длине. -/
theorem leftover_eq_zero_of_even : ∀ xs : List ℝ, Even xs.length → leftover xs = 0
  | [], _ => rfl
  | [x], h => by
      obtain ⟨k, hk⟩ := h
      simp only [List.length_singleton] at hk
      omega
  | x0 :: x1 :: xs, h => by
      have hxs : Even xs.length := by
        obtain ⟨k, hk⟩ := h
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      simp only [leftover, leftover_eq_zero_of_even xs hxs]

/-- Следствие (чётная длина): `√2 · Σ A_i = Σ x_i` — усредняющая ветвь сохраняет сумму. -/
theorem sqrt_two_mul_sumLow_of_even (xs : List ℝ) (h : Even xs.length) :
    Real.sqrt 2 * sumLow xs = sumL xs := by
  have hmain := sqrt_two_mul_sumLow_add_leftover xs
  rw [leftover_eq_zero_of_even xs h, add_zero] at hmain
  exact hmain

/-- Следствие (чётная длина): `√2 · Σ D_i = altSum xs` — сумма деталей первой ступени есть
знакопеременная сумма (мост §5 модуля, DFT-3). -/
theorem sumHigh_eq_altSum_of_even (xs : List ℝ) (h : Even xs.length) :
    Real.sqrt 2 * sumHigh xs = altSum xs := by
  rw [sqrt_two_mul_sumHigh, altSum_eq_pairDiffSum_of_even xs h]

/-- Один уровень пирамиды — ровно один шаг Хаара: `P₁ = S`. -/
theorem haarPyramid_one (xs : List ℝ) : haarPyramid 1 xs = haarStepList xs := by
  rw [haarPyramid_succ]
  exact List.take_append_drop _ _

/-- Развёртка суммы пирамиды: голова (уровни) + накопленный хвост деталей. -/
theorem sumL_haarPyramid_succ (n : ℕ) (xs : List ℝ) :
    sumL (haarPyramid (n + 1) xs)
      = sumL (haarPyramid n ((haarStepList xs).take ((haarStepList xs).length / 2)))
        + sumL ((haarStepList xs).drop ((haarStepList xs).length / 2)) := by
  rw [haarPyramid_succ, sumL_append]

/-- Два уровня на паре: `P₂[x₀,x₁] = S[x₀,x₁]` (лишний уровень пару не трогает). -/
theorem haarPyramid_two_pair (x0 x1 : ℝ) :
    haarPyramid 2 [x0, x1] = haarStepList [x0, x1] := by
  rw [haarPyramid_succ, haarPyramid_one]
  simp only [haarStepList, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv,
    List.take, List.drop, List.cons_append, List.nil_append]

/-- Два уровня на четвёрке: `P₂[x₀,x₁,x₂,x₃] = [x₀, x₁, (x₂+x₃)/√2, (x₂−x₃)/√2]`. -/
theorem haarPyramid_two_four (x0 x1 x2 x3 : ℝ) :
    haarPyramid 2 [x0, x1, x2, x3]
      = [x0, x1, (x2 + x3) / Real.sqrt 2, (x2 - x3) / Real.sqrt 2] := by
  rw [haarPyramid_succ, haarPyramid_one]
  simp only [haarStepList, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv,
    List.take, List.drop, List.cons_append, List.nil_append]
  rw [haar_reconstruct_lo x0 x1, haar_reconstruct_hi x0 x1]

/-- ⭐ Сумма двух уровней на четвёрке: `Σ P₂[x₀,…,x₃] = x₀ + x₁ + √2·x₂`. Уровни добавляют
множитель `√2` к «прореженным» вкладам: буквальное «Σ = 2^level · Σ входа» не выполняется
(см. `demo_sum_two_levels_constants`); инвариант — энергия (`energy_haarPyramid` модуля). -/
theorem sumL_haarPyramid_two_four (x0 x1 x2 x3 : ℝ) :
    sumL (haarPyramid 2 [x0, x1, x2, x3]) = x0 + x1 + Real.sqrt 2 * x2 := by
  have h : (x2 + x3) / Real.sqrt 2 + (x2 - x3) / Real.sqrt 2 = Real.sqrt 2 * x2 := by
    rw [← add_div, sqrt_two_mul_eq_div]
    ring
  rw [haarPyramid_two_four]
  simp only [sumL_cons, sumL_nil, add_zero]
  rw [h]
  ring

/-! ## §3. Двойной мост DFT-3 -/

/-- Список попарных разностей: `[x₀−x₁, x₂−x₃, …]`; непарный хвост отбрасывается. -/
def pairDiffList : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | x0 :: x1 :: xs => (x0 - x1) :: pairDiffList xs

/-- Длина списка попарных разностей: `⌊n/2⌋`. -/
theorem length_pairDiffList : ∀ xs : List ℝ, (pairDiffList xs).length = xs.length / 2
  | [] => by simp [pairDiffList]
  | [_] => by simp [pairDiffList]
  | x0 :: x1 :: xs => by
      simp only [pairDiffList, List.length_cons, length_pairDiffList xs]
      omega

/-- `pairDiffSum` — сумма списка попарных разностей. -/
theorem pairDiffSum_eq_sumL_pairDiffList : ∀ xs : List ℝ,
    pairDiffSum xs = sumL (pairDiffList xs)
  | [] => rfl
  | [_] => rfl
  | x0 :: x1 :: xs => by
      rw [pairDiffSum, pairDiffList, sumL_cons, pairDiffSum_eq_sumL_pairDiffList xs]

/-- ⭐ ДВОЙНОЙ МОСТ DFT-3: мост §5, применённый к списку попарных разностей. Для длины,
кратной 4, знакопеременная сумма разностей первого уровня равна сумме четвёрочных разностей
второго уровня, то есть `Σ_j (−1)^j (d_{2j}−d_{2j+1}) = Σ_j (d_{4j}−d_{4j+1}−d_{4j+2}+d_{4j+3})`. -/
theorem altSum_pairDiffList_of_four_mul (xs : List ℝ) (h : 4 ∣ xs.length) :
    altSum (pairDiffList xs) = pairDiffSum (pairDiffList xs) := by
  apply altSum_eq_pairDiffSum_of_even
  rw [length_pairDiffList]
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

/-- Развёртка двойного моста по четвёркам: рекурсивная форма суммы
`Σ_j (d_{4j} − d_{4j+1} − d_{4j+2} + d_{4j+3})`. -/
theorem pairDiffSum_pairDiffList_four (x0 x1 x2 x3 : ℝ) (xs : List ℝ) :
    pairDiffSum (pairDiffList (x0 :: x1 :: x2 :: x3 :: xs))
      = (x0 - x1 - x2 + x3) + pairDiffSum (pairDiffList xs) := by
  simp only [pairDiffList, pairDiffSum_cons_cons]
  ring

/-! ## §4. Численные свидетели -/

/-- Витрина (одна ступень): `S [3,1] = [4/√2, 2/√2]`. -/
theorem demo_step_three_one :
    haarStepList [(3 : ℝ), 1] = [4 / Real.sqrt 2, 2 / Real.sqrt 2] := by
  have h1 : ((3 : ℝ) + 1) / Real.sqrt 2 = 4 / Real.sqrt 2 := by norm_num
  have h2 : ((3 : ℝ) - 1) / Real.sqrt 2 = 2 / Real.sqrt 2 := by norm_num
  simp only [haarStepList, h1, h2]

/-- Витрина: два уровня на паре `(3,1)` дают те же коэффициенты `(4/√2, 2/√2)`. -/
theorem demo_pyramid_two :
    haarPyramid 2 [(3 : ℝ), 1] = [4 / Real.sqrt 2, 2 / Real.sqrt 2] := by
  rw [haarPyramid_two_pair, demo_step_three_one]

/-- ⭐ Витрина (главный свидетель §1): `x = (3,1)` через два уровня туда-обратно даёт `(3,1)`. -/
theorem demo_roundtrip_two_levels :
    unstepPyramid 2 (haarPyramid 2 [(3 : ℝ), 1]) = [(3 : ℝ), 1] :=
  unstepPyramid_haarPyramid 2 [(3 : ℝ), 1]

/-- Витрина: явный обратный ход двух уровней по коэффициентам `(4/√2, 2/√2)`. -/
theorem demo_unstep_two :
    unstepPyramid 2 [4 / Real.sqrt 2, 2 / Real.sqrt 2] = [(3 : ℝ), 1] := by
  rw [← demo_pyramid_two, demo_roundtrip_two_levels]

/-- Витрина: два уровня на четвёрке `(1,2,3,4)` дают `[1, 2, 7/√2, −1/√2]`. -/
theorem demo_pyramid_four :
    haarPyramid 2 [(1 : ℝ), 2, 3, 4] = [1, 2, 7 / Real.sqrt 2, -1 / Real.sqrt 2] := by
  have h1 : ((3 : ℝ) + 4) / Real.sqrt 2 = 7 / Real.sqrt 2 := by norm_num
  have h2 : ((3 : ℝ) - 4) / Real.sqrt 2 = -1 / Real.sqrt 2 := by norm_num
  rw [haarPyramid_two_four]
  simp only [h1, h2]

/-- Витрина: четвёрка `(1,2,3,4)` через два уровня туда-обратно даёт `(1,2,3,4)`. -/
theorem demo_roundtrip_two_levels_four :
    unstepPyramid 2 (haarPyramid 2 [(1 : ℝ), 2, 3, 4]) = [(1 : ℝ), 2, 3, 4] :=
  unstepPyramid_haarPyramid 2 [(1 : ℝ), 2, 3, 4]

/-- Витрина §2: сумма двух уровней на `(1,2,3,4)` равна `1 + 2 + √2·3`. -/
theorem demo_sum_two_levels :
    sumL (haarPyramid 2 [(1 : ℝ), 2, 3, 4]) = 1 + 2 + Real.sqrt 2 * 3 :=
  sumL_haarPyramid_two_four 1 2 3 4

/-- Витрина (граница §2): для константной четвёрки `(1,1,1,1)` сумма двух уровней равна
`2 + √2`, а не `4·4 = 16`: буквальное «Σ = 2^level · Σ исходных» не выполняется. -/
theorem demo_sum_two_levels_constants :
    sumL (haarPyramid 2 [(1 : ℝ), 1, 1, 1]) = 2 + Real.sqrt 2 := by
  rw [sumL_haarPyramid_two_four]
  simp only [mul_one]
  norm_num

/-- Витрина §3 (одна ступень): для `d = [1,4,2,8,5,7]` обе части моста §5 равны `−11`. -/
theorem demo_altSum_pairDiffSum :
    altSum [1, 4, 2, 8, 5, 7] = -11 ∧ pairDiffSum [1, 4, 2, 8, 5, 7] = -11 := by
  constructor <;> norm_num [altSum, pairDiffSum]

/-- Витрина §3 (двойной мост): при `d = [3,1,4,1,5,9,2,6]` (длина 8, кратна 4) обе части
двойного моста равны `−1`. -/
theorem demo_double_bridge :
    altSum (pairDiffList [3, 1, 4, 1, 5, 9, 2, 6]) = -1
      ∧ pairDiffSum (pairDiffList [3, 1, 4, 1, 5, 9, 2, 6]) = -1 := by
  constructor
  · rw [altSum_pairDiffList_of_four_mul [3, 1, 4, 1, 5, 9, 2, 6] (by norm_num : 4 ∣ 8)]
    norm_num [pairDiffList, pairDiffSum]
  · norm_num [pairDiffList, pairDiffSum]

/-- Витрина §3 (честная рамка): «наивная» форма двойного моста — чередование знаков по
четвёркам на ИСХОДНОМ уровне — неверна: для `d = [1,…,8]` слева `−4`, справа `0`.
Верная форма — `altSum_pairDiffList_of_four_mul`. -/
theorem demo_literal_double_bridge_fails :
    altSum [1, 2, 3, 4, 5, 6, 7, 8] = -4
      ∧ altSum (pairDiffList (pairDiffList [1, 2, 3, 4, 5, 6, 7, 8])) = 0 := by
  constructor <;> norm_num [altSum, pairDiffList]

end WaveletHaarInvert
