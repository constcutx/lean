/-
  wavelet_transform.lean — machine-checked формализация ВЕЙВЛЕТ-ПРЕОБРАЗОВАНИЯ ХААРА
  (namespace `WaveletTransform`, Lean 4 / mathlib).

  КОНТЕКСТ ПРОЕКТА (зачем это здесь):
  * ath/phy.md, пункт P32: вейвлет-аналогия «T22 mult(j) = Хаар-детали; Миди = сжатие ×2» —
    многоуровневое разложение периода цифр дроби 1/p на «детали» разных масштабов.
  * ath/docs/number_theory.md, §14j: самоподобие base b^ℓ как «укрупнение»: цифры периода
    образуют Хаар-пирамиду (грубые приближения — усреднения пар соседних цифр,
    детали — их полуразности); грубейшая деталь = знакопеременная сумма цифр.
  * theorems.md §IV (DFT-3): X_{T/2} = Σ_i (−1)^i d_i — знакопеременная сумма цифр периода
    (объект Миди-теории); это в точности грубейшая деталь Хаара периода.
  * x_alt_finset.lean проекта (конструкция `midy_telescope`): знакопеременная сумма цифр
    как основной объект; §5 ниже даёт её вейвлет-интерпретацию (сумма попарных разностей
    соседних цифр = сумма деталей первого уровня).

  СОДЕРЖАНИЕ ФАЙЛА:
  §1 функции Хаара phi, psi на ℝ и двухмасштабные (refinement) соотношения + витрины значений;
  §2 ортонормальность: интегралы Лебега ∫phi, ∫psi, ∫phi², ∫psi², ∫phi·psi;
  §3 одноуровневое дискретное преобразование Хаара на x : Fin m × Fin 2 → ℝ:
     сохранение энергии (равенство Парсеваля) и точное восстановление;
  §4 многоуровневая пирамида Хаара на списках: длина и сохранение энергии для любых n и xs;
  §5 МОСТ К ПРОЕКТУ: altSum (знакопеременная сумма) = pairDiffSum (сумма деталей первого
     уровня) для чётной длины; аналог для нечётной длины;
  §6 (опционально) ортогональность банка фильтров Хаара (low-pass / high-pass, матрица 2×2).

  Запрещённых конструкций (заглушек, дополнительных аксиом, небезопасного кода) нет.
-/
import Mathlib

open MeasureTheory

namespace WaveletTransform

/-! ## §1. Функции Хаара на ℝ и двухмасштабные соотношения -/

/-- Функция Хаара-масштаба (материнское «усредняющее» плечо): индикатор `[0, 1)`. -/
noncomputable def phi (t : ℝ) : ℝ := (Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) t

/-- Вейвлет Хаара: `+1` на `[0, 1/2)`, `−1` на `[1/2, 1)`, вне `[0, 1)` — ноль. -/
noncomputable def psi (t : ℝ) : ℝ :=
  (Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) t
    - (Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) t

theorem phi_eq_one_of_mem {t : ℝ} (h : t ∈ Set.Ico 0 1) : phi t = 1 := by
  simp only [phi, Set.indicator_of_mem h]

theorem phi_eq_zero_of_notMem {t : ℝ} (h : t ∉ Set.Ico 0 1) : phi t = 0 := by
  simp only [phi, Set.indicator_of_notMem h]

theorem psi_eq_one_of_mem {t : ℝ} (h : t ∈ Set.Ico 0 (1 / 2)) : psi t = 1 := by
  have h2 : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [h.2, hc.1]
  simp only [psi, Set.indicator_of_mem h, Set.indicator_of_notMem h2, sub_zero]

theorem psi_eq_neg_one_of_mem {t : ℝ} (h : t ∈ Set.Ico (1 / 2) 1) : psi t = -1 := by
  have h1 : t ∉ Set.Ico 0 (1 / 2) := fun hc => by linarith [hc.2, h.1]
  simp only [psi, Set.indicator_of_notMem h1, Set.indicator_of_mem h, zero_sub]

theorem psi_eq_zero_of_notMem {t : ℝ} (h : t ∉ Set.Ico 0 1) : psi t = 0 := by
  have h1 : t ∉ Set.Ico 0 (1 / 2) := fun hc => h ⟨hc.1, by linarith [hc.2]⟩
  have h2 : t ∉ Set.Ico (1 / 2) 1 := fun hc => h ⟨by linarith [hc.1], hc.2⟩
  simp only [psi, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero]

/-- Двухмасштабное (refinement) уравнение масштабирующей функции Хаара:
`phi t = phi (2t) + phi (2t − 1)`. -/
theorem phi_two_scale (t : ℝ) : phi t = phi (2 * t) + phi (2 * t - 1) := by
  rcases lt_or_ge t 0 with h | h
  · have h0 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    have h2t : 2 * t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    have h2t1 : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    rw [phi_eq_zero_of_notMem h0, phi_eq_zero_of_notMem h2t, phi_eq_zero_of_notMem h2t1]
    ring
  rcases lt_or_ge t (1 / 2) with h2 | h2
  · have ht : t ∈ Set.Ico 0 1 := ⟨h, by linarith⟩
    have h2t : 2 * t ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
    have h2t1 : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    rw [phi_eq_one_of_mem ht, phi_eq_one_of_mem h2t, phi_eq_zero_of_notMem h2t1]
    ring
  rcases lt_or_ge t 1 with h3 | h3
  · have ht : t ∈ Set.Ico 0 1 := ⟨h, h3⟩
    have h2t : 2 * t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2, h2]
    have h2t1 : 2 * t - 1 ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
    rw [phi_eq_one_of_mem ht, phi_eq_zero_of_notMem h2t, phi_eq_one_of_mem h2t1]
    ring
  · have h0 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2]
    have h2t : 2 * t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2]
    have h2t1 : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2]
    rw [phi_eq_zero_of_notMem h0, phi_eq_zero_of_notMem h2t, phi_eq_zero_of_notMem h2t1]
    ring

/-- Двухмасштабное уравнение вейвлета Хаара: `psi t = phi (2t) − phi (2t − 1)`. -/
theorem psi_two_scale (t : ℝ) : psi t = phi (2 * t) - phi (2 * t - 1) := by
  rcases lt_or_ge t 0 with h | h
  · have h0 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    have hmid : t ∉ Set.Ico 0 (1 / 2) := fun hc => by linarith [hc.1]
    have h2t : 2 * t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    have h2t1 : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    rw [psi_eq_zero_of_notMem h0, phi_eq_zero_of_notMem h2t, phi_eq_zero_of_notMem h2t1]
    ring
  rcases lt_or_ge t (1 / 2) with h2 | h2
  · have ht : t ∈ Set.Ico 0 (1 / 2) := ⟨h, h2⟩
    have h2t : 2 * t ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
    have h2t1 : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    rw [psi_eq_one_of_mem ht, phi_eq_one_of_mem h2t, phi_eq_zero_of_notMem h2t1]
    ring
  rcases lt_or_ge t 1 with h3 | h3
  · have ht : t ∈ Set.Ico (1 / 2) 1 := ⟨h2, h3⟩
    have h2t : 2 * t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2, h2]
    have h2t1 : 2 * t - 1 ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
    rw [psi_eq_neg_one_of_mem ht, phi_eq_zero_of_notMem h2t, phi_eq_one_of_mem h2t1]
    ring
  · have h0 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2]
    have hmid : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [hc.2]
    have h2t : 2 * t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2]
    have h2t1 : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2]
    rw [psi_eq_zero_of_notMem h0, phi_eq_zero_of_notMem h2t, phi_eq_zero_of_notMem h2t1]
    ring

/-- Витрина: `phi 0 = 1`. -/
theorem phi_zero : phi 0 = 1 := phi_eq_one_of_mem (by constructor <;> norm_num)

/-- Витрина: `phi 1 = 0` (интервал полуоткрытый: правая граница не входит). -/
theorem phi_one : phi 1 = 0 := phi_eq_zero_of_notMem (by simp [Set.mem_Ico])

/-- Витрина: `psi (1/4) = 1`. -/
theorem psi_quarter : psi (1 / 4) = 1 := psi_eq_one_of_mem (by constructor <;> norm_num)

/-- Витрина: `psi (3/4) = −1`. -/
theorem psi_three_quarter : psi (3 / 4) = -1 :=
  psi_eq_neg_one_of_mem (by constructor <;> norm_num)

/-! ## §2. Ортонормальность: интегралы Лебега на ℝ -/

/-- Индикатор любого полуинтервала `[a, b)` интегрируем по Лебегу на ℝ
(мера конечна). -/
theorem integrable_indicator_Ico (a b : ℝ) :
    Integrable (fun t : ℝ => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) t) volume :=
  (integrableOn_const (C := (1 : ℝ)) (s := Set.Ico a b)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ico

/-- `∫ phi = 1`. -/
theorem integral_phi : ∫ t : ℝ, phi t = 1 := by
  unfold phi
  rw [integral_indicator_const (1 : ℝ) (s := Set.Ico 0 1) measurableSet_Ico,
    Real.volume_real_Ico_of_le (by norm_num : (0 : ℝ) ≤ 1), smul_eq_mul]
  norm_num

/-- `∫ psi = 0` (вейвлет имеет нулевое среднее). -/
theorem integral_psi : ∫ t : ℝ, psi t = 0 := by
  have h1 := integrable_indicator_Ico 0 (1 / 2)
  have h2 := integrable_indicator_Ico (1 / 2) 1
  unfold psi
  rw [integral_sub h1 h2,
    integral_indicator_const (1 : ℝ) (s := Set.Ico 0 (1 / 2)) measurableSet_Ico,
    integral_indicator_const (1 : ℝ) (s := Set.Ico (1 / 2) 1) measurableSet_Ico,
    Real.volume_real_Ico_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.volume_real_Ico_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), smul_eq_mul, smul_eq_mul]
  norm_num

/-- Точечно `phi² = phi` (phi принимает только значения 0 и 1). -/
theorem phi_sq (t : ℝ) : (phi t) ^ 2 = phi t := by
  by_cases h : t ∈ Set.Ico 0 1
  · simp only [phi, Set.indicator_of_mem h]
    norm_num
  · simp only [phi, Set.indicator_of_notMem h]
    norm_num

/-- Точечно `psi² = 1_{[0,1)}`. -/
theorem psi_sq (t : ℝ) : (psi t) ^ 2 = (Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) t := by
  rcases lt_or_ge t 0 with h | h
  · have h1 : t ∉ Set.Ico 0 (1 / 2) := fun hc => by linarith [hc.1]
    have h2 : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [hc.1]
    have h3 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    simp only [psi, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
      Set.indicator_of_notMem h3]
    norm_num
  rcases lt_or_ge t (1 / 2) with h2 | h2
  · have h1 : t ∈ Set.Ico 0 (1 / 2) := ⟨h, h2⟩
    have h4 : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [hc.1, h2]
    have h3 : t ∈ Set.Ico 0 1 := ⟨h, by linarith⟩
    simp only [psi, Set.indicator_of_mem h1, Set.indicator_of_notMem h4,
      Set.indicator_of_mem h3]
    norm_num
  rcases lt_or_ge t 1 with h3 | h3
  · have h1 : t ∉ Set.Ico 0 (1 / 2) := fun hc => by linarith [hc.2, h2]
    have h2' : t ∈ Set.Ico (1 / 2) 1 := ⟨h2, h3⟩
    have h4 : t ∈ Set.Ico 0 1 := ⟨h, h3⟩
    simp only [psi, Set.indicator_of_notMem h1, Set.indicator_of_mem h2',
      Set.indicator_of_mem h4]
    norm_num
  · have h1 : t ∉ Set.Ico 0 (1 / 2) := fun hc => by linarith [hc.2, h2]
    have h2' : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [hc.2, h3]
    have h4 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2, h3]
    simp only [psi, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2',
      Set.indicator_of_notMem h4]
    norm_num

/-- Точечно `phi · psi = psi` (вне `[0,1)` обе части нули, внутри phi = 1). -/
theorem phi_mul_psi (t : ℝ) : phi t * psi t = psi t := by
  by_cases h : t ∈ Set.Ico 0 1
  · rw [phi, Set.indicator_of_mem h, one_mul]
  · rw [phi, Set.indicator_of_notMem h, zero_mul, psi_eq_zero_of_notMem h]

/-- `∫ phi² = 1`. -/
theorem integral_phi_sq : ∫ t : ℝ, (phi t) ^ 2 = 1 := by
  simpa only [phi_sq] using integral_phi

/-- `∫ psi² = 1`. -/
theorem integral_psi_sq : ∫ t : ℝ, (psi t) ^ 2 = 1 := by
  have h : (fun t : ℝ => (psi t) ^ 2) = phi := funext psi_sq
  rw [h]
  exact integral_phi

/-- `∫ phi · psi = 0` — ортогональность масштабирующей функции и вейвлета. -/
theorem integral_phi_mul_psi : ∫ t : ℝ, phi t * psi t = 0 := by
  have h : (fun t : ℝ => phi t * psi t) = psi := funext phi_mul_psi
  rw [h, integral_psi]

/-! ## §3. Одноуровневое дискретное преобразование Хаара -/

section Discrete

variable {m : ℕ}

/-- «Усредняющее» плечо Хаара: `A_i = (x_{i,0} + x_{i,1})/√2`. -/
noncomputable def haarA (x : Fin m × Fin 2 → ℝ) (i : Fin m) : ℝ :=
  (x (i, 0) + x (i, 1)) / Real.sqrt 2

/-- «Детализирующее» плечо Хаара: `D_i = (x_{i,0} − x_{i,1})/√2`. -/
noncomputable def haarD (x : Fin m × Fin 2 → ℝ) (i : Fin m) : ℝ :=
  (x (i, 0) - x (i, 1)) / Real.sqrt 2

/-- Одноуровневое дискретное преобразование Хаара: пара `(A_i, D_i)` на месте пары
`(x_{i,0}, x_{i,1})`. -/
noncomputable def haarStep (x : Fin m × Fin 2 → ℝ) : Fin m × Fin 2 → ℝ :=
  fun p => if p.2 = 0 then haarA x p.1 else haarD x p.1

/-- Энергия дискретного сигнала: `Σ_p x_p²`. -/
def energy (x : Fin m × Fin 2 → ℝ) : ℝ := ∑ p : Fin m × Fin 2, (x p) ^ 2

/-- Обратное одноуровневое преобразование: `x_0 = (a + d)/√2`, `x_1 = (a − d)/√2`. -/
noncomputable def haarUnstep (y : Fin m × Fin 2 → ℝ) : Fin m × Fin 2 → ℝ :=
  fun p => if p.2 = 0 then (y (p.1, 0) + y (p.1, 1)) / Real.sqrt 2
            else (y (p.1, 0) - y (p.1, 1)) / Real.sqrt 2

theorem haarStep_apply_zero (x : Fin m × Fin 2 → ℝ) (i : Fin m) :
    haarStep x (i, 0) = haarA x i := by
  simp [haarStep]

theorem haarStep_apply_one (x : Fin m × Fin 2 → ℝ) (i : Fin m) :
    haarStep x (i, 1) = haarD x i := by
  simp [haarStep]

theorem haarUnstep_apply_zero (y : Fin m × Fin 2 → ℝ) (i : Fin m) :
    haarUnstep y (i, 0) = (y (i, 0) + y (i, 1)) / Real.sqrt 2 := by
  simp [haarUnstep]

theorem haarUnstep_apply_one (y : Fin m × Fin 2 → ℝ) (i : Fin m) :
    haarUnstep y (i, 1) = (y (i, 0) - y (i, 1)) / Real.sqrt 2 := by
  simp [haarUnstep]

/-- Вспомогательная алгебра: `(u+v)/√2` и `(u−v)/√2` восстанавливают `u`. -/
theorem haar_reconstruct_lo (u v : ℝ) :
    ((u + v) / Real.sqrt 2 + (u - v) / Real.sqrt 2) / Real.sqrt 2 = u := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← add_div, div_div, h2]
  ring

/-- Вспомогательная алгебра: `(u+v)/√2` и `(u−v)/√2` восстанавливают `v`. -/
theorem haar_reconstruct_hi (u v : ℝ) :
    ((u + v) / Real.sqrt 2 - (u - v) / Real.sqrt 2) / Real.sqrt 2 = v := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← sub_div, div_div, h2]
  ring

/-- Ключевая алгебра пары Хаара: энергия пары сохраняется. -/
theorem pair_energy (u v : ℝ) :
    ((u + v) / Real.sqrt 2) ^ 2 + ((u - v) / Real.sqrt 2) ^ 2 = u ^ 2 + v ^ 2 := by
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- ⭐ Равенство Парсеваля для шага Хаара: `energy (haarStep x) = energy x`. -/
theorem energy_haarStep (x : Fin m × Fin 2 → ℝ) :
    energy (haarStep x) = energy x := by
  simp only [energy]
  rw [Fintype.sum_prod_type (fun p : Fin m × Fin 2 => (haarStep x p) ^ 2),
    Fintype.sum_prod_type (fun p : Fin m × Fin 2 => (x p) ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, haarStep_apply_zero, haarStep_apply_one]
  exact pair_energy (x (i, 0)) (x (i, 1))

/-- Точное восстановление: `haarUnstep (haarStep x) = x`. -/
theorem haarUnstep_haarStep (x : Fin m × Fin 2 → ℝ) : haarUnstep (haarStep x) = x := by
  funext p
  rcases p with ⟨i, j⟩
  fin_cases j <;>
    simp [haarUnstep, haarStep, haarA, haarD, haar_reconstruct_lo, haar_reconstruct_hi]

/-- Точное восстановление: `haarStep (haarUnstep y) = y`. -/
theorem haarStep_haarUnstep (y : Fin m × Fin 2 → ℝ) : haarStep (haarUnstep y) = y := by
  funext p
  rcases p with ⟨i, j⟩
  fin_cases j <;>
    simp [haarStep, haarUnstep, haarA, haarD, haar_reconstruct_lo, haar_reconstruct_hi]

/-! ### §3a. Числовая витрина: m = 1, x = (3, 1) -/

/-- Витринный сигнал длины 2: `x_0 = 3`, `x_1 = 1`. -/
noncomputable def demoX : Fin 1 × Fin 2 → ℝ := fun p => if p.2 = 0 then 3 else 1

theorem demoX_zero : demoX (0, 0) = 3 := by
  simp [demoX]

theorem demoX_one : demoX (0, 1) = 1 := by
  simp [demoX]

/-- `A = (3+1)/√2 = 4/√2`. -/
theorem demo_haarA : haarA demoX 0 = 4 / Real.sqrt 2 := by
  simp only [haarA, demoX_zero, demoX_one]
  norm_num

/-- `D = (3−1)/√2 = 2/√2`. -/
theorem demo_haarD : haarD demoX 0 = 2 / Real.sqrt 2 := by
  simp only [haarD, demoX_zero, demoX_one]
  norm_num

/-- Энергия витринного сигнала: `3² + 1² = 10`. -/
theorem demo_energy : energy demoX = 10 := by
  simp only [energy, Fintype.sum_prod_type (fun p : Fin 1 × Fin 2 => (demoX p) ^ 2),
    Fin.sum_univ_one, Fin.sum_univ_two, demoX_zero, demoX_one]
  norm_num

/-- Энергия сохраняется в витрине: `A² + D² = 16/2 + 4/2 = 10 = energy x`. -/
theorem demo_energy_split : (haarA demoX 0) ^ 2 + (haarD demoX 0) ^ 2 = energy demoX := by
  rw [demo_haarA, demo_haarD, demo_energy]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end Discrete

/-! ## §4. Многоуровневая пирамида Хаара (списки) -/

section Pyramid

/-- Шаг Хаара на списке: пары `(x0, x1)` заменяются на `((x0+x1)/√2, (x0−x1)/√2)`,
непарный хвост `[x]` остаётся без изменений. -/
noncomputable def haarStepList : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x0 :: x1 :: xs => (x0 + x1) / Real.sqrt 2 :: (x0 - x1) / Real.sqrt 2 :: haarStepList xs

/-- Энергия списка: `Σ xᵢ²`. -/
def energyL (xs : List ℝ) : ℝ := (xs.map (fun x => x ^ 2)).sum

@[simp] theorem energyL_nil : energyL [] = 0 := rfl

@[simp] theorem energyL_cons (x : ℝ) (xs : List ℝ) : energyL (x :: xs) = x ^ 2 + energyL xs := rfl

/-- Энергия аддитивна относительно конкатенации списков. -/
theorem energyL_append (xs ys : List ℝ) : energyL (xs ++ ys) = energyL xs + energyL ys := by
  induction xs with
  | nil => simp only [List.nil_append, energyL_nil, zero_add]
  | cons x xs ih => simp only [List.cons_append, energyL_cons, ih]; ring

/-- Длина шага Хаара сохраняется. -/
theorem length_haarStepList : ∀ xs : List ℝ, (haarStepList xs).length = xs.length
  | [] => rfl
  | [x] => rfl
  | x0 :: x1 :: xs => by
      simp only [haarStepList, List.length_cons, length_haarStepList xs]

/-- ⭐ Сохранение энергии при шаге Хаара — для ЛЮБОГО списка. -/
theorem energy_haarStepList : ∀ xs : List ℝ, energyL (haarStepList xs) = energyL xs
  | [] => rfl
  | [x] => by simp only [haarStepList, energyL_cons, energyL_nil]
  | x0 :: x1 :: xs => by
      have ih := energy_haarStepList xs
      simp only [haarStepList, energyL_cons, ih]
      linarith [pair_energy x0 x1]

/-- Одноуровневая пирамида Хаара: `haarPyramid n xs` — `n` шагов Хаара, где на каждом
следующем уровне усреднения продолжаются только на голове списка (`take (len/2)`),
а детали (`drop (len/2)`) накапливаются в хвосте. -/
noncomputable def haarPyramid : ℕ → List ℝ → List ℝ
  | 0, xs => xs
  | n + 1, xs =>
      let ys := haarStepList xs
      haarPyramid n (ys.take (ys.length / 2)) ++ ys.drop (ys.length / 2)

/-- Развёртка рекурсивного определения пирамиды. -/
theorem haarPyramid_succ (n : ℕ) (xs : List ℝ) :
    haarPyramid (n + 1) xs
      = haarPyramid n ((haarStepList xs).take ((haarStepList xs).length / 2))
        ++ (haarStepList xs).drop ((haarStepList xs).length / 2) := rfl

/-- Длина пирамиды Хаара равна длине входа. -/
theorem length_haarPyramid (n : ℕ) (xs : List ℝ) :
    (haarPyramid n xs).length = xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      rw [haarPyramid_succ, List.length_append, ih, List.length_take, List.length_drop,
        length_haarStepList]
      omega

/-- ⭐ Сохранение энергии пирамидой Хаара: для ВСЕХ `n` и `xs`, без условий чётности;
`take`/`drop` делят список на две части, шаг Хаара энергию сохраняет. -/
theorem energy_haarPyramid (n : ℕ) (xs : List ℝ) :
    energyL (haarPyramid n xs) = energyL xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      rw [haarPyramid_succ, energyL_append, ih, ← energyL_append, List.take_append_drop,
        energy_haarStepList]

end Pyramid

/-! ## §5. МОСТ К ПРОЕКТУ: «грубейшая деталь Хаара» = X_{T/2} -/

section Bridge

/-- Знакопеременная сумма цифр (знаков Миди): `altSum [x₀, x₁, x₂, …] = x₀ − x₁ + x₂ − …`.
Для списка чётной длины это в точности `X_{T/2} = Σ_i (−1)^i d_i` из DFT-3
(theorems.md §IV; ср. `midy_telescope` в x_alt_finset.lean проекта). -/
def altSum : List ℝ → ℝ
  | [] => 0
  | x :: xs => x - altSum xs

/-- Сумма попарных разностей соседних элементов: `(x₀−x₁) + (x₂−x₃) + …` — это сумма
«деталей» первого уровня Хаара (`pairDiffSum xs = √2 · Σ_i D_i`, где `D_i` — детали шага
`haarStepList`), то есть грубейшая деталь периода при сжатии ×2 (Миди, phy.md P32). -/
def pairDiffSum : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | x0 :: x1 :: xs => (x0 - x1) + pairDiffSum xs

theorem altSum_cons (x : ℝ) (xs : List ℝ) : altSum (x :: xs) = x - altSum xs := rfl

theorem altSum_cons_cons (x0 x1 : ℝ) (xs : List ℝ) :
    altSum (x0 :: x1 :: xs) = x0 - x1 + altSum xs := by
  rw [altSum_cons, altSum_cons]
  ring

theorem pairDiffSum_cons_cons (x0 x1 : ℝ) (xs : List ℝ) :
    pairDiffSum (x0 :: x1 :: xs) = (x0 - x1) + pairDiffSum xs := rfl

/-- ⭐ Знакопеременная сумма цифр чётной длины равна сумме попарных разностей соседних
цифр, то есть сумме деталей первого уровня Хаара («грубейшая деталь», ср. Миди = сжатие ×2).
Именно эту величину `X_{T/2}` использует Миди-теория проекта (DFT-3, theorems.md §IV;
`midy_telescope` в x_alt_finset.lean): для цифр периода `d_i` вклад
`X_{T/2} = Σ_i (−1)^i d_i` равен `Σ_i (d_{2i} − d_{2i+1})`. -/
theorem altSum_eq_pairDiffSum_of_even :
    ∀ xs : List ℝ, Even xs.length → altSum xs = pairDiffSum xs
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
      have ih := altSum_eq_pairDiffSum_of_even xs hxs
      simp only [altSum_cons_cons, pairDiffSum_cons_cons, ih]

/-- Последний элемент списка (`0` для пустого списка) — нужен для нечётного аналога. -/
def lastElem : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | _ :: x1 :: xs => lastElem (x1 :: xs)

theorem lastElem_cons_cons (x0 x1 : ℝ) (xs : List ℝ) :
    lastElem (x0 :: x1 :: xs) = lastElem (x1 :: xs) := rfl

/-- Аналог для НЕЧЁТНОЙ длины: `altSum xs = pairDiffSum xs + последний элемент xs`.
Проверка на примерах: `[a]` ⟹ `a = a`; `[a,b,c]` ⟹ `a−b+c = (a−b) + c`. -/
theorem altSum_eq_pairDiffSum_of_odd :
    ∀ xs : List ℝ, Odd xs.length → altSum xs = pairDiffSum xs + lastElem xs
  | [], h => by
      obtain ⟨k, hk⟩ := h
      simp only [List.length_nil] at hk
      omega
  | [x], _ => by
      simp only [altSum, pairDiffSum, lastElem]
      ring
  | x0 :: x1 :: xs, h => by
      have hxs : Odd xs.length := by
        obtain ⟨k, hk⟩ := h
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      have ih := altSum_eq_pairDiffSum_of_odd xs hxs
      have hne : xs ≠ [] := by
        intro hnil
        rw [hnil] at hxs
        obtain ⟨k, hk⟩ := hxs
        simp only [List.length_nil] at hk
        omega
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [altSum_cons_cons, ih, pairDiffSum_cons_cons, lastElem_cons_cons, lastElem_cons_cons]
      ring

/-- Витрина моста: для периода длины 4 (`[1,2,3,4]`) грубейшая деталь равна `−2`. -/
theorem altSum_demo : altSum [1, 2, 3, 4] = -2 := by
  norm_num [altSum]

/-- Витрина моста: сумма деталей первого уровня равна той же величине `−2`. -/
theorem pairDiffSum_demo : pairDiffSum [1, 2, 3, 4] = -2 := by
  norm_num [pairDiffSum]

end Bridge

/-! ## §6. (опционально) Ортогональность банка фильтров Хаара -/

section Filters

/-- `√2 · √2 = 2`. -/
theorem sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := by
  rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `(√2)⁻¹ · (√2)⁻¹ = 1/2`. -/
theorem half_sqrt_inv_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, sqrt_two_mul_self]
  norm_num

/-- `2 · (√2)⁻¹ = √2` (эквивалентно `2/√2 = √2`). -/
theorem two_mul_inv_sqrt_two : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
  rw [← div_eq_mul_inv, div_eq_iff (by positivity : Real.sqrt 2 ≠ 0), sqrt_two_mul_self]

/-- Низкочастотный фильтр Хаара `[1, 1]/√2` (low-pass). -/
noncomputable def lowPass : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2

/-- Высокочастотный фильтр Хаара `[1, −1]/√2` (high-pass). -/
noncomputable def highPass : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)

/-- Сумма коэффициентов low-pass: `1/√2 + 1/√2 = √2` (постоянная составляющая проходит). -/
theorem lowPass_sum : ∑ i : Fin 2, lowPass i = Real.sqrt 2 := by
  rw [Fin.sum_univ_two]
  simp only [lowPass, div_eq_mul_inv, one_mul]
  rw [← two_mul, two_mul_inv_sqrt_two]

/-- Сумма коэффициентов high-pass равна нулю (вейвлет не видит постоянную составляющую). -/
theorem highPass_sum : ∑ i : Fin 2, highPass i = 0 := by
  rw [Fin.sum_univ_two]
  simp [highPass]

/-- Фильтры ортогональны: `⟨low, high⟩ = 0`. -/
theorem lowPass_highPass_orthogonal : ∑ i : Fin 2, lowPass i * highPass i = 0 := by
  rw [Fin.sum_univ_two]
  simp [lowPass, highPass]

/-- Нормировка low-pass: `⟨low, low⟩ = 1`. -/
theorem lowPass_norm : ∑ i : Fin 2, lowPass i * lowPass i = 1 := by
  rw [Fin.sum_univ_two]
  simp [lowPass, half_sqrt_inv_mul_self]
  norm_num

/-- Нормировка high-pass: `⟨high, high⟩ = 1`. -/
theorem highPass_norm : ∑ i : Fin 2, highPass i * highPass i = 1 := by
  rw [Fin.sum_univ_two]
  simp [highPass, half_sqrt_inv_mul_self]
  norm_num

/-- Матрица Хаара `H = (1/√2) • !![1, 1; 1, −1]` (явная таблица как `Matrix`). -/
noncomputable def haarMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]

@[simp] theorem haarMatrix_zero_zero : haarMatrix 0 0 = 1 / Real.sqrt 2 := by
  simp [haarMatrix]

@[simp] theorem haarMatrix_zero_one : haarMatrix 0 1 = 1 / Real.sqrt 2 := by
  simp [haarMatrix]

@[simp] theorem haarMatrix_one_zero : haarMatrix 1 0 = 1 / Real.sqrt 2 := by
  simp [haarMatrix]

@[simp] theorem haarMatrix_one_one : haarMatrix 1 1 = -(1 / Real.sqrt 2) := by
  simp [haarMatrix]

/-- Ортогональность банка фильтров: `H * H = 1` (H — симметричная инволюция, H² = I). -/
theorem haarMatrix_mul_self : haarMatrix * haarMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [haarMatrix, Matrix.mul_apply, Fin.sum_univ_two, half_sqrt_inv_mul_self] <;>
    norm_num

/-- Матрица Хаара симметрична: `Hᵀ = H`. -/
theorem haarMatrix_transpose : haarMatrix.transpose = haarMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [haarMatrix]

end Filters

end WaveletTransform
