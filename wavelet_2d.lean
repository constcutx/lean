/-
  wavelet_2d.lean — machine-checked формализация ДВУМЕРНОГО (сепарабельного) ВЕЙВЛЕТА ХААРА
  (namespace `Wavelet2D`, Lean 4 / mathlib; модуль `wavelet_transform`).

  КОНТЕКСТ (продолжение wave56-семейства wavelet_transform → wavelet_haar_invert → wavelet_cwt):
  * ath/phy.md P32 — «T22 mult(j) = Хаар-детали; Миди = сжатие ×2»;
  * theorems.md §IV (DFT-3), ath/docs/number_theory.md §14j — Хаар-пирамида цифр периода.
  Одномерный модуль `WaveletTransform` даёт: шаг Хаара `haarStep` на векторах `Fin m × Fin 2 → ℝ`,
  равенство Парсеваля `energy_haarStep` (энергия сохраняется ТОЧНО, множителя нет),
  обратный шаг `haarUnstep` и точное восстановление (`haarUnstep_haarStep`, `haarStep_haarUnstep`).

  ИНДЕКСАЦИЯ (адаптация под 1D-модуль): ось длины `2m` кодируется парами `(i, a)`, `a : Fin 2`
  (`a = 0` — «низкая» половина пары, `a = 1` — «высокая»); в точности как у вектора
  `Fin m × Fin 2 → ℝ` шага `haarStep`. 2D-массив — это `Mat2 m n` (матрица `2m × 2n`
  в спаренной индексации). Поддиапазоны LL/LH/HL/HH (§4) — уже обычные матрицы
  `Fin m → Fin n → ℝ`.

  СОДЕРЖАНИЕ:
  §1 энергия 2D-массива `energy2`; `haarStepRow` — шаг Хаара по каждой строке; равенство
     Парсеваля `energy2_haarStepRow` (константа та же, что в 1D: ровно 1);
  §2 `haarStepCol` — шаг по столбцам, симметрия энергии `energy2_eq_sum_cols`,
     `energy2_haarStepCol`; 2D-шаг `haarStep2D = haarStepCol ∘ haarStepRow` и 2D-Парсеваль
     `energy2_haarStep2D`;
  §3 обратные шаги `haarUnstepRow`, `haarUnstepCol`, `haarUnstep2D`; точное восстановление
     в ОБОИХ порядках: `haarUnstep2D_haarStep2D`, `haarStep2D_haarUnstep2D`;
  §4 (stretch) четыре поддиапазона: `energyMat`, `band`, `LL/LH/HL/HH`; разложение энергии
     `energy2_eq_sum_band`, `energy2_eq_LL_add_LH_add_HL_add_HH`, `energy_haarStep2D_four_bands`;
  §5 числовые свидетели: матрица !![3, 1; 2, 5] — коэффициенты 11/2, −1/2, −3/2, 5/2,
     энергия 39 до и после, точный roundtrip (норм-контроль norm_num).

  Запрещённых конструкций (sorry/axiom/admit/unsafe/native_decide/set_option) нет.
-/
import Mathlib
import wavelet_transform

open WaveletTransform

namespace Wavelet2D

noncomputable section

/-! ## §0. Индексация: 2D-массивы в «спаренной» индексации 1D-шага -/

/-- 2D-массив (матрица `2m × 2n`) в спаренной индексации 1D-шага Хаара: строка `(i, a)`,
    столбец `(j, b)`, где `i : Fin m`, `j : Fin n`, `a b : Fin 2`
    (`0` — «низкая» половина пары, `1` — «высокая»). -/
abbrev Mat2 (m n : ℕ) : Type := (Fin m × Fin 2) → (Fin n × Fin 2) → ℝ

variable {m n : ℕ}

/-! ## §1. Энергия 2D-массива и шаг Хаара по строкам -/

/-- Энергия 2D-массива: сумма энергий всех строк (`energy` — из `WaveletTransform`). -/
def energy2 (y : Mat2 m n) : ℝ := ∑ q, energy (y q)

/-- Развёртка: энергия — сумма квадратов всех клеток. -/
theorem energy2_apply (y : Mat2 m n) : energy2 y = ∑ q, ∑ r, (y q r) ^ 2 := rfl

/-- Шаг Хаара по каждой строке: строка `q : Fin n × Fin 2 → ℝ` преобразуется как 1D-сигнал. -/
def haarStepRow (x : Mat2 m n) : Mat2 m n := fun q => haarStep (x q)

/-- Значение шага по строкам в клетке: это 1D-шаг по строке `q`. -/
theorem haarStepRow_apply (x : Mat2 m n) (q : Fin m × Fin 2) (r : Fin n × Fin 2) :
    haarStepRow x q r = haarStep (x q) r := rfl

/-- ⭐ Равенство Парсеваля для шага по строкам: `energy2` сохраняется. Константа сохранения —
    та же, что в 1D `energy_haarStep`: ровно `1` (никакого множителя). -/
theorem energy2_haarStepRow (x : Mat2 m n) : energy2 (haarStepRow x) = energy2 x := by
  simp only [energy2]
  exact Finset.sum_congr rfl (fun q _ => energy_haarStep (x q))

/-! ## §2. Шаг по столбцам; 2D-шаг = столбцы ∘ строки -/

/-- Шаг Хаара по каждому столбцу: столбец `r : Fin m × Fin 2 → ℝ` преобразуется как 1D-сигнал. -/
def haarStepCol (y : Mat2 m n) : Mat2 m n := fun q r => haarStep (fun q' => y q' r) q

/-- Симметрия энергии: `energy2` — это сумма энергий и по строкам, и по столбцам. -/
theorem energy2_eq_sum_cols (y : Mat2 m n) :
    energy2 y = ∑ r, energy (fun q => y q r) := by
  simp only [energy2, energy]
  exact Finset.sum_comm

/-- ⭐ Равенство Парсеваля для шага по столбцам (та же константа `1`). -/
theorem energy2_haarStepCol (y : Mat2 m n) : energy2 (haarStepCol y) = energy2 y := by
  rw [energy2_eq_sum_cols, energy2_eq_sum_cols]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h : (fun q => haarStepCol y q r) = haarStep (fun q => y q r) := by
    funext q
    rfl
  rw [h]
  exact energy_haarStep (fun q => y q r)

/-- 2D-шаг Хаара (сепарабельный): сначала по строкам, затем по столбцам. -/
def haarStep2D (x : Mat2 m n) : Mat2 m n := haarStepCol (haarStepRow x)

/-- ⭐ 2D-равенство Парсеваля: `energy2 (haarStep2D x) = energy2 x`. -/
theorem energy2_haarStep2D (x : Mat2 m n) : energy2 (haarStep2D x) = energy2 x := by
  rw [haarStep2D, energy2_haarStepCol, energy2_haarStepRow]

/-! ## §3. Обратные шаги и точное восстановление -/

/-- Обратный шаг по строкам (снимает `haarStepRow`). -/
def haarUnstepRow (y : Mat2 m n) : Mat2 m n := fun q => haarUnstep (y q)

/-- Обратный шаг по столбцам (снимает `haarStepCol`). -/
def haarUnstepCol (y : Mat2 m n) : Mat2 m n := fun q r => haarUnstep (fun q' => y q' r) q

/-- ⭐ Обратный 2D-шаг: снимает столбцы, затем строки (обратный порядок к `haarStep2D`). -/
def haarUnstep2D (y : Mat2 m n) : Mat2 m n := haarUnstepRow (haarUnstepCol y)

/-- Точное восстановление: `haarUnstepRow ∘ haarStepRow = id`. -/
theorem haarUnstepRow_haarStepRow (x : Mat2 m n) : haarUnstepRow (haarStepRow x) = x := by
  funext q
  exact haarUnstep_haarStep (x q)

/-- Точное восстановление: `haarStepRow ∘ haarUnstepRow = id`. -/
theorem haarStepRow_haarUnstepRow (y : Mat2 m n) : haarStepRow (haarUnstepRow y) = y := by
  funext q
  exact haarStep_haarUnstep (y q)

/-- Точное восстановление: `haarUnstepCol ∘ haarStepCol = id`. -/
theorem haarUnstepCol_haarStepCol (y : Mat2 m n) : haarUnstepCol (haarStepCol y) = y := by
  funext q r
  exact congrFun (haarUnstep_haarStep (fun q' => y q' r)) q

/-- Точное восстановление: `haarStepCol ∘ haarUnstepCol = id`. -/
theorem haarStepCol_haarUnstepCol (y : Mat2 m n) : haarStepCol (haarUnstepCol y) = y := by
  funext q r
  exact congrFun (haarStep_haarUnstep (fun q' => y q' r)) q

/-- ⭐ ТОЧНОЕ ВОССТАНОВЛЕНИЕ (порядок «сначала строки»): `haarUnstep2D (haarStep2D x) = x`. -/
theorem haarUnstep2D_haarStep2D (x : Mat2 m n) : haarUnstep2D (haarStep2D x) = x := by
  rw [haarUnstep2D, haarStep2D, haarUnstepCol_haarStepCol, haarUnstepRow_haarStepRow]

/-- ⭐ ТОЧНОЕ ВОССТАНОВЛЕНИЕ (порядок «сначала столбцы»): `haarStep2D (haarUnstep2D y) = y`. -/
theorem haarStep2D_haarUnstep2D (y : Mat2 m n) : haarStep2D (haarUnstep2D y) = y := by
  rw [haarStep2D, haarUnstep2D, haarStepRow_haarUnstepRow, haarStepCol_haarUnstepCol]

/-! ## §4. Четыре поддиапазона LL/LH/HL/HH (stretch) -/

/-- Энергия обычной матрицы `Fin m → Fin n → ℝ`. -/
def energyMat (z : Fin m → Fin n → ℝ) : ℝ := ∑ i, ∑ j, (z i j) ^ 2

/-- Поддиапазон `(a, b)`: клетка `(i, j)` — это клетка `(i, a)` по строкам и `(j, b)`
    по столбцам (`a` — полоса строк, `b` — полоса столбцов). -/
def band (a b : Fin 2) (y : Mat2 m n) : Fin m → Fin n → ℝ := fun i j => y (i, a) (j, b)

/-- Поддиапазон LL: обе оси — «низкие» половины (усреднения). -/
def LL (y : Mat2 m n) : Fin m → Fin n → ℝ := band 0 0 y

/-- Поддиапазон LH: низкие частоты по строкам, высокие по столбцам. -/
def LH (y : Mat2 m n) : Fin m → Fin n → ℝ := band 0 1 y

/-- Поддиапазон HL: высокие частоты по строкам, низкие по столбцам. -/
def HL (y : Mat2 m n) : Fin m → Fin n → ℝ := band 1 0 y

/-- Поддиапазон HH: обе оси — «высокие» половины (детали). -/
def HH (y : Mat2 m n) : Fin m → Fin n → ℝ := band 1 1 y

/-- Перестановка четырёхкратной суммы: `∑ i ∑ a ∑ j ∑ b = ∑ a ∑ b ∑ i ∑ j`. -/
theorem sum_perm_four (f : Fin m → Fin 2 → Fin n → Fin 2 → ℝ) :
    (∑ i : Fin m, ∑ a : Fin 2, ∑ j : Fin n, ∑ b : Fin 2, f i a j b)
      = ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin m, ∑ j : Fin n, f i a j b := by
  calc ∑ i : Fin m, ∑ a : Fin 2, ∑ j : Fin n, ∑ b : Fin 2, f i a j b
      = ∑ a : Fin 2, ∑ i : Fin m, ∑ j : Fin n, ∑ b : Fin 2, f i a j b :=
        Finset.sum_comm
    _ = ∑ a : Fin 2, ∑ i : Fin m, ∑ b : Fin 2, ∑ j : Fin n, f i a j b := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
        exact Finset.sum_comm
    _ = ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin m, ∑ j : Fin n, f i a j b := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact Finset.sum_comm

/-- ⭐ Разложение энергии по поддиапазонам: `energy2 y = Σ_{a,b} energyMat (band a b y)`. -/
theorem energy2_eq_sum_band (y : Mat2 m n) :
    energy2 y = ∑ a : Fin 2, ∑ b : Fin 2, energyMat (band a b y) := by
  have hflat : energy2 y
      = ∑ i : Fin m, ∑ a : Fin 2, ∑ j : Fin n, ∑ b : Fin 2, (y (i, a) (j, b)) ^ 2 := by
    simp only [energy2, energy]
    rw [Fintype.sum_prod_type (fun q : Fin m × Fin 2 =>
      ∑ r : Fin n × Fin 2, (y q r) ^ 2)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact Fintype.sum_prod_type (fun r : Fin n × Fin 2 => (y (i, a) r) ^ 2)
  rw [hflat, sum_perm_four]
  simp only [energyMat, band]

/-- ⭐ Энергия раскладывается в сумму энергий четырёх поддиапазонов LL + LH + HL + HH. -/
theorem energy2_eq_LL_add_LH_add_HL_add_HH (y : Mat2 m n) :
    energy2 y = energyMat (LL y) + energyMat (LH y) + energyMat (HL y) + energyMat (HH y) := by
  rw [energy2_eq_sum_band]
  simp only [LL, LH, HL, HH, Fin.sum_univ_two]
  ring

/-- ⭐ Главная формула §4: энергия 2D-преобразования Хаара = сумма энергий четырёх
    поддиапазонов LL, LH, HL, HH. -/
theorem energy_haarStep2D_four_bands (x : Mat2 m n) :
    energy2 x = energyMat (LL (haarStep2D x)) + energyMat (LH (haarStep2D x))
      + energyMat (HL (haarStep2D x)) + energyMat (HH (haarStep2D x)) := by
  rw [← energy2_haarStep2D x, energy2_eq_LL_add_LH_add_HL_add_HH]

/-! ## §5. Числовые свидетели: матрица !![3, 1; 2, 5] -/

/-- Витринная матрица `!![3, 1; 2, 5]` (`m = n = 1`): строка `(0, a)`, столбец `(0, b)`. -/
def demoMat : Mat2 1 1 :=
  fun q r => if q.2 = 0 then (if r.2 = 0 then 3 else 1) else (if r.2 = 0 then 2 else 5)

theorem demoMat_00 : demoMat (0, 0) (0, 0) = 3 := by simp [demoMat]

theorem demoMat_01 : demoMat (0, 0) (0, 1) = 1 := by simp [demoMat]

theorem demoMat_10 : demoMat (0, 1) (0, 0) = 2 := by simp [demoMat]

theorem demoMat_11 : demoMat (0, 1) (0, 1) = 5 := by simp [demoMat]

/-- Алгебра для витрин: `(u/√2 + v/√2)/√2 = (u+v)/2`. -/
theorem add_div_sqrt_two (u v : ℝ) :
    (u / Real.sqrt 2 + v / Real.sqrt 2) / Real.sqrt 2 = (u + v) / 2 := by
  rw [← add_div, div_div, sqrt_two_mul_self]

/-- Алгебра для витрин: `(u/√2 − v/√2)/√2 = (u−v)/2`. -/
theorem sub_div_sqrt_two (u v : ℝ) :
    (u / Real.sqrt 2 - v / Real.sqrt 2) / Real.sqrt 2 = (u - v) / 2 := by
  rw [← sub_div, div_div, sqrt_two_mul_self]

/-- Витрина: шаг по строке `(3, 1)` даёт `A = 4/√2`. -/
theorem demo_rowStep_00 : haarStepRow demoMat (0, 0) (0, 0) = 4 / Real.sqrt 2 := by
  simp only [haarStepRow, haarStep_apply_zero, haarA, demoMat_00, demoMat_01]
  norm_num

/-- Витрина: шаг по строке `(3, 1)` даёт `D = 2/√2`. -/
theorem demo_rowStep_01 : haarStepRow demoMat (0, 0) (0, 1) = 2 / Real.sqrt 2 := by
  simp only [haarStepRow, haarStep_apply_one, haarD, demoMat_00, demoMat_01]
  norm_num

/-- Витрина: шаг по строке `(2, 5)` даёт `A = 7/√2`. -/
theorem demo_rowStep_10 : haarStepRow demoMat (0, 1) (0, 0) = 7 / Real.sqrt 2 := by
  simp only [haarStepRow, haarStep_apply_zero, haarA, demoMat_10, demoMat_11]
  norm_num

/-- Витрина: шаг по строке `(2, 5)` даёт `D = −3/√2`. -/
theorem demo_rowStep_11 : haarStepRow demoMat (0, 1) (0, 1) = -3 / Real.sqrt 2 := by
  simp only [haarStepRow, haarStep_apply_one, haarD, demoMat_10, demoMat_11]
  norm_num

/-- Витрина: LL-коэффициент `haarStep2D !![[3,1],[2,5]] = 11/2`. -/
theorem demo_step2D_00_00 : haarStep2D demoMat (0, 0) (0, 0) = 11 / 2 := by
  simp only [haarStep2D, haarStepCol, haarStep_apply_zero, haarA,
    demo_rowStep_00, demo_rowStep_10, add_div_sqrt_two]
  norm_num

/-- Витрина: LH-коэффициент `= −1/2`. -/
theorem demo_step2D_00_01 : haarStep2D demoMat (0, 0) (0, 1) = -1 / 2 := by
  simp only [haarStep2D, haarStepCol, haarStep_apply_zero, haarA,
    demo_rowStep_01, demo_rowStep_11, add_div_sqrt_two]
  norm_num

/-- Витрина: HL-коэффициент `= −3/2`. -/
theorem demo_step2D_01_00 : haarStep2D demoMat (0, 1) (0, 0) = -3 / 2 := by
  simp only [haarStep2D, haarStepCol, haarStep_apply_one, haarD,
    demo_rowStep_00, demo_rowStep_10, sub_div_sqrt_two]
  norm_num

/-- Витрина: HH-коэффициент `= 5/2`. -/
theorem demo_step2D_01_01 : haarStep2D demoMat (0, 1) (0, 1) = 5 / 2 := by
  simp only [haarStep2D, haarStepCol, haarStep_apply_one, haarD,
    demo_rowStep_01, demo_rowStep_11, sub_div_sqrt_two]
  norm_num

/-- Витрина: энергия строки `(3, 1)`: `3² + 1² = 10`. -/
theorem demo_row_energy_0 : energy (demoMat (0, 0)) = 10 := by
  simp only [energy]
  rw [Fintype.sum_prod_type (fun p : Fin 1 × Fin 2 => (demoMat (0, 0) p) ^ 2)]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, demoMat_00, demoMat_01]
  norm_num

/-- Витрина: энергия строки `(2, 5)`: `2² + 5² = 29`. -/
theorem demo_row_energy_1 : energy (demoMat (0, 1)) = 29 := by
  simp only [energy]
  rw [Fintype.sum_prod_type (fun p : Fin 1 × Fin 2 => (demoMat (0, 1) p) ^ 2)]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, demoMat_10, demoMat_11]
  norm_num

/-- ⭐ Витрина: энергия `!![3,1;2,5]` равна `3² + 1² + 2² + 5² = 39`. -/
theorem demo_energy : energy2 demoMat = 39 := by
  have h0 : energy (demoMat (0, 0)) = 10 := demo_row_energy_0
  have h1 : energy (demoMat (0, 1)) = 29 := demo_row_energy_1
  simp only [energy2]
  rw [Fintype.sum_prod_type (fun q : Fin 1 × Fin 2 => energy (demoMat q))]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, h0, h1]
  norm_num

/-- ⭐ Витрина 2D-Парсеваля: энергия после 2D-шага — те же 39. -/
theorem demo_energy_step2D : energy2 (haarStep2D demoMat) = 39 := by
  rw [energy2_haarStep2D, demo_energy]

/-- Витрина: энергия LL-поддиапазона: `(11/2)² = 121/4`. -/
theorem demo_band_LL : energyMat (LL (haarStep2D demoMat)) = 121 / 4 := by
  simp only [LL, band, energyMat, Fin.sum_univ_one]
  rw [demo_step2D_00_00]
  norm_num

/-- Витрина: энергия LH-поддиапазона: `(−1/2)² = 1/4`. -/
theorem demo_band_LH : energyMat (LH (haarStep2D demoMat)) = 1 / 4 := by
  simp only [LH, band, energyMat, Fin.sum_univ_one]
  rw [demo_step2D_00_01]
  norm_num

/-- Витрина: энергия HL-поддиапазона: `(−3/2)² = 9/4`. -/
theorem demo_band_HL : energyMat (HL (haarStep2D demoMat)) = 9 / 4 := by
  simp only [HL, band, energyMat, Fin.sum_univ_one]
  rw [demo_step2D_01_00]
  norm_num

/-- Витрина: энергия HH-поддиапазона: `(5/2)² = 25/4`. -/
theorem demo_band_HH : energyMat (HH (haarStep2D demoMat)) = 25 / 4 := by
  simp only [HH, band, energyMat, Fin.sum_univ_one]
  rw [demo_step2D_01_01]
  norm_num

/-- ⭐ Витрина: `121/4 + 1/4 + 9/4 + 25/4 = 39` — сумма энергий поддиапазонов. -/
theorem demo_energy_four_bands :
    energyMat (LL (haarStep2D demoMat)) + energyMat (LH (haarStep2D demoMat))
      + energyMat (HL (haarStep2D demoMat)) + energyMat (HH (haarStep2D demoMat)) = 39 := by
  rw [demo_band_LL, demo_band_LH, demo_band_HL, demo_band_HH]
  norm_num

/-- ⭐ Витрина: точный roundtrip `!![3,1;2,5]` — обратный 2D-шаг восстанавливает матрицу. -/
theorem demo_roundtrip : haarUnstep2D (haarStep2D demoMat) = demoMat :=
  haarUnstep2D_haarStep2D demoMat

/-- ⭐ Витрина: roundtrip в обратном порядке. -/
theorem demo_roundtrip_rev : haarStep2D (haarUnstep2D demoMat) = demoMat :=
  haarStep2D_haarUnstep2D demoMat

/-- ⭐ Витрина: клетка `(0,0)` восстанавливается точно: `3` (счёт «в лоб», norm_num). -/
theorem demo_roundtrip_value_00 : haarUnstep2D (haarStep2D demoMat) (0, 0) (0, 0) = 3 := by
  simp only [haarUnstep2D, haarUnstepRow, haarUnstepCol,
    haarUnstep_apply_zero, demo_step2D_00_00, demo_step2D_00_01,
    demo_step2D_01_00, demo_step2D_01_01]
  rw [add_div_sqrt_two]
  norm_num

/-- ⭐ Витрина: клетка `(0,1)(0,1)` восстанавливается точно: `5` (счёт «в лоб», norm_num). -/
theorem demo_roundtrip_value_11 : haarUnstep2D (haarStep2D demoMat) (0, 1) (0, 1) = 5 := by
  simp only [haarUnstep2D, haarUnstepRow, haarUnstepCol,
    haarUnstep_apply_one, demo_step2D_00_00, demo_step2D_00_01,
    demo_step2D_01_00, demo_step2D_01_01]
  rw [sub_div_sqrt_two]
  norm_num

end

end Wavelet2D
