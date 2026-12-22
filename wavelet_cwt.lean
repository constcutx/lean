/-
  wavelet_cwt.lean — machine-checked формализация НЕПРЕРЫВНОГО ВЕЙВЛЕТ-ПРЕОБРАЗОВАНИЯ
  (CWT) с вейвлетом Хаара (namespace `WaveletCWT`, Lean 4 / mathlib).

  КОНТЕКСТ ПРОЕКТА (зачем это здесь):
  * ath/lean/wavelet_transform.lean (модуль `WaveletTransform`): вейвлет Хаара psi на ℝ;
    ортонормальность (∫ psi = 0, ∫ psi² = 1, ∫ phi·psi = 0); дискретная пирамида Хаара;
    мост «грубейшая деталь Хаара = X_{T/2}» (Миди, theorems.md §IV, phy.md P32).
  * Настоящий файл — НЕПРЕРЫВНЫЙ аналог того же банка: CWT `cwt f a b = ∫ f(t) ψ((t−b)/a)`
    («деталь масштаба `a` в окрестности точки `b`»), его главные свойства (ковариантность
    относительно сдвига и масштаба) и точные витрины для ядра Хаара.

  СОДЕРЖАНИЕ ФАЙЛА:
  §1 определение `cwt` (ядро — `WaveletTransform.psi`), развёртка определения;
  §2 ковариантность: `cwt_translate` (сдвиг) и `cwt_dilate` (масштаб) — ГЛАВНЫЕ теоремы;
  §3 явные значения для Хаара: `cwt psi 1 0 = 1`, `cwt psi 1 1 = 0`,
     `cwt psi 1 (1/2) = −1/2`, `cwt psi 2 0 = 0`; нулевое среднее `cwt (const c) a b = 0`
     и ортогональность `cwt φ 1 0 = 0`; витрины применения `cwt_translate`/`cwt_dilate`;
  §4 уровневые вейвлеты `psi10`, `psi11` (ортонормальность: `∫ psi10² = ∫ psi11² = 1`,
     `∫ psi10·psi11 = 0`) и обращение в нуль `cwt psi a b = 0` при неперекрывающихся
     носителях (в частности, `cwt psi 1 b = 0` при `|b| ≥ 1`).

  Идейная опора (mathlib): инвариантность меры Лебега относительно сдвига
  (`integral_add_right_eq_self`, `integral_sub_right_eq_self`) и её однородность
  (`Measure.integral_comp_div`, `Measure.integral_comp_mul_left`), а также
  `integral_indicator_const` + `Real.volume_real_Ico_of_le` для явных интегралов.

  Запрещённых конструкций (заглушек, дополнительных аксиом, небезопасного кода) нет.
-/
import Mathlib
import wavelet_transform

open MeasureTheory

namespace WaveletCWT

/-! ## §1. Непрерывное вейвлет-преобразование (CWT) -/

/-- Непрерывное вейвлет-преобразование с ядром Хаара:
`cwt f a b = ∫ t, f t · ψ((t − b)/a)`.
Здесь `a` — масштаб (по смыслу `a ≠ 0`; при `a = 0` деление в Lean даёт `0`, и аргумент
ядра равен `0`), `b` — сдвиг (центр окна). Именно так устроен CWT в анализе сигналов;
нормировочный множитель `1/√a` восстановительной формулы на ковариантность не влияет
(см. §2). -/
noncomputable def cwt (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t, f t * WaveletTransform.psi ((t - b) / a)

/-- Развёртка определения `cwt` (rfl-уравнение; удобно для `rw`). -/
theorem cwt_apply (f : ℝ → ℝ) (a b : ℝ) :
    cwt f a b = ∫ t, f t * WaveletTransform.psi ((t - b) / a) := rfl

/-! ## §2. Ковариантность CWT (главные теоремы) -/

/-- ⭐ **Ковариантность сдвига.** Сдвиг сигнала на `c` сдвигает CWT по параметру положения:
`cwt (fun t ↦ f (t − c)) a b = cwt f a (b − c)`.
Доказательство — подстановка `s = t − c`: мера Лебега инвариантна относительно сдвига
(`integral_add_right_eq_self` в mathlib). Никаких гипотез интегрируемости не нужно:
интеграл Бохнера продолжен нулём на неинтегрируемые функции. -/
theorem cwt_translate (f : ℝ → ℝ) (c a b : ℝ) :
    cwt (fun t => f (t - c)) a b = cwt f a (b - c) := by
  rw [cwt_apply, cwt_apply]
  calc (∫ t, f (t - c) * WaveletTransform.psi ((t - b) / a))
      = ∫ t, f (t + c - c) * WaveletTransform.psi ((t + c - b) / a) :=
        (integral_add_right_eq_self
          (fun y => f (y - c) * WaveletTransform.psi ((y - b) / a)) c).symm
    _ = ∫ t, f t * WaveletTransform.psi ((t - (b - c)) / a) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [show t + c - c = t by ring, show t + c - b = t - (b - c) by ring]

/-- ⭐ **Ковариантность масштаба (дилатации).** Растяжение сигнала в `c > 0` раз умножает
CWT на `c` и одинаково масштабирует параметры `a`, `b`:
`cwt (fun t ↦ f (t/c)) a b = c · cwt f (a/c) (b/c)`.
Доказательство — подстановка `t = c·u`; в mathlib это `Measure.integral_comp_div`
(`∫ x, g (x/a) = |a| • ∫ y, g y`). Множитель `c` — это `|c|`, т.е. якобиан одномерной
замены: растянули сигнал — «окно» вейвлета попало в те же времена. -/
theorem cwt_dilate (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    cwt (fun t => f (t / c)) a b = c * cwt f (a / c) (b / c) := by
  have hc0 : c ≠ 0 := hc.ne'
  rw [cwt_apply, cwt_apply]
  calc (∫ t, f (t / c) * WaveletTransform.psi ((t - b) / a))
      = ∫ t, (fun u => f u * WaveletTransform.psi ((c * u - b) / a)) (t / c) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [mul_div_cancel₀ t hc0]
    _ = |c| • ∫ u, f u * WaveletTransform.psi ((c * u - b) / a) :=
        Measure.integral_comp_div (fun u => f u * WaveletTransform.psi ((c * u - b) / a)) c
    _ = c * ∫ u, f u * WaveletTransform.psi ((u - b / c) / (a / c)) := by
        rw [abs_of_pos hc, smul_eq_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards with u
        rw [show (c * u - b) / a = (u - b / c) / (a / c) by
          by_cases ha : a = 0
          · simp [ha]
          · field_simp]
    _ = c * cwt f (a / c) (b / c) := by rw [cwt_apply]

/-! ## §3. Явные значения для вейвлета Хаара -/

/-- ⭐ Витрина: автокорреляция вейвлета `cwt ψ 1 0 = ∫ ψ² = 1` — нормировка вейвлета
(при `a = 1`, `b = 0` ядро совпадает с `ψ`). -/
theorem cwt_psi_self : cwt WaveletTransform.psi 1 0 = 1 := by
  rw [cwt_apply]
  rw [show (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi ((t - 0) / 1))
      = ∫ t : ℝ, (WaveletTransform.psi t) ^ 2 from by
    apply integral_congr_ae
    filter_upwards with t
    rw [show (t - 0) / 1 = t by ring, sq]]
  exact WaveletTransform.integral_psi_sq

/-- Витрина: `cwt ψ 1 1 = 0` — носители `ψ` (это `[0, 1)`) и `ψ(· − 1)` (это `[1, 2)`)
не пересекаются, произведение тождественно нулевое. -/
theorem cwt_psi_shift_one : cwt WaveletTransform.psi 1 1 = 0 := by
  rw [cwt_apply]
  have hzero : ∀ t : ℝ,
      WaveletTransform.psi t * WaveletTransform.psi ((t - 1) / 1) = 0 := by
    intro t
    rw [div_one]
    by_cases h : t ∈ Set.Ico 0 1
    · have h2 : t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1, h.2]
      rw [WaveletTransform.psi_eq_zero_of_notMem h2, mul_zero]
    · rw [WaveletTransform.psi_eq_zero_of_notMem h, zero_mul]
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi ((t - 1) / 1))
      = ∫ _ : ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with t
        exact hzero t
    _ = 0 := by simp

/-- Точечный ключ к `cwt_psi_shift_half`: `ψ t · ψ(t − 1/2)` — это (с точностью до знака)
индикатор `[1/2, 1)`: произведение равно `−1` там, где `ψ(t) = −1`, а `ψ(t − 1/2) = 1`,
и нулю во всех остальных случаях (разбор пяти зон — `t < 0`, `[0,1/2)`, `[1/2,1)`,
`[1,3/2)`, `t ≥ 3/2`). -/
theorem psi_mul_psi_sub_half (t : ℝ) :
    WaveletTransform.psi t * WaveletTransform.psi (t - 1 / 2)
      = -((Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) t) := by
  rcases lt_or_ge t 0 with h | h
  · have h0 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1]
    have hh : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [hc.1]
    rw [WaveletTransform.psi_eq_zero_of_notMem h0, Set.indicator_of_notMem hh]
    ring
  rcases lt_or_ge t (1 / 2) with h2 | h2
  · have ht : t ∈ Set.Ico 0 (1 / 2) := ⟨h, h2⟩
    have hh : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [hc.1, h2]
    have hhalf : t - 1 / 2 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1, h2]
    rw [WaveletTransform.psi_eq_one_of_mem ht, WaveletTransform.psi_eq_zero_of_notMem hhalf,
      Set.indicator_of_notMem hh]
    ring
  rcases lt_or_ge t 1 with h3 | h3
  · have ht : t ∈ Set.Ico (1 / 2) 1 := ⟨h2, h3⟩
    have hhalf : t - 1 / 2 ∈ Set.Ico 0 (1 / 2) := ⟨by linarith, by linarith⟩
    rw [WaveletTransform.psi_eq_neg_one_of_mem ht, WaveletTransform.psi_eq_one_of_mem hhalf,
      Set.indicator_of_mem ht]
    norm_num
  · have h0 : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2, h3]
    have hh : t ∉ Set.Ico (1 / 2) 1 := fun hc => by linarith [hc.2, h3]
    rw [WaveletTransform.psi_eq_zero_of_notMem h0, Set.indicator_of_notMem hh]
    ring

/-- ⭐ Витрина: `cwt ψ 1 (1/2) = −1/2`. Сдвинутое на полшага ядро перекрывается с `ψ`
на `[1/2, 1)`, где `ψ(t) = −1`, а `ψ(t − 1/2) = +1`; вне — ноль. Это ровно
`−∫ 1_{[1/2,1)} = −(1/2)` — «полуцелая» деталь Хаара (ср. `haarD` в `WaveletTransform`). -/
theorem cwt_psi_shift_half : cwt WaveletTransform.psi 1 (1 / 2) = -1 / 2 := by
  rw [cwt_apply]
  have hpt : ∀ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi ((t - 1 / 2) / 1)
      = -((Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) t) := by
    intro t
    rw [div_one]
    exact psi_mul_psi_sub_half t
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi ((t - 1 / 2) / 1))
      = ∫ t : ℝ, -((Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) t) := by
        apply integral_congr_ae
        filter_upwards with t
        exact hpt t
    _ = -1 / 2 := by
        rw [integral_neg, integral_indicator_const (1 : ℝ) measurableSet_Ico,
          Real.volume_real_Ico_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), smul_eq_mul]
        norm_num

/-- Точечный ключ к `cwt_psi_dilate_two`: `ψ t · ψ(t/2) = ψ t`, поскольку при `t ∈ [0,1)`
имеем `t/2 ∈ [0, 1/2)`, где `ψ = 1`, а вне `[0,1)` левая часть нулевая. -/
theorem psi_mul_psi_div_two (t : ℝ) :
    WaveletTransform.psi t * WaveletTransform.psi (t / 2) = WaveletTransform.psi t := by
  by_cases h : t ∈ Set.Ico 0 1
  · have hhalf : t / 2 ∈ Set.Ico 0 (1 / 2) := ⟨by linarith [h.1], by linarith [h.2]⟩
    rcases lt_or_ge t (1 / 2) with h2 | h2
    · rw [WaveletTransform.psi_eq_one_of_mem ⟨h.1, h2⟩,
        WaveletTransform.psi_eq_one_of_mem hhalf]
      ring
    · rw [WaveletTransform.psi_eq_neg_one_of_mem ⟨h2, h.2⟩,
        WaveletTransform.psi_eq_one_of_mem hhalf]
      ring
  · rw [WaveletTransform.psi_eq_zero_of_notMem h, zero_mul]

/-- Витрина: `cwt ψ 2 0 = 0` — деталь масштаба 2 «не видит» сам вейвлет: на `[0,1/2)`
произведение `ψ(t)·ψ(t/2) = 1`, на `[1/2,1)` равно `−1`, вне `[0,1)` — ноль; сумма
(интеграл) нулевая. -/
theorem cwt_psi_dilate_two : cwt WaveletTransform.psi 2 0 = 0 := by
  rw [cwt_apply]
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi ((t - 0) / 2))
      = ∫ t : ℝ, WaveletTransform.psi t := by
        apply integral_congr_ae
        filter_upwards with t
        rw [sub_zero]
        exact psi_mul_psi_div_two t
    _ = 0 := WaveletTransform.integral_psi

/-- Витрина ортогональности: CWT «усредняющего плеча» `φ` на масштабе 1 равно
`∫ φ · ψ = 0` — масштабирующая функция и вейвлет ортогональны
(`WaveletTransform.integral_phi_mul_psi`), ядро CWT их «не видит». -/
theorem cwt_phi_kernel : cwt WaveletTransform.phi 1 0 = 0 := by
  rw [cwt_apply]
  rw [show (∫ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi ((t - 0) / 1))
      = ∫ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi t from by
    apply integral_congr_ae
    filter_upwards with t
    rw [show (t - 0) / 1 = t by ring]]
  exact WaveletTransform.integral_phi_mul_psi

/-- ⭐ **Нулевое среднее.** CWT постоянной функции равен нулю: `cwt (const c) a b = 0`
(вейвлет «не видит» постоянную составляющую — после замены `t = a·u + b` это `∫ ψ = 0`).
Формулировка без гипотез: при `a = 0` обе части дают `0`. -/
theorem cwt_const (c a b : ℝ) : cwt (fun _ => c) a b = 0 := by
  rw [cwt_apply]
  have hpt : ∀ t : ℝ, (fun _ : ℝ => c) t * WaveletTransform.psi ((t - b) / a)
      = c * (fun u => WaveletTransform.psi (u - b / a)) (t / a) := by
    intro t
    rw [sub_div]
  calc (∫ t : ℝ, (fun _ : ℝ => c) t * WaveletTransform.psi ((t - b) / a))
      = ∫ t : ℝ, c * (fun u => WaveletTransform.psi (u - b / a)) (t / a) := by
        apply integral_congr_ae
        filter_upwards with t
        exact hpt t
    _ = c * ∫ t : ℝ, (fun u => WaveletTransform.psi (u - b / a)) (t / a) :=
        integral_const_mul c _
    _ = c * (|a| • ∫ u : ℝ, WaveletTransform.psi (u - b / a)) := by
        exact congrArg (fun z => c * z)
          (Measure.integral_comp_div (fun u => WaveletTransform.psi (u - b / a)) a)
    _ = c * (|a| • ∫ u : ℝ, WaveletTransform.psi u) := by
        rw [integral_sub_right_eq_self (fun u => WaveletTransform.psi u) (b / a)]
    _ = 0 := by rw [WaveletTransform.integral_psi, smul_zero, mul_zero]

/-- Витрина нулевого среднего: `cwt (const 1) a b = 0` для всех `a`, `b`. -/
theorem cwt_const_one (a b : ℝ) : cwt (fun _ => (1 : ℝ)) a b = 0 := cwt_const 1 a b

/-- Витрина ковариантности сдвига (использование `cwt_translate`): сдвиг самого вейвлета
на `1/2` при масштабе 1 даёт ту же «полуцелую деталь» `−1/2`, что и `cwt ψ 1 (1/2)`. -/
theorem cwt_translate_psi_demo :
    cwt (fun t => WaveletTransform.psi (t - 1 / 2)) 1 1 = -1 / 2 := by
  rw [cwt_translate WaveletTransform.psi (1 / 2) 1 1]
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h]
  exact cwt_psi_shift_half

/-- Витрина ковариантности масштаба (использование `cwt_dilate`): растянутый вдвое вейвлет
при масштабе 2 даёт `2 · ∫ ψ² = 2` (множитель `c = 2` — якобиан замены). -/
theorem cwt_dilate_psi_demo :
    cwt (fun t => WaveletTransform.psi (t / 2)) 2 0 = 2 := by
  have h := cwt_dilate WaveletTransform.psi (show (0 : ℝ) < 2 by norm_num) (2 : ℝ) 0
  simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), zero_div, cwt_psi_self, mul_one] at h
  exact h

/-! ## §4. Уровневые вейвлеты и разнесённые носители -/

/-- Уровневый вейвлет «10» (масштаб 2, сдвиг 0) с нормировкой `√2`. -/
noncomputable def psi10 (t : ℝ) : ℝ := Real.sqrt 2 * WaveletTransform.psi (2 * t)

/-- Уровневый вейвлет «11» (масштаб 2, сдвиг 1) с нормировкой `√2`. -/
noncomputable def psi11 (t : ℝ) : ℝ := Real.sqrt 2 * WaveletTransform.psi (2 * t - 1)

/-- Точечно: `psi10 t ² = 2 · 1_{[0,1/2)}` (подстановка `t ↝ 2t` в `ψ² = 1_{[0,1)}`). -/
theorem psi10_sq (t : ℝ) :
    (psi10 t) ^ 2 = 2 * (Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) t := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases h : t ∈ Set.Ico 0 (1 / 2)
  · have h2t : 2 * t ∈ Set.Ico 0 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [psi10, mul_pow, h2, WaveletTransform.psi_sq, Set.indicator_of_mem h2t,
      Set.indicator_of_mem h]
  · have h2t : 2 * t ∉ Set.Ico 0 1 := fun hc => h ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [psi10, mul_pow, h2, WaveletTransform.psi_sq, Set.indicator_of_notMem h2t,
      Set.indicator_of_notMem h]

/-- Точечно: `psi11 t ² = 2 · 1_{[1/2,1)}`. -/
theorem psi11_sq (t : ℝ) :
    (psi11 t) ^ 2 = 2 * (Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) t := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases h : t ∈ Set.Ico (1 / 2) 1
  · have h2t : 2 * t - 1 ∈ Set.Ico 0 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [psi11, mul_pow, h2, WaveletTransform.psi_sq, Set.indicator_of_mem h2t,
      Set.indicator_of_mem h]
  · have h2t : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => h ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [psi11, mul_pow, h2, WaveletTransform.psi_sq, Set.indicator_of_notMem h2t,
      Set.indicator_of_notMem h]

/-- ⭐ Ортонормальность уровневого вейвлета: `∫ psi10² = 1`
(нормировка `√2` при ширине носителя `1/2`). -/
theorem integral_psi10_sq : ∫ t : ℝ, (psi10 t) ^ 2 = 1 := by
  calc (∫ t : ℝ, (psi10 t) ^ 2)
      = ∫ t : ℝ, (2 : ℝ) * (Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) t := by
        apply integral_congr_ae
        filter_upwards with t
        exact psi10_sq t
    _ = 2 * ∫ t : ℝ, (Set.Ico 0 (1 / 2)).indicator (fun _ => (1 : ℝ)) t :=
        integral_const_mul 2 _
    _ = 1 := by
        rw [integral_indicator_const (1 : ℝ) measurableSet_Ico,
          Real.volume_real_Ico_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
        norm_num

/-- ⭐ Ортонормальность уровневого вейвлета: `∫ psi11² = 1`. -/
theorem integral_psi11_sq : ∫ t : ℝ, (psi11 t) ^ 2 = 1 := by
  calc (∫ t : ℝ, (psi11 t) ^ 2)
      = ∫ t : ℝ, (2 : ℝ) * (Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) t := by
        apply integral_congr_ae
        filter_upwards with t
        exact psi11_sq t
    _ = 2 * ∫ t : ℝ, (Set.Ico (1 / 2) 1).indicator (fun _ => (1 : ℝ)) t :=
        integral_const_mul 2 _
    _ = 1 := by
        rw [integral_indicator_const (1 : ℝ) measurableSet_Ico,
          Real.volume_real_Ico_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), smul_eq_mul]
        norm_num

/-- Точечная ортогональность уровневых вейвлетов: `psi10 t · psi11 t = 0` — носители
`[0, 1/2)` и `[1/2, 1)` не пересекаются. -/
theorem psi10_mul_psi11 (t : ℝ) : psi10 t * psi11 t = 0 := by
  by_cases h : 2 * t ∈ Set.Ico 0 1
  · have h1 : 2 * t - 1 ∉ Set.Ico 0 1 := fun hc => by linarith [hc.1, h.2]
    rw [psi10, psi11, WaveletTransform.psi_eq_zero_of_notMem h1]
    ring
  · rw [psi10, psi11, WaveletTransform.psi_eq_zero_of_notMem h]
    ring

/-- ⭐ Ортогональность уровневых вейвлетов: `∫ psi10 · psi11 = 0`. -/
theorem integral_psi10_mul_psi11 : ∫ t : ℝ, psi10 t * psi11 t = 0 := by
  calc (∫ t : ℝ, psi10 t * psi11 t)
      = ∫ _ : ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with t
        exact psi10_mul_psi11 t
    _ = 0 := by simp

/-- Точечно: при `|b| ≥ 1` произведение `ψ t · ψ(t − b)` равно нулю — сдвинутый носитель
`[b, b+1)` не пересекается с `[0, 1)`. -/
theorem psi_mul_psi_shift_zero {b : ℝ} (hb : 1 ≤ |b|) (t : ℝ) :
    WaveletTransform.psi t * WaveletTransform.psi (t - b) = 0 := by
  by_cases h : t ∈ Set.Ico 0 1
  · have hnb : t - b ∉ Set.Ico 0 1 := by
      rcases le_total 0 b with hb0 | hb0
      · have hb1 : 1 ≤ b := by rwa [abs_of_nonneg hb0] at hb
        intro hc
        linarith [hc.1, h.2, hb1]
      · have hb1 : b ≤ -1 := by
          have hb' : 1 ≤ -b := by rwa [abs_of_nonpos hb0] at hb
          linarith
        intro hc
        linarith [hc.2, h.1, hb1]
    rw [WaveletTransform.psi_eq_zero_of_notMem hnb, mul_zero]
  · rw [WaveletTransform.psi_eq_zero_of_notMem h, zero_mul]

/-- ⭐ Обобщение витрины `cwt ψ 1 1 = 0`: при `|b| ≥ 1` носители не перекрываются, поэтому
`cwt ψ 1 b = 0` (сдвиг на целый период или больше, в любую сторону). -/
theorem cwt_psi_shift_ge_one {b : ℝ} (hb : 1 ≤ |b|) : cwt WaveletTransform.psi 1 b = 0 := by
  rw [cwt_apply]
  simp only [div_one]
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi (t - b))
      = ∫ _ : ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with t
        exact psi_mul_psi_shift_zero hb t
    _ = 0 := by simp

/-- Точечно: если окно `[b, b + a)` (при `a > 0`) не пересекается с носителем `[0, 1)`,
а именно `b ≥ 1` или `b ≤ −a`, то `ψ t · ψ((t − b)/a) = 0`. -/
theorem psi_mul_psi_shift_scale_zero {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b ∨ b ≤ -a) (t : ℝ) :
    WaveletTransform.psi t * WaveletTransform.psi ((t - b) / a) = 0 := by
  by_cases h : t ∈ Set.Ico 0 1
  · have hnb : (t - b) / a ∉ Set.Ico 0 1 := by
      rcases hb with hb1 | hb2
      · have hlt : (t - b) / a < 0 := div_neg_of_neg_of_pos (by linarith [h.2, hb1]) ha
        intro hc
        linarith [hc.1, hlt]
      · have hgt : 1 ≤ (t - b) / a := by
          rw [le_div_iff₀ ha]
          linarith [h.1, hb2]
        intro hc
        linarith [hc.2, hgt]
    rw [WaveletTransform.psi_eq_zero_of_notMem hnb, mul_zero]
  · rw [WaveletTransform.psi_eq_zero_of_notMem h, zero_mul]

/-- ⭐ Обобщение `cwt_psi_shift_ge_one` на произвольный масштаб: если при `a > 0` окно
`[b, b + a)` не пересекает носитель вейвлета `[0, 1)` (`b ≥ 1` или `b ≤ −a`), то
`cwt ψ a b = 0`. При `a = 1` это в точности `cwt ψ 1 b = 0` для `|b| ≥ 1`. -/
theorem cwt_psi_shift_scale {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b ∨ b ≤ -a) :
    cwt WaveletTransform.psi a b = 0 := by
  rw [cwt_apply]
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi ((t - b) / a))
      = ∫ _ : ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with t
        exact psi_mul_psi_shift_scale_zero ha hb t
    _ = 0 := by simp

end WaveletCWT
