/-
  wavelet_cwt_phi.lean — ЗАМЫКАНИЕ CWT-ВИТРИН: ПОЛНАЯ «ПИЛА» ∫ φ(t)·ψ(t−b) dt
  для вейвлета Хаара (`WaveletCWTPhi`, Lean 4 / mathlib).

  КОНТЕКСТ ПРОЕКТА (зачем это здесь):
  * ath/lean/wavelet_transform.lean (`WaveletTransform`): функции Хаара phi (индикатор
    [0,1)) и psi (+1 на [0,1/2), −1 на [1/2,1)), ортонормальность ∫phi=∫psi·phi=0,
    ∫psi²=1, Хаар-пирамида и мост «грубейшая деталь = знакопеременная сумма цифр».
  * ath/lean/wavelet_cwt.lean (`WaveletCWT`): непрерывное вейвлет-преобразование
    `cwt f a b = ∫ f(t)·ψ((t−b)/a)`, его ковариантность (сдвиг, масштаб), витрины для
    ядра Хаара и уже доказанное `cwt_phi_kernel : cwt φ 1 0 = 0` (ортогональность φ ⊥ ψ).

  НАСТОЯЩИЙ ФАЙЛ замыкает серию витрин: CWT самого масштабирующего плеча φ по ядру ψ.
  Так как ψ(t−b) = 1_{[b, b+1/2)}(t) − 1_{[b+1/2, b+1)}(t), а φ = 1_{[0,1)}, произведение
  есть разность двух индикаторов, и интеграл — кусочно-линейная «пила» (sawtooth):

      cwt φ 1 b = b          при −1/2 ≤ b ≤ 1/2   (`cwt_phi_mid`),
      cwt φ 1 b = 1 − b      при  1/2 ≤ b ≤ 1     (`cwt_phi_right`),
      cwt φ 1 b = −(b + 1)   при −1 ≤ b ≤ −1/2    (`cwt_phi_left`),
      cwt φ 1 b = 0          при |b| ≥ 1          (`cwt_phi_far`).

  СОДЕРЖАНИЕ:
  §1 точечный ключ `phi_mul_psi_sub` (произведение φ·ψ(·−b) через индикаторы, без гипотез);
  §2 три ветви пилы и её носитель;
  §3 стыки b = ±1/2 и b = ±1 (непротиворечивость ветвей);
  §4 витрины: четверти, единица, ноль (согласие с `WaveletCWT.cwt_phi_kernel`);
  §5 сводная формула `cwt_phi_sawtooth_of_abs_le_one`.

  Идейная опора (mathlib): перенос индикатора при сдвиге аргумента, произведение
  индикаторов как индикатор пересечения (`Set.Ico_inter_Ico`), `integral_indicator_const`
  и `Real.volume_real_Ico_of_le` для явного взятия меры (как в wavelet_cwt.lean).

  Запрещённых конструкций (заглушек, дополнительных аксиом, небезопасного кода) нет.
-/
import Mathlib
import wavelet_transform
import wavelet_cwt

open MeasureTheory

namespace WaveletCWTPhi

open WaveletCWT

/-! ## §1. Точечный ключ: φ(t)·ψ(t − b) через индикаторы -/

/-- **Точечный ключ ко всей пиле.** Произведение масштабирующего плеча на сдвинутое ядро
равно разности индикаторов двух полуинтервалов:
`φ(t)·ψ(t−b) = 1_{[max 0 b, min 1 (b+1/2))}(t) − 1_{[max 0 (b+1/2), min 1 (b+1))}(t)`.
Первый интервал — это `[0,1) ∩ [b, b+1/2)`, второй — `[0,1) ∩ [b+1/2, b+1)`.
Формула верна для всех `b` и `t`; конкретные ветви пилы получаются подстановкой гипотез
о `b` и вычислением меры каждого из двух интервалов. -/
theorem phi_mul_psi_sub (t b : ℝ) :
    WaveletTransform.phi t * WaveletTransform.psi (t - b) =
      (Set.Ico (max 0 b) (min 1 (b + 1 / 2))).indicator (fun _ => (1 : ℝ)) t
        - (Set.Ico (max 0 (b + 1 / 2)) (min 1 (b + 1))).indicator
            (fun _ => (1 : ℝ)) t := by
  -- перенос индикатора при сдвиге аргумента: `t − b ∈ [c, d) ↔ t ∈ [b + c, b + d)`
  have htrans : ∀ c d : ℝ,
      (Set.Ico c d).indicator (fun _ => (1 : ℝ)) (t - b)
        = (Set.Ico (b + c) (b + d)).indicator (fun _ => (1 : ℝ)) t := by
    intro c d
    by_cases h : t - b ∈ Set.Ico c d
    · have ht : t ∈ Set.Ico (b + c) (b + d) :=
        ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun hc => h ⟨by linarith [hc.1], by linarith [hc.2]⟩)]
  -- произведение `1_{[0,1)}` на индикатор множества `s` есть индикатор пересечения
  have hmul : ∀ s : Set ℝ,
      (Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) t * s.indicator (fun _ => (1 : ℝ)) t
        = (Set.Ico 0 1 ∩ s).indicator (fun _ => (1 : ℝ)) t := by
    intro s
    by_cases h : t ∈ Set.Ico 0 1
    · rw [Set.indicator_of_mem h, one_mul]
      by_cases hs : t ∈ s
      · have hmem : t ∈ Set.Ico 0 1 ∩ s := ⟨h, hs⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun hc => hs hc.2)]
    · rw [Set.indicator_of_notMem h, zero_mul,
        Set.indicator_of_notMem (fun hc => h hc.1)]
  unfold WaveletTransform.phi WaveletTransform.psi
  rw [mul_sub, htrans 0 (1 / 2), htrans (1 / 2) 1]
  simp only [add_zero]
  rw [hmul (Set.Ico b (b + 1 / 2)), hmul (Set.Ico (b + 1 / 2) (b + 1))]
  simp only [Set.Ico_inter_Ico]

/-! ## §2. Пила: три ветви и носитель -/

/-- ⭐ **Средняя ветвь пилы.** `cwt φ 1 b = b` при `−1/2 ≤ b ≤ 1/2`. Произведение
`φ(t)·ψ(t−b)` равно `1_{[b, b+1/2)} − 1_{[b+1/2, 1)}` (подслучай `b ≥ 0`) либо
`1_{[0, b+1/2)} − 1_{[b+1/2, b+1)}` (подслучай `b ≤ 0`); в обоих случаях длины интервалов
дают `1/2` и `1/2 − b`, то есть интеграл равен `b`. При `b = 0` это согласуется с
`WaveletCWT.cwt_phi_kernel` (ортогональность φ ⊥ ψ). -/
theorem cwt_phi_mid {b : ℝ} (hb0 : -(1 / 2) ≤ b) (hb : b ≤ 1 / 2) :
    cwt WaveletTransform.phi 1 b = b := by
  rw [cwt_apply]
  simp only [div_one]
  have hpt : ∀ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi (t - b)
      = (Set.Ico (max 0 b) (b + 1 / 2)).indicator (fun _ => (1 : ℝ)) t
        - (Set.Ico (b + 1 / 2) (min 1 (b + 1))).indicator (fun _ => (1 : ℝ)) t := by
    intro t
    rw [phi_mul_psi_sub t b,
      min_eq_right (show b + 1 / 2 ≤ (1 : ℝ) by linarith),
      max_eq_right (show (0 : ℝ) ≤ b + 1 / 2 by linarith)]
  calc (∫ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi (t - b))
      = ∫ t : ℝ, ((Set.Ico (max 0 b) (b + 1 / 2)).indicator (fun _ => (1 : ℝ)) t
          - (Set.Ico (b + 1 / 2) (min 1 (b + 1))).indicator (fun _ => (1 : ℝ)) t) := by
        apply integral_congr_ae
        filter_upwards with t
        exact hpt t
    _ = b := by
        rw [integral_sub (WaveletTransform.integrable_indicator_Ico (max 0 b) (b + 1 / 2))
              (WaveletTransform.integrable_indicator_Ico (b + 1 / 2) (min 1 (b + 1))),
          integral_indicator_const (1 : ℝ) measurableSet_Ico,
          integral_indicator_const (1 : ℝ) measurableSet_Ico,
          Real.volume_real_Ico_of_le (show max 0 b ≤ b + 1 / 2 by
            exact max_le (by linarith) (by linarith)),
          Real.volume_real_Ico_of_le (show b + 1 / 2 ≤ min 1 (b + 1) by
            exact le_min (by linarith) (by linarith)),
          smul_eq_mul, smul_eq_mul]
        rcases le_total 0 b with hbpos | hbneg
        · rw [max_eq_right hbpos, min_eq_left (show (1 : ℝ) ≤ b + 1 by linarith)]
          ring
        · rw [max_eq_left hbneg, min_eq_right (show b + 1 ≤ (1 : ℝ) by linarith)]
          ring

/-- ⭐ **Правая ветвь пилы.** `cwt φ 1 b = 1 − b` при `1/2 ≤ b ≤ 1`. При таких `b` имеем
`b + 1/2 ≥ 1`, поэтому отрицательная часть носителя ядра (`[b+1/2, b+1)`) не пересекает
`[0,1)` и произведение равно `1_{[b, 1)}`; интеграл последнего равен `1 − b`. -/
theorem cwt_phi_right {b : ℝ} (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1) :
    cwt WaveletTransform.phi 1 b = 1 - b := by
  rw [cwt_apply]
  simp only [div_one]
  have hpt : ∀ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi (t - b)
      = (Set.Ico b 1).indicator (fun _ => (1 : ℝ)) t := by
    intro t
    rw [phi_mul_psi_sub t b,
      min_eq_left (show (1 : ℝ) ≤ b + 1 / 2 by linarith),
      max_eq_right (show (0 : ℝ) ≤ b by linarith),
      max_eq_right (show (0 : ℝ) ≤ b + 1 / 2 by linarith),
      min_eq_left (show (1 : ℝ) ≤ b + 1 by linarith),
      Set.indicator_of_notMem (show t ∉ Set.Ico (b + 1 / 2) 1 from
        fun hc => by linarith [hc.1, hc.2])]
    ring
  calc (∫ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi (t - b))
      = ∫ t : ℝ, (Set.Ico b 1).indicator (fun _ => (1 : ℝ)) t := by
        apply integral_congr_ae
        filter_upwards with t
        exact hpt t
    _ = 1 - b := by
        rw [integral_indicator_const (1 : ℝ) measurableSet_Ico,
          Real.volume_real_Ico_of_le hb1, smul_eq_mul, mul_one]

/-- ⭐ **Левая ветвь пилы.** `cwt φ 1 b = −(b + 1)` при `−1 ≤ b ≤ −1/2`. При таких `b`
имеем `b + 1/2 ≤ 0`, поэтому положительная часть `[b, b+1/2)` не пересекает `[0,1)`,
и произведение равно `−1_{[0, b+1)}`; интеграл равен `−(b + 1)`. -/
theorem cwt_phi_left {b : ℝ} (hb : -(1) ≤ b) (hb2 : b ≤ -(1 / 2)) :
    cwt WaveletTransform.phi 1 b = -(b + 1) := by
  rw [cwt_apply]
  simp only [div_one]
  have hpt : ∀ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi (t - b)
      = -((Set.Ico 0 (b + 1)).indicator (fun _ => (1 : ℝ)) t) := by
    intro t
    rw [phi_mul_psi_sub t b,
      max_eq_left (show b ≤ (0 : ℝ) by linarith),
      min_eq_right (show b + 1 / 2 ≤ (1 : ℝ) by linarith),
      max_eq_left (show b + 1 / 2 ≤ (0 : ℝ) by linarith),
      min_eq_right (show b + 1 ≤ (1 : ℝ) by linarith),
      Set.indicator_of_notMem (show t ∉ Set.Ico 0 (b + 1 / 2) from
        fun hc => by linarith [hc.1, hc.2])]
    ring
  calc (∫ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi (t - b))
      = ∫ t : ℝ, -((Set.Ico 0 (b + 1)).indicator (fun _ => (1 : ℝ)) t) := by
        apply integral_congr_ae
        filter_upwards with t
        exact hpt t
    _ = -(b + 1) := by
        rw [integral_neg, integral_indicator_const (1 : ℝ) measurableSet_Ico,
          Real.volume_real_Ico_of_le (show (0 : ℝ) ≤ b + 1 by linarith),
          smul_eq_mul, mul_one, sub_zero]

/-- Точечно: при `|b| ≥ 1` произведение `φ t · ψ(t − b)` равно нулю — сдвинутый носитель
`[b, b + 1)` не пересекается с `[0, 1)`. -/
theorem phi_mul_psi_far_zero {b : ℝ} (hb : 1 ≤ |b|) (t : ℝ) :
    WaveletTransform.phi t * WaveletTransform.psi (t - b) = 0 := by
  by_cases ht : t ∈ Set.Ico 0 1
  · have hnb : t - b ∉ Set.Ico 0 1 := by
      rcases le_total 0 b with hb0 | hb0
      · have hb1 : 1 ≤ b := by rwa [abs_of_nonneg hb0] at hb
        intro hc
        linarith [hc.1, ht.2, hb1]
      · have hb1 : b ≤ -1 := by
          have hb' : 1 ≤ -b := by rwa [abs_of_nonpos hb0] at hb
          linarith
        intro hc
        linarith [hc.2, ht.1, hb1]
    rw [WaveletTransform.psi_eq_zero_of_notMem hnb, mul_zero]
  · rw [WaveletTransform.phi_eq_zero_of_notMem ht, zero_mul]

/-- ⭐ **Вне носителя.** При `|b| ≥ 1` окно `[b, b + 1)` не пересекается с носителем `φ`,
поэтому `cwt φ 1 b = 0`; это обобщение нулевых концов пилы (`b = ±1`) и аналог
`WaveletCWT.cwt_psi_shift_ge_one` для «усредняющего» плеча. -/
theorem cwt_phi_far {b : ℝ} (hb : 1 ≤ |b|) : cwt WaveletTransform.phi 1 b = 0 := by
  rw [cwt_apply]
  simp only [div_one]
  calc (∫ t : ℝ, WaveletTransform.phi t * WaveletTransform.psi (t - b))
      = ∫ _ : ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with t
        exact phi_mul_psi_far_zero hb t
    _ = 0 := by simp

/-! ## §3. Стыки ветвей: b = ±1/2 и b = ±1 -/

/-- Стык при `b = 1/2`: `cwt_phi_mid` (применим при `b ≤ 1/2`) и `cwt_phi_right`
(применим при `1/2 ≤ b`) дают одно и то же значение `1/2`. -/
theorem cwt_phi_at_half : cwt WaveletTransform.phi 1 (1 / 2) = 1 / 2 := by
  have h₁ := cwt_phi_mid (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := cwt_phi_right (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  linarith

/-- Стык при `b = −1/2`: `cwt_phi_mid` и `cwt_phi_left` дают `−1/2`. -/
theorem cwt_phi_at_neg_half : cwt WaveletTransform.phi 1 (-(1 / 2)) = -(1 / 2) := by
  have h₁ := cwt_phi_mid (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := cwt_phi_left (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
  linarith

/-- Стык при `b = 1`: `cwt_phi_right` и `cwt_phi_far` дают `0`. -/
theorem cwt_phi_at_one : cwt WaveletTransform.phi 1 1 = 0 := by
  have h₁ := cwt_phi_right (b := (1 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := cwt_phi_far (b := (1 : ℝ)) (by norm_num)
  linarith

/-- Стык при `b = −1`: `cwt_phi_left` и `cwt_phi_far` дают `0`. -/
theorem cwt_phi_at_neg_one : cwt WaveletTransform.phi 1 (-1) = 0 := by
  have h₁ := cwt_phi_left (b := (-1 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := cwt_phi_far (b := (-1 : ℝ)) (by norm_num)
  linarith

/-! ## §4. Витрины: четверти, единица, ноль -/

/-- Витрина: `cwt φ 1 (1/4) = 1/4` (средняя ветвь, `b` меньше полуширины). -/
theorem cwt_phi_shift_quarter : cwt WaveletTransform.phi 1 (1 / 4) = 1 / 4 :=
  cwt_phi_mid (b := (1 / 4 : ℝ)) (by norm_num) (by norm_num)

/-- Витрина: `cwt φ 1 (3/4) = 1/4` — правая ветвь `1 − b` при `b = 3/4`. -/
theorem cwt_phi_shift_three_quarter : cwt WaveletTransform.phi 1 (3 / 4) = 1 / 4 := by
  rw [cwt_phi_right (b := (3 / 4 : ℝ)) (by norm_num) (by norm_num)]
  norm_num

/-- Витрина: `cwt φ 1 (−1/4) = −1/4` (средняя ветвь, слева от нуля). -/
theorem cwt_phi_shift_neg_quarter : cwt WaveletTransform.phi 1 (-(1 / 4)) = -(1 / 4) :=
  cwt_phi_mid (b := -(1 / 4 : ℝ)) (by norm_num) (by norm_num)

/-- Витрина: `cwt φ 1 (−3/4) = −1/4` — левая ветвь `−(b + 1)` при `b = −3/4`. -/
theorem cwt_phi_shift_neg_three_quarter : cwt WaveletTransform.phi 1 (-(3 / 4)) = -(1 / 4) := by
  rw [cwt_phi_left (b := -(3 / 4 : ℝ)) (by norm_num) (by norm_num)]
  norm_num

/-- Витрина: `cwt φ 1 1 = 0` — правый конец носителя пилы (частный случай `cwt_phi_far`). -/
theorem cwt_phi_shift_one : cwt WaveletTransform.phi 1 1 = 0 :=
  cwt_phi_far (b := (1 : ℝ)) (by norm_num)

/-- Витрина: `cwt φ 1 0 = 0` — согласование с уже доказанным `WaveletCWT.cwt_phi_kernel`
(ортогональность `∫ φ·ψ = 0`); средняя ветвь при `b = 0` тоже даёт ноль. -/
theorem cwt_phi_self : cwt WaveletTransform.phi 1 0 = 0 :=
  WaveletCWT.cwt_phi_kernel

/-! ## §5. Сводная формула («пила» целиком) -/

/-- ⭐ **Полная пила.** При `|b| ≤ 1` значения CWT масштабирующего плеча склеиваются из трёх
ветвей: `−(b+1)` слева, `b` в середине, `1 − b` справа (в точках стыка `b = ±1/2` обе
соседние ветви дают одно и то же значение — см. §3). При `|b| ≥ 1` значение нулевое,
`cwt_phi_far`. -/
theorem cwt_phi_sawtooth_of_abs_le_one {b : ℝ} (hb : |b| ≤ 1) :
    cwt WaveletTransform.phi 1 b =
      if b ≤ -(1 / 2) then -(b + 1) else if b ≤ 1 / 2 then b else 1 - b := by
  have hb_low : -(1 : ℝ) ≤ b := neg_le_of_abs_le hb
  have hb_high : b ≤ (1 : ℝ) := le_of_abs_le hb
  rcases le_or_gt b (-(1 / 2)) with h | h
  · rw [ite_eq_left h, cwt_phi_left hb_low h]
  · rw [ite_eq_right (not_le.mpr h)]
    rcases le_or_gt b (1 / 2) with h2 | h2
    · rw [ite_eq_left h2, cwt_phi_mid (by linarith) h2]
    · rw [ite_eq_right (not_le.mpr h2), cwt_phi_right (le_of_lt h2) hb_high]

end WaveletCWTPhi
