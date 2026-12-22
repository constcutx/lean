/-
  wavelet_cwt_psi.lean — АВТОКОРРЕЛЯЦИЯ ВЕЙВЛЕТА ХААРА ψ·ψ: «тент с провалом»
  R(b) = cwt ψ 1 b = ∫ t, ψ(t)·ψ(t − b) dt (Lean 4 / mathlib, namespace `WaveletCWTPsi`).

  КОНТЕКСТ ПРОЕКТА (зачем это здесь):
  * ath/lean/wavelet_transform.lean (`WaveletTransform`): функции Хаара
    phi = 1_{[0,1)} и psi = 1_{[0,1/2)} − 1_{[1/2,1)}; ортонормальность ∫ psi = 0,
    ∫ psi² = 1, ∫ phi·psi = 0.
  * ath/lean/wavelet_cwt.lean (`WaveletCWT`): непрерывное вейвлет-преобразование
    `cwt f a b = ∫ f(t)·ψ((t−b)/a)` и первые витрины по ядру Хаара: `cwt ψ 1 0 = 1`
    (норма), `cwt ψ 1 (1/2) = −1/2` (полуцелая деталь), `cwt ψ 1 1 = 0`, а также
    `cwt ψ 1 b = 0` при |b| ≥ 1 (`cwt_psi_shift_ge_one`).
  * ath/lean/wavelet_cwt_phi.lean (`WaveletCWTPhi`, волна 58): полная «пила»
    ∫ φ(t)·ψ(t−b) dt — CWT масштабирующего плеча φ по ядру ψ.

  НАСТОЯЩИЙ ФАЙЛ замыкает «парную» к волне 58 картину: ПОЛНАЯ АВТОКОРРЕЛЯЦИЯ самого
  вейвлета — кусочно-линейный «тент с провалом»:

      R(b) = 1 − 3·|b|    при |b| ≤ 1/2    (`cwt_psi_tent_mid_abs`; R(0) = 1, R(±1/2) = −1/2),
      R(b) = |b| − 1      при 1/2 ≤ |b| ≤ 1 (`cwt_psi_tent_flank_abs`; R(±1) = 0),
      R(b) = 0            при |b| ≥ 1      (`cwt_psi_far`).

  Точечно произведение ψ(t)·ψ(t−b) — комбинация индикаторов полуинтервалов, поэтому
  интеграл берётся явно через `integral_indicator_const` и `Real.volume_real_Ico_of_le`.

  СОДЕРЖАНИЕ:
  §1 точечные ключи `psi_mul_psi_sub_mid` (0 ≤ b ≤ 1/2) и `psi_mul_psi_sub_right`
     (1/2 ≤ b ≤ 1): произведение ψ(t)·ψ(t−b) через индикаторы;
  §2 ветви тента: `cwt_psi_mid`, `cwt_psi_right`, `cwt_psi_left`, `cwt_psi_flank_left`,
     нулевые крылья `cwt_psi_far`/`cwt_psi_far_right`/`cwt_psi_far_left`, а также
     чётность `cwt_psi_neg_eq`/`cwt_psi_abs`;
  §3 стыки b = 0, ±1/2, ±1 (согласование ветвей со старыми витринами `WaveletCWT`);
  §4 витрины: четверти (1/4, 3/4, −1/4, −3/4);
  §5 сводные формулы `cwt_psi_tent_mid_abs`, `cwt_psi_tent_flank_abs`,
     `cwt_psi_tent_of_abs_le_one`.

  Идейная опора (mathlib): значения psi на полуинтервалах (`psi_eq_one_of_mem`,
  `psi_eq_neg_one_of_mem`, `psi_eq_zero_of_notMem`), интеграл индикатора
  (`integral_indicator_const`, `Real.volume_real_Ico_of_le`) и инвариантность меры
  Лебега при сдвиге (`integral_sub_right_eq_self`) — те же инструменты, что в
  `wavelet_cwt.lean` и `wavelet_cwt_phi.lean`.

  Запрещённых конструкций (заглушек, дополнительных аксиом, небезопасного кода) нет.
-/
import Mathlib
import wavelet_transform
import wavelet_cwt

open MeasureTheory

namespace WaveletCWTPsi

open WaveletCWT

/-! ## §1. Точечные ключи: ψ(t)·ψ(t − b) через индикаторы -/

/-- **Точечный ключ средней ветви.** При `0 ≤ b ≤ 1/2` произведение равно
`1_{[b,1/2)} + 1_{[b+1/2,1)} − 1_{[1/2,b+1/2)}`: на `[b,1/2)` оба множителя `+1`; на
`[1/2,b+1/2)` вейвлет даёт `−1`, а сдвинутый на `b` — `+1`; на `[b+1/2,1)` оба дают
`−1`; вне трёх интервалов хотя бы один множитель нулевой (раскладка на пять зон:
`t < b`, `[b,1/2)`, `[1/2,b+1/2)`, `[b+1/2,1)`, `t ≥ 1`). -/
theorem psi_mul_psi_sub_mid {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (t : ℝ) :
    WaveletTransform.psi t * WaveletTransform.psi (t - b)
      = (Set.Ico b (1 / 2)).indicator (fun _ => (1 : ℝ)) t
        + (Set.Ico (b + 1 / 2) 1).indicator (fun _ => (1 : ℝ)) t
        - (Set.Ico (1 / 2) (b + 1 / 2)).indicator (fun _ => (1 : ℝ)) t := by
  rcases lt_or_ge t b with h1 | h1
  · -- зона t < b: сдвинутый вейвлет нулевой
    have htb : t - b < 0 := by linarith
    rw [WaveletTransform.psi_eq_zero_of_notMem (show t - b ∉ Set.Ico 0 1 from
          fun hc => by linarith [hc.1, htb]),
      mul_zero,
      Set.indicator_of_notMem (show t ∉ Set.Ico b (1 / 2) from fun hc => by linarith [hc.1, h1]),
      Set.indicator_of_notMem (show t ∉ Set.Ico (b + 1 / 2) 1 from
        fun hc => by linarith [hc.1, h1]),
      Set.indicator_of_notMem (show t ∉ Set.Ico (1 / 2) (b + 1 / 2) from
        fun hc => by linarith [hc.1, h1, hb])]
    ring
  · rcases lt_or_ge t (1 / 2) with h2 | h2
    · -- зона [b, 1/2): оба множителя +1
      have ht : t ∈ Set.Ico 0 (1 / 2) := ⟨by linarith, h2⟩
      have htb : t - b ∈ Set.Ico 0 (1 / 2) := ⟨by linarith, by linarith⟩
      rw [WaveletTransform.psi_eq_one_of_mem ht,
        WaveletTransform.psi_eq_one_of_mem htb,
        Set.indicator_of_mem (show t ∈ Set.Ico b (1 / 2) from ⟨h1, h2⟩),
        Set.indicator_of_notMem (show t ∉ Set.Ico (b + 1 / 2) 1 from
          fun hc => by linarith [hc.1, h2]),
        Set.indicator_of_notMem (show t ∉ Set.Ico (1 / 2) (b + 1 / 2) from
          fun hc => by linarith [hc.1, h2])]
      ring
    · rcases lt_or_ge t (b + 1 / 2) with h3 | h3
      · -- зона [1/2, b+1/2): вклад −1
        have ht : t ∈ Set.Ico (1 / 2) 1 := ⟨h2, by linarith⟩
        have htb : t - b ∈ Set.Ico 0 (1 / 2) := ⟨by linarith, by linarith⟩
        rw [WaveletTransform.psi_eq_neg_one_of_mem ht,
          WaveletTransform.psi_eq_one_of_mem htb,
          Set.indicator_of_notMem (show t ∉ Set.Ico b (1 / 2) from
            fun hc => by linarith [hc.2, h2]),
          Set.indicator_of_notMem (show t ∉ Set.Ico (b + 1 / 2) 1 from
            fun hc => by linarith [hc.1, h3]),
          Set.indicator_of_mem (show t ∈ Set.Ico (1 / 2) (b + 1 / 2) from ⟨h2, h3⟩)]
        ring
      · rcases lt_or_ge t 1 with h4 | h4
        · -- зона [b+1/2, 1): оба множителя −1
          have ht : t ∈ Set.Ico (1 / 2) 1 := ⟨by linarith, h4⟩
          have htb : t - b ∈ Set.Ico (1 / 2) 1 := ⟨by linarith, by linarith⟩
          rw [WaveletTransform.psi_eq_neg_one_of_mem ht,
            WaveletTransform.psi_eq_neg_one_of_mem htb,
            Set.indicator_of_notMem (show t ∉ Set.Ico b (1 / 2) from
              fun hc => by linarith [hc.2, h2]),
            Set.indicator_of_mem (show t ∈ Set.Ico (b + 1 / 2) 1 from ⟨h3, h4⟩),
            Set.indicator_of_notMem (show t ∉ Set.Ico (1 / 2) (b + 1 / 2) from
              fun hc => by linarith [hc.2, h3])]
          ring
        · -- зона t ≥ 1: вейвлет нулевой
          have hnt : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2, h4]
          rw [WaveletTransform.psi_eq_zero_of_notMem hnt, zero_mul,
            Set.indicator_of_notMem (show t ∉ Set.Ico b (1 / 2) from
              fun hc => by linarith [hc.2, h2]),
            Set.indicator_of_notMem (show t ∉ Set.Ico (b + 1 / 2) 1 from
              fun hc => by linarith [hc.2, h4, hb]),
            Set.indicator_of_notMem (show t ∉ Set.Ico (1 / 2) (b + 1 / 2) from
              fun hc => by linarith [hc.2, h3])]
          ring

set_option linter.unusedVariables false in
/-- **Точечный ключ правого крыла.** При `1/2 ≤ b ≤ 1` произведение равно
`−1_{[b,1)}`: левая половина носителя даёт ноль (сдвинутый вейвлет там нулевой),
а на `[b,1)` вейвлет даёт `−1`, тогда как сдвинутый — `+1` (его положительная
половина сдвинулась влево). Раскладка: `t < b`, `[b,1)`, `t ≥ 1`. -/
theorem psi_mul_psi_sub_right {b : ℝ} (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1) (t : ℝ) :
    WaveletTransform.psi t * WaveletTransform.psi (t - b)
      = -((Set.Ico b 1).indicator (fun _ => (1 : ℝ)) t) := by
  rcases lt_or_ge t b with h1 | h1
  · -- t < b: сдвинутый вейвлет нулевой
    have htb : t - b < 0 := by linarith
    rw [WaveletTransform.psi_eq_zero_of_notMem (show t - b ∉ Set.Ico 0 1 from
          fun hc => by linarith [hc.1, htb]),
      mul_zero,
      Set.indicator_of_notMem (show t ∉ Set.Ico b 1 from fun hc => by linarith [hc.1, h1])]
    ring
  · rcases lt_or_ge t 1 with h2 | h2
    · -- t ∈ [b, 1): вейвлет −1, сдвинутый +1
      have ht : t ∈ Set.Ico (1 / 2) 1 := ⟨by linarith, h2⟩
      have htb : t - b ∈ Set.Ico 0 (1 / 2) := ⟨by linarith, by linarith [hb1]⟩
      rw [WaveletTransform.psi_eq_neg_one_of_mem ht,
        WaveletTransform.psi_eq_one_of_mem htb,
        Set.indicator_of_mem (show t ∈ Set.Ico b 1 from ⟨h1, h2⟩)]
      ring
    · -- t ≥ 1: вне носителя
      have hnt : t ∉ Set.Ico 0 1 := fun hc => by linarith [hc.2, h2]
      rw [WaveletTransform.psi_eq_zero_of_notMem hnt, zero_mul,
        Set.indicator_of_notMem (show t ∉ Set.Ico b 1 from fun hc => by linarith [hc.2, h2])]
      ring

/-! ## §2. Ветви тента: гребень, крылья, чётность -/

/-- ⭐ **Средний гребень тента.** `cwt ψ 1 b = 1 − 3b` при `0 ≤ b ≤ 1/2`: суммарная мера
трёх участков из `psi_mul_psi_sub_mid` равна `(1/2 − b) + (1/2 − b) − b`. При `b = 0`
это норма `∫ ψ² = 1` (`cwt_psi_self`), при `b = 1/2` — «полуцелая деталь» `−1/2`
(`cwt_psi_shift_half`). -/
theorem cwt_psi_mid {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    cwt WaveletTransform.psi 1 b = 1 - 3 * b := by
  rw [cwt_apply]
  simp only [div_one]
  have h1 : Integrable (fun t : ℝ => (Set.Ico b (1 / 2)).indicator (fun _ => (1 : ℝ)) t) :=
    WaveletTransform.integrable_indicator_Ico b (1 / 2)
  have h2 : Integrable (fun t : ℝ => (Set.Ico (b + 1 / 2) 1).indicator (fun _ => (1 : ℝ)) t) :=
    WaveletTransform.integrable_indicator_Ico (b + 1 / 2) 1
  have h3 : Integrable (fun t : ℝ => (Set.Ico (1 / 2) (b + 1 / 2)).indicator
      (fun _ => (1 : ℝ)) t) :=
    WaveletTransform.integrable_indicator_Ico (1 / 2) (b + 1 / 2)
  have h12 : Integrable (fun t : ℝ => (Set.Ico b (1 / 2)).indicator (fun _ => (1 : ℝ)) t
      + (Set.Ico (b + 1 / 2) 1).indicator (fun _ => (1 : ℝ)) t) := h1.add h2
  have hI1 : ∫ t : ℝ, (Set.Ico b (1 / 2)).indicator (fun _ => (1 : ℝ)) t = 1 / 2 - b := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ico, Real.volume_real_Ico_of_le hb,
      smul_eq_mul, mul_one]
  have hI2 : ∫ t : ℝ, (Set.Ico (b + 1 / 2) 1).indicator (fun _ => (1 : ℝ)) t = 1 / 2 - b := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ico,
      Real.volume_real_Ico_of_le (show b + 1 / 2 ≤ (1 : ℝ) by linarith), smul_eq_mul, mul_one]
    ring
  have hI3 : ∫ t : ℝ, (Set.Ico (1 / 2) (b + 1 / 2)).indicator (fun _ => (1 : ℝ)) t = b := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ico,
      Real.volume_real_Ico_of_le (show (1 / 2 : ℝ) ≤ b + 1 / 2 by linarith), smul_eq_mul,
      mul_one]
    ring
  have hI12 : ∫ t : ℝ, ((Set.Ico b (1 / 2)).indicator (fun _ => (1 : ℝ)) t
      + (Set.Ico (b + 1 / 2) 1).indicator (fun _ => (1 : ℝ)) t)
      = (1 / 2 - b) + (1 / 2 - b) := by
    rw [integral_add h1 h2, hI1, hI2]
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi (t - b))
      = ∫ t : ℝ, ((Set.Ico b (1 / 2)).indicator (fun _ => (1 : ℝ)) t
          + (Set.Ico (b + 1 / 2) 1).indicator (fun _ => (1 : ℝ)) t
          - (Set.Ico (1 / 2) (b + 1 / 2)).indicator (fun _ => (1 : ℝ)) t) := by
        apply integral_congr_ae
        filter_upwards with t
        exact psi_mul_psi_sub_mid hb0 hb t
    _ = (1 / 2 - b) + (1 / 2 - b) - b := by
        rw [integral_sub h12 h3, hI12, hI3]
    _ = 1 - 3 * b := by ring

/-- ⭐ **Правое крыло тента.** `cwt ψ 1 b = b − 1` при `1/2 ≤ b ≤ 1`: единственный
ненулевой участок `[b,1)` даёт `−(1 − b)`. При `b = 1` — ноль (`cwt_psi_shift_one`). -/
theorem cwt_psi_right {b : ℝ} (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1) :
    cwt WaveletTransform.psi 1 b = b - 1 := by
  rw [cwt_apply]
  simp only [div_one]
  have hI : ∫ t : ℝ, (Set.Ico b 1).indicator (fun _ => (1 : ℝ)) t = 1 - b := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ico, Real.volume_real_Ico_of_le hb1,
      smul_eq_mul, mul_one]
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi (t - b))
      = ∫ t : ℝ, -((Set.Ico b 1).indicator (fun _ => (1 : ℝ)) t) := by
        apply integral_congr_ae
        filter_upwards with t
        exact psi_mul_psi_sub_right hb hb1 t
    _ = -(1 - b) := by rw [integral_neg, hI]
    _ = b - 1 := by ring

/-- **Чётность автокорреляции.** `cwt ψ 1 (−c) = cwt ψ 1 c`: тент симметричен
относительно `b = 0`. Доказательство — сдвиг переменной интегрирования
(`integral_sub_right_eq_self`) плюс коммутативность умножения. -/
theorem cwt_psi_neg_eq (c : ℝ) :
    cwt WaveletTransform.psi 1 (-c) = cwt WaveletTransform.psi 1 c := by
  rw [cwt_apply, cwt_apply]
  simp only [div_one, sub_neg_eq_add]
  have hshift :
      (∫ t : ℝ, WaveletTransform.psi (t - c) * WaveletTransform.psi t)
        = ∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi (t + c) := by
    simpa only [sub_add_cancel] using
      (integral_sub_right_eq_self
        (fun y : ℝ => WaveletTransform.psi y * WaveletTransform.psi (y + c)) c)
  calc (∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi (t + c))
      = ∫ t : ℝ, WaveletTransform.psi (t - c) * WaveletTransform.psi t := hshift.symm
    _ = ∫ t : ℝ, WaveletTransform.psi t * WaveletTransform.psi (t - c) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [mul_comm]

/-- Чётность в удобной форме: `cwt ψ 1 b = cwt ψ 1 (−b)`. -/
theorem cwt_psi_abs (b : ℝ) :
    cwt WaveletTransform.psi 1 b = cwt WaveletTransform.psi 1 (-b) := by
  have h := cwt_psi_neg_eq (-b)
  simpa only [neg_neg] using h

/-- ⭐ **Левый средний гребень.** `cwt ψ 1 b = 1 + 3b` при `−1/2 ≤ b ≤ 0` — зеркало
средней ветви (`cwt_psi_mid`) относительно нуля: `R(−c) = R(c) = 1 − 3c = 1 + 3b`. -/
theorem cwt_psi_left {b : ℝ} (hb : -(1 / 2) ≤ b) (hb0 : b ≤ 0) :
    cwt WaveletTransform.psi 1 b = 1 + 3 * b := by
  rw [cwt_psi_abs b,
    cwt_psi_mid (b := -b) (show (0 : ℝ) ≤ -b by linarith) (show -b ≤ 1 / 2 by linarith)]
  ring

/-- ⭐ **Левое крыло тента.** `cwt ψ 1 b = −(b + 1)` при `−1 ≤ b ≤ −1/2` — зеркало
правого крыла (`cwt_psi_right`): `R(−c) = R(c) = c − 1 = −b − 1`. -/
theorem cwt_psi_flank_left {b : ℝ} (hb : -(1) ≤ b) (hb2 : b ≤ -(1 / 2)) :
    cwt WaveletTransform.psi 1 b = -(b + 1) := by
  rw [cwt_psi_abs b,
    cwt_psi_right (b := -b) (show (1 / 2 : ℝ) ≤ -b by linarith) (show -b ≤ 1 by linarith)]
  ring

/-- ⭐ **Вне носителя.** При `|b| ≥ 1` носители `ψ` и `ψ(· − b)` не пересекаются, поэтому
`cwt ψ 1 b = 0`; это в точности `WaveletCWT.cwt_psi_shift_ge_one`, включённое в общую
картину тента. -/
theorem cwt_psi_far {b : ℝ} (hb : 1 ≤ |b|) : cwt WaveletTransform.psi 1 b = 0 :=
  WaveletCWT.cwt_psi_shift_ge_one hb

/-- Правое нулевое крыло: `cwt ψ 1 b = 0` при `b ≥ 1`. -/
theorem cwt_psi_far_right {b : ℝ} (hb : 1 ≤ b) : cwt WaveletTransform.psi 1 b = 0 :=
  cwt_psi_far (by rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ b)])

/-- Левое нулевое крыло: `cwt ψ 1 b = 0` при `b ≤ −1`. -/
theorem cwt_psi_far_left {b : ℝ} (hb : b ≤ -1) : cwt WaveletTransform.psi 1 b = 0 := by
  rw [cwt_psi_abs b]
  exact cwt_psi_far_right (show (1 : ℝ) ≤ -b by linarith)

/-! ## §3. Стыки: b = 0, ±1/2, ±1 -/

/-- Стык `b = 0`: `cwt ψ 1 0 = 1` — норма вейвлета; средняя ветвь даёт `1 − 0 = 1`,
что согласуется с `WaveletCWT.cwt_psi_self` (`∫ ψ² = 1`). -/
theorem cwt_psi_at_zero : cwt WaveletTransform.psi 1 0 = 1 := by
  have h := cwt_psi_mid (b := (0 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Стык `b = 1/2`: и гребень, и правое крыло дают `−1/2`; согласуется со старой
витриной `WaveletCWT.cwt_psi_shift_half` (полуцелая деталь Хаара). -/
theorem cwt_psi_at_half : cwt WaveletTransform.psi 1 (1 / 2) = -1 / 2 := by
  have h₁ := cwt_psi_mid (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := cwt_psi_right (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  linarith

/-- Стык `b = −1/2`: левый гребень даёт `1 + 3·(−1/2) = −1/2` — то же, что и в
`WaveletCWT.cwt_psi_shift_half` (симметрия). -/
theorem cwt_psi_at_neg_half : cwt WaveletTransform.psi 1 (-(1 / 2)) = -1 / 2 := by
  have h := cwt_psi_left (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
  linarith

/-- Стык `b = 1`: правое крыло даёт `1 − 1 = 0`, правое нулевое крыло — тоже `0`;
согласуется с `WaveletCWT.cwt_psi_shift_one`. -/
theorem cwt_psi_at_one : cwt WaveletTransform.psi 1 1 = 0 := by
  have h₁ := cwt_psi_right (b := (1 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := cwt_psi_far_right (b := (1 : ℝ)) (by norm_num)
  linarith

/-- Стык `b = −1`: левое крыло даёт `−(−1 + 1) = 0`, левое нулевое крыло — тоже `0`. -/
theorem cwt_psi_at_neg_one : cwt WaveletTransform.psi 1 (-1) = 0 := by
  have h₁ := cwt_psi_flank_left (b := (-1 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := cwt_psi_far_left (b := (-1 : ℝ)) (by norm_num)
  linarith

/-! ## §4. Витрины: четверти -/

/-- Витрина: `cwt ψ 1 (1/4) = 1/4` (средний гребень: `1 − 3/4`). -/
theorem cwt_psi_shift_quarter : cwt WaveletTransform.psi 1 (1 / 4) = 1 / 4 := by
  rw [cwt_psi_mid (b := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
  norm_num

/-- Витрина: `cwt ψ 1 (3/4) = −1/4` (правое крыло: `3/4 − 1`). -/
theorem cwt_psi_shift_three_quarter : cwt WaveletTransform.psi 1 (3 / 4) = -1 / 4 := by
  rw [cwt_psi_right (b := (3 / 4 : ℝ)) (by norm_num) (by norm_num)]
  norm_num

/-- Витрина: `cwt ψ 1 (−1/4) = 1/4` (левый гребень: `1 − 3/4`). -/
theorem cwt_psi_shift_neg_quarter : cwt WaveletTransform.psi 1 (-(1 / 4)) = 1 / 4 := by
  rw [cwt_psi_left (b := -(1 / 4 : ℝ)) (by norm_num) (by norm_num)]
  norm_num

/-- Витрина: `cwt ψ 1 (−3/4) = −1/4` (левое крыло: `−(−3/4 + 1)`). -/
theorem cwt_psi_shift_neg_three_quarter : cwt WaveletTransform.psi 1 (-(3 / 4)) = -1 / 4 := by
  rw [cwt_psi_flank_left (b := -(3 / 4 : ℝ)) (by norm_num) (by norm_num)]
  norm_num

/-! ## §5. Сводные формулы («тент с провалом» целиком) -/

/-- ⭐ **Средний гребень через модуль.** При `|b| ≤ 1/2` тент равен `1 − 3·|b|` —
единая формула для обеих половин (слева `cwt_psi_left`, справа `cwt_psi_mid`). -/
theorem cwt_psi_tent_mid_abs {b : ℝ} (hb : |b| ≤ 1 / 2) :
    cwt WaveletTransform.psi 1 b = 1 - 3 * |b| := by
  rcases le_or_gt 0 b with h | h
  · rw [cwt_psi_mid (b := b) h (le_of_abs_le hb), abs_of_nonneg h]
  · rw [cwt_psi_left (b := b) (neg_le_of_abs_le hb) (le_of_lt h), abs_of_neg h]
    ring

/-- ⭐ **Крыло через модуль.** При `1/2 ≤ |b| ≤ 1` тент равен `|b| − 1` — единая формула
для обеих сторон (слева `cwt_psi_flank_left`, справа `cwt_psi_right`). -/
theorem cwt_psi_tent_flank_abs {b : ℝ} (hb : 1 / 2 ≤ |b|) (hb1 : |b| ≤ 1) :
    cwt WaveletTransform.psi 1 b = |b| - 1 := by
  rcases le_or_gt 0 b with h | h
  · have hb' : (1 / 2 : ℝ) ≤ b := by rwa [abs_of_nonneg h] at hb
    rw [cwt_psi_right (b := b) hb' (le_of_abs_le hb1), abs_of_nonneg h]
  · have hb' : (1 / 2 : ℝ) ≤ -b := by rwa [abs_of_neg h] at hb
    rw [cwt_psi_flank_left (b := b) (neg_le_of_abs_le hb1) (by linarith), abs_of_neg h]
    ring

/-- ⭐ **Тент целиком.** При `|b| ≤ 1` обе формулы склеиваются в одну: значение равно
`1 − 3·|b|` на гребне (`|b| ≤ 1/2`) и `|b| − 1` на крыльях (`1/2 ≤ |b| ≤ 1`); при
`|b| ≥ 1` — ноль (`cwt_psi_far`). В точках стыка `|b| = 1/2` обе ветви дают `−1/2`
(см. §3), при `|b| = 1` крыло даёт `0`. -/
theorem cwt_psi_tent_of_abs_le_one {b : ℝ} (hb : |b| ≤ 1) :
    cwt WaveletTransform.psi 1 b = if |b| ≤ 1 / 2 then 1 - 3 * |b| else |b| - 1 := by
  rcases le_or_gt |b| (1 / 2) with h | h
  · rw [ite_eq_left h]
    exact cwt_psi_tent_mid_abs h
  · rw [ite_eq_right (not_le.mpr h)]
    exact cwt_psi_tent_flank_abs (le_of_lt h) hb

end WaveletCWTPsi
