/-
# variance_witnesses.lean — VARIANCE-VITR: витрины VARIANCE §7 + редукция Th.2 для b = 3

Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732.  Namespace: VarianceWitnesses.
Импорт: `variance_th2` (тянет variance_th1q / variance_final / variance_start / GiriMean / …).
Задача: LEANIFY_PLAN §92 (P2) — «витрины §7 (p = 37) + редукция Th.2 (мост к K3p/K6p)».

ГИГИЕНА.  В файле НЕТ `sorry` / `axiom` / `native_decide` / `unsafe` и нет `set_option`.
Числовые витрины закрыты либо переиспользованием уже доказанных общих теорем
(`variance_th2_b2`, `T_two`, `hReduced_neg111`, `BchiPsi_37_3`, …), либо `decide`
по ℕ/ℤ-суммам (kernel-вычислимым) + `norm_num` — без `native_decide`.

## ЧТО ЗДЕСЬ ЕСТЬ (сводка, сверено с ath/research/var_th2_research.md §0/§3.2)

### 1. ВИТРИНЫ p = 37 (числа — табл. ниже; знаки уточнены)

    b | ord_37(b) | период | S = Σd | Q = Σd² | T(b,37) | corr(b,37) | σ²
    --+-----------+--------+-------+--------+---------+------------+--------
    2 |    36     |   36   |  18   |   18   |   1/4   |  0 (не прим.)| 1/4
    3 |    18     |   18   |  18   |   34   |   2/3   | 4/3 = h(−111)/6 | 8/9
    4 |    18     |   18   |  27   |   65   |   5/4   | 1/2 = h(−148)/4 | 49/36

Тонкость b = 2: ord_37(2) = 36 = p−1 ≠ (p−1)/2, т.е. ГИПОТЕЗА Th.2 (q = (p−1)/2)
для b = 2 при p = 37 НЕ выполняется — здесь реализуется случай ПОЛНОГО периода
(2 — первообразный корень mod 37), и σ² = 1/4 = T(2,37) есть витрина
полно-периодной цели (`VarianceStart.variance_full_goal`), а не Th.2.
Для b = 3 и b = 4 (ord = 18 = (p−1)/2) Th.2 применима.

### 2. ЗНАК corr₃ (вопрос из постановки: «= −8/6? уточни знак!»)

ОТВЕТ: corr₃ = +h(−111)/6 = +8/6 = +4/3 > 0,  тогда как  B_{χψ₃} = −8 = −h(−111) < 0.
Знак «минус» сидит в B_{χψ₃} = −h и сокращается с B_{ψ̄₃} = B_{ψ₃} = −1/3:

    corr₃ = (χ(3)/2)·ψ̄₃(37)·B_{χψ₃}·B_{ψ̄₃}
           = (1/2)·(1)·(−8)·(−1/3) = 4/3 = +h(−111)/6.

Общий факт при p ≡ 1 mod 4: χ(3)·ψ₃(p) = (3/p)(p/3) = (−1)^{(p−1)/2} = +1
(квадратичная взаимность — `chiQ_three_mul` ниже), поэтому corr(3,p) = h(−3p)/6 > 0
для всех допустимых p (мост M1; см. §7).

### 3. РЕДУКЦИЯ Th.2 → ЧИСЛО КЛАССОВ для b = 3 (мост к K3p)

`corr3_eq_sixth_of_bridge`: из моста-гипотезы `B_{χψ₃} = −h` (для h : ℕ) следует
`corr3 = h/6` (алгебра + взаимность).  Мост для всех p с ord_p(3) = (p−1)/2
сформулирован def-целью `bridge3_goal` (это в точности K3P-конвейер: поле Q(√−3p),
дискриминант −3p ≡ 1 mod 4, кольцо Z[(1+√−3p)/2]; ср. §5 var_th2_research).
`corr3_class_goal_of_bridge` : bridge3_goal → corr3_class_goal (corr₃ = h(−3p)/6).
Точка p = 37 замкнута полностью (переиспользование `BchiPsi_37_3_eq_h`).

### 4. ЯКОРЬ b = 2 (закрыт безусловно)

* Th.2 b = 2 (p ≡ 1 mod 4, ord_p(2) = (p−1)/2): σ² = T(2,p) = 1/4 — общая теорема
  `VarianceTh2.variance_th2_b2` (0 sorry) + свежий инстанс p = 41 (orderOf — здесь).
* Th.1 b = 2 (p ≡ 3 mod 4): σ² = th1RHS — общая безусловная теорема
  `VarianceTh1Q.variance_th1_goal_unconditional` (см. variance_th1q.lean) + витрина p = 7.

### 5. Осталось (открытые def-цели)

* `bridge3_goal` — мост B_{χψ₃} = −h(−3p) для всех p ≡ 1 mod 4 с ord_p(3) = (p−1)/2
  (K3P-конвейер; численно — 1284 проверки, 0 нарушений, var_th2_research §2.3).
* Общая сумма corr(b,p) по характерам X_d⁻ (SUZ'95 (6)) — не формализована (L5 §5 плана).
* b = 6 (K6p) и другие d | b — вне этого файла (нужен интерфейс corr с делителями d | b).
-/

import Mathlib
import variance_th2

noncomputable section

open scoped BigOperators

namespace VarianceWitnesses

instance instPrimeW_41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩

/-! ## §1. Порядки: p = 37 (b = 2, 3, 4) и p = 41 (b = 2) -/

/-- `ord_37(2) = 36 = p−1` — двойка первообразный корень mod 37
(в частности ГИПОТЕЗА Th.2 `(p−1)/2` для b = 2 не выполнена). -/
theorem orderOf_2_37 : orderOf (2 : ZMod 37) = 36 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 36)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- `ord_37(2) ≠ 18`: при b = 2, p = 37 Th.2 (q = (p−1)/2) НЕ применима. -/
theorem orderOf_2_37_ne_half : orderOf (2 : ZMod 37) ≠ (37 - 1) / 2 := by
  rw [orderOf_2_37]
  norm_num

/-- `ord_37(3) = 18 = (p−1)/2` — гипотеза Th.2 для b = 3 выполнена. -/
theorem orderOf_3_37 : orderOf (3 : ZMod 37) = 18 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- `ord_37(4) = 18 = (p−1)/2` — гипотеза Th.2 для b = 4 выполнена. -/
theorem orderOf_4_37 : orderOf (4 : ZMod 37) = 18 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- `ord_41(2) = 20 = (41−1)/2` — свежий инстанс для якоря b = 2. -/
theorem orderOf_2_41 : orderOf (2 : ZMod 41) = 20 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 20)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-! ## §2. Значения `T(b,37)` — через суммы Дедекинда (mod-редукция, без вычислений)

`s(37,b) = s(37 mod b, b)` (`DedekindStart.dedekindSum_mod`), а `s(1,n) = (n−1)(n−2)/(12n)`
(`DedekindStart.dedekindSum_basic`):  s(37,3) = s(1,3) = 1/18;  s(37,4) = s(1,4) = 1/8. -/

theorem dedekindSum_37_3 :
    DedekindStart.dedekindSum ((37 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1 / 18 := by
  rw [← DedekindStart.dedekindSum_mod ((37 : ℕ) : ℤ) ((3 : ℕ) : ℤ)]
  rw [show ((37 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 by norm_num]
  rw [DedekindStart.dedekindSum_basic 3]
  norm_num

theorem dedekindSum_37_4 :
    DedekindStart.dedekindSum ((37 : ℕ) : ℤ) ((4 : ℕ) : ℤ) = 1 / 8 := by
  rw [← DedekindStart.dedekindSum_mod ((37 : ℕ) : ℤ) ((4 : ℕ) : ℤ)]
  rw [show ((37 : ℕ) : ℤ) % ((4 : ℕ) : ℤ) = 1 by norm_num]
  rw [DedekindStart.dedekindSum_basic 4]
  norm_num

theorem dedekindSum_37_2 :
    DedekindStart.dedekindSum ((37 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 0 :=
  VarianceTh2.dedekindSum_two ((37 : ℕ) : ℤ)

theorem T_3_37 : VarianceStart.T 3 37 = 2 / 3 := by
  unfold VarianceStart.T
  rw [dedekindSum_37_3]
  norm_num

theorem T_4_37 : VarianceStart.T 4 37 = 5 / 4 := by
  unfold VarianceStart.T
  rw [dedekindSum_37_4]
  norm_num

theorem T_2_37 : VarianceStart.T 2 37 = 1 / 4 := VarianceTh2.T_two 37

/-! ## §3. Целочисленные суммы цифр p = 37 (kernel-`decide`, ℤ)

`giri_S p b l = Σ_{i<l} d_i`, `digitSumSqInt p b l = Σ_{i<l} d_i²` — целочисленные
суммы длинного деления; вычислимы ядром (`decide`), в отличие от ℚ-сумм. -/

theorem giri_S_37_3 : GiriMean.giri_S 37 3 18 = 18 := by decide
theorem digitSumSqInt_37_3 : VarianceStart.digitSumSqInt 37 3 18 = 34 := by decide
theorem giri_S_37_4 : GiriMean.giri_S 37 4 18 = 27 := by decide
theorem digitSumSqInt_37_4 : VarianceStart.digitSumSqInt 37 4 18 = 65 := by decide
theorem giri_S_37_2_full : GiriMean.giri_S 37 2 36 = 18 := by decide
theorem digitSumSqInt_37_2_full : VarianceStart.digitSumSqInt 37 2 36 = 18 := by decide

/-! ## §4. Витрины σ² для p = 37, b = 2..4

Маршрут: `VarianceStart.variance_r3d_eq` (σ² = (l·Qℤ − S²)/l², делений нет) +
целочисленные суммы §3 + `norm_num`. -/

/-- **σ²(1/37 в базе 3) = 8/9** (период 18, S = 18, Q = 34). -/
theorem sigma_sq_37_b3 : VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) = 8 / 9 := by
  have hl : (((18 : ℕ)) : ℚ) ≠ 0 := by norm_num
  rw [VarianceStart.variance_r3d_eq 37 3 18 hl, giri_S_37_3, digitSumSqInt_37_3]
  norm_num

/-- **σ²(1/37 в базе 4) = 49/36** (период 18, S = 27, Q = 65). -/
theorem sigma_sq_37_b4 : VarianceStart.variance 18 (ConvS3Real.r3_d 37 4) = 49 / 36 := by
  have hl : (((18 : ℕ)) : ℚ) ≠ 0 := by norm_num
  rw [VarianceStart.variance_r3d_eq 37 4 18 hl, giri_S_37_4, digitSumSqInt_37_4]
  norm_num

/-- **σ²(1/37 в базе 2) = 1/4 для ПОЛНОГО периода 36** (= p−1; ср. §1):
стационарная 0/1-строка с балансом половин, S = Q = 18. -/
theorem sigma_sq_37_b2_full : VarianceStart.variance 36 (ConvS3Real.r3_d 37 2) = 1 / 4 := by
  have hl : (((36 : ℕ)) : ℚ) ≠ 0 := by norm_num
  rw [VarianceStart.variance_r3d_eq 37 2 36 hl, giri_S_37_2_full, digitSumSqInt_37_2_full]
  norm_num

/-- Полно-периодная формула для p = 37, b = 2: σ² = T(2,37) (= 1/4)
(витрина цели `VarianceStart.variance_full_goal`). -/
theorem full_period_37_2 :
    VarianceStart.variance 36 (ConvS3Real.r3_d 37 2) = VarianceStart.T 2 37 := by
  rw [sigma_sq_37_b2_full, T_2_37]

/-- Сумма цифр базы 3 при p = 37: S = 18 = (b−1)(p−1)/4. -/
theorem digitSum_37_b3 : VarianceStart.digitSum 18 (ConvS3Real.r3_d 37 3) = 18 := by
  rw [VarianceStart.digitSum_r3d, giri_S_37_3]
  norm_num

/-- Сумма квадратов цифр базы 3 при p = 37: Q = 34. -/
theorem digitSumSq_37_b3 : VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 3) = 34 := by
  rw [VarianceStart.digitSumSq_r3d, digitSumSqInt_37_3]
  norm_num

/-- Сумма квадратов цифр базы 4 при p = 37: Q = 65. -/
theorem digitSumSq_37_b4 : VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 4) = 65 := by
  rw [VarianceStart.digitSumSq_r3d, digitSumSqInt_37_4]
  norm_num

/-! ## §5. Формы Th.2 при p = 37 (σ²-форма и S-форма) -/

/-- **Th.2, p = 37, b = 3:** σ² = T(3,37) + (2·3/36)·(4/3) = 2/3 + 2/9 = 8/9. -/
theorem th2_b3_37 :
    VarianceStart.variance 18 (ConvS3Real.r3_d 37 3)
      = VarianceStart.T 3 37 + 2 * (3 : ℚ) / ((37 : ℚ) - 1) * (4 / 3) := by
  rw [sigma_sq_37_b3, T_3_37]
  norm_num

/-- **Th.2, p = 37, b = 4:** σ² = T(4,37) + (2·4/36)·(1/2) = 5/4 + 1/9 = 49/36.
(corr(4,37) = 1/2 = h(−148)/4 — численно; класс-числовая сторона — см. отчёт,
h(−148) = 2 в Lean ядром не считается за разумное время.) -/
theorem th2_b4_37 :
    VarianceStart.variance 18 (ConvS3Real.r3_d 37 4)
      = VarianceStart.T 4 37 + 2 * (4 : ℚ) / ((37 : ℚ) - 1) * (1 / 2) := by
  rw [sigma_sq_37_b4, T_4_37]
  norm_num

/-- **S-форма (∗∗) Th.2 для p = 37, b = 3:** Q = 18·T + 18·(b−1)²/4 + b·corr = 34. -/
theorem th2S_b3_37 :
    VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 3)
      = (18 : ℚ) * VarianceStart.T 3 37 + (18 : ℚ) * ((3 : ℚ) - 1) ^ 2 / 4
        + (3 : ℚ) * (4 / 3) := by
  rw [digitSumSq_37_b3, T_3_37]
  norm_num

/-- **S-форма (∗∗) Th.2 для p = 37, b = 4:** Q = 18·T + 18·(b−1)²/4 + b·corr = 65. -/
theorem th2S_b4_37 :
    VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 4)
      = (18 : ℚ) * VarianceStart.T 4 37 + (18 : ℚ) * ((4 : ℚ) - 1) ^ 2 / 4
        + (4 : ℚ) * (1 / 2) := by
  rw [digitSumSq_37_b4, T_4_37]
  norm_num

/-! ## §6. Витрина §7 variance_th2: B_{χψ₃} = −8 = −h(−111), corr₃ = +h(−111)/6

Переиспользование уже доказанного (носитель — `variance_th2.lean` §7;
`BchiPsi` там определён ровно формулой (4) статьи для d = b: сумма по k = 1..pb−1
с χ(k)ψ(k)·k, pb = 3·37 = 111).  ЗДЕСЬ фиксируем знаки: B < 0, corr > 0. -/

theorem BchiPsi_37_3 :
    VarianceTh2.BchiPsi 37 3 (VarianceTh2.chiQ 37) (VarianceTh2.chiQ 3) = -8 :=
  VarianceTh2.BchiPsi_37_3

theorem hReduced_neg111 : VarianceTh2.hReduced (-111) = 8 := VarianceTh2.hReduced_neg111

theorem BchiPsi_37_3_eq_neg_h :
    VarianceTh2.BchiPsi 37 3 (VarianceTh2.chiQ 37) (VarianceTh2.chiQ 3)
      = -((VarianceTh2.hReduced (-111) : ℕ) : ℂ) :=
  VarianceTh2.BchiPsi_37_3_eq_h

theorem corr3_37 : VarianceTh2.corr3 37 = 4 / 3 := VarianceTh2.corr3_37

theorem corr3_37_eq_h :
    VarianceTh2.corr3 37 = ((VarianceTh2.hReduced (-111) : ℕ) : ℂ) / 6 :=
  VarianceTh2.corr3_37_eq_h

/-- Знак: corr₃ = +8/6 = +4/3 (а НЕ −8/6): B = −8 сокращается с B_{ψ₃} = −1/3. -/
theorem corr3_37_eq_eight_over_six : VarianceTh2.corr3 37 = (8 : ℂ) / 6 := by
  rw [VarianceTh2.corr3_37]
  norm_num

/-- Теоремa 2 для p = 37, b = 3 в форме `corr3` (ℂ-версия §5). -/
theorem th2_b3_37_corr3 :
    (VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) : ℂ)
      = (VarianceStart.T 3 37 : ℂ)
        + 2 * (3 : ℂ) / ((37 : ℂ) - 1) * VarianceTh2.corr3 37 := by
  rw [sigma_sq_37_b3, T_3_37, VarianceTh2.corr3_37]
  norm_num

/-! ## §7. Редукция Th.2 для b = 3: corr(3,p) = h(−3p)/6

Ключевой шаг (`chiQ_three_mul`): при p ≡ 1 mod 4 квадратичная взаимность даёт
χ(3)·ψ₃(p) = (3/p)(p/3) = +1 — множитель перед B_{χψ₃}B_{ψ₃} РАВЕН 1/2
для ВСЕХ p ≡ 1 mod 4 (не зависит от p mod 3).  Поэтому из моста
B_{χψ₃}(p) = −h(−3p) (K3P-конвейер) следует  corr(3,p) = h(−3p)/6. -/

/-- Мост `chiQ` ↔ `legendreSym` (как в variance_final для χ₂). -/
lemma chiQ_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ℤ) :
    VarianceTh2.chiQ p (a : ZMod p) = ((legendreSym p a : ℤ) : ℂ) := by
  unfold VarianceTh2.chiQ legendreSym
  norm_num

/-- **χ(3)·ψ₃(p) = 1 при p ≡ 1 (mod 4), p > 3**: (3/p)(p/3) = (−1)^{(p−1)/2} = +1
(квадратичная взаимность `legendreSym.quadratic_reciprocity_one_mod_four`). -/
theorem chiQ_three_mul (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 1) :
    VarianceTh2.chiQ p (3 : ZMod p) * VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3) = 1 := by
  have hcast1 : VarianceTh2.chiQ p (3 : ZMod p)
      = ((legendreSym p (3 : ℤ) : ℤ) : ℂ) := by
    have h := chiQ_eq_legendreSym p (3 : ℤ)
    rwa [show ((3 : ℤ) : ZMod p) = (3 : ZMod p) by norm_num] at h
  have hcast2 : VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3)
      = ((legendreSym 3 (p : ℤ) : ℤ) : ℂ) := by
    have h := chiQ_eq_legendreSym 3 (p : ℤ)
    rwa [Int.cast_natCast] at h
  have h3ndvd : ¬ (3 : ℕ) ∣ p := by
    intro hd
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h
    · omega
    · rw [← h] at hp3
      omega
  have hpne : ((p : ℤ) : ZMod 3) ≠ 0 := by
    rw [Int.cast_natCast]
    intro hz
    exact h3ndvd ((ZMod.natCast_eq_zero_iff p 3).mp hz)
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4
    (by norm_num : (3 : ℕ) ≠ 2)
  have hsq := legendreSym.sq_one (p := 3) (a := (p : ℤ)) hpne
  have h1 : legendreSym p (3 : ℤ) = legendreSym 3 (p : ℤ) := by
    simpa using hrec.symm
  have hZ : legendreSym p (3 : ℤ) * legendreSym 3 (p : ℤ) = 1 := by
    rw [h1, ← sq]
    exact hsq
  calc VarianceTh2.chiQ p (3 : ZMod p) * VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3)
      = ((legendreSym p (3 : ℤ) : ℤ) : ℂ) * ((legendreSym 3 (p : ℤ) : ℤ) : ℂ) := by
        rw [hcast1, hcast2]
    _ = ((legendreSym p (3 : ℤ) * legendreSym 3 (p : ℤ) : ℤ) : ℂ) := by
        push_cast
        ring
    _ = 1 := by rw [hZ]; norm_num

/-- **`B_{ψ₃} = −1/3` (kernel-версия):** прямая сумма `(1/3)(1·χ₃(1) + 2·χ₃(2)) = −1/3`;
`χ₃(2) = −1` — `decide` (без native_decide, в отличие от версии §7 variance_th2). -/
theorem Bpsi_three_kernel : VarianceTh2.Bpsi 3 (VarianceTh2.chiQ 3) = -1 / 3 := by
  have h2 : VarianceTh2.chiQ 3 (2 : ZMod 3) = -1 := by
    have h : (quadraticChar (ZMod 3) (2 : ZMod 3) : ℤ) = -1 := by decide
    change (quadraticChar (ZMod 3) (2 : ZMod 3) : ℂ) = -1
    rw [h]
    norm_num
  have hsum : (∑ k ∈ (Finset.Icc 1 (3 - 1) : Finset ℕ),
      (k : ℂ) * VarianceTh2.chiQ 3 (k : ZMod 3)) = -1 := by
    rw [show (Finset.Icc 1 (3 - 1) : Finset ℕ) = {1, 2} by decide]
    simp [h2]
    norm_num
  rw [VarianceTh2.Bpsi, hsum]
  norm_num

/-- **РЕДУКЦИЯ (алгебра, безусловно):** из моста `B_{χψ₃}(p) = −h` (h : ℕ)
следует `corr₃(p) = h/6`.  (B_{ψ₃} = −1/3 и χ(3)ψ₃(p) = 1 — оба множителя учтены.) -/
theorem corr3_eq_sixth_of_bridge {p h : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 1)
    (hB : VarianceTh2.BchiPsi p 3 (VarianceTh2.chiQ p) (VarianceTh2.chiQ 3)
      = -((h : ℕ) : ℂ)) :
    VarianceTh2.corr3 p = ((h : ℕ) : ℂ) / 6 := by
  have hχ := chiQ_three_mul p hp3 hp4
  unfold VarianceTh2.corr3
  rw [hB, Bpsi_three_kernel]
  linear_combination (((h : ℕ) : ℂ) / 6) * hχ

/-- `corr3Q p = h(−3p)/6` — рациональная «тень» поправки corr(3,p). -/
def corr3Q (p : ℕ) : ℚ := (VarianceTh2.hReduced (-(3 * (p : ℤ))) : ℚ) / 6

/-- Редукция в форме `corr3Q`: из моста B_{χψ₃}(p) = −h(−3p) следует
`corr3(p) = h(−3p)/6` (как элемент ℂ через ℚ). -/
theorem corr3_eq_corr3Q_of_bridge {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 1)
    (hB : VarianceTh2.BchiPsi p 3 (VarianceTh2.chiQ p) (VarianceTh2.chiQ 3)
      = -((VarianceTh2.hReduced (-(3 * (p : ℤ))) : ℕ) : ℂ)) :
    VarianceTh2.corr3 p = ((corr3Q p : ℚ) : ℂ) := by
  rw [corr3_eq_sixth_of_bridge (h := VarianceTh2.hReduced (-(3 * (p : ℤ)))) hp3 hp4 hB]
  unfold corr3Q
  push_cast
  ring

/-- **DEF-ЦЕЛЬ (мост K3p, открытая):** B_{χψ₃}(p) = −h(−3p) для всех p ≡ 1 mod 4
с ord_p(3) = (p−1)/2.  Математика: класс-числовой конвейер K3P (Q(√−3p),
дискр. −3p ≡ 1 mod 4, кольцо Z[(1+√−3p)/2]); численно подтверждено для 324 пар
(p < 10⁴; var_th2_research §2.3), включая p = 37 (−8 = −h(−111)) и p = 157. -/
def bridge3_goal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → p % 4 = 1 → orderOf (3 : ZMod p) = (p - 1) / 2 →
    VarianceTh2.BchiPsi p 3 (VarianceTh2.chiQ p) (VarianceTh2.chiQ 3)
      = -((VarianceTh2.hReduced (-(3 * (p : ℤ))) : ℕ) : ℂ)

/-- **DEF-ЦЕЛЬ (замкнутая форма corr для b = 3):** corr(3,p) = h(−3p)/6. -/
def corr3_class_goal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → p % 4 = 1 → orderOf (3 : ZMod p) = (p - 1) / 2 →
    VarianceTh2.corr3 p = ((corr3Q p : ℚ) : ℂ)

/-- **РЕДУКЦИЯ (безусловная):** из моста K3p следует замкнутая форма corr₃ = h(−3p)/6. -/
theorem corr3_class_goal_of_bridge (h : bridge3_goal) : corr3_class_goal := by
  intro p hp hp3 hp4 hord
  exact @corr3_eq_corr3Q_of_bridge p hp hp3 hp4 (@h p hp hp3 hp4 hord)

-- p = 37: обе стороны моста замкнуты --------------------------------------

theorem bridge3_at_37 :
    VarianceTh2.BchiPsi 37 3 (VarianceTh2.chiQ 37) (VarianceTh2.chiQ 3)
      = -((VarianceTh2.hReduced (-(3 * (37 : ℤ))) : ℕ) : ℂ) := by
  rw [show -(3 * (37 : ℤ)) = -111 by norm_num]
  exact VarianceTh2.BchiPsi_37_3_eq_h

theorem corr3_class_at_37 :
    VarianceTh2.corr3 37 = ((corr3Q 37 : ℚ) : ℂ) :=
  corr3_eq_corr3Q_of_bridge (p := 37) (by norm_num) (by norm_num) bridge3_at_37

theorem corr3Q_37 : corr3Q 37 = 4 / 3 := by
  unfold corr3Q
  rw [show -(3 * ((37 : ℕ) : ℤ)) = -111 by norm_num]
  rw [VarianceTh2.hReduced_neg111]
  norm_num

/-- То же в «десятичном» виде: corr(3,37) = (4/3 : ℚ), поднятое в ℂ. -/
theorem corr3_class_at_37_value : VarianceTh2.corr3 37 = ((4 / 3 : ℚ) : ℂ) := by
  rw [corr3_class_at_37, corr3Q_37]

/-- **σ²-форма Th.2 для p = 37, b = 3 через h(−111):**
σ² = T(3,37) + (2·3/36)·(h(−111)/6) = 2/3 + 2/9 = 8/9. -/
theorem th2_b3_37_via_class :
    VarianceStart.variance 18 (ConvS3Real.r3_d 37 3)
      = VarianceStart.T 3 37 + 2 * (3 : ℚ) / ((37 : ℚ) - 1)
          * (((VarianceTh2.hReduced (-111) : ℕ) : ℚ) / 6) := by
  rw [sigma_sq_37_b3, T_3_37, VarianceTh2.hReduced_neg111]
  norm_num

/-- **S-форма (∗∗) для p = 37, b = 3 через h(−111):**
Q = 18·T + 18·(b−1)²/4 + 3·(h(−111)/6) = 12 + 18 + 4 = 34. -/
theorem th2S_b3_37_via_class :
    VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 3)
      = (18 : ℚ) * VarianceStart.T 3 37 + (18 : ℚ) * ((3 : ℚ) - 1) ^ 2 / 4
        + (3 : ℚ) * (((VarianceTh2.hReduced (-111) : ℕ) : ℚ) / 6) := by
  rw [digitSumSq_37_b3, T_3_37, VarianceTh2.hReduced_neg111]
  norm_num

/-! ## §8. Якорь b = 2 (закрыт безусловно)

Th.2 (p ≡ 1 mod 4): X₁⁻ = X₂⁻ = ∅ ⇒ corr = 0, σ² = T(2,p) = 1/4 — общая теорема
`VarianceTh2.variance_th2_b2`.  Th.1 (p ≡ 3 mod 4): общая безусловная
`VarianceTh1Q.variance_th1_goal_unconditional`; витрина p = 7: σ² = 2/9. -/

/-- **Th.2 для b = 2 (общая, 0 sorry):** σ² = T(2,p) для всех p ≡ 1 mod 4
с ord_p(2) = (p−1)/2 (переиспользование `VarianceTh2.variance_th2_b2`). -/
theorem sigma_sq_b2 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 1)
    (hord : orderOf (2 : ZMod p) = (p - 1) / 2) :
    VarianceStart.variance ((p - 1) / 2) (ConvS3Real.r3_d p 2) = VarianceStart.T 2 p :=
  VarianceTh2.variance_th2_b2 p hp3 hp4 hord

/-- Значение: σ² = 1/4 (T(2,p) = 1/4, `VarianceTh2.T_two`). -/
theorem sigma_sq_b2_value (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 1)
    (hord : orderOf (2 : ZMod p) = (p - 1) / 2) :
    VarianceStart.variance ((p - 1) / 2) (ConvS3Real.r3_d p 2) = 1 / 4 := by
  rw [sigma_sq_b2 p hp3 hp4 hord, VarianceTh2.T_two]

/-- Свежий инстанс: p = 41, b = 2: σ² = 1/4 (ord_41(2) = 20 — §1). -/
theorem sigma_sq_41_b2 : VarianceStart.variance 20 (ConvS3Real.r3_d 41 2) = 1 / 4 :=
  sigma_sq_b2_value 41 (by norm_num) (by norm_num) orderOf_2_41

/-- Инстанс p = 17 (переиспользование `VarianceTh2.v17_b2_value`). -/
theorem sigma_sq_17_b2 : VarianceStart.variance 8 (ConvS3Real.r3_d 17 2) = 1 / 4 :=
  VarianceTh2.v17_b2_value

/-- **Th.1 для b = 2, p = 7** (общая безусловная теорема variance_th1q):
σ² = th1RHS(7,2). -/
theorem th1_b2_p7 :
    VarianceStart.variance 3 (ConvS3Real.r3_d 7 2) = VarianceStart.th1RHS 7 2 :=
  VarianceTh1Q.variance_th1_goal_unconditional 7 2 (by norm_num) (by norm_num)
    (by norm_num) GiriMean.giri_orderOf_2_7

/-- Значение: σ²(1/7 в базе 2) = 2/9. -/
theorem th1_b2_p7_value : VarianceStart.variance 3 (ConvS3Real.r3_d 7 2) = 2 / 9 := by
  rw [th1_b2_p7, VarianceStart.th1RHS_7]

/-! ## §9. Сводная таблица витрин -/

/-- **Витрины p = 37 (сводка):**
σ²(база 2, полный период 36) = 1/4;
σ²(база 3) = 8/9;  σ²(база 4) = 49/36;
B_{χψ₃} = −8;  corr₃ = 4/3. -/
theorem witnesses_table :
    VarianceStart.variance 36 (ConvS3Real.r3_d 37 2) = 1 / 4
      ∧ VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) = 8 / 9
      ∧ VarianceStart.variance 18 (ConvS3Real.r3_d 37 4) = 49 / 36
      ∧ VarianceTh2.BchiPsi 37 3 (VarianceTh2.chiQ 37) (VarianceTh2.chiQ 3) = -8
      ∧ VarianceTh2.corr3 37 = 4 / 3 :=
  ⟨sigma_sq_37_b2_full, sigma_sq_37_b3, sigma_sq_37_b4, BchiPsi_37_3, corr3_37⟩

end VarianceWitnesses
