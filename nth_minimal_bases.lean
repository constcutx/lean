import Mathlib

-- ============================================================
-- nth_minimal_bases.lean — МИНИМАЛЬНЫЕ БАЗЫ k-х РЕПТЕНДОВ + МИДИ-КОНТРПРИМЕРЫ
-- (план LEANIFY §24, §22; агент A9; 13.09.2026)
-- ============================================================
-- §24. МИНИМАЛЬНЫЕ БАЗЫ k-х РЕПТЕНДОВ.
--
-- ЧЕСТНОЕ ОПРЕДЕЛЕНИЕ (сверено с отчётами, на которые ссылается пункт 24):
--   * ath/research/nth_bases_stats.py / nth_bases_stats_report.md:
--         b_min(P, k) = min{ b ≥ 2 : ord_P(b) = (P−1)/k },   k | P−1,
--     т.е. наименьшая база b, в которой ПЕРИОД дроби 1/P в базе b равен
--     ровно (P−1)/k («P — k-й рептенд в базе b», ath/docs/nth_reptend_prime.tex).
--     Статистика (13.09.2026): P < 10^5, 9591 простых, 49 615 пар (P,k),
--     2 ≤ k ≤ 24, k | P−1; независимая валидация — 0 расхождений;
--     max b_min = 632 при P = 84181, k = 23 (d = (P−1)/k = 3660).
--   * В тексте ТЗ формулировка искажена («ord_P(b) | k»); верное условие —
--     РАВЕНСТВО ord_P(b) = (P−1)/k. Делимость k | P−1 — лишь необходимое и
--     достаточное условие СУЩЕСТВОВАНИЯ базы ([reptend_nk.lean, ReptendNK]).
--   * ВИТРИНЫ (P ≤ 61): 7→6, 13→5, 19→8, 31→15, 37→8, 43→2, 61→8, 67→3
--     (ath/docs/theorems.md, ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ 4; ath/research/reptend_n3_check.py).
--     Это ровно значения k = 3: b_min(P,3) — минимальная база 3-го рептенда
--     (целевой порядок (P−1)/3). Сверено с отчётом (пересчёт M2, 13.09):
--         b_min(7,3)=6, b_min(13,3)=5, b_min(19,3)=8, b_min(31,3)=15, b_min(37,3)=8.
--   * ЭТО НЕ МИНИМАЛЬНЫЕ ПЕРВООБРАЗНЫЕ КОРНИ: наименьший первообразный корень
--     равен 3 для P=7, 2 для P=13, 2 для P=19, 3 для P=31, 2 для P=37 —
--     ни одно из этих чисел не совпадает с b_min(P,3); у первообразного корня
--     порядок P−1, а у b_min(P,3) — втрое меньший порядок (P−1)/3.
--
-- Что доказано в файле (§1): витрины b_min(7,3) = 6, b_min(13,3) = 5,
-- b_min(19,3) = 8 (полностью: порядок через `orderOf_eq_iff` + `decide`,
-- минимальность перебором всех баз 2 ≤ b′ < b), а также b_min(31,3) = 15
-- и b_min(37,3) = 8 (та же полная схема). Остальные значения — данные
-- (nth_bases_stats_report.md), в Lean не берутся.
--
-- §22. МИДИ-КОНТРПРИМЕРЫ ДЛЯ СОСТАВНЫХ N.
--   Классическая теорема Миди (для простого p, чётного периода T = 2m):
--   половинки периода 1/p суммируются в 10^m − 1 (девятки). Для СОСТАВНЫХ N
--   это ломается (ath/research/vis10_midy_report.md §4.4; там же критерий:
--   A + B = 10^m − 1 ⟺ N | 10^m + 1 — проверен на 2399 составных N < 10^4):
--     * N = 21: 1/21 = 0.(047619), период T = 6, m = 3: 047 + 619 = 666 ≠ 999;
--     * N = 39: 1/39 = 0.(025641), период T = 6, m = 3: 025 + 641 = 666 ≠ 999.
--   Составные-исключения (Миди выполняется): N = 49, 77, 91 (для N = 77:
--   10³ ≡ −1 (mod 77), 012 + 987 = 999).
--   В файле: определения IsPeriod / midyHalfSum / Midy, витрины на ℚ
--   (1/21 = 47619/999999, 1/39 = 25641/999999), леммы not_midy_21, not_midy_39,
--   повёрнутые записи 047619 + 619047 = 666666, 025641 + 641025 = 666666,
--   эталоны простых (7: 142 + 857 = 999; 13: 076 + 923 = 999) и нарушение
--   критерия делимости для 21, 39.
--
-- В файле нет заглушек (sorry), аксиом, native_decide и переопределения
-- доверенной проверки ядра: все конечные проверки — `decide`/`norm_num`.
-- ============================================================

namespace NthMinimalBases

-- ============================================================
-- §1. МИНИМАЛЬНЫЕ БАЗЫ k-х РЕПТЕНДОВ (витрины: k = 3, P ≤ 61)
-- ============================================================

/-- `IsLeastBase P b d` — «`b` есть НАИМЕНЬШАЯ база `≥ 2` с порядком `d`»:
`orderOf b = d` в `ZMod P` (т.е. период дроби `1/P` в базе `b` равен ровно `d`)
и ни одна база `2 ≤ b' < b` не даёт порядка `d`. -/
def IsLeastBase (P b d : ℕ) : Prop :=
  2 ≤ b ∧ orderOf (b : ZMod P) = d ∧
    ∀ b' : ℕ, 2 ≤ b' → b' < b → orderOf (b' : ZMod P) ≠ d

/-- Сертификат «маленькой базы»: если `b^d ≠ 1`, то `orderOf b ≠ d`
(было бы `orderOf b = d`, то `b^d = b^(orderOf b) = 1` — `pow_orderOf_eq_one`). -/
theorem orderOf_ne_of_pow_ne_one {G : Type*} [Monoid G] {b : G} {d : ℕ}
    (h : b ^ d ≠ 1) : orderOf b ≠ d := by
  intro hd
  have hpow := pow_orderOf_eq_one b
  rw [hd] at hpow
  exact h hpow

-- --- Порядки конкретных баз (все — через orderOf_eq_iff: b^d = 1 и b^m ≠ 1
-- --- для 0 < m < d; конечный перебор — interval_cases + decide). ---

/-- `ord_7(6) = 2`: 6 ≡ −1 (mod 7), 6² = 36 ≡ 1, 6¹ ≠ 1. -/
theorem ord_7_6 : orderOf (6 : ZMod 7) = 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2)]
  refine ⟨by decide, ?_⟩
  intro m hm2 hm0
  interval_cases m <;> decide

/-- `ord_13(5) = 4`: 5² = 25 ≡ −1 (mod 13), 5⁴ ≡ 1; 5, 5², 5³ ≠ 1. -/
theorem ord_13_5 : orderOf (5 : ZMod 13) = 4 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  refine ⟨by decide, ?_⟩
  intro m hm4 hm0
  interval_cases m <;> decide

/-- `ord_19(8) = 6`: 8³ = 512 ≡ 512 − 494 = 18 ≡ −1 (mod 19), 8⁶ ≡ 1. -/
theorem ord_19_8 : orderOf (8 : ZMod 19) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm6 hm0
  interval_cases m <;> decide

/-- `ord_31(15) = 10`: 15⁵ ≡ −1 (mod 31) (15² ≡ 8, 15⁴ ≡ 2, 15⁵ ≡ 30), 15¹⁰ ≡ 1. -/
theorem ord_31_15 : orderOf (15 : ZMod 31) = 10 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 10)]
  refine ⟨by decide, ?_⟩
  intro m hm10 hm0
  interval_cases m <;> decide

/-- `ord_37(8) = 12`: 8⁶ ≡ −1 (mod 37) (8² ≡ 27, 8³ ≡ 31, 8⁶ ≡ 36), 8¹² ≡ 1. -/
theorem ord_37_8 : orderOf (8 : ZMod 37) = 12 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 12)]
  refine ⟨by decide, ?_⟩
  intro m hm12 hm0
  interval_cases m <;> decide

-- --- Дополнительные порядки баз, нужные для МИНИМАЛЬНОСТИ (у этих баз
-- --- целевая степень равна 1, поэтому «сертификат малой базы» не проходит). ---

/-- `ord_19(7) = 3`: 7³ = 343 = 19·18 + 1 ≡ 1; 7 ≠ 1, 7² = 49 ≡ 11 ≠ 1.
(Для цели d = 6: 7⁶ = 1, но порядок 3 ≠ 6 — база 7 не даёт 3-го рептенда.)
Запись `↑7` (Nat.cast) выбрана так, чтобы лемма переписывала цели вида
`orderOf (b' : ZMod 19)` при `b' = 7` (см. `b_min_19`). -/
theorem ord_19_7 : orderOf ((7 : ℕ) : ZMod 19) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨by decide, ?_⟩
  intro m hm3 hm0
  interval_cases m <;> decide

/-- `ord_31(2) = 5`: 2⁵ = 32 ≡ 1 (mod 31); 2, 4, 8, 16 ≠ 1. (Запись `↑2` — см. `ord_19_7`.) -/
theorem ord_31_2 : orderOf ((2 : ℕ) : ZMod 31) = 5 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  refine ⟨by decide, ?_⟩
  intro m hm5 hm0
  interval_cases m <;> decide

/-- `ord_31(4) = 5`: 4⁵ = 1024 = 31·33 + 1 ≡ 1; 4, 16, 2, 8 ≠ 1. (Запись `↑4` — см. `ord_19_7`.) -/
theorem ord_31_4 : orderOf ((4 : ℕ) : ZMod 31) = 5 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  refine ⟨by decide, ?_⟩
  intro m hm5 hm0
  interval_cases m <;> decide

/-- `ord_31(8) = 5`: 8⁵ = 32768 = 31·1057 + 1 ≡ 1; 8, 2, 16, 4 ≠ 1. (Запись `↑8` — см. `ord_19_7`.) -/
theorem ord_31_8 : orderOf ((8 : ℕ) : ZMod 31) = 5 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  refine ⟨by decide, ?_⟩
  intro m hm5 hm0
  interval_cases m <;> decide

/-- `ord_37(6) = 4`: 6⁴ = 1296 = 37·35 + 1 ≡ 1; 6 ≠ 1, 6² = 36 ≡ −1 ≠ 1,
6³ ≡ 31 ≠ 1. (Для цели d = 12: 6¹² = 1, но порядок 4 ≠ 12;
запись `↑6` — см. `ord_19_7`.) -/
theorem ord_37_6 : orderOf ((6 : ℕ) : ZMod 37) = 4 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  refine ⟨by decide, ?_⟩
  intro m hm4 hm0
  interval_cases m <;> decide

-- --- ВИТРИНЫ: b_min(P, 3) для P = 7, 13, 19, 31, 37 (все — с полной
-- --- минимальностью: перебор ВСЕХ баз 2 ≤ b' < b). ---
-- Целевой порядок 3-го рептенда: d = (P−1)/3.

/-- ВИТРИНА 7→6: b_min(7,3) = 6, т.е. 6 — наименьшая база с ord_7(b) = (7−1)/3 = 2. -/
theorem b_min_7 : IsLeastBase 7 6 2 := by
  refine ⟨by norm_num, ord_7_6, ?_⟩
  intro b' hb2 hb6
  interval_cases b' <;> exact orderOf_ne_of_pow_ne_one (by decide)

/-- ВИТРИНА 13→5: b_min(13,3) = 5, т.е. 5 — наименьшая база с ord_13(b) = 4. -/
theorem b_min_13 : IsLeastBase 13 5 4 := by
  refine ⟨by norm_num, ord_13_5, ?_⟩
  intro b' hb2 hb5
  interval_cases b' <;> exact orderOf_ne_of_pow_ne_one (by decide)

/-- ВИТРИНА 19→8: b_min(19,3) = 8, т.е. 8 — наименьшая база с ord_19(b) = 6.
Перебор b' = 2..7: базы 2,3,4,5,6 дают b'⁶ ≠ 1 (orderOf_ne_of_pow_ne_one),
база 7 имеет порядок 3 (ord_19_7), т.е. 7⁶ = 1, но 3 ≠ 6. -/
theorem b_min_19 : IsLeastBase 19 8 6 := by
  refine ⟨by norm_num, ord_19_8, ?_⟩
  intro b' hb2 hb8
  interval_cases b'
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · rw [ord_19_7]; norm_num

/-- ВИТРИНА 31→15: b_min(31,3) = 15, т.е. 15 — наименьшая база с ord_31(b) = 10.
Перебор b' = 2..14: базы 2, 4, 8 имеют порядок 5 (ord_31_2/4/8), остальные
дают b'¹⁰ ≠ 1. -/
theorem b_min_31 : IsLeastBase 31 15 10 := by
  refine ⟨by norm_num, ord_31_15, ?_⟩
  intro b' hb2 hb15
  interval_cases b'
  · rw [ord_31_2]; norm_num
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · rw [ord_31_4]; norm_num
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · rw [ord_31_8]; norm_num
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)

/-- ВИТРИНА 37→8: b_min(37,3) = 8, т.е. 8 — наименьшая база с ord_37(b) = 12.
Перебор b' = 2..7: базы 2,3,4,5,7 дают b'¹² ≠ 1, база 6 имеет порядок 4
(ord_37_6; 6¹² = 1, но 4 ≠ 12). -/
theorem b_min_37 : IsLeastBase 37 8 12 := by
  refine ⟨by norm_num, ord_37_8, ?_⟩
  intro b' hb2 hb8
  interval_cases b'
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · exact orderOf_ne_of_pow_ne_one (by decide)
  · rw [ord_37_6]; norm_num
  · exact orderOf_ne_of_pow_ne_one (by decide)

/-- Сводная витрина §1 (пункт 24): три главные пары плана (P≤19). -/
theorem b_min_showcases :
    IsLeastBase 7 6 2 ∧ IsLeastBase 13 5 4 ∧ IsLeastBase 19 8 6 :=
  ⟨b_min_7, b_min_13, b_min_19⟩

-- ============================================================
-- §2. МИДИ-КОНТРПРИМЕРЫ: СОСТАВНЫЕ N = 21, 39 (пункт 22)
-- ============================================================

/-- `IsPeriod N T` — «`T` есть период разложения `1/N` по базе 10»:
`T > 0`, `10^T ≡ 1 (mod N)` и никакое меньшее положительное `e` не даёт
`10^e ≡ 1 (mod N)` (минимальность периода). -/
def IsPeriod (N T : ℕ) : Prop :=
  0 < T ∧ 10 ^ T % N = 1 ∧ ∀ e : ℕ, 0 < e → e < T → 10 ^ e % N ≠ 1

/-- Полусумма Миди: период дроби `1/N` как `T`-значное число
`C = (10^T − 1)/N` (с ведущими нулями) режется пополам на блоки по `m = T/2`
цифр; `A = ⌊C/10^m⌋`, `B = C mod 10^m`; возвращается `A + B`. -/
def midyHalfSum (N T : ℕ) : ℕ :=
  (10 ^ T - 1) / N / 10 ^ (T / 2) + (10 ^ T - 1) / N % 10 ^ (T / 2)

/-- `Midy N` — «для `N` выполняется равенство Миди»: для (единственного)
периода `T` дроби `1/N` чётной длины половинки периода суммируются в
`10^(T/2) − 1` (девятки). Для простого `N` с чётным периодом это теорема
(`midy_general.lean`, `MidyGeneral.mg_main`); для составных — не всегда. -/
def Midy (N : ℕ) : Prop :=
  ∀ T : ℕ, IsPeriod N T → 2 ∣ T → midyHalfSum N T = 10 ^ (T / 2) - 1

-- --- N = 21 ---

/-- Период 1/21: `ord_21(10) = 6` (10² ≡ 16, 10³ ≡ 13, 10⁴ ≡ 4, 10⁵ ≡ 19;
10⁶ ≡ 1), делители 6: 1, 2, 3 — не годятся. -/
theorem period_21 : IsPeriod 21 6 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro e he0 he6
  interval_cases e <;> decide

/-- Витрина N = 21: `1/21 = 47619/999999 = 0.(047619)`; половинки 047 и 619
(блоки по m = 3 цифры) дают 47 + 619 = 666 вместо 999. -/
theorem midyHalfSum_21 : midyHalfSum 21 6 = 666 := by
  norm_num [midyHalfSum]

/-- КОНТРПРИМЕР: равенство Миди ЛОЖНО для N = 21. -/
theorem not_midy_21 : ¬ Midy 21 := by
  intro h
  have hh : midyHalfSum 21 6 = 10 ^ (6 / 2) - 1 := h 6 period_21 (by norm_num)
  rw [midyHalfSum_21] at hh
  norm_num at hh

-- --- N = 39 ---

/-- Период 1/39: `ord_39(10) = 6` (10² ≡ 22, 10³ ≡ 25, 10⁴ ≡ 16, 10⁵ ≡ 4;
10⁶ ≡ 1), делители 6: 1, 2, 3 — не годятся. -/
theorem period_39 : IsPeriod 39 6 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro e he0 he6
  interval_cases e <;> decide

/-- Витрина N = 39: `1/39 = 25641/999999 = 0.(025641)`; половинки 025 и 641
дают 25 + 641 = 666 вместо 999. -/
theorem midyHalfSum_39 : midyHalfSum 39 6 = 666 := by
  norm_num [midyHalfSum]

/-- КОНТРПРИМЕР: равенство Миди ЛОЖНО для N = 39. -/
theorem not_midy_39 : ¬ Midy 39 := by
  intro h
  have hh : midyHalfSum 39 6 = 10 ^ (6 / 2) - 1 := h 6 period_39 (by norm_num)
  rw [midyHalfSum_39] at hh
  norm_num at hh

-- --- Точные витрины на рациональных (формулировка ТЗ дословно) ---

/-- Точная запись контрпримера N = 21: `1/21 = 0.(047619)`,
т.е. `1/21 = 47619/999999`; разложение периода на полублоки 047 = 47 и 619,
сумма 47 + 619 = 666 ≠ 999. -/
theorem not_midy_21_witness :
    (1 : ℚ) / 21 = 47619 / 999999 ∧
    (47619 : ℕ) = 47 * 10 ^ 3 + 619 ∧
    (47 : ℕ) + 619 = 666 ∧
    (666 : ℕ) ≠ 999 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Точная запись контрпримера N = 39: `1/39 = 0.(025641)`,
т.е. `1/39 = 25641/999999`; полублоки 025 = 25 и 641, сумма 25 + 641 = 666 ≠ 999. -/
theorem not_midy_39_witness :
    (1 : ℚ) / 39 = 25641 / 999999 ∧
    (25641 : ℕ) = 25 * 10 ^ 3 + 641 ∧
    (25 : ℕ) + 641 = 666 ∧
    (666 : ℕ) ≠ 999 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Повёрнутая запись (сдвиг на половину периода) для N = 21, дословно как
в плане: 047619 + 619047 = 666666 (та же сумма 666 полублоков). -/
theorem rotation_21 : (47619 : ℕ) + 619047 = 666666 := by norm_num

/-- Повёрнутая запись для N = 39, дословно как в плане:
025641 + 641025 = 666666. -/
theorem rotation_39 : (25641 : ℕ) + 641025 = 666666 := by norm_num

-- --- Эталоны: у простых Миди работает ---

/-- Эталон (простое p = 7): половинки 142 и 857 дают ровно 999. -/
theorem midyHalfSum_7 : midyHalfSum 7 6 = 999 := by norm_num [midyHalfSum]

/-- Эталон (простое p = 13): 076 + 923 = 999. -/
theorem midyHalfSum_13 : midyHalfSum 13 6 = 999 := by norm_num [midyHalfSum]

-- --- Связь с критерием vis10_midy_report §4.4 (для T = 2m: Миди ⟺ N | 10^m + 1) ---

/-- Критерий Миди нарушен для N = 21 = 3·7: `21 ∤ 10³ + 1 = 1001 = 7·11·13`
(7 | 1001, но 3 ∤ 1001, значит и 21 ∤ 1001). -/
theorem not_dvd_21 : ¬ 21 ∣ 10 ^ 3 + 1 := by norm_num

/-- Критерий Миди нарушен для N = 39 = 3·13: `39 ∤ 1001 = 7·11·13`. -/
theorem not_dvd_39 : ¬ 39 ∣ 10 ^ 3 + 1 := by norm_num

-- --- Составное-ИСКЛЮЧЕНИЕ: N = 77 (Миди держится, т.к. 77 | 10³ + 1) ---

/-- Критерий Миди для N = 77 выполнен: `77 | 10³ + 1 = 1001` (1001 = 7·11·13). -/
theorem dvd_77 : 77 ∣ 10 ^ 3 + 1 := by norm_num

/-- Витрина N = 77 (составное, но Миди работает): `1/77 = 0.(012987)`,
половинки 012 и 987 дают 12 + 987 = 999. -/
theorem midyHalfSum_77 : midyHalfSum 77 6 = 999 := by norm_num [midyHalfSum]

/-- Контрпримеры к Миди в одной лемме (сводка пункта 22). -/
theorem midy_counterexamples : ¬ Midy 21 ∧ ¬ Midy 39 :=
  ⟨not_midy_21, not_midy_39⟩

end NthMinimalBases
