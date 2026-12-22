/-
  sum_digits_orbits.lean — СУММА ЦИФР ПЕРИОДА 1/P В БАЗЕ b НА ОРБИТЕ СТЕПЕНЕЙ:
  ОБОБЩЕНИЕ НА ЛЮБОЙ ПЕРИОД T = ord_p(b) (T | p − 1).

  МАТЕМАТИКА.
  p — простое, gcd(b, p) = 1, T = orderOf (b : ZMod p) — длина периода дроби
  1/p в базе b (T | p − 1 по теореме Лагранжа, см. orderOf_dvd_pred). Остатки и
  цифры периода (та же модель, что в binary_basic.lean):
      r_i = b^i mod p          (r_0 = 1, r_{i+1} = (b·r_i) mod p),
      d_i = (b · r_i) / p      (i = 0, …, T − 1).
  Шаг длинного деления: b·r_i = p·d_i + r_{i+1}  (Nat.div_add_mod; dig_step).

  §1. ЦИКЛИЧНОСТЬ. Из b^T ≡ 1 (mod p) (orderOf-условие: pow_orderOf_eq_one)
      следует r_T = r_0 (= 1 при p > 1) — цикл замкнулся на периоде.

  §2 (ГЛАВНОЕ) — ТЕЛЕСКОП-ТОЖДЕСТВО. Суммируя шаг деления по i < T:
      b·Σ r_i = p·Σ d_i + Σ r_{i+1},
  и сдвигая Σ_{i<T} r_{i+1} = Σ_{i<T} r_i (вот где нужна цикличность §1),
  получаем формулу без деления
      p · Σ_{i<T} d_i = (b − 1) · Σ_{i<T} r_i
  и её делённую форму Σ d_i = (b − 1)·Σ r_i / p (p > 0).

  ВАЖНО: §2 НЕ требует ни простоты p, ни gcd(b,p) = 1 — нужна лишь цикличность
  b^T ≡ 1 (mod p). Для полного периода T = p − 1 (b — примитивный корень) это
  в точности `BinaryBasic.sum_dig_mul`, а с суммой остатков Σ r_i = p(p−1)/2 —
  формула (Σ d_i)·2 = (b−1)(p−1) (`BinaryBasic.sum_digits_full`). Настоящий файл
  даёт обобщение на T = ord_p(b) (T | p − 1), в частности на k-е рептенды
  T = (p−1)/k (§4): формула зависит только от T и не требует знания k.

  ПЕРЕИСПОЛЬЗОВАНИЕ. `import binary_basic` — из него взяты определения `r`, `dig`
  и лемма шага `dig_step` (namespace BinaryBasic); обобщающие теоремы — ниже.

  СОДЕРЖАНИЕ.
  §0. Вспомогательное: сдвиг суммы по циклу (sum_range_shift_of_eq),
      «orderOf = N по проверке степеней» (orderOf_eq_of_pow).
  §1. Цикличность: r_cycle_of_pow_eq_one, r_cycle_orderOf, r_zero_eq_one,
      r_orderOf_eq_one; T | p − 1 (orderOf_dvd_pred).
  §2. Главное: sum_r_shift_of_cycle, b_mul_sum_r_eq, dig_sum_mul_of_cycle,
      dig_sum_mul (главная форма задачи), dig_sum_mul_orderOf, dig_sum_eq_div;
      сверка с полным периодом: full_period_binary_basic, full_period_via_orbits.
  §3. Свидетели p = 13, b = 5, T = 4: Σ d_i = 8, Σ r_i = 26, 13·8 = 4·26 = 104
      (orderOf_13_5, sum_dig_13_5, sum_r_13_5, witness_13_5, witness_13_5_eq_104,
      witness_13_5_values, witness_13_5_setting).
  §4. Бонус: k-е рептенды T = (p − 1)/k (dig_sum_mul_kth, dig_sum_eq_div_kth)
      и свидетели: p = 7, b = 2, k = 2 (T = 3); p = 13, b = 3, k = 4 (T = 3).

  Запрещённые конструкции (sorry/axiom/native_decide/unsafe) не используются:
  численные факты — `decide`/`norm_num`, цикличность — `pow_orderOf_eq_one`
  и `ZMod.natCast_eq_natCast_iff'`.
-/

import Mathlib
import binary_basic

open Finset

open scoped BigOperators

namespace SumDigitsOrbits

-- Определения остатка r и цифры dig, а также тождество шага деления dig_step
-- переиспользуются из BinaryBasic (binary_basic.lean).
open BinaryBasic (r dig dig_step)

-- ============================================================
-- §0. ВСПОМОГАТЕЛЬНЫЕ ЛЕММЫ
-- ============================================================

/-- Сдвиг суммы по циклу: если f T = f 0, то Σ_{i<T} f (i+1) = Σ_{i<T} f i.
Сравниваем `Finset.sum_range_succ'` (Σ_{i<T+1} f i = Σ_{i<T} f (i+1) + f 0)
и `Finset.sum_range_succ` (Σ_{i<T+1} f i = Σ_{i<T} f i + f T): обе равны одной
и той же сумме, а f T = f 0 — сокращаем слагаемое. -/
theorem sum_range_shift_of_eq {T : ℕ} {f : ℕ → ℕ} (h : f T = f 0) :
    (∑ i ∈ Finset.range T, f (i + 1)) = ∑ i ∈ Finset.range T, f i := by
  have h1 : (∑ i ∈ Finset.range (T + 1), f i)
      = (∑ i ∈ Finset.range T, f (i + 1)) + f 0 := Finset.sum_range_succ' f T
  have h2 : (∑ i ∈ Finset.range (T + 1), f i)
      = (∑ i ∈ Finset.range T, f i) + f T := Finset.sum_range_succ f T
  rw [h] at h2
  exact Nat.add_right_cancel (h1.symm.trans h2)

/-- orderOf = N по проверке степеней: если b^N = 1 (N ≠ 0) и b^d ≠ 1 для всех
собственных делителей d | N, то orderOf (b : ZMod p) = N. Техника — как в
x_alt_kn.lean (xkn_orderOf_eq_of_pow); нужна для численных свидетелей (§3, §4),
т.к. `orderOf` невычислим (Nat.find), и `decide` напрямую его не берёт. -/
theorem orderOf_eq_of_pow {p b N : ℕ} (hN : N ≠ 0)
    (hpow : (b : ZMod p) ^ N = 1)
    (hne : ∀ d : ℕ, d ∣ N → d < N → (b : ZMod p) ^ d ≠ 1) :
    orderOf (b : ZMod p) = N := by
  have hdvd : orderOf (b : ZMod p) ∣ N :=
    (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpow
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · by_contra hlt
    exact (hne (orderOf (b : ZMod p)) hdvd (Nat.lt_of_not_le hlt))
      (pow_orderOf_eq_one (x := (b : ZMod p)))

-- ============================================================
-- §1. ЦИКЛИЧНОСТЬ НА ПЕРИОДЕ T = orderOf (b : ZMod p)
-- ============================================================

/-- ЦИКЛИЧНОСТЬ (§1), общая форма: если b^T ≡ 1 (mod p), то r_T = r_0.
Переход «b^T = 1 в ZMod p» → «b^T mod p = 1 mod p» — natCast_eq_natCast_iff'. -/
theorem r_cycle_of_pow_eq_one (p b T : ℕ) (hroot : (b : ZMod p) ^ T = 1) :
    r p b T = r p b 0 := by
  dsimp [BinaryBasic.r]
  exact (ZMod.natCast_eq_natCast_iff' (b ^ T) 1 p).mp (by push_cast; exact hroot)

/-- ЦИКЛИЧНОСТЬ (§1): r_T = r_0 при T = orderOf (b : ZMod p) — прямо из
b^{orderOf b} = 1 (pow_orderOf_eq_one). -/
theorem r_cycle_orderOf (p b : ℕ) :
    r p b (orderOf (b : ZMod p)) = r p b 0 :=
  r_cycle_of_pow_eq_one p b (orderOf (b : ZMod p)) (pow_orderOf_eq_one (b : ZMod p))

/-- r_0 = b^0 mod p = 1 при p > 1. -/
theorem r_zero_eq_one (p b : ℕ) (hp : 1 < p) : r p b 0 = 1 :=
  Nat.mod_eq_of_lt hp

/-- ЦИКЛИЧНОСТЬ (§1), форма «возврат в 1»: r_T = 1 при p > 1. -/
theorem r_orderOf_eq_one (p b : ℕ) (hp : 1 < p) :
    r p b (orderOf (b : ZMod p)) = 1 := by
  rw [r_cycle_orderOf]
  exact r_zero_eq_one p b hp

/-- Контекстное следствие: T = orderOf (b : ZMod p) делит p − 1 (теорема
Лагранжа/Ферма для группы (ZMod p)ˣ: |(ZMod p)ˣ| = p − 1, порядок делит
размер группы). В §2 не используется — там достаточно одной цикличности. -/
theorem orderOf_dvd_pred (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    orderOf (b : ZMod p) ∣ p - 1 :=
  ZMod.orderOf_dvd_card_sub_one (BinaryBasic.b_cast_ne_zero p b hcop)

-- ============================================================
-- §2. ГЛАВНОЕ: ТЕЛЕСКОП-ТОЖДЕСТВО p·Σd = (b−1)·Σr
-- ============================================================

/-- Сдвиг сумм остатков по циклу: Σ_{i<T} r_{i+1} = Σ_{i<T} r_i при r_T = r_0
(следствие цикличности §1 для конкретной функции f = r p b). -/
theorem sum_r_shift_of_cycle (p b T : ℕ) (hcycle : r p b T = r p b 0) :
    (∑ i ∈ Finset.range T, r p b (i + 1)) = ∑ i ∈ Finset.range T, r p b i :=
  sum_range_shift_of_eq (f := r p b) hcycle

/-- Просуммированный шаг деления: b·Σ r_i = p·Σ d_i + Σ r_i.
Тождество шага b·r_i = p·d_i + r_{i+1} (dig_step) суммируется по i < T,
и сдвиг Σ r_{i+1} = Σ r_i (цикличность, hcycle) заменяет второй остаток. -/
theorem b_mul_sum_r_eq (p b T : ℕ) (hcycle : r p b T = r p b 0) :
    b * (∑ i ∈ Finset.range T, r p b i)
      = p * (∑ i ∈ Finset.range T, dig p b i) + ∑ i ∈ Finset.range T, r p b i := by
  have hshift := sum_r_shift_of_cycle p b T hcycle
  calc b * (∑ i ∈ Finset.range T, r p b i)
      = ∑ i ∈ Finset.range T, b * r p b i :=
        Finset.mul_sum (Finset.range T) (r p b) b
    _ = ∑ i ∈ Finset.range T, (p * dig p b i + r p b (i + 1)) :=
        Finset.sum_congr rfl (fun i _ => dig_step p b i)
    _ = (∑ i ∈ Finset.range T, p * dig p b i) + ∑ i ∈ Finset.range T, r p b (i + 1) :=
        Finset.sum_add_distrib
    _ = p * (∑ i ∈ Finset.range T, dig p b i) + ∑ i ∈ Finset.range T, r p b (i + 1) := by
        rw [Finset.mul_sum (Finset.range T) (dig p b) p]
    _ = p * (∑ i ∈ Finset.range T, dig p b i) + ∑ i ∈ Finset.range T, r p b i := by
        rw [hshift]

/-- §2, форма без деления: (b−1)·Σ r_i = p·Σ d_i.
Из b·Σr = p·Σd + Σr вычитаем Σr (равенство точное, натуральное вычитание
законно). -/
theorem dig_sum_mul_of_cycle (p b T : ℕ) (hcycle : r p b T = r p b 0) :
    (b - 1) * (∑ i ∈ Finset.range T, r p b i)
      = p * (∑ i ∈ Finset.range T, dig p b i) := by
  have hmain := b_mul_sum_r_eq p b T hcycle
  have hsub : b * (∑ i ∈ Finset.range T, r p b i) - (∑ i ∈ Finset.range T, r p b i)
      = p * (∑ i ∈ Finset.range T, dig p b i) := by omega
  rw [Nat.sub_mul, one_mul]
  exact hsub

/-- ГЛАВНАЯ ТЕОРЕМА (§2): если b^T ≡ 1 (mod p), то
p · Σ_{i<T} d_i = (b − 1) · Σ_{i<T} r_i — «сумма цифр периода, умноженная на p,
равна (b−1), умноженному на сумму остатков» (форма без деления). -/
theorem dig_sum_mul (p b T : ℕ) (hroot : (b : ZMod p) ^ T = 1) :
    p * (∑ i ∈ Finset.range T, dig p b i)
      = (b - 1) * (∑ i ∈ Finset.range T, r p b i) :=
  (dig_sum_mul_of_cycle p b T (r_cycle_of_pow_eq_one p b T hroot)).symm

/-- ГЛАВНАЯ ТЕОРЕМА (§2) для периода T = orderOf (b : ZMod p) — без гипотез:
p · Σ_{i<T} d_i = (b − 1) · Σ_{i<T} r_i, где T = ord_p(b). -/
theorem dig_sum_mul_orderOf (p b : ℕ) :
    p * (∑ i ∈ Finset.range (orderOf (b : ZMod p)), dig p b i)
      = (b - 1) * (∑ i ∈ Finset.range (orderOf (b : ZMod p)), r p b i) :=
  dig_sum_mul p b (orderOf (b : ZMod p)) (pow_orderOf_eq_one (b : ZMod p))

/-- Делённая форма §2 (при p > 0): Σ_{i<T} d_i = (b − 1)·Σ_{i<T} r_i / p. -/
theorem dig_sum_eq_div (p b T : ℕ) (hp : 0 < p) (hcycle : r p b T = r p b 0) :
    (∑ i ∈ Finset.range T, dig p b i)
      = (b - 1) * (∑ i ∈ Finset.range T, r p b i) / p := by
  have h := dig_sum_mul_of_cycle p b T hcycle
  rw [h]
  exact (Nat.mul_div_right (∑ i ∈ Finset.range T, dig p b i) (m := p) hp).symm

/-- Сверка с полным периодом: при T = p − 1 (orderOf (b : ZMod p) = p − 1)
обобщённая формула §2 — это в точности `BinaryBasic.sum_dig_mul`
(цитируем её напрямую; так подтверждается переиспользование binary_basic). -/
theorem full_period_binary_basic (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (b - 1) * (∑ i ∈ Finset.range (p - 1), r p b i)
      = p * (∑ i ∈ Finset.range (p - 1), dig p b i) :=
  BinaryBasic.sum_dig_mul p b hcop hord

/-- То же самое, но выведенное из обобщённого §2 (через orderOf-цикличность):
показывает, что §2 действительно обобщает полный период. -/
theorem full_period_via_orbits (p b : ℕ) (hord : orderOf (b : ZMod p) = p - 1) :
    (b - 1) * (∑ i ∈ Finset.range (p - 1), r p b i)
      = p * (∑ i ∈ Finset.range (p - 1), dig p b i) := by
  have hroot : (b : ZMod p) ^ (p - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod p)
  exact dig_sum_mul_of_cycle p b (p - 1) (r_cycle_of_pow_eq_one p b (p - 1) hroot)

-- ============================================================
-- §3. СВИДЕТЕЛИ: p = 13, b = 5, T = 4 (Σd = 8, Σr = 26, 13·8 = 4·26 = 104)
-- ============================================================

/-- Порядок: ord_13(5) = 4 (5^4 ≡ 1 (mod 13), а 5^1, 5^2 ≢ 1; проверка
делителей 4 через `decide` — orderOf невычислим, считаем степени). -/
theorem orderOf_13_5 : orderOf ((5 : ℕ) : ZMod 13) = 4 := by
  refine orderOf_eq_of_pow (p := 13) (b := 5) (N := 4) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d
    · norm_num at hd
    · decide
    · decide
    · norm_num at hd

/-- Сумма цифр: Σ_{i<4} d_i = 0 + 1 + 4 + 3 = 8 (1/13 = 0.0143̄₅). -/
theorem sum_dig_13_5 : (∑ i ∈ Finset.range 4, dig 13 5 i) = 8 := by decide

/-- Сумма остатков: Σ_{i<4} r_i = 1 + 5 + 12 + 8 = 26. -/
theorem sum_r_13_5 : (∑ i ∈ Finset.range 4, r 13 5 i) = 26 := by decide

/-- §3 ГЛАВНЫЙ СВИДЕТЕЛЬ: тождество §2 при p = 13, b = 5, T = orderOf = 4
(выведено из dig_sum_mul_orderOf переписыванием, без пересчёта). -/
theorem witness_13_5 :
    13 * (∑ i ∈ Finset.range 4, dig 13 5 i)
      = (5 - 1) * (∑ i ∈ Finset.range 4, r 13 5 i) := by
  have h := dig_sum_mul_orderOf 13 5
  rwa [orderOf_13_5] at h

/-- §3 ЧИСЛОВОЕ СЛЕДСТВИЕ: 13·8 = 4·26 = 104 — равенство свидетеля в числах
(само равенство 13·8 = 4·26 получено из §2, а не пересчётом). -/
theorem witness_13_5_eq_104 : 13 * 8 = 4 * 26 ∧ 13 * 8 = 104 ∧ 4 * 26 = 104 := by
  have h : 13 * 8 = 4 * 26 := by
    calc 13 * 8 = 13 * (∑ i ∈ Finset.range 4, dig 13 5 i) := by rw [sum_dig_13_5]
      _ = (5 - 1) * (∑ i ∈ Finset.range 4, r 13 5 i) := by
            rw [← orderOf_13_5]
            exact dig_sum_mul_orderOf 13 5
      _ = (5 - 1) * 26 := by rw [sum_r_13_5]
      _ = 4 * 26 := by norm_num
  exact ⟨h, by norm_num, by norm_num⟩

/-- §3 контрольная сводка значений свидетеля. -/
theorem witness_13_5_values :
    (∑ i ∈ Finset.range 4, dig 13 5 i) = 8
      ∧ (∑ i ∈ Finset.range 4, r 13 5 i) = 26
      ∧ 13 * 8 = 4 * 26 :=
  ⟨sum_dig_13_5, sum_r_13_5, by norm_num⟩

/-- gcd(5, 13) = 1 (условие задачи: b взаимно просто с p). -/
theorem coprime_13_5 : Nat.Coprime 13 5 := by
  have h13 : Nat.Prime 13 := by norm_num
  rw [h13.coprime_iff_not_dvd]
  intro h
  have hle : 13 ≤ 5 := Nat.le_of_dvd (by norm_num) h
  omega

/-- §3: условия задачи выполнены: p = 13 простое, gcd(5, 13) = 1, T = 4.
Замечание: T = 4 ≠ 12 = p − 1, так что 1/13 в базе 5 — «третий рептенд»
(T = (p−1)/3): формула полного периода binary_basic здесь неприменима,
работает именно обобщение §2. -/
theorem witness_13_5_setting :
    Nat.Prime 13 ∧ Nat.Coprime 13 5 ∧ orderOf ((5 : ℕ) : ZMod 13) = 4 :=
  ⟨by norm_num, coprime_13_5, orderOf_13_5⟩

-- ============================================================
-- §4 (БОНУС). k-е РЕПТЕНДЫ: T = (p − 1)/k
-- ============================================================

/-- §4: формула для k-х рептендов. Знание k не нужно: гипотеза hT лишь
говорит, что T = (p−1)/k совпадает с orderOf (b : ZMod p); подставляем
T := (p−1)/k в §2 и получаем p·Σ d_i = (b−1)·Σ r_i на отрезке i < (p−1)/k. -/
theorem dig_sum_mul_kth (p b k : ℕ) (hT : orderOf (b : ZMod p) = (p - 1) / k) :
    p * (∑ i ∈ Finset.range ((p - 1) / k), dig p b i)
      = (b - 1) * (∑ i ∈ Finset.range ((p - 1) / k), r p b i) := by
  have hroot : (b : ZMod p) ^ ((p - 1) / k) = 1 := by
    rw [← hT]
    exact pow_orderOf_eq_one (b : ZMod p)
  exact dig_sum_mul p b ((p - 1) / k) hroot

/-- §4, делённая форма: Σ_{i<(p−1)/k} d_i = (b−1)·Σ r_i / p. -/
theorem dig_sum_eq_div_kth (p b k : ℕ) (hT : orderOf (b : ZMod p) = (p - 1) / k)
    (hp : 0 < p) :
    (∑ i ∈ Finset.range ((p - 1) / k), dig p b i)
      = (b - 1) * (∑ i ∈ Finset.range ((p - 1) / k), r p b i) / p := by
  have hroot : (b : ZMod p) ^ ((p - 1) / k) = 1 := by
    rw [← hT]
    exact pow_orderOf_eq_one (b : ZMod p)
  exact dig_sum_eq_div p b ((p - 1) / k) hp (r_cycle_of_pow_eq_one p b ((p - 1) / k) hroot)

/-- ord_7(2) = 3 (2^3 = 8 ≡ 1; 2^1, 2^2 ≢ 1). -/
theorem orderOf_7_2 : orderOf ((2 : ℕ) : ZMod 7) = 3 := by
  refine orderOf_eq_of_pow (p := 7) (b := 2) (N := 3) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d
    · norm_num at hd
    · decide
    · decide

/-- Σ_{i<3} d_i = 0 + 0 + 1 = 1 (1/7 = 0.001001…₂). -/
theorem sum_dig_7_2 : (∑ i ∈ Finset.range 3, dig 7 2 i) = 1 := by decide

/-- Σ_{i<3} r_i = 1 + 2 + 4 = 7. -/
theorem sum_r_7_2 : (∑ i ∈ Finset.range 3, r 7 2 i) = 7 := by decide

/-- §4 свидетель: p = 7, b = 2, k = 2, T = (7−1)/2 = 3; 7·1 = 1·7 = 7. -/
theorem witness_7_2_kth :
    7 * (∑ i ∈ Finset.range 3, dig 7 2 i)
      = (2 - 1) * (∑ i ∈ Finset.range 3, r 7 2 i) := by
  have h := dig_sum_mul_kth 7 2 2 (by rw [orderOf_7_2])
  simpa using h

/-- §4 значения свидетеля p = 7, b = 2. -/
theorem witness_7_2_values :
    (∑ i ∈ Finset.range 3, dig 7 2 i) = 1
      ∧ (∑ i ∈ Finset.range 3, r 7 2 i) = 7
      ∧ 7 * 1 = 1 * 7 :=
  ⟨sum_dig_7_2, sum_r_7_2, by norm_num⟩

/-- ord_13(3) = 3 (3^3 = 27 ≡ 1; 3^1, 3^2 ≢ 1). -/
theorem orderOf_13_3 : orderOf ((3 : ℕ) : ZMod 13) = 3 := by
  refine orderOf_eq_of_pow (p := 13) (b := 3) (N := 3) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d
    · norm_num at hd
    · decide
    · decide

/-- Σ_{i<3} d_i = 0 + 0 + 2 = 2 (1/13 = 0.002002…₃). -/
theorem sum_dig_13_3 : (∑ i ∈ Finset.range 3, dig 13 3 i) = 2 := by decide

/-- Σ_{i<3} r_i = 1 + 3 + 9 = 13. -/
theorem sum_r_13_3 : (∑ i ∈ Finset.range 3, r 13 3 i) = 13 := by decide

/-- §4 свидетель: p = 13, b = 3, k = 4, T = (13−1)/4 = 3; 13·2 = 2·13 = 26. -/
theorem witness_13_3_kth :
    13 * (∑ i ∈ Finset.range 3, dig 13 3 i)
      = (3 - 1) * (∑ i ∈ Finset.range 3, r 13 3 i) := by
  have h := dig_sum_mul_kth 13 3 4 (by rw [orderOf_13_3])
  simpa using h

/-- §4 значения свидетеля p = 13, b = 3. -/
theorem witness_13_3_values :
    (∑ i ∈ Finset.range 3, dig 13 3 i) = 2
      ∧ (∑ i ∈ Finset.range 3, r 13 3 i) = 13
      ∧ 13 * 2 = 2 * 13 :=
  ⟨sum_dig_13_3, sum_r_13_3, by norm_num⟩

/-- §4: p = 7 простое, gcd(2, 7) = 1 (условия второго свидетеля). -/
theorem coprime_7_2_setting : Nat.Prime 7 ∧ Nat.Coprime 7 2 := by
  refine ⟨by norm_num, ?_⟩
  have h7 : Nat.Prime 7 := by norm_num
  rw [h7.coprime_iff_not_dvd]
  intro h
  have hle : 7 ≤ 2 := Nat.le_of_dvd (by norm_num) h
  omega

end SumDigitsOrbits
