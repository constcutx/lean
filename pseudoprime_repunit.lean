/-
# pseudoprime_repunit.lean — псевдопростые base 10 и делимость репьюнитов (LEANIFY §21, агент A9)

Машинно проверенные факты о связи порядка `ord_n(10)` с репьюнитами
`R k = (10 ^ k − 1) / 9` для составных `n` (блок B плана LEANIFY, пункт 21;
продолжение `repunit_prime.lean` (R_def) и `carmichael_periods.lean` §17–20):

* §21-ядро. `n ∣ R k ⟹ ord_n(10) ∣ k`; при `gcd(n, 9) = 1` верно и обратное:
  `10 ^ k ≡ 1 (mod n) ⟹ n ∣ R k` (в частности `n ∣ R_{ord_n(10)}`);
  точная характеризация `n ∣ R k ↔ ord_{9n}(10) ∣ k` — минимальный repunit,
  делящийся на `n`, имеет длину `ord_{9n}(10)`.
* Витрины 9, 33, 91, 99, 259, 451 (псевдопростые base 10): порядки `ord_n(10)`
  (1, 2, 6, 2, 6, 10) и делимости репьюнитов (точные минимальные длины
  9, 6, 6, 18, 6, 10).
* Связь с Кармайклом (теорема Корсельта–Кармайкла): для числа Кармайкла `n`,
  взаимно простого с 10, `10^{n−1} ≡ 1 (mod n)`, значит `ord_n(10) ∣ n − 1`;
  витрины 561 (16 ∣ 560), 1729 (18 ∣ 1728), 2821 (30 ∣ 2820) поверх
  `carmichael_periods.lean`.

## Замечание о реестровой формулировке

Реестровое «n ∣ (10^{ord}−10)/9» (`number_theory.md` §12p, LEANIFY §21)
буквально НЕ подтверждается: `(10^k − 10)/9 = 10 · R_{k−1}`, и, например,
для `n = 91`, `k = ord = 6` это `111110 ≡ 90 (mod 91)`. Буквальное
«n ∣ R_{ord_n(10)}» тоже верно ровно при `3 ∤ n` (для `n = 33`: `ord = 2`,
`R 2 = 11`, `33 ∤ 11`). Здесь доказаны КОРРЕКТНЫЕ формы (см. выше) и
витрины-исправления: минимальные длины репьюнитов: 9 → 9, 33 → 6, 91 → 6,
99 → 18, 259 → 6, 451 → 10; для 561 реестровое «R_16» заменяется на R_48.

## Механика

Узел «ZMod ↔ делимость» — `ten_pow_zmod_eq_one_iff_dvd`:
`(10 : ZMod m)^k = 1 ↔ m ∣ 10^k − 1` (natCast-форма + `Nat.ModEq`); далее —
`orderOf_dvd_iff_pow_eq_one`. Порядки малых модулей — `orderOf_eq_iff` +
`interval_cases`/`decide`; составных — CRT-мультипликативность
`CarmichaelPeriods.orderOf_zmod_mul` (§0 `carmichael_periods.lean`).
Псевдопростое свойство — mathlib-предикаты `Nat.FermatPsp`/`Nat.ProbablePrime`,
числа Кармайкла — `Nat.IsCarmichael`.

Без sorry/axiom/native_decide. Сборка (cwd = ath/lean):
  python3 m2_compile.py pseudoprime_repunit.lean --olean
-/

import Mathlib
import repunit_prime
import carmichael_periods

namespace PseudoprimeRepunit

open RepunitPrime CarmichaelPeriods

/-! ## §0. Мост `ZMod` ↔ делимость -/

/-- `(10 : ZMod m) ^ k = 1 ↔ m ∣ 10 ^ k − 1` (для всех `m`, `k`). -/
theorem ten_pow_zmod_eq_one_iff_dvd (m k : ℕ) :
    (10 : ZMod m) ^ k = 1 ↔ m ∣ 10 ^ k - 1 := by
  have hnat : ((10 ^ k : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) ↔ m ∣ 10 ^ k - 1 := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' (one_le_pow₀ (show (1 : ℕ) ≤ 10 by norm_num))]
  rw [Nat.cast_pow, Nat.cast_one] at hnat
  exact hnat

/-! ## §1. Ядро §21: репьюниты и порядок `ord_n(10)` -/

/-- **§21(a).** Если `n ∣ R k`, то `ord_n(10) ∣ k` (длина любого репьюнита,
делящегося на `n`, кратна периоду `ord_n(10)`). -/
theorem orderOf_dvd_of_dvd_R (n k : ℕ) (h : n ∣ R k) :
    orderOf (10 : ZMod n) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one]
  refine (ten_pow_zmod_eq_one_iff_dvd n k).mpr ?_
  have h' : n ∣ 9 * R k := dvd_mul_of_dvd_right h 9
  rwa [nine_mul_R k] at h'

/-- **§21(b) — лемма плана.** Если `10 ^ k ≡ 1 (mod n)` и `gcd(n, 9) = 1`,
то `n ∣ R k`. Условие `3 ∤ n` существенно: при `n = 33` и `k = 2` имеем
`10 ^ 2 ≡ 1 (mod 33)`, но `R 2 = 11` и `33 ∤ 11` (см. `not_dvd_R_orderOf_33`). -/
theorem dvd_R_of_pow_eq_one {n k : ℕ} (h9 : n.Coprime 9)
    (h : (10 : ZMod n) ^ k = 1) : n ∣ R k := by
  have hdiv : n ∣ 10 ^ k - 1 := (ten_pow_zmod_eq_one_iff_dvd n k).mp h
  have h9' : n ∣ 9 * R k := by
    rwa [← nine_mul_R k] at hdiv
  exact (h9.dvd_mul_left).mp h9'

/-- **§21: `n ∣ R_{ord_n(10)}` при `gcd(n, 9) = 1`** — корректная форма
реестрового «n ∣ R_ord» (в частности, для псевдопростых `n`, не кратных 3). -/
theorem dvd_R_orderOf (n : ℕ) (h9 : n.Coprime 9) :
    n ∣ R (orderOf (10 : ZMod n)) :=
  dvd_R_of_pow_eq_one h9 (pow_orderOf_eq_one _)

/-- **§21 (точная характеризация).** `n ∣ R k ↔ ord_{9n}(10) ∣ k`:
минимальный репьюнит, делящийся на `n`, имеет длину `ord_{9n}(10)`.
Эквивалентно `n ∣ R k ↔ 9n ∣ 10^k − 1`. -/
theorem dvd_R_iff_orderOf_dvd (n k : ℕ) :
    n ∣ R k ↔ orderOf (10 : ZMod (9 * n)) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one, ten_pow_zmod_eq_one_iff_dvd, ← nine_mul_R k]
  exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 9)).symm

/-! ## §2. Связь с Кармайклом (Корсельт–Кармайкл): `ord ∣ n − 1` -/

/-- Для числа Кармайкла `n`, взаимно простого с 10: `10^{n−1} ≡ 1 (mod n)`
(псевдопростое свойство для всех оснований), значит `ord_n(10) ∣ n − 1`. -/
theorem orderOf_dvd_sub_one_of_isCarmichael {n : ℕ} (hc : Nat.IsCarmichael n)
    (h10 : Nat.Coprime 10 n) : orderOf (10 : ZMod n) ∣ n - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  exact (Nat.probablePrime_iff_zmod_one n (by norm_num : (10 : ℕ) ≠ 0)).mp
    (hc.probablePrime_of_coprime h10)

/-- Для псевдопростого base 10 (составного `n` с `10^{n−1} ≡ 1 (mod n)`):
`ord_n(10) ∣ n − 1`. -/
theorem orderOf_dvd_pred_of_fermatPsp {n : ℕ} (h : Nat.FermatPsp n 10) :
    orderOf (10 : ZMod n) ∣ n - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  exact (Nat.probablePrime_iff_zmod_one n (by norm_num : (10 : ℕ) ≠ 0)).mp h.1

/-! ## §3. Таблица порядков `ord_m(10)` для витрин §21 -/

theorem orderOf_10_zmod_9 : orderOf (10 : ZMod 9) = 1 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 9)) (n := 1) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  omega

theorem orderOf_10_zmod_27 : orderOf (10 : ZMod 27) = 3 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 27)) (n := 3) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

theorem orderOf_10_zmod_37 : orderOf (10 : ZMod 37) = 3 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 37)) (n := 3) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

theorem orderOf_10_zmod_41 : orderOf (10 : ZMod 41) = 5 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 41)) (n := 5) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

theorem orderOf_10_zmod_81 : orderOf (10 : ZMod 81) = 9 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 81)) (n := 9) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

/-- `ord_33(10) = lcm(ord_3, ord_11) = lcm(1, 2) = 2`. -/
theorem orderOf_10_zmod_33 : orderOf (10 : ZMod 33) = 2 := by
  have h := orderOf_zmod_mul (m := 3) (n := 11) (a := 10)
    (by decide : Nat.Coprime 3 11)
  rw [show (3 * 11 : ℕ) = 33 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 33) = 2
  rw [h, show orderOf ((10 : ℕ) : ZMod 3) = 1 from orderOf_10_zmod_3,
    show orderOf ((10 : ℕ) : ZMod 11) = 2 from orderOf_10_zmod_11]
  decide

/-- `ord_91(10) = lcm(ord_7, ord_13) = lcm(6, 6) = 6`. -/
theorem orderOf_10_zmod_91 : orderOf (10 : ZMod 91) = 6 := by
  have h := orderOf_zmod_mul (m := 7) (n := 13) (a := 10)
    (by decide : Nat.Coprime 7 13)
  rw [show (7 * 13 : ℕ) = 91 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 91) = 6
  rw [h, show orderOf ((10 : ℕ) : ZMod 7) = 6 from orderOf_10_zmod_7,
    show orderOf ((10 : ℕ) : ZMod 13) = 6 from orderOf_10_zmod_13]
  decide

/-- `ord_99(10) = lcm(ord_9, ord_11) = lcm(1, 2) = 2`. -/
theorem orderOf_10_zmod_99 : orderOf (10 : ZMod 99) = 2 := by
  have h := orderOf_zmod_mul (m := 9) (n := 11) (a := 10)
    (by decide : Nat.Coprime 9 11)
  rw [show (9 * 11 : ℕ) = 99 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 99) = 2
  rw [h, show orderOf ((10 : ℕ) : ZMod 9) = 1 from orderOf_10_zmod_9,
    show orderOf ((10 : ℕ) : ZMod 11) = 2 from orderOf_10_zmod_11]
  decide

/-- `ord_259(10) = lcm(ord_7, ord_37) = lcm(6, 3) = 6`. -/
theorem orderOf_10_zmod_259 : orderOf (10 : ZMod 259) = 6 := by
  have h := orderOf_zmod_mul (m := 7) (n := 37) (a := 10)
    (by decide : Nat.Coprime 7 37)
  rw [show (7 * 37 : ℕ) = 259 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 259) = 6
  rw [h, show orderOf ((10 : ℕ) : ZMod 7) = 6 from orderOf_10_zmod_7,
    show orderOf ((10 : ℕ) : ZMod 37) = 3 from orderOf_10_zmod_37]
  decide

/-- `ord_451(10) = lcm(ord_11, ord_41) = lcm(2, 5) = 10`. -/
theorem orderOf_10_zmod_451 : orderOf (10 : ZMod 451) = 10 := by
  have h := orderOf_zmod_mul (m := 11) (n := 41) (a := 10)
    (by decide : Nat.Coprime 11 41)
  rw [show (11 * 41 : ℕ) = 451 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 451) = 10
  rw [h, show orderOf ((10 : ℕ) : ZMod 11) = 2 from orderOf_10_zmod_11,
    show orderOf ((10 : ℕ) : ZMod 41) = 5 from orderOf_10_zmod_41]
  decide

/-- `ord_297(10) = lcm(ord_27, ord_11) = lcm(3, 2) = 6` (минимальный индекс
репьюнита для `n = 33`: `33 ∣ R 6`). -/
theorem orderOf_10_zmod_297 : orderOf (10 : ZMod 297) = 6 := by
  have h := orderOf_zmod_mul (m := 27) (n := 11) (a := 10)
    (by decide : Nat.Coprime 27 11)
  rw [show (27 * 11 : ℕ) = 297 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 297) = 6
  rw [h, show orderOf ((10 : ℕ) : ZMod 27) = 3 from orderOf_10_zmod_27,
    show orderOf ((10 : ℕ) : ZMod 11) = 2 from orderOf_10_zmod_11]
  decide

/-- `ord_819(10) = lcm(ord_9, ord_91) = lcm(1, 6) = 6` (`n = 91`). -/
theorem orderOf_10_zmod_819 : orderOf (10 : ZMod 819) = 6 := by
  have h := orderOf_zmod_mul (m := 9) (n := 91) (a := 10)
    (by decide : Nat.Coprime 9 91)
  rw [show (9 * 91 : ℕ) = 819 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 819) = 6
  rw [h, show orderOf ((10 : ℕ) : ZMod 9) = 1 from orderOf_10_zmod_9,
    show orderOf ((10 : ℕ) : ZMod 91) = 6 from orderOf_10_zmod_91]
  decide

/-- `ord_891(10) = lcm(ord_81, ord_11) = lcm(9, 2) = 18` (`n = 99`). -/
theorem orderOf_10_zmod_891 : orderOf (10 : ZMod 891) = 18 := by
  have h := orderOf_zmod_mul (m := 81) (n := 11) (a := 10)
    (by decide : Nat.Coprime 81 11)
  rw [show (81 * 11 : ℕ) = 891 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 891) = 18
  rw [h, show orderOf ((10 : ℕ) : ZMod 81) = 9 from orderOf_10_zmod_81,
    show orderOf ((10 : ℕ) : ZMod 11) = 2 from orderOf_10_zmod_11]
  decide

/-- `ord_2331(10) = lcm(ord_9, ord_259) = lcm(1, 6) = 6` (`n = 259`). -/
theorem orderOf_10_zmod_2331 : orderOf (10 : ZMod 2331) = 6 := by
  have h := orderOf_zmod_mul (m := 9) (n := 259) (a := 10)
    (by decide : Nat.Coprime 9 259)
  rw [show (9 * 259 : ℕ) = 2331 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 2331) = 6
  rw [h, show orderOf ((10 : ℕ) : ZMod 9) = 1 from orderOf_10_zmod_9,
    show orderOf ((10 : ℕ) : ZMod 259) = 6 from orderOf_10_zmod_259]
  decide

/-- `ord_4059(10) = lcm(ord_9, ord_451) = lcm(1, 10) = 10` (`n = 451`). -/
theorem orderOf_10_zmod_4059 : orderOf (10 : ZMod 4059) = 10 := by
  have h := orderOf_zmod_mul (m := 9) (n := 451) (a := 10)
    (by decide : Nat.Coprime 9 451)
  rw [show (9 * 451 : ℕ) = 4059 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 4059) = 10
  rw [h, show orderOf ((10 : ℕ) : ZMod 9) = 1 from orderOf_10_zmod_9,
    show orderOf ((10 : ℕ) : ZMod 451) = 10 from orderOf_10_zmod_451]
  decide

/-- `ord_5049(10) = lcm(ord_297, ord_17) = lcm(6, 16) = 48` (`n = 561`;
реестровое «R_16» неверно — минимальный индекс равен 48). -/
theorem orderOf_10_zmod_5049 : orderOf (10 : ZMod 5049) = 48 := by
  have h := orderOf_zmod_mul (m := 297) (n := 17) (a := 10)
    (by decide : Nat.Coprime 297 17)
  rw [show (297 * 17 : ℕ) = 5049 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 5049) = 48
  rw [h, show orderOf ((10 : ℕ) : ZMod 297) = 6 from orderOf_10_zmod_297,
    show orderOf ((10 : ℕ) : ZMod 17) = 16 from orderOf_10_zmod_17]
  decide

/-- `ord_15561(10) = lcm(ord_9, ord_1729) = lcm(1, 18) = 18` (`n = 1729`). -/
theorem orderOf_10_zmod_15561 : orderOf (10 : ZMod 15561) = 18 := by
  have h := orderOf_zmod_mul (m := 9) (n := 1729) (a := 10)
    (by decide : Nat.Coprime 9 1729)
  rw [show (9 * 1729 : ℕ) = 15561 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 15561) = 18
  rw [h, show orderOf ((10 : ℕ) : ZMod 9) = 1 from orderOf_10_zmod_9,
    show orderOf ((10 : ℕ) : ZMod 1729) = 18 from orderOf_10_zmod_1729]
  decide

/-- `ord_25389(10) = lcm(ord_9, ord_2821) = lcm(1, 30) = 30` (`n = 2821`). -/
theorem orderOf_10_zmod_25389 : orderOf (10 : ZMod 25389) = 30 := by
  have h := orderOf_zmod_mul (m := 9) (n := 2821) (a := 10)
    (by decide : Nat.Coprime 9 2821)
  rw [show (9 * 2821 : ℕ) = 25389 by norm_num] at h
  change orderOf ((10 : ℕ) : ZMod 25389) = 30
  rw [h, show orderOf ((10 : ℕ) : ZMod 9) = 1 from orderOf_10_zmod_9,
    show orderOf ((10 : ℕ) : ZMod 2821) = 30 from orderOf_10_zmod_2821]
  decide

/-! ## §4. Витрины §21: псевдопростые base 10 (9, 33, 91, 99, 259, 451) -/

/-- Тест Ферма по основанию 10 из делимости порядка: `ord_n(10) ∣ n − 1`
⟹ `n ∣ 10^{n−1} − 1` («вероятное простое» base 10). Тот же путь нужен, чтобы
не вычислять в ядре `10^450` (порог exponentiation.threshold = 256). -/
theorem probablePrime_of_orderOf_dvd (n : ℕ) (h : orderOf (10 : ZMod n) ∣ n - 1) :
    Nat.ProbablePrime n 10 :=
  (Nat.probablePrime_iff_zmod_one n (by norm_num : (10 : ℕ) ≠ 0)).mpr
    ((orderOf_dvd_iff_pow_eq_one (x := (10 : ZMod n))).mp h)

/-- `9 = 3²` — псевдопростое base 10 (`ord = 1 ∣ 8`). -/
theorem fermatPsp_9 : Nat.FermatPsp 9 10 :=
  ⟨probablePrime_of_orderOf_dvd 9 (by rw [orderOf_10_zmod_9]; norm_num),
    by norm_num, by norm_num⟩

/-- `33 = 3·11` — псевдопростое base 10 (`ord = 2 ∣ 32`). -/
theorem fermatPsp_33 : Nat.FermatPsp 33 10 :=
  ⟨probablePrime_of_orderOf_dvd 33 (by rw [orderOf_10_zmod_33]; norm_num),
    by norm_num, by norm_num⟩

/-- `91 = 7·13` — псевдопростое base 10 (`ord = 6 ∣ 90`). -/
theorem fermatPsp_91 : Nat.FermatPsp 91 10 :=
  ⟨probablePrime_of_orderOf_dvd 91 (by rw [orderOf_10_zmod_91]; norm_num),
    by norm_num, by norm_num⟩

/-- `99 = 9·11` — псевдопростое base 10 (`ord = 2 ∣ 98`). -/
theorem fermatPsp_99 : Nat.FermatPsp 99 10 :=
  ⟨probablePrime_of_orderOf_dvd 99 (by rw [orderOf_10_zmod_99]; norm_num),
    by norm_num, by norm_num⟩

/-- `259 = 7·37` — псевдопростое base 10 (`ord = 6 ∣ 258`). -/
theorem fermatPsp_259 : Nat.FermatPsp 259 10 :=
  ⟨probablePrime_of_orderOf_dvd 259 (by rw [orderOf_10_zmod_259]; norm_num),
    by norm_num, by norm_num⟩

/-- `451 = 11·41` — псевдопростое base 10 (`ord = 10 ∣ 450`). -/
theorem fermatPsp_451 : Nat.FermatPsp 451 10 :=
  ⟨probablePrime_of_orderOf_dvd 451 (by rw [orderOf_10_zmod_451]; norm_num),
    by norm_num, by norm_num⟩

/-- **§21 витрина `n = 9`**: псевдопростое base 10; `ord = 1`; `1 ∣ 8`. -/
theorem pseudoprime_9 : Nat.FermatPsp 9 10 ∧ orderOf (10 : ZMod 9) = 1 ∧
    orderOf (10 : ZMod 9) ∣ 9 - 1 :=
  ⟨fermatPsp_9, orderOf_10_zmod_9, orderOf_dvd_pred_of_fermatPsp fermatPsp_9⟩

/-- **§21 витрина `n = 33`**: псевдопростое base 10; `ord = 2`; `2 ∣ 32`. -/
theorem pseudoprime_33 : Nat.FermatPsp 33 10 ∧ orderOf (10 : ZMod 33) = 2 ∧
    orderOf (10 : ZMod 33) ∣ 33 - 1 :=
  ⟨fermatPsp_33, orderOf_10_zmod_33, orderOf_dvd_pred_of_fermatPsp fermatPsp_33⟩

/-- **§21 витрина `n = 91`**: псевдопростое base 10; `ord = 6`; `6 ∣ 90`. -/
theorem pseudoprime_91 : Nat.FermatPsp 91 10 ∧ orderOf (10 : ZMod 91) = 6 ∧
    orderOf (10 : ZMod 91) ∣ 91 - 1 :=
  ⟨fermatPsp_91, orderOf_10_zmod_91, orderOf_dvd_pred_of_fermatPsp fermatPsp_91⟩

/-- **§21 витрина `n = 99`**: псевдопростое base 10; `ord = 2`; `2 ∣ 98`. -/
theorem pseudoprime_99 : Nat.FermatPsp 99 10 ∧ orderOf (10 : ZMod 99) = 2 ∧
    orderOf (10 : ZMod 99) ∣ 99 - 1 :=
  ⟨fermatPsp_99, orderOf_10_zmod_99, orderOf_dvd_pred_of_fermatPsp fermatPsp_99⟩

/-- **§21 витрина `n = 259`**: псевдопростое base 10; `ord = 6`; `6 ∣ 258`. -/
theorem pseudoprime_259 : Nat.FermatPsp 259 10 ∧ orderOf (10 : ZMod 259) = 6 ∧
    orderOf (10 : ZMod 259) ∣ 259 - 1 :=
  ⟨fermatPsp_259, orderOf_10_zmod_259, orderOf_dvd_pred_of_fermatPsp fermatPsp_259⟩

/-- **§21 витрина `n = 451`**: псевдопростое base 10; `ord = 10`; `10 ∣ 450`. -/
theorem pseudoprime_451 : Nat.FermatPsp 451 10 ∧ orderOf (10 : ZMod 451) = 10 ∧
    orderOf (10 : ZMod 451) ∣ 451 - 1 :=
  ⟨fermatPsp_451, orderOf_10_zmod_451, orderOf_dvd_pred_of_fermatPsp fermatPsp_451⟩

/-! ## §5. `n ∣ R_{ord}`: реестровая форма (при `3 ∤ n`) и контрпримеры -/

/-- `91 ∣ R_{ord_91(10)} = R 6` — реестровая форма выполнена (`3 ∤ 91`). -/
theorem dvd_R_orderOf_91 : 91 ∣ R (orderOf (10 : ZMod 91)) :=
  dvd_R_orderOf 91 (by decide)

/-- `259 ∣ R_{ord_259(10)} = R 6`. -/
theorem dvd_R_orderOf_259 : 259 ∣ R (orderOf (10 : ZMod 259)) :=
  dvd_R_orderOf 259 (by decide)

/-- `451 ∣ R_{ord_451(10)} = R 10`. -/
theorem dvd_R_orderOf_451 : 451 ∣ R (orderOf (10 : ZMod 451)) :=
  dvd_R_orderOf 451 (by decide)

/-- **Контрпример к буквальному «n ∣ R_ord»**: `9 ∤ R 1 = 1`. -/
theorem not_dvd_R_orderOf_9 : ¬ (9 ∣ R (orderOf (10 : ZMod 9))) := by
  rw [orderOf_10_zmod_9]
  decide

/-- **Контрпример**: `33 ∤ R_{ord_33(10)} = R 2 = 11` (хотя `10^2 ≡ 1 (mod 33)`). -/
theorem not_dvd_R_orderOf_33 : ¬ (33 ∣ R (orderOf (10 : ZMod 33))) := by
  rw [orderOf_10_zmod_33]
  decide

/-- **Контрпример**: `99 ∤ R_{ord_99(10)} = R 2 = 11`. -/
theorem not_dvd_R_orderOf_99 : ¬ (99 ∣ R (orderOf (10 : ZMod 99))) := by
  rw [orderOf_10_zmod_99]
  decide

/-! ## §6. Точные минимальные длины репьюнитов: `n ∣ R k ↔ ord_{9n}(10) ∣ k` -/

/-- **§21: `n = 9`** — `9 ∣ R k ↔ 9 ∣ k` (минимальный индекс 9). -/
theorem dvd_R_iff_9 (k : ℕ) : 9 ∣ R k ↔ 9 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 9 k
  rwa [show (9 * 9 : ℕ) = 81 by norm_num, orderOf_10_zmod_81] at h

/-- **§21: `n = 33`** — `33 ∣ R k ↔ 6 ∣ k` (минимальный индекс 6, не 2). -/
theorem dvd_R_iff_33 (k : ℕ) : 33 ∣ R k ↔ 6 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 33 k
  rwa [show (9 * 33 : ℕ) = 297 by norm_num, orderOf_10_zmod_297] at h

/-- **§21: `n = 91`** — `91 ∣ R k ↔ 6 ∣ k`. -/
theorem dvd_R_iff_91 (k : ℕ) : 91 ∣ R k ↔ 6 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 91 k
  rwa [show (9 * 91 : ℕ) = 819 by norm_num, orderOf_10_zmod_819] at h

/-- **§21: `n = 99`** — `99 ∣ R k ↔ 18 ∣ k` (минимальный индекс 18, не 2). -/
theorem dvd_R_iff_99 (k : ℕ) : 99 ∣ R k ↔ 18 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 99 k
  rwa [show (9 * 99 : ℕ) = 891 by norm_num, orderOf_10_zmod_891] at h

/-- **§21: `n = 259`** — `259 ∣ R k ↔ 6 ∣ k`. -/
theorem dvd_R_iff_259 (k : ℕ) : 259 ∣ R k ↔ 6 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 259 k
  rwa [show (9 * 259 : ℕ) = 2331 by norm_num, orderOf_10_zmod_2331] at h

/-- **§21: `n = 451`** — `451 ∣ R k ↔ 10 ∣ k`. -/
theorem dvd_R_iff_451 (k : ℕ) : 451 ∣ R k ↔ 10 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 451 k
  rwa [show (9 * 451 : ℕ) = 4059 by norm_num, orderOf_10_zmod_4059] at h

/-- Свидетель минимальности: `9 ∣ R 9`. -/
theorem dvd_R_9_9 : 9 ∣ R 9 := (dvd_R_iff_9 9).mpr (dvd_refl 9)

/-- Свидетель минимальности: `33 ∣ R 6`. -/
theorem dvd_R_6_33 : 33 ∣ R 6 := (dvd_R_iff_33 6).mpr (dvd_refl 6)

/-- Свидетель минимальности: `91 ∣ R 6`. -/
theorem dvd_R_6_91 : 91 ∣ R 6 := (dvd_R_iff_91 6).mpr (dvd_refl 6)

/-- Свидетель минимальности: `99 ∣ R 18`. -/
theorem dvd_R_18_99 : 99 ∣ R 18 := (dvd_R_iff_99 18).mpr (dvd_refl 18)

/-- Свидетель минимальности: `259 ∣ R 6`. -/
theorem dvd_R_6_259 : 259 ∣ R 6 := (dvd_R_iff_259 6).mpr (dvd_refl 6)

/-- Свидетель минимальности: `451 ∣ R 10`. -/
theorem dvd_R_10_451 : 451 ∣ R 10 := (dvd_R_iff_451 10).mpr (dvd_refl 10)

/-! ## §7. Соединение с `carmichael_periods.lean`: `ord ∣ n − 1` и минимальные R -/

/-- **561** (`§17`): `ord_561(10) = 16 ∣ 560` (Корсельт–Кармайкл). -/
theorem orderOf_10_zmod_561_dvd : orderOf (10 : ZMod 561) ∣ 560 := by
  have h := orderOf_dvd_sub_one_of_isCarmichael isCarmichael_561
    (by decide : Nat.Coprime 10 561)
  simpa using h

/-- **1729** (`§18`): `ord_1729(10) = 18 ∣ 1728`. -/
theorem orderOf_10_zmod_1729_dvd : orderOf (10 : ZMod 1729) ∣ 1728 := by
  have h := orderOf_dvd_sub_one_of_isCarmichael isCarmichael_1729
    (by decide : Nat.Coprime 10 1729)
  simpa using h

/-- **2821** (`§19`): `ord_2821(10) = 30 ∣ 2820`. -/
theorem orderOf_10_zmod_2821_dvd : orderOf (10 : ZMod 2821) ∣ 2820 := by
  have h := orderOf_dvd_sub_one_of_isCarmichael isCarmichael_2821
    (by decide : Nat.Coprime 10 2821)
  simpa using h

/-- **561**: `561 ∣ R k ↔ 48 ∣ k` — минимальный индекс 48 (реестровое «R_16»
неверно: `3 ∣ 561`; `ord_5049(10) = lcm(3, 2, 16) = 48`). -/
theorem dvd_R_iff_561 (k : ℕ) : 561 ∣ R k ↔ 48 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 561 k
  rwa [show (9 * 561 : ℕ) = 5049 by norm_num, orderOf_10_zmod_5049] at h

/-- **1729**: `1729 ∣ R k ↔ 18 ∣ k` (реестровое «1729 → R_18» подтверждено). -/
theorem dvd_R_iff_1729 (k : ℕ) : 1729 ∣ R k ↔ 18 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 1729 k
  rwa [show (9 * 1729 : ℕ) = 15561 by norm_num, orderOf_10_zmod_15561] at h

/-- **2821**: `2821 ∣ R k ↔ 30 ∣ k`. -/
theorem dvd_R_iff_2821 (k : ℕ) : 2821 ∣ R k ↔ 30 ∣ k := by
  have h := dvd_R_iff_orderOf_dvd 2821 k
  rwa [show (9 * 2821 : ℕ) = 25389 by norm_num, orderOf_10_zmod_25389] at h

/-- Свидетель: `561 ∣ R 48` (минимальный репьюнит для 561). -/
theorem dvd_R_561_48 : 561 ∣ R 48 := (dvd_R_iff_561 48).mpr (dvd_refl 48)

/-- Свидетель: `1729 ∣ R 18`. -/
theorem dvd_R_1729_18 : 1729 ∣ R 18 := (dvd_R_iff_1729 18).mpr (dvd_refl 18)

/-- Свидетель: `2821 ∣ R 30`. -/
theorem dvd_R_2821_30 : 2821 ∣ R 30 := (dvd_R_iff_2821 30).mpr (dvd_refl 30)

/-- Исправление реестра: `¬ 561 ∣ R 16` (хотя `ord_561(10) = 16`). -/
theorem not_dvd_R_561_16 : ¬ (561 ∣ R 16) := by
  rw [dvd_R_iff_561]
  decide

end PseudoprimeRepunit
