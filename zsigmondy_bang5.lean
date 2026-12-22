import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2
import zsigmondy_bang3
import zsigmondy_bang4

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 5: чётное семейство `n = 2 * p ^ k`

Продолжение компонент 1–3 (`ath/lean/zsigmondy_bang_pilot.lean`,
`ath/lean/zsigmondy_bang2.lean`, `ath/lean/zsigmondy_bang3.lean`). Компоненты 2–3
закрыли все **простые степени** `n = p ^ k` (включая `p = 2`) и все нечётные
простые `n = p`. Здесь закрывается следующая « элементарная » серия — **все
чётные числа вида `n = 2 * p ^ k`** с нечётным простым `p` и `k ≥ 1`:
добавлены `n = 6` (кроме `a = 2`), `10, 14, 18, 22, 26, 34, 38, 46, 50, 54, …`.

Метод — «плюс-лестница» (аналог `S`-аргумента компоненты 3 для сумм):

* `y = a ^ (p ^ (k-1))`, `T = (y ^ p + 1) / (y + 1)` — знакопеременная
  геометрическая сумма; у `T` есть простой делитель `q`, не делящий `y + 1`
  (иначе все простые `T` равны `p`, `T = p ^ m`, и LTE для **сумм**
  (`padicValNat.pow_add_pow`) даёт `m = 1`, `T = p` — противоречие с оценкой
  `T ≥ y ^ (p-2) * (y-1) > p`; единственное исключение `y = 2, p = 3` —
  это ровно Банг-исключение `(a, n) = (2, 6)`);
* для такого `q`: `a ^ (p ^ k) ≡ -1 (mod q)`, откуда `orderOf (a : ZMod q)`
  делит `2 * p ^ k`, но не делит `p ^ k`; разбор «`D = 2 * p ^ e`, `e < k`»
  через `x ^ 2 = 1 ⟹ x = ±1` и `q ∤ y + 1` даёт `e = k`, т.е. `ord = 2 * p ^ k`.

Структура:

* §1 — чётность `T` (вспомогательные `ZMod 2`-леммы);
* §2 — тождество знакопеременной суммы над `ℤ`, оценка снизу, числовые границы
  (`p < y ^ (p-2) * (y-1)` вне случая `(y, p) = (2, 3)`);
* §3 — LTE для сумм: `v_p(y ^ p + 1) = v_p(y + 1) + 1` (mathlib
  `padicValNat.pow_add_pow`) и итерированная форма
  `v_p(a ^ (p ^ k) + 1) = v_p(a + 1) + k`;
* §4 — порядковый слой: `orderOf_eq_two_mul_prime_pow`;
* §5 — главная теорема `exists_primitivePrimeDivisor_two_mul_prime_pow`;
* §6 — следствия и витрины (`n = 6, 10, 14, 18, 50`; свидетели; LTE-демо);
* §7 — честный статус (комментарий).

Отчёт: `ath/research/zsigmondy_pr5_report.md`.
-/

namespace ZsigmondyBang5

open ZsigmondyBang ZsigmondyBang2 ZsigmondyBang3

-- ============================================================
-- §1. ЧЁТНОСТЬ ЗНАКОПЕРЕМЕННОЙ СУММЫ (ZMod 2)
-- ============================================================

/-- В `ZMod 2` сложение идемпотентно: `x + x = 0`. -/
lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- Приведение нечётного числа в `ZMod 2`. -/
lemma zmod2_natCast_of_odd {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  have h : n % 2 = 1 % 2 := by
    rw [show 1 % 2 = 1 by norm_num]
    exact Nat.odd_iff.mp hn
  exact (ZMod.natCast_eq_natCast_iff n 1 2).mpr h

/-- Если `2 ∤ n`, то `n` нечётно. -/
lemma odd_of_not_two_dvd {n : ℕ} (h : ¬ 2 ∣ n) : Odd n := by
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · exact absurd (Nat.dvd_of_mod_eq_zero hm) h
  · exact hm

/-- Если `n = 1` в `ZMod 2`, то `n` нечётно. -/
lemma odd_of_zmod_two {n : ℕ} (h : (n : ZMod 2) = 1) : Odd n := by
  apply odd_of_not_two_dvd
  intro hd
  have h0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr hd
  rw [h] at h0
  exact one_ne_zero h0

-- ============================================================
-- §2. ЗНАКОПЕРЕМЕННАЯ СУММА: ТОЖДЕСТВО, ОЦЕНКИ, ГРАНИЦЫ
-- ============================================================

/-- **Тождество знакопеременной суммы** (частный случай `geom_sum₂_mul`):
для нечётного `p` сумма `Σ_{i<p} (-1)^i y^{p-1-i}` при умножении на `y + 1`
даёт `y ^ p + 1`. -/
theorem geom_alt_mul {y p : ℕ} (hpodd : Odd p) :
    (∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i)) * ((y : ℤ) + 1)
      = (y : ℤ) ^ p + 1 := by
  have h := geom_sum₂_mul (y : ℤ) (-1 : ℤ) p
  rw [show (y : ℤ) - (-1) = (y : ℤ) + 1 by ring] at h
  rw [h, Odd.neg_one_pow hpodd]
  ring

/-- Знакопеременная сумма `T` (заданная делением `(y ^ p + 1) / (y + 1)`)
совпадает со знакопеременной суммой над `ℤ`. -/
lemma alt_cast_int {y p T : ℕ} (hpodd : Odd p) (hT : (y + 1) * T = y ^ p + 1) :
    (T : ℤ) = ∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i) := by
  have hZ := geom_alt_mul (y := y) (p := p) hpodd
  have h1 : (T : ℤ) * ((y : ℤ) + 1) = (y : ℤ) ^ p + 1 := by
    have hTz : ((T * (y + 1) : ℕ) : ℤ) = (T : ℤ) * ((y : ℤ) + 1) := by push_cast; ring
    rw [← hTz, mul_comm T (y + 1), hT]
    push_cast
    ring
  have h2 : ((y : ℤ) + 1) ≠ 0 := by omega
  exact mul_right_cancel₀ h2 (h1.trans hZ.symm)

/-- Перенос тождества знакопеременной суммы в любое кольцо. -/
lemma alt_cast_zmod {y p T : ℕ} {R : Type*} [Ring R]
    (hZ : (T : ℤ) = ∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i)) :
    (T : R) = ∑ i ∈ Finset.range p, (y : R) ^ i * (-1 : R) ^ (p - 1 - i) := by
  calc (T : R) = ((T : ℤ) : R) := by simp
    _ = ((∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i) : ℤ) : R) := by rw [hZ]
    _ = ∑ i ∈ Finset.range p, (y : R) ^ i * (-1 : R) ^ (p - 1 - i) := by
        push_cast
        rfl

/-- `T` нечётна — случай чётного `y` (по модулю 2 в `ZMod 2`). -/
lemma zmod_two_eq_one_of_even {y p T : ℕ} (hp : p ≠ 0) (hy : Even y)
    (hT : (y + 1) * T = y ^ p + 1) : (T : ZMod 2) = 1 := by
  have hc : ((y + 1 : ℕ) : ZMod 2) * (T : ZMod 2) = ((y ^ p + 1 : ℕ) : ZMod 2) := by
    rw [← Nat.cast_mul, hT]
  have hy1 : ((y + 1 : ℕ) : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hy
    push_cast
    rw [zmod_two_add_self]
    ring
  have hyp : ((y ^ p : ℕ) : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := hy
    push_cast
    rw [zmod_two_add_self]
    exact zero_pow hp
  rw [hy1, Nat.cast_add, Nat.cast_one, hyp, zero_add] at hc
  simpa using hc

/-- `T` нечётна — случай нечётного `y` (знакопеременная сумма над `ZMod 2`). -/
lemma zmod_two_eq_one_of_odd {y p T : ℕ} (hpodd : Odd p) (hy : Odd y)
    (hT : (y + 1) * T = y ^ p + 1) : (T : ZMod 2) = 1 := by
  have hZ := alt_cast_int (y := y) (p := p) (T := T) hpodd hT
  have hcast := alt_cast_zmod (y := y) (p := p) (T := T) (R := ZMod 2) hZ
  have hy1 : (y : ZMod 2) = 1 := zmod2_natCast_of_odd hy
  have hneg : (-1 : ZMod 2) = 1 := by
    have h2 : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
    rw [neg_eq_iff_add_eq_zero]
    have h : (1 : ZMod 2) + 1 = 2 := by ring
    rw [h, h2]
  rw [hcast]
  have hterm : ∀ i ∈ Finset.range p, (y : ZMod 2) ^ i * (-1 : ZMod 2) ^ (p - 1 - i) = 1 := by
    intro i _
    rw [hy1, hneg]
    simp
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact zmod2_natCast_of_odd hpodd

/-- **`T = (y ^ p + 1) / (y + 1)` нечётна** при нечётном `p`. -/
theorem alt_sum_odd {y p T : ℕ} (hpodd : Odd p) (hT : (y + 1) * T = y ^ p + 1) :
    Odd T := by
  apply odd_of_zmod_two
  rcases Nat.even_or_odd y with hy | hy
  · exact zmod_two_eq_one_of_even hpodd.pos.ne' hy hT
  · exact zmod_two_eq_one_of_odd hpodd hy hT

/-- `T > 1` при `y ≥ 2`, `p > 1`. -/
lemma one_lt_alt_sum {y p T : ℕ} (hy : 2 ≤ y) (hp : 1 < p)
    (hT : (y + 1) * T = y ^ p + 1) : 1 < T := by
  have hpow : y < y ^ p := by
    calc y = y ^ 1 := (pow_one y).symm
      _ < y ^ p := Nat.pow_lt_pow_right (by omega : 1 < y) hp
  have hmul : (y + 1) * 1 < (y + 1) * T := by
    rw [mul_one, hT]
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Оценка снизу**: `T ≥ y ^ (p-2) * (y - 1)`. -/
lemma alt_sum_lower_bound {y p T : ℕ} (hy : 1 ≤ y) (hp : 2 ≤ p)
    (hT : (y + 1) * T = y ^ p + 1) : y ^ (p - 2) * (y - 1) ≤ T := by
  have hident : (y + 1) * (y ^ (p - 2) * (y - 1)) + y ^ (p - 2) = y ^ p := by
    have hsq : (y + 1) * (y - 1) + 1 = y ^ 2 := by
      cases y with
      | zero => omega
      | succ k => rw [Nat.succ_sub_one]; ring
    calc (y + 1) * (y ^ (p - 2) * (y - 1)) + y ^ (p - 2)
        = y ^ (p - 2) * ((y + 1) * (y - 1)) + y ^ (p - 2) * 1 := by ring
      _ = y ^ (p - 2) * ((y + 1) * (y - 1) + 1) := by ring
      _ = y ^ (p - 2) * y ^ 2 := by rw [hsq]
      _ = y ^ p := by
          rw [← pow_add]
          congr 1
          omega
  have hmul : (y + 1) * (y ^ (p - 2) * (y - 1)) < (y + 1) * T := by
    rw [hT]
    omega
  exact (Nat.lt_of_mul_lt_mul_left hmul).le

/-- Числовая граница: `p < 2 ^ (p - 2)` при `p ≥ 5`. -/
lemma two_pow_sub_two_gt {p : ℕ} (hp : 5 ≤ p) : p < 2 ^ (p - 2) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 * n < 2 * 2 ^ (n - 2) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
    have h3 : n + 1 ≤ 2 * n := by omega
    have h4 : 2 * 2 ^ (n - 2) = 2 ^ (n + 1 - 2) := by
      rw [show n + 1 - 2 = n - 1 by omega, show n - 1 = n - 2 + 1 by omega, pow_succ]
      ring
    omega

/-- **Числовая граница для `T`**: `p < y ^ (p-2) * (y-1)` для `y ≥ 2`,
нечётного простого `p`, кроме исключения `(y, p) = (2, 3)`. -/
lemma prime_lt_alt_bound {y p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hy : 2 ≤ y)
    (hne : ¬ (y = 2 ∧ p = 3)) : p < y ^ (p - 2) * (y - 1) := by
  have hp3 : p = 3 ∨ 5 ≤ p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk
      have hp2' : 2 ≤ p := hp.two_le
      omega
    rcases (by omega : k = 1 ∨ 2 ≤ k) with h1 | h2
    · left; omega
    · right; omega
  rcases hp3 with rfl | hp5
  · -- p = 3
    have hy3 : 3 ≤ y := by
      have hyne : y ≠ 2 := by
        intro h
        exact hne ⟨h, rfl⟩
      omega
    have hgoal : 3 < y * (y - 1) := by
      have h2 : 2 ≤ y - 1 := by omega
      calc 3 < 3 * 2 := by norm_num
        _ ≤ y * (y - 1) := Nat.mul_le_mul hy3 h2
    rw [show (3 : ℕ) - 2 = 1 by norm_num, pow_one]
    exact hgoal
  · -- p ≥ 5
    have h2p := two_pow_sub_two_gt hp5
    have h1 : 2 ^ (p - 2) ≤ y ^ (p - 2) := Nat.pow_le_pow_left hy _
    have h2 : 1 ≤ y - 1 := by omega
    have h3 : 2 ^ (p - 2) ≤ y ^ (p - 2) * (y - 1) := by
      calc 2 ^ (p - 2) = 2 ^ (p - 2) * 1 := (mul_one _).symm
        _ ≤ y ^ (p - 2) * (y - 1) := Nat.mul_le_mul h1 h2
    omega

-- ============================================================
-- §3. LTE ДЛЯ СУММ
-- ============================================================

/-- **LTE для сумм, один шаг** (`y = 1`): для нечётного простого `p`,
`p ∣ y + 1`, `p ∤ y` имеем `v_p(y ^ p + 1) = v_p(y + 1) + 1`.
Обёртка mathlib-леммы `padicValNat.pow_add_pow` (lifting the exponent
для сумм). -/
theorem padicValNat_pow_add_one {p y : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (hpy : p ∣ y + 1) (hpny : ¬ p ∣ y) :
    padicValNat p (y ^ p + 1) = padicValNat p (y + 1) + 1 := by
  have h := padicValNat.pow_add_pow (p := p) (x := y) (y := 1) hpodd hpy hpny hpodd
  rw [one_pow, padicValNat.self (Fact.out (p := p.Prime)).one_lt] at h
  simpa using h

/-- **Итерированный LTE для сумм**: для нечётного простого `p` с `p ∣ a + 1`,
`1 < a` и любого `k`: `v_p(a ^ (p ^ k) + 1) = v_p(a + 1) + k`.
(Индукция по `k`; шаг — предыдущая лемма с базой `a ^ (p ^ k)`.) -/
theorem padicValNat_pow_prime_pow_add_one {p a k : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (ha : 1 < a) (hpa : p ∣ a + 1) :
    padicValNat p (a ^ (p ^ k) + 1) = padicValNat p (a + 1) + k := by
  have hp := Fact.out (p := p.Prime)
  have hpna : ¬ p ∣ a := by
    intro h
    have h1 : p ∣ (a + 1) - a := Nat.dvd_sub hpa h
    rw [show a + 1 - a = 1 by omega] at h1
    exact hp.not_dvd_one h1
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ p ^ k := one_le_pow_of_one_le (by have := hp.two_le; omega)
    have hlt : 1 < a ^ (p ^ k) := by
      calc 1 < a := ha
        _ ≤ a ^ (p ^ k) := le_self_pow (by omega) (pow_pos hp.pos k).ne'
    have hpos : 0 < padicValNat p (a ^ (p ^ k) + 1) := by
      rw [ih]
      have h1' : 1 ≤ padicValNat p (a + 1) := by
        have hne1 : a + 1 ≠ 0 := by omega
        exact (padicValNat_dvd_iff_le (p := p) (a := a + 1) (n := 1) hne1).mp (by simpa using hpa)
      omega
    have hne : a ^ (p ^ k) + 1 ≠ 0 := by
      have hpos1 : 1 ≤ a ^ (p ^ k) := one_le_pow_of_one_le (by omega : 1 ≤ a)
      omega
    have hpy : p ∣ a ^ (p ^ k) + 1 := by
      simpa using (padicValNat_dvd_iff_le (p := p) (a := a ^ (p ^ k) + 1) (n := 1) hne).mpr hpos
    have hpny : ¬ p ∣ a ^ (p ^ k) := by
      intro h'
      have h2 : p ∣ (a ^ (p ^ k) + 1) - a ^ (p ^ k) := Nat.dvd_sub hpy h'
      rw [show a ^ (p ^ k) + 1 - a ^ (p ^ k) = 1 by omega] at h2
      exact hp.not_dvd_one h2
    have hstep := padicValNat_pow_add_one (p := p) (y := a ^ (p ^ k)) hpodd hpy hpny
    have hpow : a ^ (p ^ (k + 1)) + 1 = (a ^ (p ^ k)) ^ p + 1 := by
      rw [show p ^ (k + 1) = p ^ k * p by rw [pow_succ], pow_mul]
    rw [hpow, hstep, ih]
    omega

-- ============================================================
-- §4. ПОРЯДКОВЫЙ СЛОЙ ДЛЯ n = 2 * p ^ k
-- ============================================================

/-- **Сравнение по модулю `q`**: если `y ≡ -1 (mod q)`, то знакопеременная
сумма `T ≡ p (mod q)`. -/
lemma alt_sum_modEq_prime {y p T q : ℕ} (hpodd : Odd p)
    (hZ : (T : ℤ) = ∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i))
    (hy : (y : ZMod q) = -1) : (T : ZMod q) = (p : ZMod q) := by
  have hcast := alt_cast_zmod (y := y) (p := p) (T := T) (R := ZMod q) hZ
  rw [hcast]
  have hterm : ∀ i ∈ Finset.range p, (y : ZMod q) ^ i * (-1 : ZMod q) ^ (p - 1 - i) = 1 := by
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    rw [hy]
    have heven : Even (p - 1) := by
      obtain ⟨k, hk⟩ := hpodd
      exact ⟨k, by omega⟩
    have h1 : (-1 : ZMod q) ^ i * (-1 : ZMod q) ^ (p - 1 - i) = (-1 : ZMod q) ^ (p - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, Even.neg_one_pow heven]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- **Мост порядка для `n = 2 * p ^ k`**: если простое `q ≠ 2` делит
`a ^ (p ^ k) + 1`, но не делит `a ^ (p ^ (k-1)) + 1`, то
`orderOf (a : ZMod q) = 2 * p ^ k`. Ядро случая «удвоенной простой степени»:
`ord | 2 * p ^ k`, `ord ∤ p ^ k`, разбор `ord = 2 * p ^ e` (`e < k`)
противоречит `q ∤ a ^ (p ^ (k-1)) + 1` через `x ^ 2 = 1 ⟹ x = ±1`. -/
theorem orderOf_eq_two_mul_prime_pow {a p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ a ^ (p ^ j) + 1) (hndiv : ¬ q ∣ a ^ (p ^ (j - 1)) + 1) :
    orderOf (a : ZMod q) = 2 * p ^ j := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hapj : (a : ZMod q) ^ (p ^ j) = -1 := by
    have h0 : ((a ^ (p ^ j) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (a ^ (p ^ j) + 1) q).mpr hdiv
    have h1 : (a : ZMod q) ^ (p ^ j) + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_pow] using h0
    linear_combination h1
  have hne : (1 : ZMod q) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by
      have h4 : (1 : ZMod q) + 1 = 0 := by linear_combination h
      calc (2 : ZMod q) = 1 + 1 := by ring
        _ = 0 := h4
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact hq.ne_one h1
    · exact hq2 h1
  set D := orderOf (a : ZMod q) with hD
  have hDdvd : D ∣ 2 * p ^ j := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [mul_comm 2 (p ^ j), pow_mul, hapj, neg_one_sq]
  have hDnotp : ¬ D ∣ p ^ j := by
    intro h
    have h1 : (a : ZMod q) ^ (p ^ j) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hapj] at h1
    exact hne h1.symm
  have hDeven : Even D := by
    by_contra hnot
    have hodd : Odd D := Nat.not_even_iff_odd.mp hnot
    have hcop : D.Coprime 2 := Nat.coprime_two_right.mpr hodd
    have hd : D ∣ (p ^ j) * 2 := by rwa [mul_comm] at hDdvd
    exact hDnotp (hcop.dvd_of_dvd_mul_right hd)
  obtain ⟨d, hd⟩ := hDeven
  have hD2 : D = 2 * d := by omega
  have hdvd2 : 2 * d ∣ 2 * p ^ j := by rw [← hD2]; exact hDdvd
  have hdpow : d ∣ p ^ j := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd2
  obtain ⟨e, hej, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdpow
  have heq : e = j := by
    by_contra hne'
    have he_lt : e < j := by omega
    have hae1 : ((a : ZMod q) ^ (p ^ e)) ^ 2 = 1 := by
      rw [← pow_mul]
      rw [show p ^ e * 2 = 2 * p ^ e by ring, ← hD2]
      exact pow_orderOf_eq_one _
    rw [pow_two] at hae1
    rcases mul_self_eq_one_iff.mp hae1 with h1 | h1
    · have hd_e : D ∣ p ^ e := orderOf_dvd_of_pow_eq_one h1
      rw [hD2] at hd_e
      have hpos : 0 < p ^ e := pow_pos hp.pos e
      have hle := Nat.le_of_dvd hpos hd_e
      have hp_le : p ^ e ≤ p ^ (j - 1) := Nat.pow_le_pow_right (by omega : 0 < p) (by omega)
      have hpow_pos : 1 < p ^ (j - 1) := by
        calc (1 : ℕ) < p := hp.one_lt
          _ ≤ p ^ (j - 1) := le_self_pow (by omega) (by omega)
      omega
    · have h2 : (a : ZMod q) ^ (p ^ (j - 1)) = -1 := by
        rw [show p ^ (j - 1) = p ^ e * p ^ (j - 1 - e) by rw [← pow_add]; congr 1; omega]
        rw [pow_mul, h1]
        exact Odd.neg_one_pow (Odd.pow hpodd)
      have h3 : q ∣ a ^ (p ^ (j - 1)) + 1 := by
        have h0 : ((a ^ (p ^ (j - 1)) + 1 : ℕ) : ZMod q) = 0 := by
          push_cast
          rw [h2]
          ring
        exact (ZMod.natCast_eq_zero_iff (a ^ (p ^ (j - 1)) + 1) q).mp h0
      exact hndiv h3
  rw [hD2, heq]

-- ============================================================
-- §5. ГЛАВНАЯ ТЕОРЕМА: n = 2 * p ^ k
-- ============================================================

/-- **Банг для `n = 2 * p ^ k`** (`p` — нечётное простое, `k ≥ 1`), все `a ≥ 2`,
с единственным исключением `(a, p, k) = (2, 3, 1)` (это `n = 6`, `a = 2`):
`a ^ (2 * p ^ k) - 1` имеет примитивный простой делитель.

Схема. Пусть `y = a ^ (p ^ (k-1))`, `T = (y ^ p + 1)/(y + 1)`. Если бы каждый
простой делитель `q` числа `T` делил `y + 1`, то `y ≡ -1` и `T ≡ p (mod q)`,
значит `q = p`; тогда `T = p ^ m`, и LTE для сумм даёт `m = 1`, т.е. `T = p`,
что противоречит оценке `T ≥ y ^ (p-2) * (y-1) > p` (случай `y = 2`, `p = 3`
и есть исключение). Для хорошего `q ∤ y + 1`: `a ^ (p ^ k) ≡ -1 (mod q)`,
поэтому `ord | 2 * p ^ k` и `ord ∤ p ^ k`; разбор `ord = 2 * p ^ e` даёт `e = k`
(§4), т.е. `q` примитивен. -/
theorem exists_primitivePrimeDivisor_two_mul_prime_pow {a p j : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (hexc : ¬ (a = 2 ∧ p = 3 ∧ j = 1)) :
    ∃ q, IsPrimitivePrimeDivisor a (2 * p ^ j) q := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have ha1 : 1 ≤ a := by omega
  set y : ℕ := a ^ (p ^ (j - 1)) with hydef
  have hy2 : 2 ≤ y := by
    have hle1 : 1 ≤ p ^ (j - 1) := one_le_pow_of_one_le (by have := hp.two_le; omega)
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ (p ^ (j - 1)) := Nat.pow_le_pow_right (by omega) hle1
  have hdiv : y + 1 ∣ y ^ p + 1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow (x := y) (y := 1) hpodd
  set T : ℕ := (y ^ p + 1) / (y + 1) with hTdef
  have hTmul : (y + 1) * T = y ^ p + 1 := by
    rw [hTdef]
    exact Nat.mul_div_cancel' hdiv
  have hT1 : 1 < T := one_lt_alt_sum hy2 hp.one_lt hTmul
  have hTodd : Odd T := alt_sum_odd hpodd hTmul
  have hne_ex : ¬ (y = 2 ∧ p = 3) := by
    rintro ⟨hy_eq, hp_eq⟩
    have hj1 : j = 1 := by
      by_contra hj1
      have hj2 : 2 ≤ j := by omega
      have h3 : 3 ≤ p ^ (j - 1) := by
        calc 3 = p ^ 1 := by simp [hp_eq]
          _ ≤ p ^ (j - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have h8 : 8 ≤ y := by
        rw [hydef]
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
          _ ≤ a ^ (p ^ (j - 1)) := Nat.pow_le_pow_right (by omega) h3
      omega
    have ha2 : a = 2 := by
      rw [hydef, hj1] at hy_eq
      simpa using hy_eq
    exact hexc ⟨ha2, hp_eq, hj1⟩
  have key : ∃ q, q.Prime ∧ q ∣ T ∧ ¬ q ∣ y + 1 := by
    by_contra hcon
    push Not at hcon
    have hZ := alt_cast_int hpodd hTmul
    have huniq : ∀ {d : ℕ}, d.Prime → d ∣ T → d = p := by
      intro d hd hdT
      have hdy : d ∣ y + 1 := hcon d hd hdT
      have hy_mod : (y : ZMod d) = -1 := by
        have h0 : ((y + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (y + 1) d).mpr hdy
        have h1 : (y : ZMod d) + 1 = 0 := by simpa [Nat.cast_add, Nat.cast_one] using h0
        linear_combination h1
      have hcong := alt_sum_modEq_prime hpodd hZ hy_mod
      have h0 : (T : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff T d).mpr hdT
      have hp0 : (p : ZMod d) = 0 := by rw [← hcong]; exact h0
      have hdp : d ∣ p := (ZMod.natCast_eq_zero_iff p d).mp hp0
      rcases (Nat.dvd_prime hp).mp hdp with h1 | h1
      · exact absurd h1 hd.ne_one
      · exact h1
    have hTne : T ≠ 0 := by omega
    have hTpow : T = p ^ T.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hTne huniq
    have hlen1 : 1 ≤ T.primeFactorsList.length := by
      by_contra h0
      have h00 : T.primeFactorsList.length = 0 := by omega
      rw [hTpow, h00, pow_zero] at hT1
      omega
    have hpT : p ∣ T := by
      rw [hTpow]
      simpa using Nat.pow_dvd_pow p hlen1
    have hpy1 : p ∣ y + 1 := hcon p hp hpT
    have hpny : ¬ p ∣ y := by
      intro hpy'
      have h1 : p ∣ (y + 1) - y := Nat.dvd_sub hpy1 hpy'
      rw [show y + 1 - y = 1 by omega] at h1
      exact hp.not_dvd_one h1
    haveI : Fact p.Prime := ⟨hp⟩
    have hlte : padicValNat p (y ^ p + 1) = padicValNat p (y + 1) + 1 :=
      padicValNat_pow_add_one hpodd hpy1 hpny
    have hmul : padicValNat p ((y + 1) * T) =
        padicValNat p (y + 1) + padicValNat p T :=
      padicValNat.mul (p := p) (by omega) (by omega)
    have hvpT : padicValNat p T = T.primeFactorsList.length := by
      conv_lhs => rw [hTpow]
      rw [padicValNat.prime_pow]
    have hE2 : padicValNat p (y ^ p + 1) =
        padicValNat p (y + 1) + T.primeFactorsList.length := by
      rw [← hTmul, hmul, hvpT]
    have hlen : T.primeFactorsList.length = 1 := by omega
    have hTp : T = p := by rw [hTpow, hlen, pow_one]
    have hgt : p < T := by
      have hbound := alt_sum_lower_bound (by omega : 1 ≤ y) hp.two_le hTmul
      have hnum := prime_lt_alt_bound hp hp2 hy2 hne_ex
      omega
    omega
  obtain ⟨q, hqp, hqT, hqny⟩ := key
  have hq2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqT
    have hne : ¬ Even T := Nat.not_even_iff_odd.mpr hTodd
    exact hne (even_iff_two_dvd.mpr hqT)
  have hexp : p ^ (j - 1) * p = p ^ j := by
    calc p ^ (j - 1) * p = p ^ (j - 1) * p ^ 1 := by rw [pow_one]
      _ = p ^ (j - 1 + 1) := by rw [← pow_add]
      _ = p ^ j := by congr 1; omega
  have hdiv_q : q ∣ a ^ (p ^ j) + 1 := by
    have h1 : q ∣ y ^ p + 1 := by
      rw [← hTmul]
      exact dvd_mul_of_dvd_right hqT (y + 1)
    have h2 : y ^ p + 1 = a ^ (p ^ j) + 1 := by
      rw [hydef, ← hexp, pow_mul]
    rwa [h2] at h1
  have hndiv_q : ¬ q ∣ a ^ (p ^ (j - 1)) + 1 := by
    intro h
    apply hqny
    rwa [hydef]
  exact ⟨q, isPrimitivePrimeDivisor_of_orderOf ha1
    (Nat.mul_pos (by norm_num) (pow_pos hp.pos j)) hqp
    (orderOf_eq_two_mul_prime_pow hp hp2 hj hqp hq2 hdiv_q hndiv_q)⟩

-- ============================================================
-- §6. СЛЕДСТВИЯ И ВИТРИНЫ
-- ============================================================

/-- Срез Банга: `n = 2 * p ^ k` с нечётным простым `p`, все `k ≥ 1`. -/
theorem bang_two_mul_prime_pow (a p k : ℕ) (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hexc : ¬ (a = 2 ∧ p = 3 ∧ k = 1)) :
    ∃ q, IsPrimitivePrimeDivisor a (2 * p ^ k) q :=
  exists_primitivePrimeDivisor_two_mul_prime_pow ha hp hp2 hk hexc

/-- Для `k ≥ 2` случай `n = 2 * p ^ k` безусловен (без исключения). -/
theorem exists_primitivePrimeDivisor_two_mul_prime_pow_of_two_le {a p k : ℕ}
    (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ≤ k) :
    ∃ q, IsPrimitivePrimeDivisor a (2 * p ^ k) q :=
  exists_primitivePrimeDivisor_two_mul_prime_pow ha hp hp2 (by omega)
    (by rintro ⟨-, -, h1⟩; omega)

/-- `n = 6 = 2 · 3`: при `a ≥ 3` безусловно (исключение — только `a = 2`). -/
theorem bang_six {a : ℕ} (ha : 3 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 6 q := by
  have h := exists_primitivePrimeDivisor_two_mul_prime_pow (a := a) (p := 3) (j := 1) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨h1, -, -⟩; omega)
  simpa using h

/-- `n = 10 = 2 · 5`: безусловно для всех `a ≥ 2`. -/
theorem bang_ten {a : ℕ} (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 10 q := by
  have h := exists_primitivePrimeDivisor_two_mul_prime_pow (a := a) (p := 5) (j := 1) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h1, -⟩; norm_num at h1)
  simpa using h

/-- `n = 14 = 2 · 7`: безусловно для всех `a ≥ 2`. -/
theorem bang_fourteen {a : ℕ} (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 14 q := by
  have h := exists_primitivePrimeDivisor_two_mul_prime_pow (a := a) (p := 7) (j := 1) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h1, -⟩; norm_num at h1)
  simpa using h

/-- `n = 18 = 2 · 3²`: безусловно для всех `a ≥ 2`. -/
theorem bang_eighteen {a : ℕ} (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 18 q := by
  have h := exists_primitivePrimeDivisor_two_mul_prime_pow_of_two_le (a := a) (p := 3) (k := 2)
    ha (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- `n = 50 = 2 · 5²`: безусловно для всех `a ≥ 2`. -/
theorem bang_fifty {a : ℕ} (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 50 q := by
  have h := exists_primitivePrimeDivisor_two_mul_prime_pow_of_two_le (a := a) (p := 5) (k := 2)
    ha (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- (3, 6): q = 7 (3⁶ − 1 = 728 = 2³ · 7 · 13; ord_7(3) = 6). -/
theorem witness_three_six_seven : IsPrimitivePrimeDivisor 3 6 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (3, 10): q = 61 (3¹⁰ − 1 = 2³ · 11² · 61; ord_61(3) = 10). -/
theorem witness_three_ten_sixtyone : IsPrimitivePrimeDivisor 3 10 61 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 14): q = 43 (2¹⁴ − 1 = 3 · 43 · 127; ord_43(2) = 14). -/
theorem witness_two_fourteen_fortythree : IsPrimitivePrimeDivisor 2 14 43 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 18): q = 19 (2¹⁸ − 1 = 3³ · 7 · 19 · 73; ord_19(2) = 18). -/
theorem witness_two_eighteen_nineteen : IsPrimitivePrimeDivisor 2 18 19 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 50): q = 251 (ord_251(2) = 50 = 2 · 5²; `251 | 2 ^ 50 − 1`). -/
theorem witness_two_fifty_twohundredfiftyone : IsPrimitivePrimeDivisor 2 50 251 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- LTE-витрина (суммы): `v₃(2⁹ + 1) = v₃(2 + 1) + 2 = 3` (итерированный
LTE, `k = 2`). -/
theorem lte_demo_two_nine_add : padicValNat 3 (2 ^ 9 + 1) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := padicValNat_pow_prime_pow_add_one (p := 3) (a := 2) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ 9 + 1 = 2 ^ (3 ^ 2) + 1 by norm_num]
  rw [h, show (2 : ℕ) + 1 = 3 by norm_num, padicValNat.self (by norm_num : 1 < 3)]

/-- LTE-витрина: `v₃(2²⁷ + 1) = 1 + 3 = 4` (`k = 3`). -/
theorem lte_demo_two_twentyseven_add : padicValNat 3 (2 ^ 27 + 1) = 4 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := padicValNat_pow_prime_pow_add_one (p := 3) (a := 2) (k := 3)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ 27 + 1 = 2 ^ (3 ^ 3) + 1 by norm_num]
  rw [h, show (2 : ℕ) + 1 = 3 by norm_num, padicValNat.self (by norm_num : 1 < 3)]

/-- Независимая числовая проверка LTE: `v₃(2⁹ + 1) = 3` через `3³ ∣ 513`
и `3⁴ ∤ 513`. -/
theorem lte_check_two_nine_add : padicValNat 3 (2 ^ 9 + 1) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 : 3 ^ 3 ∣ (2 ^ 9 + 1 : ℕ) := by norm_num
  have h2 : ¬ 3 ^ 4 ∣ (2 ^ 9 + 1 : ℕ) := by norm_num
  have hne : (2 ^ 9 + 1 : ℕ) ≠ 0 := by norm_num
  have h3 : 3 ≤ padicValNat 3 (2 ^ 9 + 1) := (padicValNat_dvd_iff_le hne).mp h1
  have h4 : ¬ 4 ≤ padicValNat 3 (2 ^ 9 + 1) :=
    fun h => h2 ((padicValNat_dvd_iff_le hne).mpr h)
  omega

/-- Мост в действии для n = 6: `ord_7(3) = 6`. -/
theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_six_seven

/-- Мост в действии для n = 18: `ord_19(2) = 18`. -/
theorem orderOf_two_zmod_nineteen : orderOf (2 : ZMod 19) = 18 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_eighteen_nineteen

/-- Мост в действии для n = 50: `ord_251(2) = 50`. -/
theorem orderOf_two_zmod_twohundredfiftyone : orderOf (2 : ZMod 251) = 50 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_fifty_twohundredfiftyone

/-- Структура Зигмонди: `6 ∣ 7 − 1`. -/
theorem six_dvd_seven_sub_one : 6 ∣ 7 - 1 :=
  dvd_sub_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_six_seven

/-- Структура Зигмонди: `50 ∣ 251 − 1`. -/
theorem fifty_dvd_twohundredfiftyone_sub_one : 50 ∣ 251 - 1 :=
  dvd_sub_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_fifty_twohundredfiftyone

/-- `Nat.Coprime 3 7`. -/
theorem coprime_three_seven : Nat.Coprime 3 7 :=
  coprime_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_three_six_seven

-- ============================================================
-- §7. ЧЕСТНЫЙ СТАТУС (после компонента 5)
-- ============================================================

/-
Закрыто для b = 1 (BangStatement):
* n = 2 — обе стороны (пилот; исключение a + 1 = 2 ^ k);
* n = 3, n = 4 (пилот); n = 2 ^ k, k ≥ 2 (компонента 2);
* n = p — нечётное простое (компонента 2);
* n = p ^ k — нечётное простое p, все k ≥ 1 (компонента 3);
* все простые степени p ^ k, k ≥ 2 (компонента 3 + 2);
* n = 2 * p ^ k — нечётное простое p, все k ≥ 1, кроме n = 6 при a = 2
  (ЭТОТ ФАЙЛ); в частности n = 6 (a ≥ 3), 10, 14, 18, 22, 26, 34, 38, 46, 50, …
* для k ≥ 2 случай n = 2 * p ^ k безусловен (ЭТОТ ФАЙЛ).

Осталось (ядро плана Ш1–Ш5, см. ath/research/zsigmondy_pr_report.md):
* n с как минимум двумя различными простыми делителями, не имеющие вида
  p ^ k или 2 * p ^ k (например n = 12, 15, 20, 21, 24, 28, 30, 33, …) —
  циклотомический слой, показатели v_q(Φ_n), оценки и сборка
  Биркгофа–Вандивера; оценка остатка ~1100–2100 строк, риск высокий (Ш3).
-/

end ZsigmondyBang5
