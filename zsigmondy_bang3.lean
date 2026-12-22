import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 3: `n = p ^ k` (LTE-связки, оценки, порядковый слой)

Продолжение компонент 1–2 (`ath/lean/zsigmondy_bang_pilot.lean`,
`ath/lean/zsigmondy_bang2.lean`). Компонента 2 закрыла два бесконечных семейства:
`n = 2 ^ k` (`k ≥ 2`) и `n = p` (нечётное простое). Здесь закрывается следующий
элементарный шаг плана (Ш3a): **все простые степени `n = p ^ k`** для нечётного
простого `p` и любого `k ≥ 1` — тем самым добавлены `n = 9, 25, 27, 49, 81, 121, …`.

Структура:

* §1 — оценки геометрической суммы и `a ^ n - 1`;
* §2 — **LTE-связки**: один шаг `v_p(x ^ p - 1) = v_p(x - 1) + 1`
  (mathlib LTE, `padicValNat.pow_sub_pow`), итерированный LTE
  `v_p(a ^ (p ^ k) - 1) = v_p(a - 1) + k` (индукция) и
  `v_p(∑_{i<p} x ^ i) = 1`;
* §3 — порядковый слой для `n = p ^ k`: `q ∣ S_k`, `q ∤ x - 1` ⟹
  `orderOf (a : ZMod q) = p ^ k`;
* §4 — **главная теорема**: `∃ q, IsPrimitivePrimeDivisor a (p ^ k) q`
  для нечётного простого `p`, `k ≥ 1` (элементарное доказательство через
  оценку `S ≥ x + 1` и противоречие с LTE `v_p(S) = 1`);
* §5 — следствия: все простые степени `p ^ k` с `k ≥ 2` (включая `p = 2`,
  объединение с компонентой 2), полный охват простых степеней;
* §6 — витрины: свидетели `n = 9, 25, 27, 81, 121`, LTE-демонстрации,
  порядковые следствия;
* §7 — честный статус (комментарий).

Отчёт: `ath/research/zsigmondy_pr3_report.md`.
-/

namespace ZsigmondyBang3

open ZsigmondyBang ZsigmondyBang2

-- ============================================================
-- §1. ОЦЕНКИ: ГЕОМЕТРИЧЕСКАЯ СУММА И a ^ n - 1
-- ============================================================

/-- Сумма `∑_{i<n} x ^ i` положительна при `n ≥ 1` (слагаемое `i = 0` равно 1). -/
lemma geom_sum_pos {x n : ℕ} (hn : 1 ≤ n) : 0 < ∑ i ∈ Finset.range n, x ^ i := by
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range n := by
    intro i hi
    simp only [Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => x ^ i) hsub
    (fun i _ _ => Nat.zero_le (x ^ i))
  have hpair : (∑ i ∈ ({0} : Finset ℕ), x ^ i) = 1 := by simp
  rw [hpair] at hle
  omega

/-- **Оценка геометрической суммы**: при `n ≥ 2` слагаемые `i = 0, 1` дают
`x + 1 ≤ ∑_{i<n} x ^ i`. Это ключевая оценка случая `n = p ^ k`. -/
lemma add_one_le_geom_sum {x n : ℕ} (hn : 2 ≤ n) : x + 1 ≤ ∑ i ∈ Finset.range n, x ^ i := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => x ^ i) hsub
    (fun i _ _ => Nat.zero_le (x ^ i))
  have hpair : (∑ i ∈ ({0, 1} : Finset ℕ), x ^ i) = x + 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [hpair] at hle
  exact hle

/-- Оценка `0 < a ^ n - 1` при `a ≥ 2`, `n ≥ 1`. -/
lemma pow_sub_one_pos {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) : 0 < a ^ n - 1 := by
  have h2 : 2 ≤ a ^ n := by
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega : 0 < a) hn
  omega

/-- Оценка монотонности: `a ^ m - 1 < a ^ n - 1` при `a ≥ 2`, `m < n`. -/
lemma pow_sub_one_lt_pow_sub_one {a m n : ℕ} (ha : 2 ≤ a) (hmn : m < n) :
    a ^ m - 1 < a ^ n - 1 := by
  have h1 : 1 ≤ a ^ m := one_le_pow_of_one_le (by omega)
  have h2 : a ^ m < a ^ n := Nat.pow_lt_pow_right (by omega : 1 < a) hmn
  omega

-- ============================================================
-- §2. LTE-СВЯЗКИ
-- ============================================================

/-- **LTE, один шаг** (`y = 1`): для нечётного простого `p`, `1 < x`,
`p ∣ x - 1`, `p ∤ x` имеем `v_p(x ^ p - 1) = v_p(x - 1) + 1`.
Обёртка mathlib-леммы `padicValNat.pow_sub_pow` (lifting the exponent). -/
theorem padicValNat_pow_sub_one_add {p x : ℕ} [Fact p.Prime] (hp1 : Odd p) (hx : 1 < x)
    (hpx : p ∣ x - 1) (hpnx : ¬ p ∣ x) :
    padicValNat p (x ^ p - 1) = padicValNat p (x - 1) + 1 := by
  have hp := Fact.out (p := p.Prime)
  have h := padicValNat.pow_sub_pow (p := p) (x := x) (y := 1) hp1 hx hpx hpnx
    (n := p) hp.ne_zero
  rw [padicValNat.self hp.one_lt] at h
  simpa using h

/-- **Итерированный LTE**: для нечётного простого `p` с `p ∣ a - 1`, `1 < a`
и любого `k`: `v_p(a ^ (p ^ k) - 1) = v_p(a - 1) + k`.
(Индукция по `k`; шаг — предыдущая лемма с базой `a ^ (p ^ k)`.) -/
theorem padicValNat_pow_prime_pow_sub_one {p a k : ℕ} [Fact p.Prime] (hp1 : Odd p)
    (ha : 1 < a) (hpa : p ∣ a - 1) :
    padicValNat p (a ^ (p ^ k) - 1) = padicValNat p (a - 1) + k := by
  have hp := Fact.out (p := p.Prime)
  have hane : a - 1 ≠ 0 := by omega
  have hva : 1 ≤ padicValNat p (a - 1) :=
    (padicValNat_dvd_iff_le (p := p) (a := a - 1) (n := 1) hane).mp (by simpa using hpa)
  induction k with
  | zero => simp
  | succ k ih =>
    have hle1 : 1 ≤ p ^ k := one_le_pow_of_one_le (by have := hp.two_le; omega)
    have hlt : 1 < a ^ (p ^ k) := by
      have h2 : a ≤ a ^ (p ^ k) := by
        have h3 : a ^ 1 ≤ a ^ (p ^ k) := Nat.pow_le_pow_right (by omega : 0 < a) hle1
        simpa using h3
      exact lt_of_lt_of_le ha h2
    have hne : a ^ (p ^ k) - 1 ≠ 0 := by omega
    have hpos : 1 ≤ padicValNat p (a ^ (p ^ k) - 1) := by rw [ih]; omega
    have hy1 : p ∣ a ^ (p ^ k) - 1 := by
      simpa using
        (padicValNat_dvd_iff_le (p := p) (a := a ^ (p ^ k) - 1) (n := 1) hne).mpr hpos
    have hpy : ¬ p ∣ a ^ (p ^ k) := by
      intro hpy'
      have h1 : p ∣ a ^ (p ^ k) - (a ^ (p ^ k) - 1) := Nat.dvd_sub hpy' hy1
      rw [Nat.sub_sub_self (by omega : 1 ≤ a ^ (p ^ k))] at h1
      exact hp.not_dvd_one h1
    have hstep := padicValNat_pow_sub_one_add (p := p) hp1 hlt hy1 hpy
    have hpow : a ^ (p ^ (k + 1)) = (a ^ (p ^ k)) ^ p := by
      rw [pow_succ, pow_mul]
    rw [hpow, hstep, ih]
    omega

/-- **LTE-связка для геометрической суммы**: `v_p(∑_{i<p} x ^ i) = 1`
при нечётном простом `p`, `1 < x`, `p ∣ x - 1`, `p ∤ x`
(ровно один «лишний» множитель `p` в `x ^ p - 1` сверх `x - 1`). -/
theorem padicValNat_geom_sum_eq_one {p x : ℕ} [Fact p.Prime] (hp1 : Odd p) (hx : 1 < x)
    (hpx : p ∣ x - 1) (hpnx : ¬ p ∣ x) :
    padicValNat p (∑ i ∈ Finset.range p, x ^ i) = 1 := by
  have hp := Fact.out (p := p.Prime)
  have hx1 : 1 ≤ x := by omega
  have hSpos : 0 < ∑ i ∈ Finset.range p, x ^ i :=
    geom_sum_pos (x := x) (by have := hp.two_le; omega)
  have hxne : x - 1 ≠ 0 := by omega
  have hmul := padicValNat.mul (p := p) (ne_of_gt hSpos) hxne
  rw [geom_sum_mul_of_one_le hx1 p,
    padicValNat_pow_sub_one_add (p := p) hp1 hx hpx hpnx] at hmul
  omega

-- ============================================================
-- §3. ПОРЯДКОВЫЙ СЛОЙ ДЛЯ n = p ^ k
-- ============================================================

/-- **Мост порядка для `p ^ k`**: если `q` делит `∑_{i<p} (a ^ (p ^ (k-1)))^i`
и `q ∤ a ^ (p ^ (k-1)) - 1`, то `orderOf (a : ZMod q) = p ^ k`.
(Простота `q` не нужна; нужна простота `p`.) Ядро случая «степень простого»:
`ord` делит `p ^ k`, но не делит `p ^ (k-1)`. -/
theorem orderOf_eq_prime_pow_of_dvd_geom_sum {a p k q : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hk : 1 ≤ k)
    (hqS : q ∣ ∑ i ∈ Finset.range p, (a ^ (p ^ (k - 1))) ^ i)
    (hqx : ¬ q ∣ a ^ (p ^ (k - 1)) - 1) :
    orderOf (a : ZMod q) = p ^ k := by
  have hx1 : 1 ≤ a ^ (p ^ (k - 1)) := one_le_pow_of_one_le ha
  have hxpow : (a ^ (p ^ (k - 1))) ^ p = a ^ (p ^ k) := by
    have hexp : p ^ (k - 1) * p = p ^ k := by
      calc p ^ (k - 1) * p = p ^ (k - 1) * p ^ 1 := by rw [pow_one]
        _ = p ^ (k - 1 + 1) := by rw [← pow_add]
        _ = p ^ k := by congr 1; omega
    rw [← pow_mul, hexp]
  have hq1 : q ∣ a ^ (p ^ k) - 1 := by
    have h1 : q ∣ (∑ i ∈ Finset.range p, (a ^ (p ^ (k - 1))) ^ i) *
        (a ^ (p ^ (k - 1)) - 1) := dvd_mul_of_dvd_left hqS _
    rwa [geom_sum_mul_of_one_le hx1 p, hxpow] at h1
  have horddvd : orderOf (a : ZMod q) ∣ p ^ k :=
    orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_dvd_sub_one ha hq1)
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow hp).mp horddvd
  have hjk : j = k := by
    by_contra hne
    have hjm : j ≤ k - 1 := by omega
    have hdm : orderOf (a : ZMod q) ∣ p ^ (k - 1) := by
      rw [hjeq]
      exact Nat.pow_dvd_pow p hjm
    have hpowm : (a : ZMod q) ^ (p ^ (k - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdm
    exact hqx (dvd_sub_one_of_pow_eq_one ha hpowm)
  rw [hjeq, hjk]

/-- **Примитивный делитель из геометрической суммы**: простое `q ∣ S_k`,
`q ∤ a ^ (p ^ (k-1)) - 1` ⟹ `q` примитивен для `a ^ (p ^ k) - 1`. -/
theorem isPrimitivePrimeDivisor_of_dvd_geom_sum {a p k q : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hk : 1 ≤ k) (hq : q.Prime)
    (hqS : q ∣ ∑ i ∈ Finset.range p, (a ^ (p ^ (k - 1))) ^ i)
    (hqx : ¬ q ∣ a ^ (p ^ (k - 1)) - 1) :
    IsPrimitivePrimeDivisor a (p ^ k) q :=
  isPrimitivePrimeDivisor_of_orderOf ha (pow_pos hp.pos k) hq
    (orderOf_eq_prime_pow_of_dvd_geom_sum hp ha hk hqS hqx)

-- ============================================================
-- §4. ГЛАВНАЯ ТЕОРЕМА: n = p ^ k, p — НЕЧЁТНОЕ ПРОСТОЕ
-- ============================================================

/-- **Банг для `n = p ^ k`** (`p` — нечётное простое, `k ≥ 1`), все `a ≥ 2`:
`a ^ (p ^ k) - 1` имеет примитивный простой делитель.

Схема. Пусть `x = a ^ (p ^ (k-1))`, `S = ∑_{i<p} x ^ i`, так что
`S * (x - 1) = x ^ p - 1 = a ^ (p ^ k) - 1` и `S ≥ x + 1`.
Если бы каждый простой делитель `q` числа `S` делил `x - 1`, то `x ≡ 1 (mod q)`
и `S ≡ p (mod q)`, значит `q ∣ p`, т.е. `q = p`; тогда `S = p ^ m`, `p ∣ x - 1`,
и LTE даёт `v_p(S) = 1`, т.е. `S = p ≤ x - 1 < x + 1 ≤ S` — противоречие.
Значит, есть простое `q ∣ S` с `q ∤ x - 1`; из `S ∣ a ^ (p ^ k) - 1` следует
`ord_q(a) = p ^ k` (§3), т.е. `q` примитивен. -/
theorem exists_primitivePrimeDivisor_prime_pow {a p k : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) : ∃ q, IsPrimitivePrimeDivisor a (p ^ k) q := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have ha1 : 1 ≤ a := by omega
  set x : ℕ := a ^ (p ^ (k - 1)) with hxdef
  have hx1 : 1 ≤ x := by rw [hxdef]; exact one_le_pow_of_one_le ha1
  have hx2 : 2 ≤ x := by
    have h2 : 2 ≤ a ^ (p ^ (k - 1)) := by
      have hle1 : 1 ≤ p ^ (k - 1) := one_le_pow_of_one_le (by have := hp.two_le; omega)
      calc 2 ≤ a := ha
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ (p ^ (k - 1)) := Nat.pow_le_pow_right (by omega : 0 < a) hle1
    rwa [← hxdef] at h2
  set S : ℕ := ∑ i ∈ Finset.range p, x ^ i with hSdef
  have hS_ge : x + 1 ≤ S := by
    rw [hSdef]
    exact add_one_le_geom_sum (x := x) (by have := hp.two_le; omega)
  have hS_ne0 : S ≠ 0 := by omega
  have hprod : S * (x - 1) = x ^ p - 1 := by
    rw [hSdef]
    exact geom_sum_mul_of_one_le hx1 p
  have key : ∃ q, q.Prime ∧ q ∣ S ∧ ¬ q ∣ x - 1 := by
    by_contra hcon
    push Not at hcon
    have huniq : ∀ {d : ℕ}, d.Prime → d ∣ S → d = p := by
      intro d hd hdS
      have hxd : (x : ZMod d) = 1 :=
        (zmod_natCast_eq_one_iff_dvd hx1).mpr (hcon d hd hdS)
      have hSd : (S : ZMod d) = (p : ZMod d) := by
        rw [hSdef, Nat.cast_sum]
        trans ∑ i ∈ Finset.range p, (1 : ZMod d)
        · exact Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_pow, hxd, one_pow])
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hp0 : (p : ZMod d) = 0 := by
        rw [← hSd]
        exact (ZMod.natCast_eq_zero_iff S d).mpr hdS
      have hdp : d ∣ p := (ZMod.natCast_eq_zero_iff p d).mp hp0
      rcases (Nat.dvd_prime hp).mp hdp with h1 | h1
      · exact absurd h1 hd.ne_one
      · exact h1
    have hSpow : S = p ^ S.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hS_ne0 huniq
    have hk1 : 1 ≤ S.primeFactorsList.length := by
      by_contra hk0
      have hk0' : S.primeFactorsList.length = 0 := by omega
      rw [hSpow, hk0', pow_zero] at hS_ge
      omega
    have hpS : p ∣ S := by
      rw [hSpow]
      simpa using Nat.pow_dvd_pow p hk1
    have hpx1 : p ∣ x - 1 := hcon p hp hpS
    have hp_x : ¬ p ∣ x := by
      intro hpx'
      have h1 : p ∣ x - (x - 1) := Nat.dvd_sub hpx' hpx1
      rw [Nat.sub_sub_self hx1] at h1
      exact hp.not_dvd_one h1
    have hvS : padicValNat p S = 1 := by
      have h := padicValNat_geom_sum_eq_one (p := p) (x := x) hpodd hx2 hpx1 hp_x
      rwa [← hSdef] at h
    have hSk : S = p := by
      have h2 : padicValNat p S = S.primeFactorsList.length := by
        conv_lhs => rw [hSpow]
        rw [padicValNat.prime_pow]
      have h1 : S.primeFactorsList.length = 1 := by omega
      rw [hSpow, h1, pow_one]
    have hp_le : p ≤ x - 1 := Nat.le_of_dvd (by omega) hpx1
    omega
  obtain ⟨q, hq, hqS, hqnx⟩ := key
  have hqS' : q ∣ ∑ i ∈ Finset.range p, (a ^ (p ^ (k - 1))) ^ i := by
    rwa [hSdef, hxdef] at hqS
  have hqnx' : ¬ q ∣ a ^ (p ^ (k - 1)) - 1 := by
    rwa [hxdef] at hqnx
  exact ⟨q, isPrimitivePrimeDivisor_of_dvd_geom_sum hp ha1 hk hq hqS' hqnx'⟩

-- ============================================================
-- §5. СЛЕДСТВИЯ: ПРОСТЫЕ СТЕПЕНИ
-- ============================================================

/-- Срез Банга: `n = p ^ k`, `p` — нечётное простое, `k ≥ 1`. -/
theorem bang_prime_pow (a p k : ℕ) (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ∃ q, IsPrimitivePrimeDivisor a (p ^ k) q :=
  exists_primitivePrimeDivisor_prime_pow ha hp hp2 hk

/-- Следствие: `n = p ^ 2` (квадрат нечётного простого) — безусловно. -/
theorem exists_primitivePrimeDivisor_prime_sq {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hp2 : p ≠ 2) : ∃ q, IsPrimitivePrimeDivisor a (p ^ 2) q :=
  exists_primitivePrimeDivisor_prime_pow ha hp hp2 (by norm_num)

/-- **Все простые степени `p ^ k`, `k ≥ 2`** (включая `p = 2`): объединение
главной теоремы с семейством `n = 2 ^ k` из компоненты 2. -/
theorem exists_primitivePrimeDivisor_prime_pow_of_two_le {a p k : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hk : 2 ≤ k) : ∃ q, IsPrimitivePrimeDivisor a (p ^ k) q := by
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    exact exists_primitivePrimeDivisor_pow_two ha hk
  · have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hodd
      omega
    exact exists_primitivePrimeDivisor_prime_pow ha hp hp2 (by omega)

/-- **Полный охват простых степеней**: `n = p ^ k` (`p` простое, `k ≥ 1`);
единственное исключение — `n = 2` при `a + 1 = 2 ^ j` (исключение Банга). -/
theorem exists_primitivePrimeDivisor_of_prime_pow {a p k : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hk : 1 ≤ k) (hexc : ¬ (p = 2 ∧ k = 1 ∧ ∃ j, a + 1 = 2 ^ j)) :
    ∃ q, IsPrimitivePrimeDivisor a (p ^ k) q := by
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    by_cases hk1 : k = 1
    · subst hk1
      have hexc' : ¬ ∃ j, a + 1 = 2 ^ j := by
        rintro ⟨j, hj⟩
        exact hexc ⟨rfl, rfl, ⟨j, hj⟩⟩
      exact (exists_primitivePrimeDivisor_two_iff ha).mpr hexc'
    · exact exists_primitivePrimeDivisor_pow_two ha (by omega)
  · have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hodd
      omega
    exact exists_primitivePrimeDivisor_prime_pow ha hp hp2 hk

-- ============================================================
-- §6. ВИТРИНЫ: СВИДЕТЕЛИ, LTE-ДЕМОНСТРАЦИИ, ПОРЯДКОВЫЙ СЛОЙ
-- ============================================================

/-- (3, 9): q = 757 (3⁹ − 1 = 19682 = 2 · 13 · 757; ord_757(3) = 9). -/
theorem witness_three_nine_757 : IsPrimitivePrimeDivisor 3 9 757 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (5, 9): q = 19 (5⁹ − 1 = 1953124 = 2² · 19 · 25699; ord_19(5) = 9). -/
theorem witness_five_nine_19 : IsPrimitivePrimeDivisor 5 9 19 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 25): q = 601 (2²⁵ − 1 = 31 · 601 · 1801; ord_601(2) = 25). -/
theorem witness_two_twentyfive_601 : IsPrimitivePrimeDivisor 2 25 601 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (3, 27): q = 109 (3²⁷ − 1 делится на 109; ord_109(3) = 27 = 3³). -/
theorem witness_three_twentyseven_109 : IsPrimitivePrimeDivisor 3 27 109 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 81): q = 2593 (ord_2593(2) = 81 = 3⁴). Примитивность проверена по
делителям `81` — критерий `isPrimitiveDivisor_iff_forall_dvd` компоненты 2. -/
theorem witness_two_eightyone_2593 : IsPrimitivePrimeDivisor 2 81 2593 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (81 : ℕ) = 3 ^ 4 by norm_num,
    isPrimitiveDivisor_iff_forall_dvd (by norm_num : 1 ≤ (2 : ℕ))]
  refine ⟨by norm_num, ?_⟩
  intro m hm hm1 hmlt
  rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hm with ⟨j, hjle, rfl⟩
  interval_cases j
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hmlt

/-- (2, 121): q = 727 (ord_727(2) = 121 = 11²). Примитивность проверена по
делителям `121` — критерий `isPrimitiveDivisor_iff_forall_dvd`. -/
theorem witness_two_onehundredtwentyone_727 : IsPrimitivePrimeDivisor 2 121 727 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (121 : ℕ) = 11 ^ 2 by norm_num,
    isPrimitiveDivisor_iff_forall_dvd (by norm_num : 1 ≤ (2 : ℕ))]
  refine ⟨by norm_num, ?_⟩
  intro m hm hm1 hmlt
  rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hm with ⟨j, hjle, rfl⟩
  interval_cases j
  · norm_num
  · norm_num
  · norm_num at hmlt

/-- LTE-витрина: `v₃(4⁹ − 1) = v₃(4 − 1) + 2 = 3` (итерированный LTE, k = 2). -/
theorem lte_demo_four_nine : padicValNat 3 (4 ^ 9 - 1) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := padicValNat_pow_prime_pow_sub_one (p := 3) (a := 4) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (4 : ℕ) ^ 9 - 1 = 4 ^ (3 ^ 2) - 1 by norm_num]
  rw [h, show (4 : ℕ) - 1 = 3 by norm_num, padicValNat.self (by norm_num : 1 < 3)]

/-- LTE-витрина: `v₃(4²⁷ − 1) = 1 + 3 = 4` (k = 3). -/
theorem lte_demo_four_twentyseven : padicValNat 3 (4 ^ 27 - 1) = 4 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := padicValNat_pow_prime_pow_sub_one (p := 3) (a := 4) (k := 3)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (4 : ℕ) ^ 27 - 1 = 4 ^ (3 ^ 3) - 1 by norm_num]
  rw [h, show (4 : ℕ) - 1 = 3 by norm_num, padicValNat.self (by norm_num : 1 < 3)]

/-- LTE-витрина: `v₅(26²⁵ − 1) = v₅(25) + 2 = 4` (k = 2, `v₅(25) = 2`). -/
theorem lte_demo_twentysix : padicValNat 5 (26 ^ 25 - 1) = 4 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := padicValNat_pow_prime_pow_sub_one (p := 5) (a := 26) (k := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h25 : padicValNat 5 (26 - 1) = 2 := by
    rw [show (26 : ℕ) - 1 = 5 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [show (26 : ℕ) ^ 25 - 1 = 26 ^ (5 ^ 2) - 1 by norm_num]
  rw [h, h25]

/-- Независимая числовая проверка LTE: `v₃(4⁹ − 1) = 3` через `3³ ∣ 262143`
и `3⁴ ∤ 262143` (без итерированной леммы). -/
theorem lte_check_four_nine : padicValNat 3 (4 ^ 9 - 1) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 : 3 ^ 3 ∣ (4 ^ 9 - 1 : ℕ) := by norm_num
  have h2 : ¬ 3 ^ 4 ∣ (4 ^ 9 - 1 : ℕ) := by norm_num
  have hne : (4 ^ 9 - 1 : ℕ) ≠ 0 := by norm_num
  have h3 : 3 ≤ padicValNat 3 (4 ^ 9 - 1) := (padicValNat_dvd_iff_le hne).mp h1
  have h4 : ¬ 4 ≤ padicValNat 3 (4 ^ 9 - 1) :=
    fun h => h2 ((padicValNat_dvd_iff_le hne).mpr h)
  omega

/-- Витрина LTE-связки для геометрической суммы: `v₃(1 + 4 + 16) = 1`. -/
theorem lte_demo_geom_sum : padicValNat 3 (∑ i ∈ Finset.range 3, 4 ^ i) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact padicValNat_geom_sum_eq_one (p := 3) (x := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Числовое значение суммы из предыдущей витрины: `1 + 4 + 16 = 21`. -/
theorem geom_sum_three_four : (∑ i ∈ Finset.range 3, 4 ^ i) = 21 := by
  norm_num [Finset.sum_range_succ]

/-- Мост в действии для n = 25: `ord_601(2) = 25`. -/
theorem orderOf_two_zmod_601 : orderOf (2 : ZMod 601) = 25 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twentyfive_601

/-- `601 ≡ 1 [MOD 25]` — структура Зигмонди. -/
theorem modEq_sixhundred_one : 601 ≡ 1 [MOD 25] :=
  modEq_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twentyfive_601

/-- `¬ 601 ∣ 25`: примитивный простой делитель не делит `n`. -/
theorem not_dvd_sixhundred_one : ¬ 601 ∣ 25 :=
  not_dvd_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twentyfive_601

/-- `Nat.Coprime 2 601`. -/
theorem coprime_two_601 : Nat.Coprime 2 601 :=
  coprime_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twentyfive_601

/-- `25 < 601`. -/
theorem lt_twentyfive_601 : 25 < 601 :=
  lt_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_twentyfive_601

/-- Главная теорема в действии: `n = 9 = 3²`, все `a ≥ 2`. -/
theorem bang_nine (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 9 q := by
  have h := exists_primitivePrimeDivisor_prime_pow (a := a) (p := 3) (k := 2) ha
    (by norm_num) (by norm_num) (by norm_num)
  simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using h

/-- Главная теорема в действии: `n = 27 = 3³`, все `a ≥ 2`. -/
theorem bang_twentyseven (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 27 q := by
  have h := exists_primitivePrimeDivisor_prime_pow (a := a) (p := 3) (k := 3) ha
    (by norm_num) (by norm_num) (by norm_num)
  simpa [show (3 : ℕ) ^ 3 = 27 by norm_num] using h

/-- Объединение семейств в действии: `n = 49 = 7²` (нечётное `p`). -/
theorem bang_fortynine (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 49 q := by
  have h := exists_primitivePrimeDivisor_prime_pow_of_two_le (a := a) (p := 7) (k := 2) ha
    (by norm_num) (by norm_num)
  simpa [show (7 : ℕ) ^ 2 = 49 by norm_num] using h

/-- Объединение семейств в действии: `n = 64 = 2⁶` (случай `p = 2`,
семейство компоненты 2). -/
theorem bang_sixtyfour (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 64 q := by
  have h := exists_primitivePrimeDivisor_prime_pow_of_two_le (a := a) (p := 2) (k := 6) ha
    (by norm_num) (by norm_num)
  simpa [show (2 : ℕ) ^ 6 = 64 by norm_num] using h

-- ============================================================
-- §7. ЧЕСТНЫЙ СТАТУС (после компонента 3)
-- ============================================================

/-
Закрыто для b = 1 (BangStatement):
* n = 2 — обе стороны (пилот; исключение a + 1 = 2 ^ k);
* n = 3, n = 4 (пилот); n = 2 ^ k, k ≥ 2 (компонента 2);
* n = p — нечётное простое (компонента 2);
* n = p ^ k — нечётное простое p, все k ≥ 1 (ЭТОТ ФАЙЛ; строго обобщает n = p);
* все простые степени p ^ k, k ≥ 2, безусловно (ЭТОТ ФАЙЛ + компонента 2);
* все простые степени p ^ k, k ≥ 1, кроме n = 2 при a + 1 = 2 ^ k (ЭТОТ ФАЙЛ).

Осталось (план ath/research/zsigmondy_pr_report.md, компоненты Ш1–Ш5):
* n с как минимум двумя различными простыми делителями — ядро (циклотомика /
  гомогенизация / показатели / оценки / сборка Биркгофа–Вандивера);
* оценка остатка ~1150–2100 строк, риск высокий (Ш3); ближайший следующий шаг —
  n = p^k * q (произведение двух простых) или циклотомический слой Ш1.
-/

end ZsigmondyBang3
