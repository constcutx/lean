import Mathlib
import zsigmondy_bang_pilot

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 2: `orderOf`-слой и два бесконечных семейства

Продолжение пилота `ath/lean/zsigmondy_bang_pilot.lean` (namespace
`ZsigmondyBang`). Пилот закрыл API примитивных делителей, мост к `orderOf`,
случаи `n = 2`, `3`, `4` и исключение `(a, n) = (2, 6)`. Здесь добавлено:

* §1 — уточнения порядкового слоя: примитивность достаточно проверять на
  **делителях** `n` (`isPrimitiveDivisor_iff_forall_dvd`); конгруэнтность
  `q ≡ 1 (mod n)` в трёх формах (`ZMod`, `Nat.ModEq`, `q = n·k + 1`);
  ключевые следствия `¬ q ∣ n` и `Nat.Coprime a q`;
* §2 — чётностные кирпичи (`odd_sq_mod_four`, `pow_add_one_not_pow_two`);
* §3 — **Банг для `n = 2 ^ k`, `k ≥ 2`, всех `a ≥ 2`**
  (`exists_primitivePrimeDivisor_pow_two`; закрывает `n = 4, 8, 16, 32, …`);
* §4 — **Банг для простого `n = p ≠ 2`, всех `a ≥ 2`**
  (`exists_primitivePrimeDivisor_prime`; закрывает `n = 5, 7, 11, 13, …`);
* §5 — обёртки, витрины-свидетели и демонстрации нового API.

Проектный план полной формализации: `ath/research/zsigmondy_pr_report.md`
(компоненты Ш1–Ш5); этот файл — компонент 2.
-/

namespace ZsigmondyBang2

open ZsigmondyBang

-- ============================================================
-- §1. ПОРЯДКОВЫЙ СЛОЙ: q ≡ 1 (mod n), q ∤ n, (a, q) = 1
-- ============================================================

/-- Технический кирпич: `(a : ZMod q) = 1` влечёт `a - 1 ≡ 0 (mod q)`
(для `1 ≤ a`; вычитание в `ℕ` честное, т.к. `a ≥ 1`). -/
private lemma zmod_cast_sub_one_eq_zero_of_eq_one {a q : ℕ} (ha : 1 ≤ a)
    (h : (a : ZMod q) = 1) : ((a - 1 : ℕ) : ZMod q) = 0 := by
  have hsum : ((a - 1 : ℕ) : ZMod q) + 1 = 1 := by
    have h' : (((a - 1) + 1 : ℕ) : ZMod q) = 1 := by
      rw [Nat.sub_add_cancel ha]
      exact h
    simpa using h'
  have h'' : ((a - 1 : ℕ) : ZMod q) + 1 = 0 + 1 := by rw [hsum, zero_add]
  exact add_right_cancel h''

/-- `(a : ZMod q) = 1` равносильно `q ∣ a - 1` (при `1 ≤ a`). -/
theorem zmod_natCast_eq_one_iff_dvd {a q : ℕ} (ha : 1 ≤ a) :
    ((a : ZMod q) = 1) ↔ q ∣ a - 1 := by
  constructor
  · intro h
    exact (ZMod.natCast_eq_zero_iff (a - 1) q).mp
      (zmod_cast_sub_one_eq_zero_of_eq_one ha h)
  · intro h
    have h0 : ((a - 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (a - 1) q).mpr h
    have h1 : ((a - 1 : ℕ) : ZMod q) + 1 = 1 := by rw [h0, zero_add]
    have h' : (((a - 1) + 1 : ℕ) : ZMod q) = 1 := by simpa using h1
    rwa [Nat.sub_add_cancel ha] at h'

/-- `q ∣ a ^ e - 1` из `orderOf (a : ZMod q) ∣ e` (обратный кирпич к
`ZsigmondyBang.pow_eq_one_of_dvd_sub_one`). -/
theorem dvd_sub_one_of_orderOf_dvd {a e q : ℕ} (ha : 1 ≤ a)
    (h : orderOf (a : ZMod q) ∣ e) : q ∣ a ^ e - 1 :=
  dvd_sub_one_of_pow_eq_one ha (orderOf_dvd_iff_pow_eq_one.mp h)

/-- **Примитивность достаточно проверять на делителях `n`**: если
`q ∣ a ^ n - 1` и `q ∤ a ^ m - 1` для всех собственных делителей `m ∣ n`
(`1 ≤ m < n`), то `q` примитивен. (Обратная сторона тривиальна.) -/
theorem isPrimitiveDivisor_iff_forall_dvd {a n q : ℕ} (ha : 1 ≤ a) :
    IsPrimitiveDivisor a n q ↔
      q ∣ a ^ n - 1 ∧ ∀ m : ℕ, m ∣ n → 1 ≤ m → m < n → ¬ q ∣ a ^ m - 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m _ hm1 hmlt => h2 m hm1 hmlt⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun m hm1 hmlt hdiv => ?_⟩
    have hmdvd : orderOf (a : ZMod q) ∣ m :=
      orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_dvd_sub_one ha hdiv)
    have hndvd : orderOf (a : ZMod q) ∣ n :=
      orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_dvd_sub_one ha h1)
    have hgdvd : orderOf (a : ZMod q) ∣ Nat.gcd m n := Nat.dvd_gcd hmdvd hndvd
    exact h2 (Nat.gcd m n) (Nat.gcd_dvd_right m n) (Nat.gcd_pos_of_pos_left n hm1)
      (lt_of_le_of_lt (Nat.gcd_le_left n hm1) hmlt)
      (dvd_sub_one_of_orderOf_dvd ha hgdvd)

/-- Из примитивного простого делителя: `(q : ZMod n) = 1`, то есть
`q ≡ 1 (mod n)` — через Лагранжа/Ферма (порядок `n` делит `q - 1`). -/
theorem natCast_eq_one_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a) (hn : 0 < n)
    (h : IsPrimitivePrimeDivisor a n q) : (q : ZMod n) = 1 := by
  have hd : n ∣ q - 1 := dvd_sub_one_of_isPrimitivePrimeDivisor ha hn h
  have hq1 : 1 ≤ q := by have := h.1.two_le; omega
  have h1 : ((q - 1 : ℕ) : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff (q - 1) n).mpr hd
  have h2 : ((q - 1 : ℕ) : ZMod n) + 1 = 1 := by rw [h1, zero_add]
  have h3 : (((q - 1) + 1 : ℕ) : ZMod n) = 1 := by simpa using h2
  rwa [Nat.sub_add_cancel hq1] at h3

/-- Из примитивного простого делителя: `q ≡ 1 [MOD n]`. -/
theorem modEq_one_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a) (hn : 0 < n)
    (h : IsPrimitivePrimeDivisor a n q) : q ≡ 1 [MOD n] :=
  (ZMod.natCast_eq_natCast_iff q 1 n).mp
    (by simpa using natCast_eq_one_of_isPrimitivePrimeDivisor ha hn h)

/-- Из примитивного простого делителя: `q = n * k + 1`. -/
theorem exists_eq_mul_add_one_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a)
    (hn : 0 < n) (h : IsPrimitivePrimeDivisor a n q) : ∃ k, q = n * k + 1 := by
  obtain ⟨k, hk⟩ := dvd_sub_one_of_isPrimitivePrimeDivisor ha hn h
  have hq1 : 1 ≤ q := by have := h.1.two_le; omega
  exact ⟨k, by rw [← hk, Nat.sub_add_cancel hq1]⟩

/-- **Примитивный простой делитель не делит `n`.** (Если `q ∣ n` и `n ∣ q - 1`,
то `q ∣ 1` — противоречие.) Ответ на вопрос «q ∤ n?»: да, всегда. -/
theorem not_dvd_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a) (hn : 0 < n)
    (h : IsPrimitivePrimeDivisor a n q) : ¬ q ∣ n := by
  have hq2 : 2 ≤ q := h.1.two_le
  intro hqn
  have hq1 : q ∣ q - 1 := dvd_trans hqn (dvd_sub_one_of_isPrimitivePrimeDivisor ha hn h)
  rcases Nat.eq_zero_or_pos (q - 1) with h0 | hpos
  · exact h.1.ne_one (by omega)
  · exact absurd (Nat.le_of_dvd hpos hq1) (by omega)

/-- `Nat.Coprime a q`: примитивный простой делитель не делит `a`
(иначе `q ∣ 1`). -/
theorem coprime_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 ≤ a) (hn : 0 < n)
    (h : IsPrimitivePrimeDivisor a n q) : Nat.Coprime a q := by
  have hqa : ¬ q ∣ a := by
    intro hqa
    have hqan : q ∣ a ^ n := dvd_trans hqa (dvd_pow_self a (by omega))
    have hsub : q ∣ a ^ n - (a ^ n - 1) := Nat.dvd_sub hqan h.2.1
    rw [Nat.sub_sub_self (one_le_pow_of_one_le ha)] at hsub
    exact h.1.not_dvd_one hsub
  exact ((Nat.Prime.coprime_iff_not_dvd h.1).mpr hqa).symm

/-- `2 < q`: при `n ≥ 2` примитивный простой делитель нечётный. -/
theorem two_lt_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a) (hn : 2 ≤ n)
    (h : IsPrimitivePrimeDivisor a n q) : 2 < q := by
  have := lt_of_isPrimitivePrimeDivisor ha (by omega) h
  omega

-- ============================================================
-- §2. ЧЁТНОСТЬ: НЕЧЁТНЫЙ КВАДРАТ mod 4; a ^ m + 1 — НЕ СТЕПЕНЬ 2
-- ============================================================

/-- Для нечётного `x`: `x ^ 2 % 4 = 1`. -/
theorem odd_sq_mod_four {x : ℕ} (hx : Odd x) : x ^ 2 % 4 = 1 := by
  obtain ⟨t, rfl⟩ := hx
  have h : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
  rw [h, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add]

/-- `a ^ m + 1` при `a ≥ 2` и **чётном** `m ≥ 2` не является степенью двойки.
Ключ к семейству `n = 2 ^ k`: любой простой делитель такого числа нечётный. -/
theorem pow_add_one_not_pow_two {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hme : Even m) :
    ¬ ∃ k, a ^ m + 1 = 2 ^ k := by
  have ham4 : 4 ≤ a ^ m := by
    have h1 : 2 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
    have h2 : a ^ 2 ≤ a ^ m := Nat.pow_le_pow_right (by omega : 0 < a) hm
    omega
  rintro ⟨j, hj⟩
  by_cases h2a : 2 ∣ a
  · have h2am : 2 ∣ a ^ m :=
      dvd_trans (dvd_pow_self 2 (by omega : m ≠ 0)) (pow_dvd_pow_of_dvd h2a m)
    have h2N : ¬ 2 ∣ a ^ m + 1 := by
      intro h
      have h1 : 2 ∣ a ^ m + 1 - a ^ m := Nat.dvd_sub h h2am
      rw [Nat.add_sub_cancel_left] at h1
      exact Nat.Prime.not_dvd_one (by norm_num : Nat.Prime 2) h1
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hj
      omega
    have h : 2 ∣ 2 ^ j := dvd_pow_self 2 hj0
    rw [← hj] at h
    exact h2N h
  · have hodd : Odd a :=
      Nat.not_even_iff_odd.mp (fun he => h2a (even_iff_two_dvd.mp he))
    rw [even_iff_two_dvd] at hme
    obtain ⟨s, hs⟩ := hme
    have ham4x : a ^ m % 4 = 1 := by
      rw [hs, mul_comm 2 s, pow_mul]
      exact odd_sq_mod_four hodd.pow
    have hN4 : (a ^ m + 1) % 4 = 2 := by
      rw [Nat.add_mod, ham4x, Nat.mod_eq_of_lt (by norm_num : 1 < 4)]
    have hjle : j ≤ 1 := by
      by_contra h
      have hj2 : 2 ≤ j := by omega
      have h4dvd : 4 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj2
      have h0 : (a ^ m + 1) % 4 = 0 := by
        rw [hj]
        exact Nat.mod_eq_zero_of_dvd h4dvd
      omega
    interval_cases j <;> omega

-- ============================================================
-- §3. БАНГ ДЛЯ n = 2 ^ k (k ≥ 2), ВСЕ a ≥ 2
-- ============================================================

/-- **Банг для `n = 2 ^ k`, `k ≥ 2`**: число `a ^ (2 ^ k) - 1` имеет
примитивный простой делитель для всех `a ≥ 2`. Годится любой нечётный
простой делитель `q` числа `a ^ (2 ^ (k-1)) + 1`: тогда
`(a : ZMod q) ^ (2 ^ (k-1)) = -1`, откуда `ord_q(a) = 2 ^ k`. -/
theorem exists_primitivePrimeDivisor_pow_two {a k : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ∃ q, IsPrimitivePrimeDivisor a (2 ^ k) q := by
  set m : ℕ := 2 ^ (k - 1) with hm
  have hm2 : 2 ≤ m := by
    rw [hm]
    have h1 : 2 ^ 1 ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2) (by omega : 1 ≤ k - 1)
    simpa using h1
  have hm_even : Even m := by
    rw [even_iff_two_dvd, hm]
    exact Nat.pow_dvd_pow 2 (by omega : 1 ≤ k - 1)
  obtain ⟨q, hq, hqN, hq2⟩ :=
    exists_odd_prime_dvd_of_not_pow_two (n := a ^ m + 1)
      (by positivity) (pow_add_one_not_pow_two ha hm2 hm_even)
  have hmul : 2 ^ k = m * 2 := by
    rw [hm]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Nat.pow_succ']
    ring
  have hneg : (a : ZMod q) ^ m = -1 := by
    have h0 : ((a ^ m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqN
    have h1 : ((a : ZMod q) ^ m) + 1 = 0 := by
      rw [← h0]
      push_cast
      ring
    exact eq_neg_of_add_eq_zero_left h1
  have hneg1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by
      have h3 : (1 : ZMod q) + 1 = 0 := by
        have h4 := neg_add_cancel (1 : ZMod q)
        rwa [h] at h4
      rwa [← show (2 : ZMod q) = 1 + 1 by ring] at h3
    have hq2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hq2dvd with h1 | h1
    · exact hq.ne_one h1
    · exact hq2 h1
  have hpow_n : (a : ZMod q) ^ (2 ^ k) = 1 := by
    rw [hmul, pow_mul, hneg]
    ring
  have hdvd_n : orderOf (a : ZMod q) ∣ 2 ^ k :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow_n
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_n
  have hjk : j = k := by
    by_contra hne
    have hdm : orderOf (a : ZMod q) ∣ m := by
      rw [hjeq, hm]
      exact Nat.pow_dvd_pow 2 (by omega : j ≤ k - 1)
    have hpowm : (a : ZMod q) ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hdm
    rw [hneg] at hpowm
    exact hneg1 hpowm
  have hord : orderOf (a : ZMod q) = 2 ^ k := by rw [hjeq, hjk]
  exact ⟨q, isPrimitivePrimeDivisor_of_orderOf (by omega) (by omega) hq hord⟩

-- ============================================================
-- §4. БАНГ ДЛЯ ПРОСТОГО n = p ≠ 2, ВСЕ a ≥ 2
-- ============================================================

/-- **Банг для простого `n = p ≠ 2`**: для всех `a ≥ 2` число `a ^ p - 1`
имеет примитивный простой делитель.

Схема: `a ^ p - 1 = (a - 1) * S`, `S = ∑_{i < p} a ^ i ≥ a + 1`. Показываем,
что у `S` есть простой делитель `q` с `q ∤ a - 1`: в противном случае все
простые делители `S` равны `p` (если `d` простое делит `S` и `a - 1`, то
`a ≡ 1 (mod d)`, значит `S ≡ p (mod d)`, откуда `d ∣ p`); тогда `S = p ^ k`,
`p ∣ a - 1` и LTE даёт `v_p(S) = 1`, т.е. `k = 1`, `S = p ≤ a - 1` — но
`S ≥ a + 1`. Для такого `q`: `q ∣ a ^ p - 1`, `ord_q(a) ∣ p`, `ord_q(a) ≠ 1`
(так как `q ∤ a - 1`), значит `ord_q(a) = p` — примитивный делитель. -/
theorem exists_primitivePrimeDivisor_prime {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hp2 : p ≠ 2) : ∃ q, IsPrimitivePrimeDivisor a p q := by
  haveI : Fact p.Prime := ⟨hp⟩
  have ha1 : 1 ≤ a := by omega
  have hp_ge2 : 2 ≤ p := hp.two_le
  set S : ℕ := ∑ i ∈ Finset.range p, a ^ i with hS
  have hS_ge : a + 1 ≤ S := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range p := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => a ^ i) hsub (fun i _ _ => Nat.zero_le (a ^ i))
    have hpair : (∑ i ∈ ({0, 1} : Finset ℕ), a ^ i) = a + 1 := by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      norm_num
      omega
    rw [hpair] at hle
    rw [← hS] at hle
    exact hle
  have hS_ne0 : S ≠ 0 := by omega
  have hprod : (a - 1) * S = a ^ p - 1 := by
    rw [hS, mul_comm]
    exact geom_sum_mul_of_one_le ha1 p
  have key : ∃ q, q.Prime ∧ q ∣ S ∧ ¬ q ∣ a - 1 := by
    by_contra hcon
    push Not at hcon
    have huniq : ∀ {d : ℕ}, d.Prime → d ∣ S → d = p := by
      intro d hd hdS
      have had : (a : ZMod d) = 1 :=
        (zmod_natCast_eq_one_iff_dvd ha1).mpr (hcon d hd hdS)
      have hSd : (S : ZMod d) = (p : ZMod d) := by
        rw [hS, Nat.cast_sum]
        trans ∑ i ∈ Finset.range p, (1 : ZMod d)
        · exact Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_pow, had, one_pow])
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
      by_contra hk
      have hk0 : S.primeFactorsList.length = 0 := by omega
      rw [hSpow, hk0, pow_zero] at hS_ge
      omega
    have hpS : p ∣ S := by
      rw [hSpow]
      simpa using Nat.pow_dvd_pow p hk1
    have hpa : p ∣ a - 1 := hcon p hp hpS
    have hpna : ¬ p ∣ a := by
      intro hpa'
      have h1 : p ∣ a - (a - 1) := Nat.dvd_sub hpa' hpa
      rw [Nat.sub_sub_self ha1] at h1
      exact hp.not_dvd_one h1
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    have hvlte : padicValNat p (a ^ p - 1) = padicValNat p (a - 1) + 1 := by
      have h := padicValNat.pow_sub_pow (p := p) hpodd (by omega : 1 < a) hpa hpna
        (n := p) (by omega : p ≠ 0)
      rw [padicValNat.self hp.one_lt] at h
      simpa using h
    have hpa_ne0 : a - 1 ≠ 0 := by omega
    have hvS : padicValNat p S = 1 := by
      have hmul := padicValNat.mul (p := p) hpa_ne0 hS_ne0
      rw [hprod, hvlte] at hmul
      omega
    have hSk : S = p := by
      have h1 : padicValNat p (p ^ S.primeFactorsList.length) = S.primeFactorsList.length := by
        rw [padicValNat.pow (p := p) p S.primeFactorsList.length,
          padicValNat.self hp.one_lt, mul_one]
      rw [← hSpow] at h1
      rw [hvS] at h1
      have hk1' : S.primeFactorsList.length = 1 := by omega
      rw [hSpow, hk1', pow_one]
    have hp_le : p ≤ a - 1 := Nat.le_of_dvd (by omega) hpa
    omega
  obtain ⟨q, hq, hqS, hqna1⟩ := key
  have hqap : q ∣ a ^ p - 1 := by
    rw [← hprod]
    exact dvd_mul_of_dvd_right hqS (a - 1)
  have horddvd : orderOf (a : ZMod q) ∣ p :=
    orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_dvd_sub_one ha1 hqap)
  have hord_ne1 : orderOf (a : ZMod q) ≠ 1 := by
    intro h1
    have ha1' : (a : ZMod q) = 1 := by
      have hpow1 : (a : ZMod q) ^ 1 = 1 := h1 ▸ pow_orderOf_eq_one (a : ZMod q)
      simpa using hpow1
    exact hqna1 ((zmod_natCast_eq_one_iff_dvd ha1).mp ha1')
  have hord_eq : orderOf (a : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp horddvd with h1 | h1
    · exact absurd h1 hord_ne1
    · exact h1
  exact ⟨q, isPrimitivePrimeDivisor_of_orderOf ha1 (by omega) hq hord_eq⟩

-- ============================================================
-- §5. ОБЁРТКИ, ВИТРИНЫ И ДЕМОНСТРАЦИИ
-- ============================================================

/-- Срез Банга: `n = 2 ^ k`, `k ≥ 2` (безусловно, для всех `a ≥ 2`). -/
theorem bang_pow_two (a k : ℕ) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ∃ q, IsPrimitivePrimeDivisor a (2 ^ k) q :=
  exists_primitivePrimeDivisor_pow_two ha hk

/-- Срез Банга: `n = p` — нечётное простое (безусловно, для всех `a ≥ 2`). -/
theorem bang_prime (a p : ℕ) (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ q, IsPrimitivePrimeDivisor a p q :=
  exists_primitivePrimeDivisor_prime ha hp hp2

/-- Объединение двух бесконечных семейств: `n` — нечётное простое или
`n = 2 ^ k` (`k ≥ 2`). -/
theorem exists_primitivePrimeDivisor_of_prime_or_pow_two {a n : ℕ} (ha : 2 ≤ a)
    (h : (∃ p, p.Prime ∧ p ≠ 2 ∧ n = p) ∨ ∃ k, 2 ≤ k ∧ n = 2 ^ k) :
    ∃ q, IsPrimitivePrimeDivisor a n q := by
  rcases h with ⟨p, hp, hp2, rfl⟩ | ⟨k, hk2, rfl⟩
  · exact exists_primitivePrimeDivisor_prime ha hp hp2
  · exact exists_primitivePrimeDivisor_pow_two ha hk2

/-- (3, 5): q = 11 (3⁵ − 1 = 242 = 2 · 11², ord_11(3) = 5). -/
theorem witness_three_five_eleven : IsPrimitivePrimeDivisor 3 5 11 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (5, 5): q = 71 (5⁵ − 1 = 3124 = 4 · 11 · 71, ord_71(5) = 5). -/
theorem witness_five_five_71 : IsPrimitivePrimeDivisor 5 5 71 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 7): q = 127 = 2⁷ − 1. -/
theorem witness_two_seven_127 : IsPrimitivePrimeDivisor 2 7 127 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 16): q = 257 = 2⁸ + 1 (ord_257(2) = 16). -/
theorem witness_two_sixteen_257 : IsPrimitivePrimeDivisor 2 16 257 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 32): q = 65537 = 2¹⁶ + 1 (ord_65537(2) = 32). -/
theorem witness_two_thirty_two_65537 : IsPrimitivePrimeDivisor 2 32 65537 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- Демонстрация критерия по делителям: для `n = 4` достаточно проверить
`m = 1, 2`; `13 | 5 ^ 4 - 1`, `13 ∤ 5 ^ 1 - 1`, `13 ∤ 5 ^ 2 - 1`. -/
theorem isPrimitiveDivisor_five_four_thirteen : IsPrimitiveDivisor 5 4 13 := by
  rw [isPrimitiveDivisor_iff_forall_dvd (by norm_num)]
  refine ⟨by norm_num, ?_⟩
  intro m hm hm1 hmlt
  have hm' : m ∣ 2 ^ 2 := by simpa using hm
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm' with ⟨j, hjle, rfl⟩
  interval_cases j
  · norm_num
  · norm_num
  · norm_num at hmlt

/-- `ord_11(3) = 5` (мост в действии, витрина (3, 5, 11)). -/
theorem orderOf_three_zmod_eleven : orderOf (3 : ZMod 11) = 5 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_five_eleven

/-- `11 ≡ 1 [MOD 5]` — следствие Зигмонди-структуры. -/
theorem eleven_modEq_one_mod_five : 11 ≡ 1 [MOD 5] :=
  modEq_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_five_eleven

/-- `(11 : ZMod 5) = 1` — та же конгруэнтность в форме ZMod. -/
theorem eleven_zmod_five_eq_one : (11 : ZMod 5) = 1 :=
  natCast_eq_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_five_eleven

/-- `11 = 5 * 2 + 1`. -/
theorem eleven_eq_five_mul_two_add_one : ∃ k, 11 = 5 * k + 1 :=
  exists_eq_mul_add_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_five_eleven

/-- `11 ∤ 5`: примитивный простой делитель не делит `n`. -/
theorem not_eleven_dvd_five : ¬ 11 ∣ 5 :=
  not_dvd_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_five_eleven

/-- `Nat.Coprime 3 11`. -/
theorem coprime_three_eleven : Nat.Coprime 3 11 :=
  coprime_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_five_eleven

/-- `2 < 11`: при `n ≥ 2` примитивный простой делитель нечётный. -/
theorem two_lt_eleven : 2 < 11 :=
  two_lt_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_five_eleven

end ZsigmondyBang2
