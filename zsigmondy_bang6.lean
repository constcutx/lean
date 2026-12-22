import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2
import zsigmondy_bang3
import zsigmondy_bang4
import zsigmondy_bang5

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 6: `n = p ^ k * q` (два различных простых, один — в степени)

Продолжение компонент 1–5 (`ath/lean/zsigmondy_bang_pilot.lean`,
`zsigmondy_bang2.lean`, `zsigmondy_bang3.lean`, `zsigmondy_bang4.lean`,
`zsigmondy_bang5.lean`). Компоненты 2–3 закрыли все простые степени `n = p ^ k`,
компонента 4 — все произведения `n = p * q`, компонента 5 — чётное семейство
`n = 2 * p ^ k`. Здесь закрывается следующий естественный класс — **все
`n = p ^ k * q`** (`p ≠ q` — простые, `k ≥ 2`): к уже закрытым добавляются
`12, 20, 24, 28, 40, 44, 45, 48, 52, 56, 63, 68, 75, 76, 80, 88, 92, 96, 99`
(значения `n ≤ 100`), а также бесконечные серии `2^k * q` и `p ^ k * 2`
(последняя — повторно через компоненту 5).

Метод — «плюс-лестница» компонент 4/5, поднятая на блок `p ^ k`:
* `m = p ^ (k-1) * q`, `x = a ^ m`, `U = ∑_{i<p} x ^ i` — знакопеременная
  (`x ^ p - 1 = (x - 1) * U`) лестница из `p` ступеней;
* **ключ**: `U ∣ p * q * (a ^ (p ^ k) - 1)`. Для простого `t ∣ U`:
  либо `t = p` и `v_p(U) = 1` (LTE для разности `x ^ p - 1`; при `p = 2` —
  отдельная оценка `v_2(x + 1) = 1` через `x ≡ 1 (mod 8)`), либо `t ∤ x - 1`,
  и тогда порядок `e = ord_t(a)` делит `p ^ k * q`, но не делит
  `p ^ (k-1) * q`; случай `q ∣ e` даёт `e = p ^ k * q` — примитивный делитель
  (противоречие с отсутствием такового), а `q ∤ e` влечёт `e ∣ p ^ k`, т.е.
  `t ∣ a ^ (p ^ k) - 1` (LTE с показателем `q`);
* **численное ядро**: `p * q ≤ a ^ D`, `D = p ^ (k-1) * (p * q - q - p)`,
  ломается ровно при `(a, p, q, k) = (2, 2, 3, 2)` (то есть `(a, n) = (2, 12)`,
  классическое исключение Банга; витрина: `13 ∣ 2 ^ 12 - 1`).

Структура:

* §1 — числовые и чётностные кирпичи (в т.ч. `v_2(a ^ m + 1) = 1` при `a`
  нечётном, `m` чётном; классификация порядков `e = p ^ k * q`);
* §2 — главная теорема `exists_primitivePrimeDivisor_prime_pow_mul`;
* §3 — следствия: объединение с компонентой 5 (`q = 2`), срезы `n = 12, 20, 24,
  28, 40, 44, 45, 48, 56, 63, 75, 99`, безусловность при `(a, n) ≠ (2, 12)`;
* §4 — витрины: 7 свидетелей, LTE-демонстрации, значения лестницы `U`,
  порядковые следствия;
* §5 — честный статус (комментарий).

Отчёт: `ath/research/zsigmondy_pr6_report.md`.
-/

namespace ZsigmondyBang6

open ZsigmondyBang ZsigmondyBang2 ZsigmondyBang3 ZsigmondyBang4

-- ============================================================
-- §1. ЧИСЛОВЫЕ И ЧЁТНОСТНЫЕ КИРПИЧИ
-- ============================================================

/-- Для нечётного `a` и чётного `m`: `8 ∣ a ^ m - 1`. -/
lemma pow_even_odd_sub_one_dvd_eight {a m : ℕ} (ha : Odd a) (hm : Even m) :
    8 ∣ a ^ m - 1 := by
  obtain ⟨t, rfl⟩ := hm
  rw [show a ^ (t + t) = (a ^ t) ^ 2 by rw [pow_add, pow_two]]
  exact Nat.eight_dvd_sq_sub_one_of_odd (k := a ^ t) (ha.pow : Odd (a ^ t))

/-- **Двойка в знакопеременной лестнице `x + 1`**: для нечётного `a` и чётного
`m` имеем `v_2(a ^ m + 1) = 1` (так как `a ^ m ≡ 1 (mod 8)`). Это заменяет LTE
при `p = 2` в главной теореме. -/
lemma padicValNat_two_pow_add_one_eq_one {a m : ℕ} (ha : Odd a) (hm : Even m) :
    padicValNat 2 (a ^ m + 1) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have ha1 : 1 ≤ a := by obtain ⟨c, hc⟩ := ha; omega
  have h8 : 8 ∣ a ^ m - 1 := pow_even_odd_sub_one_dvd_eight ha hm
  obtain ⟨c, hc⟩ := h8
  have ha1m : 1 ≤ a ^ m := one_le_pow_of_one_le ha1
  have ham : a ^ m = 8 * c + 1 := by omega
  have h2 : 2 ∣ a ^ m + 1 := by
    rw [ham]
    exact ⟨4 * c + 1, by ring⟩
  have h4 : ¬ 4 ∣ a ^ m + 1 := by
    intro h
    rw [ham] at h
    obtain ⟨d, hd⟩ := h
    omega
  have hne : a ^ m + 1 ≠ 0 := by omega
  have h1 : 1 ≤ padicValNat 2 (a ^ m + 1) :=
    (padicValNat_dvd_iff_le (p := 2) (a := a ^ m + 1) (n := 1) hne).mp (by simpa using h2)
  have h2' : ¬ 2 ≤ padicValNat 2 (a ^ m + 1) := fun hh =>
    h4 (by simpa using (padicValNat_dvd_iff_le (p := 2) (a := a ^ m + 1) (n := 2) hne).mpr hh)
  omega

/-- При `q ≥ 5`: `2 * q ≤ 4 ^ (q - 2)`. -/
lemma two_mul_le_pow_four_sub_two : ∀ q : ℕ, 5 ≤ q → 2 * q ≤ 4 ^ (q - 2) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have h1 : 4 ^ (q + 1 - 2) = 4 * 4 ^ (q - 2) := by
      rw [show q + 1 - 2 = q - 2 + 1 by omega, pow_succ]
      ring
    calc 2 * (q + 1) ≤ 4 * (2 * q) := by omega
      _ ≤ 4 * 4 ^ (q - 2) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (q + 1 - 2) := h1.symm

/-- **Числовое ядро**: `p * q ≤ a ^ (p ^ (k-1) * (p*q - q - p))` для различных
простых `p, q` (`q` нечётно, `k ≥ 2`, `a ≥ 2`), кроме исключения
`(a, p, q, k) = (2, 2, 3, 2)` (то есть `(a, n) = (2, 12)`). -/
lemma pq_le_pow_of_prime_ne {a p q k : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hq2 : q ≠ 2) (hk : 2 ≤ k)
    (hexc : ¬ (a = 2 ∧ p = 2 ∧ q = 3 ∧ k = 2)) :
    p * q ≤ a ^ (p ^ (k - 1) * (p * q - q - p)) := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨j, hj⟩ := hqodd
    omega
  have hk1 : 1 ≤ k - 1 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    have hD : (2 : ℕ) ^ (k - 1) * (2 * q - q - 2) = 2 ^ (k - 1) * (q - 2) := by
      congr 1
      omega
    rw [hD]
    by_cases hq5 : q = 3
    · subst hq5
      have hD1 : 2 ^ (k - 1) * (3 - 2) = 2 ^ (k - 1) * 1 := by congr 1
      rw [hD1, mul_one]
      by_cases hk2 : k = 2
      · subst hk2
        have ha3 : 3 ≤ a := by
          by_contra h
          exact hexc ⟨by omega, rfl, rfl, rfl⟩
        calc 2 * 3 = 6 := by norm_num
          _ ≤ a ^ (2 : ℕ) := by nlinarith [sq_nonneg (a : ℤ)]
          _ = a ^ (2 ^ (2 - 1)) := by norm_num
      · have hk3 : 3 ≤ k := by omega
        have hpow4 : 4 ≤ 2 ^ (k - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 2 * 3 = 6 := by norm_num
          _ ≤ 16 := by norm_num
          _ = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) hpow4
          _ ≤ a ^ (2 ^ (k - 1)) := Nat.pow_le_pow_left ha _
    · have hq5' : 5 ≤ q := by
        obtain ⟨j, hj⟩ := hqodd
        omega
      have hD2 : 2 * (q - 2) ≤ 2 ^ (k - 1) * (q - 2) := by
        have : 2 ≤ 2 ^ (k - 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hk1
        exact Nat.mul_le_mul_right _ this
      calc 2 * q ≤ 4 ^ (q - 2) := two_mul_le_pow_four_sub_two q hq5'
        _ = 2 ^ (2 * (q - 2)) := by
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 2 ^ (2 ^ (k - 1) * (q - 2)) := Nat.pow_le_pow_right (by norm_num) hD2
        _ ≤ a ^ (2 ^ (k - 1) * (q - 2)) := Nat.pow_le_pow_left ha _
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
      omega
    have h1 : 2 * q + p ≤ p * q := by
      have h2 : 3 * (q - 1) ≤ p * (q - 1) := Nat.mul_le_mul_right (q - 1) hp3
      have h3 : p * (q - 1) + p = p * q := by
        cases q with
        | zero => omega
        | succ k => rw [Nat.succ_sub_one, Nat.mul_succ]
      have h4 : 2 * q + p ≤ 3 * (q - 1) + p := by omega
      calc 2 * q + p ≤ 3 * (q - 1) + p := h4
        _ ≤ p * (q - 1) + p := by omega
        _ = p * q := h3
    have hd_ge : q ≤ p * q - q - p := by omega
    have hp_le : p ≤ p ^ (k - 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos hk1
    have hD3 : p * q ≤ p ^ (k - 1) * (p * q - q - p) := by
      calc p * q ≤ p * (p * q - q - p) := Nat.mul_le_mul_left p hd_ge
        _ ≤ p ^ (k - 1) * (p * q - q - p) := Nat.mul_le_mul_right _ hp_le
    calc p * q ≤ 2 ^ (p * q) := le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (p ^ (k - 1) * (p * q - q - p)) := Nat.pow_le_pow_right (by norm_num) hD3
      _ ≤ a ^ (p ^ (k - 1) * (p * q - q - p)) := Nat.pow_le_pow_left ha _

/-- **Классификация порядков лестницы**: если `e ∣ p ^ k * q`, `q ∣ e`
(`p ≠ q` — простые, `k ≥ 1`) и `e ∤ p ^ (k-1) * q`, то `e = p ^ k * q`. -/
lemma eq_prime_pow_mul_of_dvd_prime_pow_mul {e p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : 1 ≤ k) (h1 : e ∣ p ^ k * q) (hqe : q ∣ e) (h2 : ¬ e ∣ p ^ (k - 1) * q) :
    e = p ^ k * q := by
  obtain ⟨f, rfl⟩ := hqe
  have hf : f ∣ p ^ k := by
    have h := h1
    rw [mul_comm (p ^ k) q] at h
    exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h
  obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hf
  have hik' : i = k := by
    by_contra hne
    have hi_le : i ≤ k - 1 := by omega
    have hpq : q * p ^ i ∣ p ^ (k - 1) * q := by
      rw [mul_comm (p ^ (k - 1)) q]
      exact Nat.mul_dvd_mul (dvd_refl q) (Nat.pow_dvd_pow p hi_le)
    exact h2 hpq
  subst hik'
  ring

-- ============================================================
-- §2. ГЛАВНАЯ ТЕОРЕМА: n = p ^ k * q
-- ============================================================

/-- **Банг для `n = p ^ k * q`** (различные простые `p ≠ q`, `k ≥ 2`, `q` нечётно),
для всех `a ≥ 2`, с единственным исключением `(a, p, q, k) = (2, 2, 3, 2)`,
то есть `(a, n) = (2, 12)` (витрина: `13 ∣ 2 ^ 12 - 1` примитивно).

Схема. Пусть `m = p ^ (k-1) * q`, `x = a ^ m`, `U = ∑_{i<p} x ^ i`, так что
`(x - 1) * U = x ^ p - 1 = a ^ (p^k q) - 1`. Если у `a ^ (p^k q) - 1` нет
примитивного делителя, то для каждого простого `t ∣ U`:
* либо `t ∣ x - 1`, и тогда `x ≡ 1`, `U ≡ p (mod t)`, значит `t = p` и
  `v_p(U) = 1` (LTE для `x ^ p - 1`; при `p = 2` — `v_2(x + 1) = 1`);
* либо `t ∤ x - 1`; тогда `e = ord_t(a)` делит `p ^ k * q`, но не делит
  `p ^ (k-1) * q`; при `q ∣ e` получаем `e = p ^ k * q` (§1) — противоречие
  (примитивный делитель), а при `q ∤ e` имеем `e ∣ p ^ k`, т.е.
  `t ∣ a ^ (p^k) - 1`, откуда LTE с показателем `q` даёт
  `v_t(U) ≤ v_t(a ^ (p^k) - 1) + v_t(q)`.
Итого `U ∣ p * q * (a ^ (p ^ k) - 1)`, а с другой стороны
`U ≥ a ^ (m * (p-1)) = a ^ (p ^ k) * a ^ D` с `D = p ^ (k-1)(p q - q - p)`,
и численное неравенство `p * q ≤ a ^ D` (§1) даёт противоречие. -/
theorem exists_primitivePrimeDivisor_prime_pow_mul {a p q k : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq2 : q ≠ 2) (hk : 2 ≤ k)
    (hexc : ¬ (a = 2 ∧ p = 2 ∧ q = 3 ∧ k = 2)) :
    ∃ d, IsPrimitivePrimeDivisor a (p ^ k * q) d := by
  by_contra hno
  have hno' : ∀ d : ℕ, ¬ IsPrimitivePrimeDivisor a (p ^ k * q) d := fun d hd => hno ⟨d, hd⟩
  have ha1 : 1 ≤ a := by omega
  have hk1 : 1 ≤ k := by omega
  have hk1' : 1 ≤ k - 1 := by omega
  have hn1 : 1 ≤ p ^ k * q := Nat.mul_pos (pow_pos hp.pos k) hq.pos
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  set m : ℕ := p ^ (k - 1) * q with hm
  set y : ℕ := a ^ (p ^ k) with hy
  set x : ℕ := a ^ m with hx
  set U : ℕ := ∑ i ∈ Finset.range p, x ^ i with hUdef
  have hmpos : 0 < m := by
    rw [hm]
    exact Nat.mul_pos (pow_pos hp.pos (k - 1)) hq.pos
  have hmne : m ≠ 0 := hmpos.ne'
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact one_le_pow_of_one_le ha1
  have hy2 : 2 ≤ y := by
    rw [hy]
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ (p ^ k) := Nat.pow_le_pow_right (by omega : 0 < a) (one_le_pow_of_one_le hp.one_le)
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact one_le_pow_of_one_le ha1
  have hx2 : 2 ≤ x := by
    rw [hx]
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ m := Nat.pow_le_pow_right (by omega : 0 < a) hmpos
  have hUx : U * (x - 1) = x ^ p - 1 := by
    rw [hUdef]
    exact geom_sum_mul_of_one_le hx1 p
  have hxne : x - 1 ≠ 0 := by omega
  have hU0 : U ≠ 0 := by
    rw [hUdef]
    exact (ZsigmondyBang3.geom_sum_pos (x := x) hp.one_le).ne'
  have hexp : m * p = p ^ k * q := by
    rw [hm]
    have hk1'' : k - 1 + 1 = k := by omega
    calc p ^ (k - 1) * q * p = p ^ (k - 1) * p * q := by ring
      _ = p ^ k * q := by rw [← pow_succ, hk1'']
  have hxp : x ^ p = a ^ (p ^ k * q) := by
    rw [hx, ← pow_mul, hexp]
  have hyq : y ^ q = a ^ (p ^ k * q) := by
    rw [hy, ← pow_mul]
  have hU_dvd : U ∣ p * q * (y - 1) := by
    have hy1ne : y - 1 ≠ 0 := by
      rw [hy]
      exact (ZsigmondyBang3.pow_sub_one_pos ha (pow_pos hp.pos k)).ne'
    have hRne : p * q * (y - 1) ≠ 0 :=
      Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hy1ne
    refine (Nat.factorization_le_iff_dvd hU0 hRne).mp ?_
    rw [Finsupp.le_def]
    intro t
    rw [Nat.factorization_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hy1ne, Finsupp.add_apply,
      Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply]
    by_cases ht : t.Prime
    · by_cases htU : t ∣ U
      · haveI : Fact t.Prime := ⟨ht⟩
        have htW : t ∣ a ^ (p ^ k * q) - 1 := by
          have h1 : t ∣ x ^ p - 1 := by
            rw [← hUx]
            exact dvd_mul_of_dvd_left htU (x - 1)
          rwa [hxp] at h1
        by_cases htx : t ∣ x - 1
        · -- ===== случай B: t ∣ x - 1 =====
          have htp : p = t := by
            have hx1z : (x : ZMod t) = 1 :=
              (ZsigmondyBang2.zmod_natCast_eq_one_iff_dvd hx1).mpr htx
            have hUp : (U : ZMod t) = (p : ZMod t) := by
              rw [hUdef, Nat.cast_sum]
              have hterm : ∀ i ∈ Finset.range p, ((x ^ i : ℕ) : ZMod t) = 1 := by
                intro i _
                rw [Nat.cast_pow, hx1z, one_pow]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, mul_one]
            have hUz0 : (U : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff U t).mpr htU
            have hpz0 : (p : ZMod t) = 0 := by rw [← hUp]; exact hUz0
            have hdvd : t ∣ p := (ZMod.natCast_eq_zero_iff p t).mp hpz0
            rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
            · exact absurd h1 ht.ne_one
            · exact h1.symm
          subst htp
          by_cases hp2eq : p = 2
          · -- p = 2
            rw [hp2eq] at htx
            rw [hp2eq]
            have hUxone : U = x + 1 := by
              rw [hUdef, hp2eq]
              norm_num [Finset.sum_range_succ]
              omega
            have hxodd : Odd x := by
              rcases Nat.even_or_odd x with hxe | hxo
              · exfalso
                obtain ⟨c, hc⟩ := hxe
                obtain ⟨d, hd⟩ := htx
                omega
              · exact hxo
            have haodd : Odd a := by
              rcases Nat.even_or_odd a with hae | hao
              · exfalso
                have hxe : Even x := by
                  rw [hx]
                  exact hae.pow_of_ne_zero hmne
                exact (Nat.not_even_iff_odd.mpr hxodd) hxe
              · exact hao
            have hmEven : Even m := by
              have hk2' : k - 1 = k - 2 + 1 := by omega
              rw [hm, hp2eq, hk2', pow_succ']
              exact ⟨2 ^ (k - 2) * q, by ring⟩
            have hUf2 : U.factorization 2 ≤ 1 := by
              rw [hUxone, Nat.factorization_def (x + 1) (by norm_num : Nat.Prime 2)]
              have hv : padicValNat 2 (x + 1) = 1 := by
                rw [hx]
                exact padicValNat_two_pow_add_one_eq_one haodd hmEven
              rw [hv]
            have hpf2 : (2 : ℕ).factorization 2 = 1 := by
              rw [Nat.factorization_def 2 (by norm_num : Nat.Prime 2),
                padicValNat.self (by norm_num : 1 < 2)]
            have hqf2 : q.factorization 2 = 0 := by
              rw [Nat.factorization_def q (by norm_num : Nat.Prime 2)]
              exact padicValNat.eq_zero_of_not_dvd
                (fun h2d => (Nat.not_even_iff_odd.mpr hqodd) (even_iff_two_dvd.mpr h2d))
            omega
          · -- p ≠ 2 (нечётное)
            have hpodd : Odd p := hp.odd_of_ne_two hp2eq
            haveI : Fact p.Prime := ⟨hp⟩
            have hLTE := padicValNat_pow_sub_one_of_dvd_sub_one (p := p) hpodd (x := x)
              (by omega : 1 < x) htx hp.ne_zero
            have hmul := padicValNat.mul (p := p) hxne hU0
            rw [mul_comm (x - 1) U, hUx] at hmul
            have hv : padicValNat p U = 1 := by
              rw [hLTE, padicValNat.self hp.one_lt] at hmul
              omega
            have hUf : U.factorization p = 1 := by
              rw [Nat.factorization_def U hp, hv]
            have hpf : p.factorization p = 1 := by
              rw [Nat.factorization_def p hp, padicValNat.self hp.one_lt]
            omega
        · -- ===== случай A: t ∤ x - 1 =====
          have he_dvd : orderOf (a : ZMod t) ∣ p ^ k * q :=
            orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_dvd_sub_one ha1 htW)
          have he_not_m : ¬ orderOf (a : ZMod t) ∣ m := by
            intro he
            have h1 : (a : ZMod t) ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp he
            have h2 : t ∣ a ^ m - 1 := dvd_sub_one_of_pow_eq_one ha1 h1
            have h3 : t ∣ x - 1 := by rwa [← hx] at h2
            exact htx h3
          by_cases hqe : q ∣ orderOf (a : ZMod t)
          · have he_eq : orderOf (a : ZMod t) = p ^ k * q :=
              eq_prime_pow_mul_of_dvd_prime_pow_mul hp hq hk1 he_dvd hqe he_not_m
            exact absurd (isPrimitivePrimeDivisor_of_orderOf ha1 hn1 ht he_eq) (hno' t)
          · have hcop : Nat.Coprime (orderOf (a : ZMod t)) q :=
              ((hq.coprime_iff_not_dvd).mpr hqe).symm
            have he_pk : orderOf (a : ZMod t) ∣ p ^ k := hcop.dvd_of_dvd_mul_right he_dvd
            have hty : t ∣ y - 1 := by
              have h1 := dvd_sub_one_of_orderOf_dvd ha1 he_pk
              rwa [← hy] at h1
            have ht2 : t ≠ 2 := by
              intro h2t
              have h2y : 2 ∣ y - 1 := h2t ▸ hty
              have hyodd : Odd y := by
                obtain ⟨c, hc⟩ := h2y
                exact ⟨c, by omega⟩
              have haodd : Odd a := by
                rcases Nat.even_or_odd a with hae | hao
                · exfalso
                  have hye : Even y := by
                    rw [hy]
                    exact hae.pow_of_ne_zero (pow_pos hp.pos k).ne'
                  exact (Nat.not_even_iff_odd.mpr hyodd) hye
                · exact hao
              have hxodd : Odd x := by
                rw [hx]
                exact haodd.pow
              obtain ⟨c, hc⟩ := hxodd
              exact (h2t ▸ htx) ⟨c, by omega⟩
            have htodd : Odd t := ht.odd_of_ne_two ht2
            have hLTE := padicValNat_pow_sub_one_of_dvd_sub_one (p := t) htodd (x := y)
              (by omega : 1 < y) hty hq.ne_zero
            have hfacUy : U.factorization t = (x ^ p - 1).factorization t := by
              have hfac1 : ((x - 1) * U).factorization =
                  (x - 1).factorization + U.factorization :=
                Nat.factorization_mul hxne hU0
              rw [mul_comm (x - 1) U, hUx] at hfac1
              have hpt := congrArg (fun f : ℕ →₀ ℕ => f t) hfac1
              rw [Finsupp.add_apply] at hpt
              have hxt0 : (x - 1).factorization t = 0 := by
                rw [Nat.factorization_def (x - 1) ht]
                exact padicValNat.eq_zero_of_not_dvd htx
              omega
            have hyfac : (x ^ p - 1).factorization t =
                (y - 1).factorization t + q.factorization t := by
              have hyx : x ^ p - 1 = y ^ q - 1 := by rw [hxp, hyq]
              rw [hyx, Nat.factorization_def (y ^ q - 1) ht, Nat.factorization_def (y - 1) ht,
                Nat.factorization_def q ht, hLTE]
            calc U.factorization t = (x ^ p - 1).factorization t := hfacUy
              _ = (y - 1).factorization t + q.factorization t := hyfac
              _ ≤ p.factorization t + q.factorization t + (y - 1).factorization t := by omega
      · rw [Nat.factorization_def U ht, padicValNat.eq_zero_of_not_dvd htU]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime U ht]
      exact Nat.zero_le _
  have hU_le : U ≤ p * q * (y - 1) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) (by omega : 0 < y - 1)) hU_dvd
  have hU_ge : a ^ (m * (p - 1)) ≤ U := by
    rw [show a ^ (m * (p - 1)) = x ^ (p - 1) by rw [hx, pow_mul], hUdef]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.sub_one_lt hp.ne_zero))
  have hnum : p * q ≤ a ^ (p ^ (k - 1) * (p * q - q - p)) :=
    pq_le_pow_of_prime_ne ha hp hq hpq hq2 hk hexc
  have hE : m * (p - 1) = p ^ k + p ^ (k - 1) * (p * q - q - p) := by
    have hge : p ≤ p * q - q := by
      have h : p + q ≤ p * q := by
        rcases le_total q p with hqp | hpq'
        · calc p + q ≤ p + p := by omega
            _ = 2 * p := by ring
            _ ≤ q * p := Nat.mul_le_mul_right p hq.two_le
            _ = p * q := by ring
        · calc p + q ≤ q + q := by omega
            _ = 2 * q := by ring
            _ ≤ p * q := Nat.mul_le_mul_right q hp.two_le
      omega
    have hqpp : q * (p - 1) = (p * q - q - p) + p := by
      have h1 : q * (p - 1) = p * q - q := by
        rw [mul_comm q (p - 1), Nat.sub_mul, one_mul]
      omega
    have hpk : p ^ (k - 1) * p = p ^ k := by
      rw [← pow_succ]
      congr 1
      omega
    calc m * (p - 1) = p ^ (k - 1) * (q * (p - 1)) := by rw [hm]; ring
      _ = p ^ (k - 1) * ((p * q - q - p) + p) := by rw [hqpp]
      _ = p ^ (k - 1) * (p * q - q - p) + p ^ (k - 1) * p := by ring
      _ = p ^ (k - 1) * (p * q - q - p) + p ^ k := by rw [hpk]
      _ = p ^ k + p ^ (k - 1) * (p * q - q - p) := by ring
  have hmain : p * q * a ^ (p ^ k) ≤ a ^ (m * (p - 1)) := by
    rw [hE, pow_add]
    calc p * q * a ^ (p ^ k) = a ^ (p ^ k) * (p * q) := by ring
      _ ≤ a ^ (p ^ k) * a ^ (p ^ (k - 1) * (p * q - q - p)) := Nat.mul_le_mul_left _ hnum
  have hylt : y - 1 < a ^ (p ^ k) := by
    have h : y - 1 < y := by omega
    rwa [hy] at h
  have hprod_lt : p * q * (y - 1) < p * q * a ^ (p ^ k) :=
    Nat.mul_lt_mul_of_pos_left hylt (Nat.mul_pos hp.pos hq.pos)
  exact absurd (lt_of_le_of_lt (le_trans hU_ge hU_le) hprod_lt) (not_lt_of_ge hmain)

-- ============================================================
-- §3. СЛЕДСТВИЯ: СРЕЗЫ, ОБЪЕДИНЕНИЕ, БЕЗУСЛОВНОСТЬ
-- ============================================================

/-- Срез Банга: `n = p ^ k * q`, `k ≥ 2`, `q` — нечётное простое, исключение
только `(a, p, q, k) = (2, 2, 3, 2)` (то есть `(a, n) = (2, 12)`). -/
theorem bang_prime_pow_mul (a p q k : ℕ) (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hq2 : q ≠ 2) (hk : 2 ≤ k)
    (hexc : ¬ (a = 2 ∧ p = 2 ∧ q = 3 ∧ k = 2)) :
    ∃ d, IsPrimitivePrimeDivisor a (p ^ k * q) d :=
  exists_primitivePrimeDivisor_prime_pow_mul ha hp hq hpq hq2 hk hexc

/-- Безусловный вариант (`n = p ^ k * q`, `k ≥ 2`) с исключением в терминах
`n`: не закрыт только случай `(a, n) = (2, 12)`. -/
theorem exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve {a p q k : ℕ}
    (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hk : 2 ≤ k) (hexc : ¬ (a = 2 ∧ p ^ k * q = 12)) :
    ∃ d, IsPrimitivePrimeDivisor a (p ^ k * q) d :=
  exists_primitivePrimeDivisor_prime_pow_mul ha hp hq hpq hq2 hk
    (by rintro ⟨h1, h2, h3, h4⟩; exact hexc ⟨h1, by rw [h2, h3, h4]; norm_num⟩)

/-- **Объединение компонент 5 и 6**: для всех `n = p ^ k * q` (`p ≠ q` — простые,
`k ≥ 2`, `q` любое простое) примитивный простой делитель существует для всех
`a ≥ 2`, с единственным исключением `(a, n) = (2, 12)`; случай `q = 2`
(`n = 2 * p ^ k`) закрыт компонентой 5. -/
theorem exists_primitivePrimeDivisor_prime_pow_mul_of_two_le {a p q k : ℕ}
    (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hk : 2 ≤ k)
    (hexc : ¬ (a = 2 ∧ p = 2 ∧ q = 3 ∧ k = 2)) :
    ∃ d, IsPrimitivePrimeDivisor a (p ^ k * q) d := by
  rcases hq.eq_two_or_odd' with hqeq2 | hqodd
  · subst hqeq2
    have hp2 : p ≠ 2 := fun h => hpq (h.trans rfl)
    have h := ZsigmondyBang5.exists_primitivePrimeDivisor_two_mul_prime_pow_of_two_le
      (a := a) (p := p) (k := k) ha hp hp2 hk
    simpa [mul_comm (p ^ k) 2] using h
  · have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hqodd) ⟨1, rfl⟩
    exact exists_primitivePrimeDivisor_prime_pow_mul ha hp hq hpq hq2 hk hexc

/-- `n = 12 = 2² · 3`: при `a ≥ 3` безусловно (исключение — только `a = 2`). -/
theorem bang_twelve {a : ℕ} (ha : 3 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 12 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 3) (k := 2) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨h, -⟩; exact absurd h (by omega))
  simpa using h

/-- `n = 20 = 2² · 5`: безусловно для всех `a ≥ 2`. -/
theorem bang_twenty {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 20 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 5) (k := 2) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 24 = 2³ · 3`: безусловно для всех `a ≥ 2`. -/
theorem bang_twentyfour {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 24 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 3) (k := 3) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 28 = 2² · 7`: безусловно для всех `a ≥ 2`. -/
theorem bang_twentyeight {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 28 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 7) (k := 2) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 40 = 2³ · 5`: безусловно для всех `a ≥ 2`. -/
theorem bang_forty {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 40 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 5) (k := 3) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 44 = 2² · 11`: безусловно для всех `a ≥ 2`. -/
theorem bang_fortyfour {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 44 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 11) (k := 2) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 45 = 3² · 5`: безусловно для всех `a ≥ 2`. -/
theorem bang_fortyfive {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 45 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 3)
    (q := 5) (k := 2) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 48 = 2⁴ · 3`: безусловно для всех `a ≥ 2`. -/
theorem bang_fortyeight {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 48 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 3) (k := 4) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 56 = 2³ · 7`: безусловно для всех `a ≥ 2`. -/
theorem bang_fiftysix {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 56 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 2)
    (q := 7) (k := 3) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 63 = 3² · 7`: безусловно для всех `a ≥ 2`. -/
theorem bang_sixtythree {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 63 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 3)
    (q := 7) (k := 2) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 75 = 3 · 5²`: безусловно для всех `a ≥ 2`. -/
theorem bang_seventyfive {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 75 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 5)
    (q := 3) (k := 2) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

/-- `n = 99 = 3² · 11`: безусловно для всех `a ≥ 2`. -/
theorem bang_ninetynine {a : ℕ} (ha : 2 ≤ a) : ∃ d, IsPrimitivePrimeDivisor a 99 d := by
  have h := exists_primitivePrimeDivisor_prime_pow_mul_of_ne_twelve (a := a) (p := 3)
    (q := 11) (k := 2) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rintro ⟨-, h⟩; exact absurd h (by norm_num))
  simpa using h

-- ============================================================
-- §4. ВИТРИНЫ
-- ============================================================

/-- (2, 12): q = 13 (2¹² − 1 = 4095 = 3² · 5 · 7 · 13; ord_13(2) = 12) —
исключение главной теоремы, закрытое вручную. -/
theorem witness_two_twelve_thirteen : IsPrimitivePrimeDivisor 2 12 13 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (3, 12): q = 73 (3¹² − 1 = 531440 = 2⁴ · 5 · 7 · 13 · 73; ord_73(3) = 12). -/
theorem witness_three_twelve_seventythree : IsPrimitivePrimeDivisor 3 12 73 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 20): q = 41 (ord_41(2) = 20; 2²⁰ − 1 содержит 41). -/
theorem witness_two_twenty_fortyone : IsPrimitivePrimeDivisor 2 20 41 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 24): q = 241 (ord_241(2) = 24; 241 = 2⁴ · 15 + 1). -/
theorem witness_two_twentyfour_twohundredfortyone : IsPrimitivePrimeDivisor 2 24 241 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 28): q = 29 (ord_29(2) = 28; 2¹⁴ ≡ −1 (mod 29)). -/
theorem witness_two_twentyeight_twentynine : IsPrimitivePrimeDivisor 2 28 29 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 48): q = 97 (ord_97(2) = 48; 97 | 2²⁴ + 1). -/
theorem witness_two_fortyeight_ninetyseven : IsPrimitivePrimeDivisor 2 48 97 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (3, 45): q = 181 (ord_181(3) = 45). -/
theorem witness_three_fortyfive_onehundredeightyone : IsPrimitivePrimeDivisor 3 45 181 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

-- ---- Демонстрации механизма ----

/-- Лестница `U` для `(a, p, q, k) = (2, 2, 5, 2)` (`n = 20`):
`x = 2¹⁰ = 1024`, `U = 1 + x = 1025 = 5² · 41`. -/
theorem demo_U_two_two_five : (∑ i ∈ Finset.range 2, ((2 : ℕ) ^ 10) ^ i) = 1025 := by
  norm_num [Finset.sum_range_succ]

/-- Почему исключение `(a, p, q, k) = (2, 2, 3, 2)` неизбежно: числовое ядро
ломается (`6 > 4 = 2 ^ (2 * (3 - 2))`). -/
theorem demo_exception_twelve : ¬ (2 * 3 ≤ 2 ^ (2 * (3 - 2))) := by norm_num

/-- Двойка в лестнице: `v_2(3⁴ + 1) = 1` (3⁴ + 1 = 82 = 2 · 41). -/
theorem demo_v_two_three_four : padicValNat 2 (3 ^ 4 + 1) = 1 :=
  padicValNat_two_pow_add_one_eq_one (by norm_num : Odd 3) ⟨2, rfl⟩

/-- Двойка в лестнице: `v_2(7² + 1) = 1` (7² + 1 = 50 = 2 · 5²). -/
theorem demo_v_two_seven_two : padicValNat 2 (7 ^ 2 + 1) = 1 :=
  padicValNat_two_pow_add_one_eq_one (by norm_num : Odd 7) ⟨1, rfl⟩

/-- Независимая проверка: `v_2(3⁴ + 1) = 1` через `2 ∣ 82` и `4 ∤ 82`. -/
theorem demo_v_two_check : padicValNat 2 (3 ^ 4 + 1) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h1 : 2 ^ 1 ∣ (3 ^ 4 + 1 : ℕ) := by norm_num
  have h2 : ¬ 2 ^ 2 ∣ (3 ^ 4 + 1 : ℕ) := by norm_num
  have hne : (3 ^ 4 + 1 : ℕ) ≠ 0 := by norm_num
  have h3 : 1 ≤ padicValNat 2 (3 ^ 4 + 1) :=
    (padicValNat_dvd_iff_le (p := 2) (a := 3 ^ 4 + 1) (n := 1) hne).mp h1
  have h4 : ¬ 2 ≤ padicValNat 2 (3 ^ 4 + 1) := fun h =>
    h2 ((padicValNat_dvd_iff_le (p := 2) (a := 3 ^ 4 + 1) (n := 2) hne).mpr h)
  omega

/-- LTE случая B в действии: `v_3(4³ − 1) = v_3(3) + 1 = 2` (4³ − 1 = 63 = 3² · 7). -/
theorem demo_lte_caseB : padicValNat 3 (4 ^ 3 - 1) = 2 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 : 3 ^ 2 ∣ (4 ^ 3 - 1 : ℕ) := by norm_num
  have h2 : ¬ 3 ^ 3 ∣ (4 ^ 3 - 1 : ℕ) := by norm_num
  have hne : (4 ^ 3 - 1 : ℕ) ≠ 0 := by norm_num
  have h3 : 2 ≤ padicValNat 3 (4 ^ 3 - 1) :=
    (padicValNat_dvd_iff_le (p := 3) (a := 4 ^ 3 - 1) (n := 2) hne).mp h1
  have h4 : ¬ 3 ≤ padicValNat 3 (4 ^ 3 - 1) := fun h =>
    h2 ((padicValNat_dvd_iff_le (p := 3) (a := 4 ^ 3 - 1) (n := 3) hne).mpr h)
  omega

-- ---- Порядковые следствия и структура Зигмонди ----

/-- Мост в действии: `ord_13(2) = 12`. -/
theorem orderOf_two_zmod_thirteen : orderOf (2 : ZMod 13) = 12 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twelve_thirteen

/-- Мост в действии: `ord_73(3) = 12`. -/
theorem orderOf_three_zmod_seventythree : orderOf (3 : ZMod 73) = 12 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_three_twelve_seventythree

/-- Мост в действии: `ord_41(2) = 20`. -/
theorem orderOf_two_zmod_fortyone : orderOf (2 : ZMod 41) = 20 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twenty_fortyone

/-- Мост в действии: `ord_241(2) = 24`. -/
theorem orderOf_two_zmod_twohundredfortyone : orderOf (2 : ZMod 241) = 24 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twentyfour_twohundredfortyone

/-- Мост в действии: `ord_97(2) = 48`. -/
theorem orderOf_two_zmod_ninetyseven : orderOf (2 : ZMod 97) = 48 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_fortyeight_ninetyseven

/-- Структура Зигмонди: `12 ∣ 13 − 1`. -/
theorem twelve_dvd_thirteen_sub_one : 12 ∣ 13 - 1 :=
  dvd_sub_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twelve_thirteen

/-- Структура Зигмонди: `20 ∣ 41 − 1`. -/
theorem twenty_dvd_fortyone_sub_one : 20 ∣ 41 - 1 :=
  dvd_sub_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twenty_fortyone

/-- `¬ 13 ∣ 12`: примитивный простой делитель не делит `n`. -/
theorem not_dvd_thirteen_twelve : ¬ 13 ∣ 12 :=
  not_dvd_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_twelve_thirteen

/-- `Nat.Coprime 2 13`. -/
theorem coprime_two_thirteen : Nat.Coprime 2 13 :=
  coprime_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_twelve_thirteen

/-- `13 ≡ 1 [MOD 12]`. -/
theorem modEq_thirteen_twelve : 13 ≡ 1 [MOD 12] :=
  modEq_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num)
    witness_two_twelve_thirteen

-- ============================================================
-- §5. ЧЕСТНЫЙ СТАТУС (после компонента 6)
-- ============================================================

/-
Закрыто для b = 1 (BangStatement):
* n = 2 — обе стороны (пилот; исключение a + 1 = 2 ^ k);
* n = 3, n = 4 (пилот); n = 2 ^ k, k ≥ 2 (компонента 2);
* n = p — нечётное простое (компонента 2); n = p ^ k, k ≥ 1 (компонента 3);
* n = p * q — различные простые (компонента 4); n = 2 * p ^ k (компонента 5);
* n = p ^ k * q — различные простые, k ≥ 2, q нечётно, все a ≥ 2, кроме
  (a, n) = (2, 12) (ЭТОТ ФАЙЛ); при q = 2 — компонента 5; n = 12 при a = 2 —
  витрина q = 13 (ЭТОТ ФАЙЛ). Новые значения n ≤ 100: 12, 20, 24, 28, 40, 44,
  45, 48, 52, 56, 63, 68, 75, 76, 80, 88, 92, 96, 99 (19 значений).

Совокупный охват n ≤ 100: 88 из 99 (после компоненты 5 было 69).
Остаются 11 значений: 30, 36, 42, 60, 66, 70, 72, 78, 84, 90, 100 — все
с ≥ 2 различными простыми, причём ни одно не имеет вида p ^ k * q
(два простых входят в степень: 36 = 2²·3², 100 = 2²·5², или три и более
различных простых: 30, 42, 60, 66, 70, 72, 78, 84, 90). Это ядро Ш1–Ш5
(циклотомика/гомогенизация/показатели/оценки/сборка Биркгофа–Вандивера),
оценка остатка ~1250–2650 строк (см. zsigmondy_pr5_report.md).
-/

end ZsigmondyBang6
