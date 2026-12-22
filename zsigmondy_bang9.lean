import Mathlib
import zsigmondy_bang8

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 9: ядро Ш2 (мост `orderOf` для `Φ_n(x, y)`)

Девятая компонента серии (`zsigmondy_bang_pilot.lean` … `zsigmondy_bang8.lean`).
Компоненты 7–8 закрыли полиномиальный слой **Ш1** (гомогенизированный
циклотомический `cyclotomic₂ n R = (cyclotomic n R).homogenize (φ n)`, БВ-разложение,
делимость, телескопы `Φ_{np} = expand_p Φ_n` при `p ∣ n` и
`Φ_{np}·Φ_n = expand_p Φ_n` при `p ∤ n`, степени/старший коэффициент).

Эта компонента открывает **Ш2 — мост к порядку**: для простого `q`, `q ∤ x·y`,
`q ∤ n`

* ⭐ `dvd_eval_cyclotomic₂_iff_orderOf`:
  `(q : ℤ) ∣ Φ_n(x, y) ↔ orderOf (x / y : ZMod q) = n`
  (обе стороны — импликация `⟸` через `IsPrimitiveRoot.isRoot_cyclotomic` и
  mathlib-лемму `isRoot_cyclotomic_iff`, импликация `⟹` — спуск по простым
  делителям `n` на телескопах Ш1 + `orderOf_pow`);
* следствия: `n ∣ q − 1` для делителя `q` значения `Φ_n(x,y)`
  (аналог `dvd_sub_one_of_isPrimitivePrimeDivisor` пилота), форма `b = 1`
  (`Φ_n(a,1)`, связь с `(a : ZMod q)`), мост к API примитивных делителей
  пилота `isPrimitivePrimeDivisor_iff_dvd_eval_cyclotomic₂`;
* числовые витрины (ядро/norm_num, ядром).

Честный статус: это мост, а не сама теорема; Ш3 (показатели `v_q(Φ_n)`),
Ш4 (оценки), Ш5 (сборка Биркгофа–Вандивера) не затрагиваются, `BangStatement`
здесь не утверждается. Отчёт: `ath/research/zsigmondy_pr9_report.md`.
-/

namespace ZsigmondyBang9

open Polynomial MvPolynomial ZsigmondyBang7 ZsigmondyBang8

-- ============================================================
-- §0. МЕЛОЧЬ: ЧИСЛОВЫЕ ФАКТЫ В ZMod БЕЗ НАТИВНЫХ РЕШАТЕЛЕЙ
-- ============================================================

/-- Равенство числовых привидений в `ZMod q` через остатки (ядром). -/
theorem zmod_natCast_eq_of_mod_eq {q a b : ℕ} (h : a % q = b % q) :
    (a : ZMod q) = (b : ZMod q) :=
  (ZMod.natCast_eq_natCast_iff' a b q).mpr h

/-- Неравенство числовых привидений в `ZMod q` через остатки (ядром). -/
theorem zmod_natCast_ne_of_mod_ne {q a b : ℕ} (h : a % q ≠ b % q) :
    (a : ZMod q) ≠ (b : ZMod q) :=
  fun hh => h ((ZMod.natCast_eq_natCast_iff' a b q).mp hh)

-- ============================================================
-- §1. КАСТ-СЛОЙ: ВЫЧИСЛЕНИЕ Φ_n(x, y) В ZMod q
-- ============================================================

/-- Согласованность `map` с числовым вычислением: значение образа равно образу
значения (`eval` коммутирует с гомоморфизмом коэффициентов). -/
theorem eval_map_cyclotomic₂ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (x : Fin 2 → R) :
    f (MvPolynomial.eval x (cyclotomic₂ n R))
      = MvPolynomial.eval (fun i => f (x i)) (cyclotomic₂ n S) := by
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, ZsigmondyBang7.map_cyclotomic₂]
  rfl

/-- Приведение значения `Φ_n(x,y)` над `ℤ` в `ZMod q`:
`↑(Φ_n(x,y)) = Φ_n(↑x, ↑y)` над `ZMod q`. -/
theorem intCast_cyclotomic₂_eval (q n : ℕ) (x y : ℤ) :
    ((MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) : ℤ) : ZMod q)
      = MvPolynomial.eval ![(x : ZMod q), (y : ZMod q)] (cyclotomic₂ n (ZMod q)) := by
  have h : (fun i : Fin 2 => ((![x, y] i : ℤ) : ZMod q)) = ![(x : ZMod q), (y : ZMod q)] := by
    funext i
    fin_cases i <;> rfl
  simpa [h] using eval_map_cyclotomic₂ (Int.castRingHom (ZMod q)) n ![x, y]

/-- Делимость `(q : ℤ) ∣ Φ_n(x,y)` равносильна обращению значения в нуль
в `ZMod q` (приведение `ZMod.intCast_zmod_eq_zero_iff_dvd`). -/
theorem dvd_iff_eval_eq_zero (q n : ℕ) (x y : ℤ) :
    (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)
      ↔ MvPolynomial.eval ![(x : ZMod q), (y : ZMod q)] (cyclotomic₂ n (ZMod q)) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd (MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) q,
    intCast_cyclotomic₂_eval]

-- ============================================================
-- §2. ИМПЛИКАЦИЯ ⟸: ПОРЯДОК n ⟹ q ∣ Φ_n(x, y)
-- ============================================================

/-- Если `orderOf (x / y : ZMod q) = n` (и `q ∤ n`, `q ∤ y`), то `q ∣ Φ_n(x,y)`:
`x/y` — примитивный корень `n`-й степени из единицы, значит корень
`cyclotomic n (ZMod q)` (`isRoot_cyclotomic_iff`), а по формуле поля
`Φ_n(x,y) = Φ_n(x/y)·y^{φ(n)}`. -/
theorem dvd_of_orderOf_eq {q : ℕ} [Fact q.Prime] {n : ℕ} (x y : ℤ)
    (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ q ∣ n)
    (hord : orderOf ((x : ZMod q) / (y : ZMod q)) = n) :
    (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero q)
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  haveI : NeZero (n : ZMod q) := ⟨fun h => hn ((ZMod.natCast_eq_zero_iff n q).mp h)⟩
  have hy' : (y : ZMod q) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hprim : IsPrimitiveRoot ((x : ZMod q) / (y : ZMod q)) n :=
    IsPrimitiveRoot.iff_orderOf.mpr hord
  have hroot : (cyclotomic n (ZMod q)).eval ((x : ZMod q) / (y : ZMod q)) = 0 :=
    hprim.isRoot_cyclotomic hnpos
  have h1 : MvPolynomial.eval ![(x : ZMod q), (y : ZMod q)] (cyclotomic₂ n (ZMod q)) = 0 := by
    rw [eval_cyclotomic₂ n (x : ZMod q) (y : ZMod q) hy', hroot, zero_mul]
  have hcast : ((MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) : ℤ) : ZMod q) = 0 := by
    rw [intCast_cyclotomic₂_eval]
    exact h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd
    (MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) q).mp hcast

-- ============================================================
-- §3. ИМПЛИКАЦИЯ ⟹: q ∣ Φ_n(x, y) ⟹ порядок = n (спуск по n)
-- ============================================================

/-- **Телескоп-шаг спуска**: при `p ∣ m` из `q ∣ Φ_m(x,y)` следует
`q ∣ Φ_{m/p}(x^p, y^p)` (обе ветви телескопов Ш1: `p ∣ m/p` и `p ∤ m/p`). -/
theorem dvd_eval_pow_of_dvd_eval {q p m : ℕ} (hp : p.Prime) (hpm : p ∣ m) (x y : ℤ)
    (h : (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ m ℤ)) :
    (q : ℤ) ∣ MvPolynomial.eval ![x ^ p, y ^ p] (cyclotomic₂ (m / p) ℤ) := by
  have hmN : m / p * p = m := Nat.div_mul_cancel hpm
  rw [← hmN] at h
  have h2 : (![x, y] : Fin 2 → ℤ) ^ p = ![x ^ p, y ^ p] := by
    funext i
    fin_cases i <;> simp
  by_cases hcase : p ∣ m / p
  · have htel := cyclotomic₂_mul_prime_of_dvd (R := ℤ) hp hcase
    rw [htel, MvPolynomial.eval_expand, h2] at h
    exact h
  · have htel := cyclotomic₂_mul_prime_mul_cyclotomic₂_of_not_dvd (R := ℤ) hp hcase
    rw [← h2, ← MvPolynomial.eval_expand]
    have heq : MvPolynomial.eval ![x, y] (MvPolynomial.expand p (cyclotomic₂ (m / p) ℤ))
        = MvPolynomial.eval ![x, y] (cyclotomic₂ (m / p * p) ℤ)
          * MvPolynomial.eval ![x, y] (cyclotomic₂ (m / p) ℤ) := by
      rw [← htel, map_mul]
    rw [heq]
    exact dvd_mul_of_dvd_left h _

/-- **Особый случай `n = p` при `orderOf = 1`**: если `x ≡ y (mod q)` и `q ∣ Φ_p(x,y)`
(`p` простое, `q ∤ y`), то `q ∣ p`. Доказательство — явная форма
`Φ_p = Σ X₀^i X₁^{p−1−i}`: при `x ≡ y` сумма равна `p·y^{p−1}`. -/
theorem prime_dvd_of_dvd_eval_prime_of_eq {q p : ℕ} [Fact q.Prime] {x y : ℤ}
    (hp : p.Prime) (hy : ¬ (q : ℤ) ∣ y) (hxy : (x : ZMod q) = (y : ZMod q))
    (hdvd : (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ p ℤ)) : q ∣ p := by
  have hy' : (y : ZMod q) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero : MvPolynomial.eval ![(x : ZMod q), (y : ZMod q)] (cyclotomic₂ p (ZMod q)) = 0 := by
    rw [← intCast_cyclotomic₂_eval q p x y]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd
      (MvPolynomial.eval ![x, y] (cyclotomic₂ p ℤ)) q).mpr hdvd
  have hsum : MvPolynomial.eval ![(x : ZMod q), (y : ZMod q)] (cyclotomic₂ p (ZMod q))
      = (p : ZMod q) * (y : ZMod q) ^ (p - 1) := by
    rw [cyclotomic₂_prime (ZMod q) hp, map_sum]
    trans ∑ i ∈ Finset.range p, (y : ZMod q) ^ (p - 1)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : i < p := Finset.mem_range.mp hi
      simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hxy, ← pow_add]
      congr 1
      omega
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at hzero
  have hp0 : (p : ZMod q) = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ hy')
  exact (ZMod.natCast_eq_zero_iff p q).mp hp0

/-- ⭐ **Импликация ⟹ (спуск)**: при `q ∤ n`, `q ∤ x`, `q ∤ y` из `q ∣ Φ_n(x,y)`
следует `orderOf (x/y : ZMod q) = n`. Индукция по `n`: для простого `p ∣ n/d`
(где `d = orderOf`) телескоп Ш1 даёт `q ∣ Φ_{n/p}(x^p, y^p)`, гипотеза индукции —
`orderOf (t^p) = n/p`, а `orderOf_pow` связывает это с `d`; особый случай `n = p`,
`d = 1` — через `prime_dvd_of_dvd_eval_prime_of_eq`. -/
theorem orderOf_eq_of_dvd_eval {q : ℕ} [Fact q.Prime] :
    ∀ n : ℕ, ¬ q ∣ n → ∀ x y : ℤ, ¬ (q : ℤ) ∣ x → ¬ (q : ℤ) ∣ y →
      (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) →
      orderOf ((x : ZMod q) / (y : ZMod q)) = n := by
  intro n
  refine Nat.strong_induction_on n fun n ih => ?_
  intro hnq x y hx hy hdvd
  have hn0 : n ≠ 0 := fun h => hnq (by rw [h]; exact dvd_zero q)
  have hy' : (y : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn0) with hn1 | hn2
  · -- n = 1: Φ₁ = X₀ − X₁, значит x ≡ y (mod q) и x/y = 1
    rw [← hn1] at hdvd ⊢
    have hxy : (x : ZMod q) = (y : ZMod q) := by
      have h0 : ((x - y : ℤ) : ZMod q) = 0 := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) q).mpr ?_
        have := hdvd
        rw [cyclotomic₂_one] at this
        simpa using this
      have h0' : (x : ZMod q) - (y : ZMod q) = 0 := by simpa using h0
      exact sub_eq_zero.mp h0'
    rw [orderOf_eq_one_iff, hxy, div_self hy']
  · -- n ≥ 2: порядок делит n; при d ≠ n спуск к противоречию
    have hx' : (x : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdiv : (q : ℤ) ∣ x ^ n - y ^ n :=
      hdvd.trans (eval_cyclotomic₂_dvd n (by omega) ℤ x y)
    have hxy_pow : (x : ZMod q) ^ n = (y : ZMod q) ^ n := by
      have h0 : ((x ^ n - y ^ n : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ n - y ^ n) q).mpr hdiv
      have h0' : (x : ZMod q) ^ n - (y : ZMod q) ^ n = 0 := by simpa using h0
      exact sub_eq_zero.mp h0'
    set t : ZMod q := (x : ZMod q) / (y : ZMod q) with ht
    have ht_pow : t ^ n = 1 := by
      rw [ht, div_pow, hxy_pow, div_self (pow_ne_zero n hy')]
    have hdn : orderOf t ∣ n := orderOf_dvd_of_pow_eq_one ht_pow
    by_contra hne
    have hs1 : n / orderOf t ≠ 1 := by
      intro hs
      have h := Nat.div_mul_cancel hdn
      rw [hs, one_mul] at h
      exact hne h
    obtain ⟨p, hpprime, hps⟩ := Nat.exists_prime_and_dvd hs1
    have hpn : p ∣ n := hps.trans (Nat.div_dvd_of_dvd hdn)
    have hNlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hpprime.one_lt
    have hqN : ¬ q ∣ n / p := fun h => hnq (h.trans (Nat.div_dvd_of_dvd hpn))
    have hdvd' : (q : ℤ) ∣ MvPolynomial.eval ![x ^ p, y ^ p] (cyclotomic₂ (n / p) ℤ) :=
      dvd_eval_pow_of_dvd_eval hpprime hpn x y hdvd
    have hx_pow : ¬ (q : ℤ) ∣ x ^ p := fun h =>
      pow_ne_zero p hx' (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ p) q).mpr h)
    have hy_pow : ¬ (q : ℤ) ∣ y ^ p := fun h =>
      pow_ne_zero p hy' (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ p) q).mpr h)
    have hIH : orderOf (((x ^ p : ℤ) : ZMod q) / ((y ^ p : ℤ) : ZMod q)) = n / p :=
      ih (n / p) hNlt hqN (x ^ p) (y ^ p) hx_pow hy_pow hdvd'
    have hIH' : orderOf (t ^ p) = n / p := by
      have h : ((x ^ p : ℤ) : ZMod q) / ((y ^ p : ℤ) : ZMod q) = t ^ p := by
        rw [ht]
        push_cast
        rw [div_pow]
      rwa [h] at hIH
    have hpow : orderOf t / (orderOf t).gcd p = n / p := by
      have hfin : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, ht_pow⟩
      have h := IsOfFinOrder.orderOf_pow t p hfin
      rw [hIH'] at h
      exact h.symm
    by_cases hp_dvd : p ∣ orderOf t
    · -- p ∣ d: делим равенство порядков на p (обе делёжки точные) ⟹ d = n
      have hgcd : (orderOf t).gcd p = p := Nat.gcd_eq_right hp_dvd
      have hquot : orderOf t / p = n / p := by
        have h := hpow
        rw [hgcd] at h
        exact h
      have heq : orderOf t = n := by
        rw [← Nat.div_mul_cancel hp_dvd, ← Nat.div_mul_cancel hpn, hquot]
      exact hne heq
    · -- p ∤ d
      have hcop : (orderOf t).gcd p = 1 := by
        rw [Nat.gcd_comm]
        exact (hpprime.coprime_iff_not_dvd.mpr hp_dvd).gcd_eq_one
      have hquot : orderOf t = n / p := by
        have h := hpow
        rw [hcop, Nat.div_one] at h
        exact h
      rcases eq_or_ne (orderOf t) 1 with hd1 | hd1
      · -- d = 1: t = 1, x ≡ y (mod q), n = p; противоречие через p·y^{p−1}
        have ht1 : t = 1 := orderOf_eq_one_iff.mp hd1
        have hxy' : (x : ZMod q) = (y : ZMod q) := by
          have h1 : (x : ZMod q) / (y : ZMod q) = 1 := by rw [← ht]; exact ht1
          exact (div_eq_one_iff_eq hy').mp h1
        have hnp : n = p := by
          have h : n / p * p = n := Nat.div_mul_cancel hpn
          rw [← hquot, hd1, one_mul] at h
          exact h.symm
        have hqp : q ∣ p :=
          prime_dvd_of_dvd_eval_prime_of_eq hpprime hy hxy' (hnp ▸ hdvd)
        exact hnq (by rw [hnp]; exact hqp)
      · -- d > 1: второй простой p′ ∣ d — тот же аргумент с точными делёжками
        obtain ⟨p', hp'prime, hp'd⟩ := Nat.exists_prime_and_dvd hd1
        have hp'n : p' ∣ n := hp'd.trans hdn
        have hNlt' : n / p' < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp'prime.one_lt
        have hqN' : ¬ q ∣ n / p' := fun h => hnq (h.trans (Nat.div_dvd_of_dvd hp'n))
        have hdvd'' : (q : ℤ) ∣ MvPolynomial.eval ![x ^ p', y ^ p'] (cyclotomic₂ (n / p') ℤ) :=
          dvd_eval_pow_of_dvd_eval hp'prime hp'n x y hdvd
        have hx_pow' : ¬ (q : ℤ) ∣ x ^ p' := fun h =>
          pow_ne_zero p' hx' (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ p') q).mpr h)
        have hy_pow' : ¬ (q : ℤ) ∣ y ^ p' := fun h =>
          pow_ne_zero p' hy' (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ p') q).mpr h)
        have hIH2 : orderOf (((x ^ p' : ℤ) : ZMod q) / ((y ^ p' : ℤ) : ZMod q)) = n / p' :=
          ih (n / p') hNlt' hqN' (x ^ p') (y ^ p') hx_pow' hy_pow' hdvd''
        have hIH2' : orderOf (t ^ p') = n / p' := by
          have h : ((x ^ p' : ℤ) : ZMod q) / ((y ^ p' : ℤ) : ZMod q) = t ^ p' := by
            rw [ht]
            push_cast
            rw [div_pow]
          rwa [h] at hIH2
        have hpow' : orderOf t / (orderOf t).gcd p' = n / p' := by
          have hfin : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, ht_pow⟩
          have h := IsOfFinOrder.orderOf_pow t p' hfin
          rw [hIH2'] at h
          exact h.symm
        have hgcd' : (orderOf t).gcd p' = p' := Nat.gcd_eq_right hp'd
        have hquot' : orderOf t / p' = n / p' := by
          have h := hpow'
          rw [hgcd'] at h
          exact h
        have heq' : orderOf t = n := by
          rw [← Nat.div_mul_cancel hp'd, ← Nat.div_mul_cancel hp'n, hquot']
        exact hne heq'

-- ============================================================
-- §4. ⭐ МОСТ: q ∣ Φ_n(x, y) ⟺ orderOf (x / y) = n
-- ============================================================

/-- ⭐ **Мост Ш2**: для простого `q`, `q ∤ x`, `q ∤ y`, `q ∤ n`
значение `Φ_n(x, y)` делится на `q` тогда и только тогда, когда класс `x/y`
в `ZMod q` имеет порядок `n`. -/
theorem dvd_eval_cyclotomic₂_iff_orderOf {q : ℕ} [Fact q.Prime] {n : ℕ} {x y : ℤ}
    (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ q ∣ n) :
    (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)
      ↔ orderOf ((x : ZMod q) / (y : ZMod q)) = n :=
  ⟨orderOf_eq_of_dvd_eval n hn x y hx hy, dvd_of_orderOf_eq x y hy hn⟩

/-- Форма импликации `⟹` моста. -/
theorem orderOf_eq_of_dvd_eval_cyclotomic₂ {q : ℕ} [Fact q.Prime] {n : ℕ} {x y : ℤ}
    (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ q ∣ n)
    (h : (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) :
    orderOf ((x : ZMod q) / (y : ZMod q)) = n :=
  (dvd_eval_cyclotomic₂_iff_orderOf hx hy hn).mp h

/-- Форма импликации `⟸` моста. -/
theorem dvd_eval_cyclotomic₂_of_orderOf_eq {q : ℕ} [Fact q.Prime] {n : ℕ} {x y : ℤ}
    (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ q ∣ n)
    (h : orderOf ((x : ZMod q) / (y : ZMod q)) = n) :
    (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) :=
  dvd_of_orderOf_eq x y hy hn h

/-- Отрицательная форма: если порядок не равен `n`, то `q ∤ Φ_n(x,y)`. -/
theorem not_dvd_eval_cyclotomic₂_of_orderOf_ne {q : ℕ} [Fact q.Prime] {n : ℕ} {x y : ℤ}
    (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ q ∣ n)
    (hne : orderOf ((x : ZMod q) / (y : ZMod q)) ≠ n) :
    ¬ (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) :=
  fun h => hne ((dvd_eval_cyclotomic₂_iff_orderOf hx hy hn).mp h)

/-- Следствие порядкового типа: делитель `q` значения `Φ_n(x,y)` (при `q ∤ n`)
удовлетворяет `n ∣ q − 1` — аналог `dvd_sub_one_of_isPrimitivePrimeDivisor`. -/
theorem dvd_sub_one_of_dvd_eval_cyclotomic₂ {q : ℕ} [Fact q.Prime] {n : ℕ} {x y : ℤ}
    (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ q ∣ n)
    (h : (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) : n ∣ q - 1 := by
  have hord := (dvd_eval_cyclotomic₂_iff_orderOf hx hy hn).mp h
  have hx' : (x : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy' : (y : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hdvd := ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx' hy')
  rwa [hord] at hdvd

-- ============================================================
-- §5. ФОРМА b = 1 И МОСТ К API ПРИМИТИВНЫХ ДЕЛИТЕЛЕЙ
-- ============================================================

/-- Форма `b = 1`: при `q ∤ a`, `q ∤ n`
`q ∣ Φ_n(a, 1) ⟺ orderOf (a : ZMod q) = n`. -/
theorem dvd_eval_cyclotomic₂_one_iff {q : ℕ} [Fact q.Prime] {a n : ℕ}
    (ha : ¬ q ∣ a) (hn : ¬ q ∣ n) :
    (q : ℤ) ∣ MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ)
      ↔ orderOf (a : ZMod q) = n := by
  have h1 : ¬ (q : ℤ) ∣ (1 : ℤ) := fun h =>
    (Fact.out : q.Prime).not_dvd_one (Int.natCast_dvd_natCast.mp h)
  have ha' : ¬ (q : ℤ) ∣ (a : ℤ) := fun h => ha (Int.natCast_dvd_natCast.mp h)
  have h := dvd_eval_cyclotomic₂_iff_orderOf (q := q) (n := n) (x := (a : ℤ)) (y := 1) ha' h1 hn
  simpa using h

/-- **Мост к API пилота**: при `q ∤ a`, `q ∤ n` примитивность простого делителя
`q` числа `a^n − 1` равносильна делимости `q ∣ Φ_n(a, 1)`. -/
theorem isPrimitivePrimeDivisor_iff_dvd_eval_cyclotomic₂ {a n q : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hq : q.Prime) (hqa : ¬ q ∣ a) (hqn : ¬ q ∣ n) :
    ZsigmondyBang.IsPrimitivePrimeDivisor a n q
      ↔ (q : ℤ) ∣ MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [ZsigmondyBang.isPrimitivePrimeDivisor_iff ha hn]
  exact ⟨fun h => (dvd_eval_cyclotomic₂_one_iff hqa hqn).mpr h.2,
    fun h => ⟨hq, (dvd_eval_cyclotomic₂_one_iff hqa hqn).mp h⟩⟩

-- ============================================================
-- §6. ВИТРИНЫ (числовые; ядро/norm_num, без нативных решателей)
-- ============================================================

/-- `orderOf (2 : ZMod 7) = 3` (2 — примитивный корень mod 7). -/
theorem demo_orderOf_seven : orderOf (2 : ZMod 7) = 3 := by
  apply orderOf_eq_prime
  · norm_num
    exact zmod_natCast_eq_of_mod_eq (by norm_num : 8 % 7 = 1 % 7)
  · exact zmod_natCast_ne_of_mod_ne (by norm_num : 2 % 7 ≠ 1 % 7)

/-- `orderOf (2 : ZMod 31) = 5` (2 — примитивный корень mod 31). -/
theorem demo_orderOf_thirty_one : orderOf (2 : ZMod 31) = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply orderOf_eq_prime
  · norm_num
    exact zmod_natCast_eq_of_mod_eq (by norm_num : 32 % 31 = 1 % 31)
  · exact zmod_natCast_ne_of_mod_ne (by norm_num : 2 % 31 ≠ 1 % 31)

/-- `orderOf (2 : ZMod 5) = 4` (через `orderOf_eq_prime_pow`, ядро). -/
theorem demo_orderOf_five : orderOf (2 : ZMod 5) = 4 := by
  have h : orderOf (2 : ZMod 5) = 2 ^ (1 + 1) := by
    apply orderOf_eq_prime_pow
    · norm_num
      exact zmod_natCast_ne_of_mod_ne (by norm_num : 4 % 5 ≠ 1 % 5)
    · norm_num
      exact zmod_natCast_eq_of_mod_eq (by norm_num : 16 % 5 = 1 % 5)
  simpa using h

/-- `7 ∣ Φ_3(2,1)` (значение равно `7`). -/
theorem demo_dvd_seven : (7 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ) := by
  rw [demo_three_two_one]

/-- `31 ∣ Φ_5(2,1)` (значение равно `31`). -/
theorem demo_dvd_thirty_one : (31 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 5 ℤ) := by
  rw [demo_five_two_one]

/-- `5 ∤ Φ_3(2,1)`: значение `7` не делится на `5`. -/
theorem demo_not_dvd_five :
    ¬ (5 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ) := by
  rw [demo_three_two_one]
  norm_num

/-- Витрина моста: `7 ∣ Φ_3(2,1) ⟺ orderOf (2 : ZMod 7) = 3`. -/
theorem demo_iff_three :
    ((7 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ))
      ↔ orderOf (2 : ZMod 7) = 3 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := dvd_eval_cyclotomic₂_iff_orderOf (q := 7) (n := 3) (x := 2) (y := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Витрина моста: `31 ∣ Φ_5(2,1) ⟺ orderOf (2 : ZMod 31) = 5`. -/
theorem demo_iff_five :
    ((31 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 5 ℤ))
      ↔ orderOf (2 : ZMod 31) = 5 := by
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have h := dvd_eval_cyclotomic₂_iff_orderOf (q := 31) (n := 5) (x := 2) (y := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Витрина формы `b = 1`: то же через `dvd_eval_cyclotomic₂_one_iff`. -/
theorem demo_one_iff_three :
    ((7 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ))
      ↔ orderOf (2 : ZMod 7) = 3 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact dvd_eval_cyclotomic₂_one_iff (q := 7) (a := 2) (n := 3) (by norm_num) (by norm_num)

/-- Витрина `n ∣ q − 1`: `3 ∣ 7 − 1` из `7 ∣ Φ_3(2,1)`. -/
theorem demo_dvd_sub_one : (3 : ℕ) ∣ 7 - 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact dvd_sub_one_of_dvd_eval_cyclotomic₂ (q := 7) (n := 3) (x := 2) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) demo_dvd_seven

/-- Витрина API пилота: `IsPrimitivePrimeDivisor 2 3 7` (2³−1 = 7). -/
theorem demo_primitive_two_three_seven : ZsigmondyBang.IsPrimitivePrimeDivisor 2 3 7 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact (isPrimitivePrimeDivisor_iff_dvd_eval_cyclotomic₂ (a := 2) (n := 3) (q := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr demo_dvd_seven

-- ============================================================
-- §7. ЧЕСТНЫЙ СТАТУС (комментарий)
-- ============================================================
--
-- Закрыто этой компонентой (слой Ш2 — мост к порядку):
--   * `eval_map_cyclotomic₂`, `intCast_cyclotomic₂_eval`, `dvd_iff_eval_eq_zero`
--     (каст-слой ℤ → ZMod q);
--   * `dvd_of_orderOf_eq` — импликация ⟸ (примитивный корень ⟹ корень Φ_n);
--   * `dvd_eval_pow_of_dvd_eval` — телескоп-шаг спуска (обе ветви Ш1);
--   * `prime_dvd_of_dvd_eval_prime_of_eq` — особый случай n = p через форму
--     Φ_p = Σ X₀^i X₁^{p−1−i};
--   * `orderOf_eq_of_dvd_eval` — импликация ⟹ (спуск по n, индукция + orderOf_pow);
--   * ⭐ `dvd_eval_cyclotomic₂_iff_orderOf` — мост целиком;
--   * следствия: `orderOf_eq_of_dvd_eval_cyclotomic₂`,
--     `not_dvd_eval_cyclotomic₂_of_orderOf_ne`, `dvd_sub_one_of_dvd_eval_cyclotomic₂`;
--   * форма b = 1: `dvd_eval_cyclotomic₂_one_iff`; мост к API пилота:
--     `isPrimitivePrimeDivisor_iff_dvd_eval_cyclotomic₂`;
--   * 11 витрин (порядки 2 mod 7/31/5, делимости 7 и 31, неделимость,
--     две формы моста, n ∣ q−1, примитивный делитель 2³−1).
--
-- Не закрыто (следующие шаги ядра, см. `ath/docs/ZSIGMONDY_SERIES_REPORT.md`):
--   * Ш3 — показатели v_q(Φ_n) (телескоп Σ_{d∣n} + LTE; случаи q ∣ n, q = 2,
--     q ∣ x ± y; опора — этот мост и телескопы Ш1);
--   * Ш4 — оценки Φ_n(x,y) ≥ (x−y)^{φ(n)} и положительность;
--   * Ш5 — сборка противоречия Биркгофа–Вандивера и исключения; теорема Банга
--     (`BangStatement` пилота) эта компонента не утверждает.
--
-- Инженерные заметки: спуск в ⟹ использует ТОЧНЫЕ делёжки `Nat.div_mul_cancel`
-- (числители кратны p) — поэтому случай `p ∤ d` не требует дополнительной
-- арифметики, кроме особого n = p при d = 1; порядок через `orderOf_pow`
-- (`LeftCancelMonoid` + `Finite`, оба есть у поля `ZMod q` при `[Fact q.Prime]`);
-- числовые витрины — без нативных решателей, через
-- `ZMod.natCast_eq_natCast_iff'` и `norm_num`.

end ZsigmondyBang9
