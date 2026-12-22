import Mathlib
import zsigmondy_bang9

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 10: ядро Ш3 (показатели `v_q(Φ_n)`)

Десятая компонента серии (`zsigmondy_bang_pilot.lean` … `zsigmondy_bang9.lean`).
Компоненты 7–8 закрыли полиномиальный слой **Ш1** (гомогенизированный
циклотомический `cyclotomic₂`, БВ-разложение, делимость, телескопы),
компонента 9 — **Ш2** (мост `q ∣ Φ_n(x,y) ⟺ orderOf (x/y) = n` при `q ∤ n`).
Эта компонента открывает **Ш3 — показатели `v_q(Φ_n(x,y))`** (q-адический
слой; ср. draft-PR #28895):

* числовой `padicValInt`/`emultiplicity`-слой и леммы о ненулевых значениях;
* LTE в терминах `padicValInt`: `padicValInt q (x^n − y^n) = v_q(x−y) + v_q(n)`
  (для нечётного `q`; из mathlib `Int.emultiplicity_pow_sub_pow`);
* отрицательная форма: `¬ ord ∣ n ⟹ q ∤ x^n − y^n` и `⟹ q ∤ Φ_n(x,y)`;
* усиление моста Ш2: `q ∣ Φ_n(x,y) ⟹ ord ∣ n` **без** условия `q ∤ n`
  (нужна только `q ∤ y`);
* ⭐ `padicValInt_cyclotomic₂_of_orderOf_eq`: при `ord = n` (и `q ∤ x, y`,
  `|x| ≠ |y|`) показатель `v_q(Φ_n)` равен показателю `v_q(x^n − y^n)`;
  доказательство — через произведение по делителям `Σ_{d ∣ n}` Ш1 и
  попарную неделимость собственных `Φ_d` (отрицательная форма).

Честный статус: это вход в Ш3; случаи `q ∣ n` (уточнение
`n = q^{v_q(n)}·ord`), `q = 2` и `q ∣ x ± y` частично закрыты здесь
и продолжаются в следующих компонентах; теорема Банга (`BangStatement`)
здесь не утверждается. Отчёт: `ath/research/zsigmondy_pr10_report.md`.
-/

namespace ZsigmondyBang10

open Polynomial MvPolynomial ZsigmondyBang7 ZsigmondyBang8 ZsigmondyBang9

-- ============================================================
-- §0. ЧИСЛОВОЙ СЛОЙ: padicValInt ↔ multiplicity И НЕНУЛЕВЫЕ ЗНАЧЕНИЯ
-- ============================================================

/-- `multiplicity` неотрицательного целого — это `padicValInt` (при `p ≠ 1`,
`z ≠ 0`). -/
theorem multiplicity_eq_padicValInt {p : ℕ} {z : ℤ} (hp : p ≠ 1) (hz : z ≠ 0) :
    multiplicity (p : ℤ) z = padicValInt p z :=
  (padicValInt.of_ne_one_ne_zero hp hz).symm

/-- `multiplicity` натурального — это `padicValNat` (при `p ≠ 1`, `n ≠ 0`). -/
theorem multiplicity_eq_padicValNat {p n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    multiplicity p n = padicValNat p n :=
  (padicValNat_def' hp hn).symm

/-- `emultiplicity` целого — это `padicValInt` (при `p ≠ 1`, `z ≠ 0`). -/
theorem emultiplicity_eq_padicValInt {p : ℕ} {z : ℤ} (hp : p ≠ 1) (hz : z ≠ 0) :
    emultiplicity (p : ℤ) z = padicValInt p z := by
  rw [← multiplicity_eq_padicValInt hp hz]
  exact FiniteMultiplicity.emultiplicity_eq_multiplicity
    (Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp, hz⟩)

/-- `emultiplicity` натурального — это `padicValNat` (при `p ≠ 1`, `n ≠ 0`). -/
theorem emultiplicity_eq_padicValNat {p n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    emultiplicity p n = padicValNat p n := by
  rw [← multiplicity_eq_padicValNat hp hn]
  exact FiniteMultiplicity.emultiplicity_eq_multiplicity
    (Nat.finiteMultiplicity_iff.mpr ⟨hp, Nat.pos_of_ne_zero hn⟩)

/-- Абсолютные значения равны, если равны `n`-е степени (`n ≠ 0`). -/
theorem abs_eq_abs_of_pow_eq_pow {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} {n : ℕ} (h : a ^ n = b ^ n) (hn₀ : n ≠ 0) : |a| = |b| := by
  rw [← pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hn₀, ← abs_pow, h, abs_pow]

/-- При `|x| ≠ |y|` и `m ≠ 0` значение `x^m − y^m` ненулевое
(нужно для аддитивности `padicValInt`). -/
theorem sub_pow_ne_zero_of_abs_ne {x y : ℤ} (habs : |x| ≠ |y|) {m : ℕ} (hm : m ≠ 0) :
    x ^ m - y ^ m ≠ 0 := fun h =>
  habs (abs_eq_abs_of_pow_eq_pow (sub_eq_zero.mp h) hm)

/-- Аддитивность `padicValInt` по произведению (все множители ненулевые). -/
theorem padicValInt_prod {ι : Type*} {s : Finset ι} {f : ι → ℤ} (q : ℕ) [Fact q.Prime]
    (h : ∀ i ∈ s, f i ≠ 0) :
    padicValInt q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt q (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ihs =>
    simp only [Finset.forall_mem_cons his, Finset.prod_cons his, Finset.sum_cons his] at h ⊢
    rw [padicValInt.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ihs h.2]

/-- Монотонность `padicValNat` по делимости. -/
theorem padicValNat_mono (p : ℕ) {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b := by
  rcases eq_or_ne p 1 with rfl | hp
  · simp
  · exact (Nat.pow_dvd_iff_le_padicValNat hp hb).mp (pow_padicValNat_dvd.trans h)

/-- Монотонность `padicValInt` по делимости. -/
theorem padicValInt_mono (p : ℕ) {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) :
    padicValInt p a ≤ padicValInt p b := by
  rw [padicValInt, padicValInt]
  exact padicValNat_mono p (Int.natAbs_dvd_natAbs.mpr h) (Int.natAbs_ne_zero.mpr hb)

-- ============================================================
-- §1. LTE В ТЕРМИНАХ padicValInt
-- ============================================================

/-- **LTE (lifting the exponent) для нечётного `q`**, в терминах `padicValInt`:
при `x ≡ y (mod q)`, `q ∤ x`, `|x| ≠ |y|`, `n ≠ 0`

`v_q(x^n − y^n) = v_q(x − y) + v_q(n)`

(следствие mathlib-леммы `Int.emultiplicity_pow_sub_pow`). -/
theorem padicValInt_pow_sub_pow {q n : ℕ} [Fact q.Prime] (hqo : Odd q) {x y : ℤ}
    (habs : |x| ≠ |y|) (hmodEq : x ≡ y [ZMOD q]) (hqx : ¬ (q : ℤ) ∣ x) (hn : n ≠ 0) :
    padicValInt q (x ^ n - y ^ n) = padicValInt q (x - y) + padicValNat q n := by
  have hq : q.Prime := Fact.out
  have hne : x ≠ y := fun h => habs (by rw [h])
  have hxy : (q : ℤ) ∣ x - y := Int.modEq_iff_dvd.mp (Int.modEq_comm.mp hmodEq)
  have hne_pow : x ^ n - y ^ n ≠ 0 := sub_pow_ne_zero_of_abs_ne habs hn
  have hne_sub : x - y ≠ 0 := sub_ne_zero.mpr hne
  apply Nat.cast_injective (R := ENat)
  rw [← emultiplicity_eq_padicValInt hq.ne_one hne_pow, Nat.cast_add,
    ← emultiplicity_eq_padicValInt hq.ne_one hne_sub,
    ← emultiplicity_eq_padicValNat hq.ne_one hn,
    Int.emultiplicity_pow_sub_pow hq hqo hxy hqx n]

-- ============================================================
-- §2. ОТРИЦАТЕЛЬНАЯ ФОРМА: ¬ord ∣ n ⟹ q ∤ x^n − y^n, q ∤ Φ_n
-- ============================================================

/-- Если порядок `x/y` в `ZMod q` не делит `n`, то `q ∤ x^n − y^n`
(при `q ∤ y`). Это числовая форма «порядок через делители». -/
theorem prime_not_dvd_pow_sub_pow_of_not_dvd_orderOf {q n : ℕ} [Fact q.Prime] {x y : ℤ}
    (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ orderOf ((x : ZMod q) / (y : ZMod q)) ∣ n) :
    ¬ (q : ℤ) ∣ x ^ n - y ^ n := by
  intro hdvd
  have hmod : (x : ZMod q) ^ n = (y : ZMod q) ^ n := by
    have h0 : (((x ^ n - y ^ n : ℤ)) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ n - y ^ n) q).mpr hdvd
    have h0' : (x : ZMod q) ^ n - (y : ZMod q) ^ n = 0 := by simpa using h0
    exact sub_eq_zero.mp h0'
  have hy' : (y : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 : ((x : ZMod q) / (y : ZMod q)) ^ n = 1 := by
    rw [div_pow, hmod, div_self (pow_ne_zero n hy')]
  exact hn (orderOf_dvd_of_pow_eq_one h1)

/-- Если порядок `x/y` в `ZMod q` не делит `n`, то `q ∤ Φ_n(x,y)`
(при `q ∤ y`), так как `Φ_n(x,y) ∣ x^n − y^n`. -/
theorem not_dvd_eval_cyclotomic₂_of_not_dvd_orderOf {q n : ℕ} [Fact q.Prime] {x y : ℤ}
    (hy : ¬ (q : ℤ) ∣ y) (hn : ¬ orderOf ((x : ZMod q) / (y : ZMod q)) ∣ n) :
    ¬ (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) := by
  intro hΦ
  rcases eq_or_ne n 0 with rfl | hn0
  · exact absurd (dvd_zero _) hn
  · exact prime_not_dvd_pow_sub_pow_of_not_dvd_orderOf hy hn
      (hΦ.trans (eval_cyclotomic₂_dvd n (Nat.pos_of_ne_zero hn0) ℤ x y))

/-- **Усиление моста Ш2**: если `q ∣ Φ_n(x,y)` и `q ∤ y`, то `ord_q(x/y) ∣ n`
(без условия `q ∤ n` и без условия `q ∤ x`). -/
theorem orderOf_dvd_of_dvd_eval_cyclotomic₂ {q n : ℕ} [Fact q.Prime] {x y : ℤ}
    (hy : ¬ (q : ℤ) ∣ y) (h : (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) :
    orderOf ((x : ZMod q) / (y : ZMod q)) ∣ n := by
  by_contra hn
  exact not_dvd_eval_cyclotomic₂_of_not_dvd_orderOf hy hn h

/-- Если `q ∣ Φ_n(x,y)`, то `q ∣ x ↔ q ∣ y`: классы `x` и `y` в `ZMod q`
обращаются в нуль одновременно. -/
theorem dvd_iff_dvd_of_dvd_eval_cyclotomic₂ {q n : ℕ} [Fact q.Prime] {x y : ℤ}
    (h : (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) :
    (q : ℤ) ∣ x ↔ (q : ℤ) ∣ y := by
  have hq : q.Prime := Fact.out
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [cyclotomic₂_zero] at h
    simp only [map_one] at h
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp h)
  have hmod : (x : ZMod q) ^ n = (y : ZMod q) ^ n := by
    have h0 : (((x ^ n - y ^ n : ℤ)) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ n - y ^ n) q).mpr
        (h.trans (eval_cyclotomic₂_dvd n (Nat.pos_of_ne_zero hn0) ℤ x y))
    have h0' : (x : ZMod q) ^ n - (y : ZMod q) ^ n = 0 := by simpa using h0
    exact sub_eq_zero.mp h0'
  constructor
  · intro hx
    have hx0 : (x : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mpr hx
    have hy0 : (y : ZMod q) = 0 := by
      have h1 : (y : ZMod q) ^ n = 0 := by rw [← hmod, hx0, zero_pow hn0]
      exact (pow_eq_zero_iff hn0).mp h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hy0
  · intro hy
    have hy0 : (y : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mpr hy
    have hx0 : (x : ZMod q) = 0 := by
      have h1 : (x : ZMod q) ^ n = 0 := by rw [hmod, hy0, zero_pow hn0]
      exact (pow_eq_zero_iff hn0).mp h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hx0

-- ============================================================
-- §3. ⭐ ПОКАЗАТЕЛЬ Φ_n ПРИ ord = n: v_q(Φ_n) = v_q(x^n − y^n)
-- ============================================================

/-- ⭐ **Показатель `Φ_n` при `ord = n`** (сердце Ш3): если `orderOf (x/y) = n`
(`q ∤ x, y`, `|x| ≠ |y|`), то

`v_q(Φ_n(x,y)) = v_q(x^n − y^n)`

— старшая `q`-адическая часть `x^n − y^n` целиком сидит в `Φ_n`. Доказательство:
произведение по делителям (`∏_{d ∣ n} Φ_d = x^n − y^n`), собственные `Φ_d`
(`d < n`, `d ∣ n`) не делятся на `q`, ибо `¬ ord ∣ d` (`ord = n`); аддитивность
`padicValInt` даёт `v_q(Φ_n) + 0 = v_q(x^n − y^n)`. -/
theorem padicValInt_cyclotomic₂_of_orderOf_eq {q n : ℕ} [Fact q.Prime] {x y : ℤ}
    (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (habs : |x| ≠ |y|)
    (hord : orderOf ((x : ZMod q) / (y : ZMod q)) = n) :
    padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ))
      = padicValInt q (x ^ n - y ^ n) := by
  have hq : q.Prime := Fact.out
  have hx' : (x : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy' : (y : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hn_dvd : n ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx' hy')
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [hq.one_lt.not_ge, tsub_eq_zero_iff_le] at hn_dvd
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hxyn : x ^ n - y ^ n ≠ 0 := sub_pow_ne_zero_of_abs_ne habs hn0
  have hprod0 : (∏ d ∈ n.divisors, MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ)) ≠ 0 := by
    rw [eval_prod_cyclotomic₂ n hnpos ℤ x y]
    exact hxyn
  have Hcyc0 : ∀ d, d ∣ n → MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ) ≠ 0 := fun d hd =>
    (Finset.prod_ne_zero_iff.mp hprod0) d (Nat.mem_divisors.mpr ⟨hd, hn0⟩)
  have hprod0' : (∏ d ∈ n.properDivisors, MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun d hd => Hcyc0 d (Nat.mem_properDivisors.mp hd).1
  rw [← eval_prod_cyclotomic₂ n hnpos ℤ x y, ← Nat.cons_self_properDivisors hn0,
    Finset.prod_cons, padicValInt.mul (Hcyc0 n dvd_rfl) hprod0', left_eq_add]
  apply padicValInt.eq_zero_of_not_dvd
  rw [Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hq)]
  rintro ⟨d, hd, hpd⟩
  rw [Nat.mem_properDivisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hnpos
  refine (not_dvd_eval_cyclotomic₂_of_not_dvd_orderOf hy ?_) hpd
  rw [hord]
  exact Nat.not_dvd_of_pos_of_lt hd0 hd.2

/-- Форма через `orderOf`: `v_q(Φ_{ord}(x,y)) = v_q(x^{ord} − y^{ord})`. -/
theorem padicValInt_cyclotomic₂_orderOf {q : ℕ} [Fact q.Prime] {x y : ℤ}
    (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (habs : |x| ≠ |y|) :
    padicValInt q
        (MvPolynomial.eval ![x, y]
          (cyclotomic₂ (orderOf ((x : ZMod q) / (y : ZMod q))) ℤ))
      = padicValInt q (x ^ orderOf ((x : ZMod q) / (y : ZMod q))
          - y ^ orderOf ((x : ZMod q) / (y : ZMod q))) :=
  padicValInt_cyclotomic₂_of_orderOf_eq hx hy habs rfl

-- ============================================================
-- §4. СЛУЧАЙ q ∣ n: v_q(Φ_{q^β · ord}) = 1
-- ============================================================

/-- ⭐ **Случай `n = q^β · ord`** (нечётное `q`, `β ≥ 1`): `v_q(Φ_n(x,y)) = 1`.
Это «q-адическая ступенька» Ш3 (ср. #28895 `padicValInt_cyclotomic₂_pow_mul_orderOf`):
при `n = q^β·k`, где `k = ord_q(x/y)` — сильная индукция по `β`, телескоп
`∏_{d ∣ q^β k} Φ_d = x^{q^β k} − y^{q^β k}` и LTE:
`v_q((x^k)^{q^β} − (y^k)^{q^β}) = v_q(x^k − y^k) + β`, причём сумма показателей
собственных делителей `q^j·k` (`j < β`) равна `β − 1` (гипотеза индукции),
а остальные делители `d` (с `k ∤ d`) дают нулевой вклад (отрицательная форма §2). -/
theorem padicValInt_cyclotomic₂_pow_mul_orderOf {q β : ℕ} [Fact q.Prime] (hqo : Odd q)
    {x y : ℤ} (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (habs : |x| ≠ |y|) (hβ : β ≠ 0) :
    padicValInt q (MvPolynomial.eval ![x, y]
      (cyclotomic₂ (q ^ β * orderOf ((x : ZMod q) / (y : ZMod q))) ℤ)) = 1 := by
  have hq : q.Prime := Fact.out
  generalize hk : orderOf ((x : ZMod q) / (y : ZMod q)) = k
  have hx' : (x : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy' : (y : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hk_dvd : k ∣ q - 1 := by
    rw [← hk]
    exact ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx' hy')
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hq.one_lt.not_ge, tsub_eq_zero_iff_le] at hk_dvd
  have habsk : |x ^ k| ≠ |y ^ k| := by
    rw [abs_pow, abs_pow]
    exact fun h => habs ((pow_left_inj₀ (abs_nonneg x) (abs_nonneg y) hk0).mp h)
  have habk : x ^ k ≠ y ^ k := fun h => habs (abs_eq_abs_of_pow_eq_pow h hk0)
  have hpowk : ((x : ZMod q) / (y : ZMod q)) ^ k = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one _
  have hxk_eq : (x : ZMod q) ^ k = (y : ZMod q) ^ k := by
    have h1 : (x : ZMod q) ^ k / (y : ZMod q) ^ k = 1 := by
      rw [← div_pow]
      exact hpowk
    exact (div_eq_one_iff_eq (pow_ne_zero k hy')).mp h1
  have habk_modEq : x ^ k ≡ y ^ k [ZMOD q] := by
    rw [Int.modEq_iff_dvd]
    have h0 : (((y ^ k - x ^ k : ℤ)) : ZMod q) = 0 := by
      have h1 : (y : ZMod q) ^ k - (x : ZMod q) ^ k = 0 := by rw [hxk_eq, sub_self]
      simpa using h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ k - x ^ k) q).mp h0
  have hqxk : ¬ (q : ℤ) ∣ x ^ k := fun h =>
    hx ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h)
  induction β using Nat.strongRecOn with
  | ind β ihβ =>
    have hqβ0 : q ^ β ≠ 0 := pow_ne_zero β hq.ne_zero
    have hn0 : q ^ β * k ≠ 0 := mul_ne_zero hqβ0 hk0
    have hsub_ne : x ^ (q ^ β * k) - y ^ (q ^ β * k) ≠ 0 :=
      sub_pow_ne_zero_of_abs_ne habs (mul_ne_zero hqβ0 hk0)
    have hcyc0 : ∀ d, d ∣ q ^ β * k →
        MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ) ≠ 0 := by
      intro d hd
      have hprod : (∏ e ∈ (q ^ β * k).divisors,
          MvPolynomial.eval ![x, y] (cyclotomic₂ e ℤ)) ≠ 0 := by
        rw [eval_prod_cyclotomic₂ (q ^ β * k) (Nat.pos_of_ne_zero hn0) ℤ x y]
        exact hsub_ne
      exact (Finset.prod_ne_zero_iff.mp hprod) d (Nat.mem_divisors.mpr ⟨hd, hn0⟩)
    apply add_left_cancel (a := padicValInt q (x ^ k - y ^ k) + β - 1)
    calc
      padicValInt q (x ^ k - y ^ k) + β - 1
          + padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ (q ^ β * k) ℤ))
        = padicValInt q (x ^ k - y ^ k) + ∑ _j ∈ Finset.range (β - 1), 1
            + padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ (q ^ β * k) ℤ)) := by
          rcases Nat.exists_eq_succ_of_ne_zero hβ with ⟨β, rfl⟩
          simp
      _ = padicValInt q (x ^ k - y ^ k)
            + ∑ j ∈ Finset.range (β - 1),
                padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ (q ^ (j + 1) * k) ℤ))
            + padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ (q ^ β * k) ℤ)) := by
          congr 2
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [ihβ (j + 1) (by omega) (by omega)]
      _ = padicValInt q (x ^ k - y ^ k)
            + ∑ j ∈ Finset.range β,
                padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ (q ^ (j + 1) * k) ℤ)) := by
          rcases Nat.exists_eq_succ_of_ne_zero hβ with ⟨β, rfl⟩
          simp [Finset.sum_range_succ, add_assoc]
      _ = ∑ j ∈ Finset.range (β + 1),
            padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ (q ^ j * k) ℤ)) := by
          rw [Finset.sum_range_succ', pow_zero, one_mul]
          have h := padicValInt_cyclotomic₂_of_orderOf_eq hx hy habs hk
          rw [h, add_comm]
      _ = ∑ d ∈ Finset.image (fun j => q ^ j * k) (Finset.range (β + 1)),
            padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ)) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact (pow_right_inj₀ hq.pos hq.ne_one).mp (mul_right_cancel₀ hk0 hab)
      _ = ∑ d ∈ ((q ^ β * k).divisors.filter (k ∣ ·)),
            padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ)) := by
          congr 1
          ext d
          simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors,
            Finset.mem_range, Nat.lt_succ_iff]
          constructor
          · rintro ⟨j, hjle, rfl⟩
            exact ⟨⟨mul_dvd_mul_right (pow_dvd_pow q hjle) k, mul_ne_zero hqβ0 hk0⟩,
              dvd_mul_left k (q ^ j)⟩
          · rintro ⟨⟨hdvd, -⟩, c, rfl⟩
            rw [mul_comm, mul_dvd_mul_iff_right hk0, Nat.dvd_prime_pow hq] at hdvd
            rcases hdvd with ⟨j, hjle, rfl⟩
            exact ⟨j, hjle, by rw [mul_comm]⟩
      _ = ∑ d ∈ (q ^ β * k).divisors,
            padicValInt q (MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ)) := by
          apply Finset.sum_filter_of_ne
          intro d hd hne
          contrapose! hne
          apply padicValInt.eq_zero_of_not_dvd
          apply not_dvd_eval_cyclotomic₂_of_not_dvd_orderOf
          exacts [hy, hk ▸ hne]
      _ = padicValInt q (∏ d ∈ (q ^ β * k).divisors,
            MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ)) := by
          rw [padicValInt_prod]
          intro d hd
          exact hcyc0 d (Nat.mem_divisors.mp hd).1
      _ = padicValInt q ((x ^ k) ^ (q ^ β) - (y ^ k) ^ (q ^ β)) := by
          rw [eval_prod_cyclotomic₂ (q ^ β * k) (Nat.pos_of_ne_zero hn0) ℤ x y]
          have h1 : x ^ (q ^ β * k) = (x ^ k) ^ (q ^ β) := by
            rw [mul_comm (q ^ β) k, ← pow_mul]
          have h2 : y ^ (q ^ β * k) = (y ^ k) ^ (q ^ β) := by
            rw [mul_comm (q ^ β) k, ← pow_mul]
          rw [h1, h2]
      _ = padicValInt q (x ^ k - y ^ k) + β := by
          rw [padicValInt_pow_sub_pow (q := q) (n := q ^ β) (x := x ^ k) (y := y ^ k)
            hqo habsk habk_modEq hqxk (pow_ne_zero β hq.ne_zero), padicValNat.prime_pow]
      _ = padicValInt q (x ^ k - y ^ k) + β - 1 + 1 := by
          rw [Nat.sub_add_cancel (show 1 ≤ padicValInt q (x ^ k - y ^ k) + β by omega)]

-- ============================================================
-- §5. УТОЧНЕНИЕ Ш3: q ∣ Φ_n(x,y) ⟺ n = q^{v_q(n)} · ord
-- ============================================================

/-- ⭐ **q-адическое уточнение порядка** (нечётное `q`; ср. #28895
`not_dvd_cyclotomic₂_of_ne_pow_padicValNat_mul_orderOf_div`): если `q ∣ Φ_n(x,y)`,
`q ∤ x` и `|x| ≠ |y|`, то `n = q^{v_q(n)} · orderOf (x/y)`. Эквивалентно:
если `n ≠ q^{v_q(n)}·ord`, то `q ∤ Φ_n(x,y)`.

Доказательство: `ord = k ∣ n` (§2), `n = k·c`; при `v_q(c) = β`, `c = q^β·r`,
`q ∤ r`; если `r > 1`, то разложение
`x^n − y^n = (∏_{d ∣ n, d ∤ q^β k} Φ_d) · (x^{q^β k} − y^{q^β k})` и LTE дают
`v_q(x^n − y^n) = v_q(x^{q^β k} − y^{q^β k}) + v_q(r) = v_q(x^{q^β k} − y^{q^β k})`,
тогда как делимость `q ∣ ∏_{d} Φ_d` (следующая из `q ∣ Φ_n`) добавила бы
к показателю `q^{v_q(n)}·k` ещё одну степень `q` — противоречие. -/
theorem not_dvd_cyclotomic₂_of_ne_pow_padicValNat_mul_orderOf {q n : ℕ} [Fact q.Prime]
    (hqo : Odd q) {x y : ℤ} (hx : ¬ (q : ℤ) ∣ x) (habs : |x| ≠ |y|)
    (hn : n ≠ q ^ padicValNat q n * orderOf ((x : ZMod q) / (y : ZMod q))) :
    ¬ (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ) := by
  intro hΦ
  have hq : q.Prime := Fact.out
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [cyclotomic₂_zero] at hΦ
    simp only [map_one] at hΦ
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp hΦ)
  generalize hk : orderOf ((x : ZMod q) / (y : ZMod q)) = k at *
  generalize hβ : padicValNat q n = β at *
  have hx' : (x : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy : ¬ (q : ℤ) ∣ y := by rwa [← dvd_iff_dvd_of_dvd_eval_cyclotomic₂ hΦ]
  have hy' : (y : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hk_dvd : k ∣ q - 1 := by
    rw [← hk]
    exact ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx' hy')
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [hq.one_lt.not_ge, tsub_eq_zero_iff_le] at hk_dvd
  have hkp : k < q := by
    have hle : k ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hk_dvd
    omega
  have hpk : ¬ q ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) hkp
  rcases em (k ∣ n) with ⟨c, hc⟩ | hkn
  · obtain ⟨r, hr⟩ : q ^ β ∣ c := by
      subst n
      rw [← hβ, padicValNat.mul hk0 (right_ne_zero_of_mul hn0),
        padicValNat.eq_zero_of_not_dvd hpk, zero_add]
      exact pow_padicValNat_dvd
    have hr1 : 1 < r := by
      contrapose! hn
      interval_cases r
      · simp [hc, hr] at hn0
      · simp [mul_comm, hc, hr]
    set Φ := fun d => MvPolynomial.eval ![x, y] (cyclotomic₂ d ℤ) with hΦdef
    have hN0 : q ^ β * k ≠ 0 := mul_ne_zero (pow_ne_zero β hq.ne_zero) hk0
    have hn' : n = q ^ β * k * r := by rw [hc, hr]; ring
    have hsubN : x ^ (q ^ β * k) - y ^ (q ^ β * k) ≠ 0 :=
      sub_pow_ne_zero_of_abs_ne habs hN0
    have hpr : ¬ q ∣ r := by
      intro hpr
      have hlt : q ^ (β + 1) ∣ n := calc
        q ^ (β + 1) = q ^ β * q := pow_succ ..
        _ ∣ q ^ β * r := mul_dvd_mul_left _ hpr
        _ = c := hr.symm
        _ ∣ n := hc ▸ dvd_mul_left c k
      rw [Nat.pow_dvd_iff_le_padicValNat hq.ne_one hn0, hβ] at hlt
      exact hlt.not_gt β.lt_succ_self
    have hn_mem : n ∈ n.divisors \ (q ^ β * k).divisors := by
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, hn0⟩, ?_⟩
      rintro ⟨hnN, -⟩
      rw [hn'] at hnN
      have hlt : q ^ β * k < q ^ β * k * r := by
        have h := Nat.mul_lt_mul_of_pos_left hr1 (Nat.pos_of_ne_zero hN0)
        simpa [mul_comm] using h
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hnN
      omega
    have hnot_prod : ¬ (q : ℤ) ∣ ∏ d ∈ n.divisors \ (q ^ β * k).divisors, Φ d := by
      intro hqP
      have hsub : (q ^ β * k).divisors ⊆ n.divisors := by
        intro d hd
        rw [Nat.mem_divisors] at hd ⊢
        exact ⟨hd.1.trans (by rw [hn']; exact dvd_mul_right _ _), hn0⟩
      have hdecomp : x ^ n - y ^ n = (∏ d ∈ n.divisors \ (q ^ β * k).divisors, Φ d) *
          (x ^ (q ^ β * k) - y ^ (q ^ β * k)) := by
        have h1 : x ^ n - y ^ n = ∏ d ∈ n.divisors, Φ d :=
          (eval_prod_cyclotomic₂ n (Nat.pos_of_ne_zero hn0) ℤ x y).symm
        have h2 : x ^ (q ^ β * k) - y ^ (q ^ β * k) = ∏ d ∈ (q ^ β * k).divisors, Φ d :=
          (eval_prod_cyclotomic₂ (q ^ β * k) (Nat.pos_of_ne_zero hN0) ℤ x y).symm
        rw [h1, h2, ← Finset.prod_sdiff hsub]
      have hqX : (q : ℤ) * (x ^ (q ^ β * k) - y ^ (q ^ β * k)) ∣ x ^ n - y ^ n := by
        rw [hdecomp]
        exact mul_dvd_mul_right hqP _
      have hmono := padicValInt_mono q hqX (sub_pow_ne_zero_of_abs_ne habs hn0)
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have hL : padicValInt q ((q : ℤ) * (x ^ (q ^ β * k) - y ^ (q ^ β * k)))
          = 1 + padicValInt q (x ^ (q ^ β * k) - y ^ (q ^ β * k)) := by
        rw [padicValInt.mul hq0 hsubN, padicValInt_self]
      have hr0 : r ≠ 0 := by omega
      have habsN : |x ^ (q ^ β * k)| ≠ |y ^ (q ^ β * k)| := by
        rw [abs_pow, abs_pow]
        exact fun h => habs ((pow_left_inj₀ (abs_nonneg x) (abs_nonneg y) hN0).mp h)
      have hqxN : ¬ (q : ℤ) ∣ x ^ (q ^ β * k) := fun h =>
        hx ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h)
      have hmodEqN : x ^ (q ^ β * k) ≡ y ^ (q ^ β * k) [ZMOD q] := by
        rw [Int.modEq_iff_dvd]
        have h1 : ((x : ZMod q) / (y : ZMod q)) ^ (q ^ β * k) = 1 := by
          rw [mul_comm (q ^ β) k, pow_mul, ← hk, pow_orderOf_eq_one, one_pow]
        have h2 : (x : ZMod q) ^ (q ^ β * k) = (y : ZMod q) ^ (q ^ β * k) := by
          have h3 : (x : ZMod q) ^ (q ^ β * k) / (y : ZMod q) ^ (q ^ β * k) = 1 := by
            rw [← div_pow]
            exact h1
          exact (div_eq_one_iff_eq (pow_ne_zero _ hy')).mp h3
        have h0 : (((y ^ (q ^ β * k) - x ^ (q ^ β * k) : ℤ)) : ZMod q) = 0 := by
          have h4 : (y : ZMod q) ^ (q ^ β * k) - (x : ZMod q) ^ (q ^ β * k) = 0 := by
            rw [h2, sub_self]
          simpa using h4
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ (q ^ β * k) - x ^ (q ^ β * k)) q).mp h0
      have hR : padicValInt q (x ^ n - y ^ n)
          = padicValInt q (x ^ (q ^ β * k) - y ^ (q ^ β * k)) := by
        rw [hn', pow_mul _ (q ^ β * k), pow_mul _ (q ^ β * k),
          padicValInt_pow_sub_pow (q := q) (n := r) (x := x ^ (q ^ β * k))
            (y := y ^ (q ^ β * k)) hqo habsN hmodEqN hqxN hr0,
          padicValNat.eq_zero_of_not_dvd hpr, add_zero]
      omega
    exact hnot_prod (hΦ.trans (Finset.dvd_prod_of_mem _ hn_mem))
  · refine (not_dvd_eval_cyclotomic₂_of_not_dvd_orderOf hy ?_) hΦ
    rwa [hk]

/-- Следствие (контрапозиция): если `q ∣ Φ_n(x,y)` (нечётное `q`, `q ∤ x`,
`|x| ≠ |y|`), то `n = q^{v_q(n)} · orderOf (x/y)`. -/
theorem eq_pow_padicValNat_mul_orderOf_of_dvd_eval_cyclotomic₂ {q n : ℕ} [Fact q.Prime]
    (hqo : Odd q) {x y : ℤ} (hx : ¬ (q : ℤ) ∣ x) (habs : |x| ≠ |y|)
    (h : (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) :
    n = q ^ padicValNat q n * orderOf ((x : ZMod q) / (y : ZMod q)) := by
  by_contra hn
  exact not_dvd_cyclotomic₂_of_ne_pow_padicValNat_mul_orderOf hqo hx habs hn h

/-- ⭐ **Полный критерий Ш3** (нечётное `q`, `q ∤ x`, `q ∤ y`, `|x| ≠ |y|`):
`q ∣ Φ_n(x,y)` тогда и только тогда, когда `n = q^{v_q(n)} · orderOf (x/y)`.
Прямая сторона — теорема выше; обратная: при `v_q(n) = 0` это мост Ш2 с
`n = ord`, при `v_q(n) ≥ 1` — `v_q(Φ_{q^β·ord}) = 1` (§4). -/
theorem dvd_eval_cyclotomic₂_iff_eq_pow_padicValNat_mul_orderOf {q n : ℕ} [Fact q.Prime]
    (hqo : Odd q) {x y : ℤ} (hx : ¬ (q : ℤ) ∣ x) (hy : ¬ (q : ℤ) ∣ y) (habs : |x| ≠ |y|) :
    (q : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)
      ↔ n = q ^ padicValNat q n * orderOf ((x : ZMod q) / (y : ZMod q)) := by
  have hq : q.Prime := Fact.out
  constructor
  · exact eq_pow_padicValNat_mul_orderOf_of_dvd_eval_cyclotomic₂ hqo hx habs
  · intro hn
    rcases eq_or_ne (padicValNat q n) 0 with hβ0 | hβ
    · -- β = 0: n = ord, мост Ш2
      have hx' : (x : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hy' : (y : ZMod q) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hord_dvd : orderOf ((x : ZMod q) / (y : ZMod q)) ∣ q - 1 :=
        ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx' hy')
      have hordn : orderOf ((x : ZMod q) / (y : ZMod q)) = n := by
        rw [hn, hβ0, pow_zero, one_mul]
      have hqn : ¬ q ∣ n := by
        rw [← hordn]
        intro hdvd
        have hpos : 0 < orderOf ((x : ZMod q) / (y : ZMod q)) :=
          Nat.pos_of_dvd_of_pos hord_dvd (Nat.sub_pos_of_lt hq.one_lt)
        have hle : orderOf ((x : ZMod q) / (y : ZMod q)) ≤ q - 1 :=
          Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hord_dvd
        have hge : q ≤ orderOf ((x : ZMod q) / (y : ZMod q)) := Nat.le_of_dvd hpos hdvd
        omega
      exact dvd_of_orderOf_eq x y hy hqn hordn
    · -- β ≥ 1: §4 даёт v_q(Φ_{q^β·ord}) = 1
      have hval := padicValInt_cyclotomic₂_pow_mul_orderOf (q := q) (β := padicValNat q n)
        hqo hx hy habs hβ
      rw [hn]
      by_contra hndvd
      have h0 := padicValInt.eq_zero_of_not_dvd hndvd
      rw [hval] at h0
      exact one_ne_zero h0

-- ============================================================
-- §6. ВИТРИНЫ (числовые; ядро/norm_num, без нативных решателей)
-- ============================================================

/-- Витрина: `v_7(Φ_3(2,1)) = v_7(2³ − 1)` (порядок 2 по модулю 7 равен 3). -/
theorem demo_padic_seven :
    padicValInt 7 (MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ))
      = padicValInt 7 ((2 : ℤ) ^ 3 - 1) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine padicValInt_cyclotomic₂_of_orderOf_eq (q := 7) (n := 3) (x := 2) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) ?_
  simpa using demo_orderOf_seven

/-- Витрина: `v_7(Φ_3(2,1)) = 1` (значение `Φ_3(2,1) = 7`). -/
theorem demo_padic_seven_one :
    padicValInt 7 (MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ)) = 1 := by
  rw [demo_padic_seven]
  have h : ((2 : ℤ) ^ 3 - 1) = 7 := by norm_num
  rw [h]
  exact padicValInt.self (by norm_num : 1 < 7)

/-- Витрина LTE: `v_7(8³ − 1) = v_7(8 − 1) + v_7(3)` (8 ≡ 1 mod 7). -/
theorem demo_lte_seven :
    padicValInt 7 ((8 : ℤ) ^ 3 - 1)
      = padicValInt 7 ((8 : ℤ) - 1) + padicValNat 7 3 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hodd : Odd 7 := by norm_num
  have habs : |(8 : ℤ)| ≠ |(1 : ℤ)| := by norm_num [abs_of_nonneg]
  have hmod : (8 : ℤ) ≡ 1 [ZMOD 7] := by norm_num
  have hqx : ¬ (7 : ℤ) ∣ 8 := by norm_num
  have hn : (3 : ℕ) ≠ 0 := by norm_num
  exact padicValInt_pow_sub_pow (q := 7) (n := 3) (x := 8) (y := 1) hodd habs hmod hqx hn

/-- Витрина отрицательной формы: `5 ∤ 2² − 1`, так как `ord_5(2) = 4 ∤ 2`. -/
theorem demo_not_dvd_sq : ¬ (5 : ℤ) ∣ (2 : ℤ) ^ 2 - 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine prime_not_dvd_pow_sub_pow_of_not_dvd_orderOf (q := 5) (n := 2) (x := 2) (y := 1)
    (by norm_num) ?_
  have ho : orderOf (((2 : ℤ) : ZMod 5) / ((1 : ℤ) : ZMod 5)) = 4 := by
    simpa using demo_orderOf_five
  rw [ho]
  norm_num

/-- Витрина: `5 ∤ Φ_2(2,1)` (значение `3`), так как `ord_5(2) = 4 ∤ 2`. -/
theorem demo_not_dvd_cyclotomic_two :
    ¬ (5 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 2 ℤ) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine not_dvd_eval_cyclotomic₂_of_not_dvd_orderOf (q := 5) (n := 2) (x := 2) (y := 1)
    (by norm_num) ?_
  have ho : orderOf (((2 : ℤ) : ZMod 5) / ((1 : ℤ) : ZMod 5)) = 4 := by
    simpa using demo_orderOf_five
  rw [ho]
  norm_num

section DemoOrderDvd

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Витрина усиленного моста: `ord_7(2) ∣ 3` из `7 ∣ Φ_3(2,1)`.
(Локальный инстанс `Fact (Nat.Prime 7)` нужен для деления в `ZMod 7`.) -/
theorem demo_order_dvd :
    orderOf (((2 : ℤ) : ZMod 7) / ((1 : ℤ) : ZMod 7)) ∣ 3 := by
  exact orderOf_dvd_of_dvd_eval_cyclotomic₂ (q := 7) (n := 3) (x := 2) (y := 1)
    (by norm_num) demo_dvd_seven

end DemoOrderDvd

/-- `ord_3(2) = 2` (нужно для витрины §4). -/
theorem demo_orderOf_two_zmod_three :
    orderOf (((2 : ℤ) : ZMod 3) / ((1 : ℤ) : ZMod 3)) = 2 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h : orderOf (2 : ZMod 3) = 2 := by
    apply orderOf_eq_prime
    · norm_num
      exact zmod_natCast_eq_of_mod_eq (by norm_num : 4 % 3 = 1 % 3)
    · exact zmod_natCast_ne_of_mod_ne (by norm_num : 2 % 3 ≠ 1 % 3)
  simpa using h

/-- ⭐ Витрина §4 (`q ∣ n`): `v_3(Φ_6(2,1)) = 1`, ибо `6 = 3¹ · ord_3(2) = 3·2`
(значение `Φ_6(2,1) = 3`). -/
theorem demo_pow_mul :
    padicValInt 3 (MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 6 ℤ)) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := padicValInt_cyclotomic₂_pow_mul_orderOf (q := 3) (β := 1) (x := 2) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h2 : (3 : ℕ) ^ 1 * orderOf (((2 : ℤ) : ZMod 3) / ((1 : ℤ) : ZMod 3)) = 6 := by
    rw [demo_orderOf_two_zmod_three]
    norm_num
  rw [h2] at h
  exact h

section DemoIffSeven

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- ⭐ Витрина §5: полный критерий Ш3 для `q = 7`, `n = 3`:
`7 ∣ Φ_3(2,1) ⟺ 3 = 7^{v_7(3)} · ord_7(2)`. -/
theorem demo_iff_seven :
    ((7 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ))
      ↔ 3 = 7 ^ padicValNat 7 3
          * orderOf (((2 : ℤ) : ZMod 7) / ((1 : ℤ) : ZMod 7)) := by
  exact dvd_eval_cyclotomic₂_iff_eq_pow_padicValNat_mul_orderOf (q := 7) (n := 3)
    (x := 2) (y := 1) (by norm_num) (by norm_num) (by norm_num) (by simp)

end DemoIffSeven

/-- Витрина §5 (уточнение): `7 ∤ Φ_2(2,1)` (значение `3`), так как
`2 ≠ 7^{v_7(2)}·ord_7(2) = 1·3`. -/
theorem demo_not_dvd_seven_two :
    ¬ (7 : ℤ) ∣ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 2 ℤ) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine not_dvd_cyclotomic₂_of_ne_pow_padicValNat_mul_orderOf (q := 7) (n := 2)
    (x := 2) (y := 1) (by norm_num) (by norm_num) (by simp) ?_
  have ho : orderOf (((2 : ℤ) : ZMod 7) / ((1 : ℤ) : ZMod 7)) = 3 := by
    simpa using demo_orderOf_seven
  rw [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 2), pow_zero, one_mul, ho]
  norm_num

-- ============================================================
-- §7. ЧЕСТНЫЙ СТАТУС (комментарий)
-- ============================================================
--
-- Закрыто этой компонентой (ядро Ш3 — показатели v_q(Φ_n), для нечётных q):
--   * §0: `multiplicity/emultiplicity = padicValInt/padicValNat`,
--     `abs_eq_abs_of_pow_eq_pow`, `sub_pow_ne_zero_of_abs_ne`, `padicValInt_prod`,
--     `padicValNat_mono`, `padicValInt_mono`;
--   * §1: ⭐ `padicValInt_pow_sub_pow` — LTE в терминах `padicValInt`
--     (нечётное `q`; из mathlib `Int.emultiplicity_pow_sub_pow`);
--   * §2: `prime_not_dvd_pow_sub_pow_of_not_dvd_orderOf`,
--     `not_dvd_eval_cyclotomic₂_of_not_dvd_orderOf` — отрицательная форма
--     (`¬ ord ∣ n ⟹ q ∤ Φ_n`); `orderOf_dvd_of_dvd_eval_cyclotomic₂` — усиление
--     моста Ш2 без условия `q ∤ n`; `dvd_iff_dvd_of_dvd_eval_cyclotomic₂`
--     (q ∣ x ↔ q ∣ y при q ∣ Φ_n);
--   * §3: ⭐ `padicValInt_cyclotomic₂_of_orderOf_eq` / `…_orderOf` —
--     при `ord = n` показатель `v_q(Φ_n)` равен `v_q(x^n − y^n)`;
--   * §4: ⭐ `padicValInt_cyclotomic₂_pow_mul_orderOf` — случай `q ∣ n`:
--     `v_q(Φ_{q^β·ord}) = 1` (нечётное `q`, β ≥ 1; индукция + телескоп + LTE);
--   * §5: ⭐ `not_dvd_cyclotomic₂_of_ne_pow_padicValNat_mul_orderOf` — уточнение
--     `n = q^{v_q(n)}·ord` (контрапозиция), следствие
--     `eq_pow_padicValNat_mul_orderOf_of_dvd_eval_cyclotomic₂` и **полный критерий**
--     `dvd_eval_cyclotomic₂_iff_eq_pow_padicValNat_mul_orderOf`:
--     `q ∣ Φ_n(x,y) ⟺ n = q^{v_q(n)} · orderOf (x/y)`
--     (нечётное q, q ∤ x, q ∤ y, |x| ≠ |y|);
--   * §6: 11 витрин (включая `v_3(Φ_6(2,1)) = 1`, критерий для q=7/n=3,
--     уточнение 7 ∤ Φ_2(2,1), LTE, отрицательные формы).
--
-- Не закрыто (продолжение Ш3 и далее, см. `ath/docs/ZSIGMONDY_SERIES_REPORT.md`):
--   * Ш3-хвост: случай `q = 2` (`padicValInt_two_cyclotomic₂_two_pow` — = 1 для
--     нечётных x, y при n = 2^m, m ≥ 2; требует LTE-версии для двойки
--     `Int.emultiplicity_two_pow_sub_pow_of_odd`), распространение §4–§5 на q = 2;
--   * Ш4 — оценки `Φ_n(x,y) ≥ (x−y)^{φ(n)}` и положительность;
--   * Ш5 — сборка противоречия Биркгофа–Вандивера и исключения; теорема Банга
--     (`BangStatement` пилота) эта компонента не утверждает.
--
-- Инженерные заметки: `Int.emultiplicity_pow_sub_pow` из mathlib покрывает LTE
-- для нечётных `q`; для `q = 2` mathlib-версии нет (её придётся строить
-- отдельно, как в #28895). Равенство показателей (§3) доказывается через
-- произведение по делителям и попарную неделимость: для собственного `d ∣ n`
-- из `d < n = ord` следует `¬ ord ∣ d`, что даёт `q ∤ Φ_d` (§2). В §5 ветка
-- `ord ∣ n` сравнивает показатели: `v_q(x^n − y^n) = v_q(x^{q^β k} − y^{q^β k})`
-- (так как `v_q(r) = 0` в разложении `n = q^β·k·r`), а гипотетическая
-- делимость `q ∣ ∏_{d ∈ n.divisors \ (q^βk).divisors} Φ_d` добавила бы лишнюю
-- степень `q` (монотонность `padicValInt_mono` + LTE) — противоречие.

end ZsigmondyBang10
