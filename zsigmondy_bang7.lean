import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2
import zsigmondy_bang3
import zsigmondy_bang4
import zsigmondy_bang5
import zsigmondy_bang6

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 7: циклотомический слой Ш1 (`cyclotomic₂`)

Седьмая компонента серии (`ath/lean/zsigmondy_bang_pilot.lean` … `zsigmondy_bang6.lean`).
Компоненты 1–6 закрыли API примитивных делителей, оба исключения Банга, малые `n`,
все простые степени, все `p * q`, все `2 * p ^ k` и все `p ^ k * q`
(охват `n ≤ 100`: 88/99). Их общий «вес» в полной теореме мал (плотность 0) —
основная масса сосредоточена в **ядре Ш1–Ш5** (Биркгоф–Вандивер), которое здесь
открывается.

Эта компонента — **Ш1: циклотомический (гомогенизированный) слой**:

* `cyclotomic₂ n R := (cyclotomic n R).homogenize n.totient` — двумерный
  «Φ_n(X, Y)» (гомогенизация циклотомического по полной степени `φ(n)`);
* однородность `IsHomogeneous (φ n)`, ненулевость, согласованность с `map`;
* **вычисление**: `Φ_n(a, 1) = Φ_n(a)` (лемма `eval_cyclotomic₂_one`) и общий
  случай `Φ_n(x, y) = Φ_n(x/y) * y ^ φ(n)` над полем;
* ⭐ **произведение по делителям**: `∏_{d ∣ n} cyclotomic₂ d R = X₀^n − X₁^n`
  (полиномиально) и его числовая форма
  `∏_{d ∣ n} Φ_d(x, y) = x^n − y^n` — базовое тождество БВ-разложения;
* **делимость**: `Φ_n(X, Y) ∣ X^n − Y^n` и численно `Φ_n(x, y) ∣ x^n − y^n`;
* малые `n` (`0–6`), простое `p`: `Φ_p(X,Y) = Σ_{i<p} X₀^i X₁^{p−1−i}` и
  просто-степенной случай `Φ_{p^{k+1}}(X,Y) = Σ_{i<p} X₀^{i p^k} X₁^{(p−1−i) p^k}`
  (та самая «p-лестница», на которой стоят компоненты 4–6);
* мостик к базе `b = 1`: `∏_{d ∣ n} Φ_d(x) = x^n − 1`.

Честный статус: это вход в ядро (Ш2 — мост `orderOf`, Ш3 — показатели
`v_q(Φ_n)`, Ш4 — оценки, Ш5 — сборка БВ-противоречия); теоремы Банга здесь
не утверждаются. Отчёт: `ath/research/zsigmondy_pr7_report.md`.
-/

namespace ZsigmondyBang7

open Polynomial MvPolynomial

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ И БАЗОВЫЕ СВОЙСТВА
-- ============================================================

/-- **Гомогенизированный циклотомический многочлен** `Φ_n(X, Y)`:
`(cyclotomic n R).homogenize (φ n)` — замена `X^k ↦ X₀^k X₁^{φ(n)−k}`.
Степень однородности — точно `φ(n)` (не «степень по запасу»), поэтому
`Φ_n(X, 1) = cyclotomic n R` и `∏_{d ∣ n} Φ_d = X₀^n − X₁^n`. -/
noncomputable def cyclotomic₂ (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  (Polynomial.cyclotomic n R).homogenize n.totient

/-- `cyclotomic₂ n R` — однородный многочлен степени `φ(n)`. -/
theorem isHomogeneous_cyclotomic₂ (n : ℕ) (R : Type*) [CommRing R] :
    (cyclotomic₂ n R).IsHomogeneous n.totient :=
  Polynomial.isHomogeneous_homogenize _

/-- `cyclotomic₂ n R ≠ 0` над нетривиальным кольцом (следует из
`cyclotomic_ne_zero` и `homogenize_eq_zero_iff`). -/
theorem cyclotomic₂_ne_zero (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    cyclotomic₂ n R ≠ 0 := by
  simp only [cyclotomic₂]
  exact fun h => Polynomial.cyclotomic_ne_zero n R
    ((Polynomial.homogenize_eq_zero_iff Polynomial.natDegree_cyclotomic_le).mp h)

/-- `map` согласован с `cyclotomic₂` (`homogenize_map` + `map_cyclotomic`). -/
theorem map_cyclotomic₂ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    MvPolynomial.map f (cyclotomic₂ n R) = cyclotomic₂ n S := by
  simp only [cyclotomic₂]
  rw [← Polynomial.homogenize_map, Polynomial.map_cyclotomic]

/-- Специализация в `Y = 1`: `Φ_n(x, 1) = Φ_n(x)` (для любого кольцевого
гомоморфизма коэффициентов). -/
theorem eval₂_cyclotomic₂_one (n : ℕ) (R : Type*) [CommRing R] {S : Type*} [CommSemiring S]
    (f : R →+* S) (x : S) :
    MvPolynomial.eval₂ f ![x, 1] (cyclotomic₂ n R) = (Polynomial.cyclotomic n R).eval₂ f x := by
  simpa [cyclotomic₂] using
    Polynomial.eval₂_homogenize_of_eq_one (p := Polynomial.cyclotomic n R)
      (n := n.totient) Polynomial.natDegree_cyclotomic_le f ![x, 1] rfl

/-- Специализация в `Y = 1` над тем же кольцом: `Φ_n(x, 1) = Φ_n(x)`. -/
theorem eval_cyclotomic₂_one (n : ℕ) (R : Type*) [CommRing R] (x : R) :
    MvPolynomial.eval ![x, 1] (cyclotomic₂ n R) = (Polynomial.cyclotomic n R).eval x :=
  eval₂_cyclotomic₂_one n R (RingHom.id R) x

/-- Общее вычисление над полем (при `y ≠ 0`): `Φ_n(x, y) = Φ_n(x / y) · y ^ φ(n)`. -/
theorem eval_cyclotomic₂ (n : ℕ) {K : Type*} [Field K] (x y : K) (hy : y ≠ 0) :
    MvPolynomial.eval ![x, y] (cyclotomic₂ n K)
      = (Polynomial.cyclotomic n K).eval (x / y) * y ^ n.totient := by
  have h := Polynomial.eval_homogenize (K := K) (p := Polynomial.cyclotomic n K)
    (n := n.totient) Polynomial.natDegree_cyclotomic_le ![x, y] (by simpa using hy)
  simp only [cyclotomic₂]
  simpa using h

-- ============================================================
-- §2. ПРОИЗВЕДЕНИЕ ПО ДЕЛИТЕЛЯМ: ∏ Φ_d = X₀^n − X₁^n
-- ============================================================

/-- ⭐ **БВ-разложение (полиномиальная форма)**: произведение `Φ_d(X, Y)` по
всем делителям `d ∣ n` равно `X₀^n − X₁^n` (гомогенизация тождества
`∏ cyclotomic d = X^n − 1`; ключ — `homogenize_finsetProd` и `∑_{d ∣ n} φ(d) = n`). -/
theorem prod_cyclotomic₂_eq_X_pow_sub (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R] :
    ∏ d ∈ n.divisors, cyclotomic₂ d R
      = (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ n - MvPolynomial.X 1 ^ n := by
  have hdeg : ∀ i ∈ n.divisors, (Polynomial.cyclotomic i R).natDegree ≤ i.totient :=
    fun i _ => Polynomial.natDegree_cyclotomic_le
  have h := Polynomial.homogenize_finsetProd (R := R) hdeg
  rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn R, Nat.sum_totient] at h
  simp only [cyclotomic₂]
  rw [← h]
  simp

/-- ⭐ **БВ-разложение (числовая форма)**: при `0 < n` и любых `x, y` в
коммутативном кольце `∏_{d ∣ n} Φ_d(x, y) = x^n − y^n`. -/
theorem eval_prod_cyclotomic₂ (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R] (x y : R) :
    ∏ d ∈ n.divisors, MvPolynomial.eval ![x, y] (cyclotomic₂ d R) = x ^ n - y ^ n := by
  rw [← MvPolynomial.eval_prod]
  rw [prod_cyclotomic₂_eq_X_pow_sub n hn R]
  change (MvPolynomial.eval₂Hom (RingHom.id R) ![x, y])
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ n - MvPolynomial.X 1 ^ n) = x ^ n - y ^ n
  rw [map_sub, map_pow, map_pow]
  simp

-- ============================================================
-- §3. ДЕЛИМОСТЬ: Φ_n ∣ X^n − Y^n
-- ============================================================

/-- `Φ_n(X, Y) ∣ X₀^n − X₁^n` при `n > 0` (слагаемое произведения §2). -/
theorem cyclotomic₂_dvd_X_pow_sub (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R] :
    cyclotomic₂ n R
      ∣ (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ n - MvPolynomial.X 1 ^ n := by
  rw [← prod_cyclotomic₂_eq_X_pow_sub n hn R]
  exact Finset.dvd_prod_of_mem (f := fun d => cyclotomic₂ d R)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

/-- Числовая делимость: `Φ_n(x, y) ∣ x^n − y^n` при `n > 0`. -/
theorem eval_cyclotomic₂_dvd (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R] (x y : R) :
    MvPolynomial.eval ![x, y] (cyclotomic₂ n R) ∣ x ^ n - y ^ n := by
  have h := MvPolynomial.eval₂_dvd (RingHom.id R) ![x, y] (cyclotomic₂_dvd_X_pow_sub n hn R)
  have h2 : x ^ n - y ^ n
      = MvPolynomial.eval₂ (RingHom.id R) ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ n - MvPolynomial.X 1 ^ n) := by
    change x ^ n - y ^ n = (MvPolynomial.eval₂Hom (RingHom.id R) ![x, y])
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ n - MvPolynomial.X 1 ^ n)
    rw [map_sub, map_pow, map_pow]
    simp
  rw [h2]
  exact h

-- ============================================================
-- §4. МАЛЫЕ n, ПРОСТЫЕ И ПРОСТЫЕ СТЕПЕНИ
-- ============================================================

theorem cyclotomic₂_zero (R : Type*) [CommRing R] : cyclotomic₂ 0 R = 1 := by
  simp [cyclotomic₂]

theorem cyclotomic₂_one (R : Type*) [CommRing R] :
    cyclotomic₂ 1 R = (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) - MvPolynomial.X 1 := by
  simp [cyclotomic₂, Polynomial.cyclotomic_one, Nat.totient_one]

theorem cyclotomic₂_two (R : Type*) [CommRing R] :
    cyclotomic₂ 2 R = (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.X 1 := by
  simp [cyclotomic₂, Polynomial.cyclotomic_two, Nat.totient_two]

theorem cyclotomic₂_three (R : Type*) [CommRing R] :
    cyclotomic₂ 3 R = (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2
      + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by
  have h3 : Nat.totient 3 = 2 := by
    rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
  simp [cyclotomic₂, Polynomial.cyclotomic_three, h3]

theorem cyclotomic₂_four (R : Type*) [CommRing R] :
    cyclotomic₂ 4 R = (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2
      + MvPolynomial.X 1 ^ 2 := by
  have h4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num : 0 < 2)]
    norm_num
  have hc : (Polynomial.cyclotomic 4 R) = Polynomial.X ^ 2 + 1 := by
    rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num,
      Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := R) (by norm_num : Nat.Prime 2) (n := 1)]
    simp
  simp [cyclotomic₂, h4, hc]

/-- Для простого `p`: `Φ_p(X, Y) = Σ_{i < p} X₀^i X₁^{p−1−i}` (гомогенизация
геометрической суммы `X^{p−1} + … + 1`). -/
theorem cyclotomic₂_prime (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) :
    cyclotomic₂ p R = ∑ i ∈ Finset.range p,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i * MvPolynomial.X 1 ^ (p - 1 - i) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hφ : p.totient = p - 1 := Nat.totient_prime hp
  simp only [cyclotomic₂, hφ, Polynomial.cyclotomic_prime]
  rw [Polynomial.homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < p := Finset.mem_range.mp hi
  rw [Polynomial.homogenize_X_pow (show i ≤ p - 1 by omega)]

/-- Для простого `p` и `k = n + 1`: `Φ_{p^k}(X, Y) = Σ_{i < p} X₀^{i p^n} X₁^{(p−1−i) p^n}`
— гомогенизированная «p-лестница» `(X^{p^n})^0 + … + (X^{p^n})^{p−1}`. -/
theorem cyclotomic₂_prime_pow_succ (R : Type*) [CommRing R] {p n : ℕ} (hp : p.Prime) :
    cyclotomic₂ (p ^ (n + 1)) R
      = ∑ i ∈ Finset.range p, (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (i * p ^ n)
          * MvPolynomial.X 1 ^ ((p - 1 - i) * p ^ n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hφ : (p ^ (n + 1)).totient = p ^ n * (p - 1) := Nat.totient_prime_pow_succ hp n
  simp only [cyclotomic₂, hφ, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
  rw [Polynomial.homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < p := Finset.mem_range.mp hi
  have hi_le : i * p ^ n ≤ p ^ n * (p - 1) := by
    calc i * p ^ n ≤ (p - 1) * p ^ n := Nat.mul_le_mul_right _ (by omega)
    _ = p ^ n * (p - 1) := by rw [Nat.mul_comm]
  have hpow : (Polynomial.X ^ p ^ n : R[X]) ^ i = Polynomial.X ^ (i * p ^ n) := by
    rw [← pow_mul, Nat.mul_comm (p ^ n) i]
  rw [hpow, Polynomial.homogenize_X_pow hi_le]
  have hsub : p ^ n * (p - 1) - i * p ^ n = (p - 1 - i) * p ^ n := by
    rw [Nat.mul_comm (p ^ n) (p - 1), ← Nat.mul_sub_right_distrib]
  rw [hsub]

/-- `Φ_5(X, Y) = X₀⁴ + X₀³X₁ + X₀²X₁² + X₀X₁³ + X₁⁴` (частный случай
`cyclotomic₂_prime` при `p = 5`). -/
theorem cyclotomic₂_five (R : Type*) [CommRing R] :
    cyclotomic₂ 5 R = (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 4
      + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
      + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 1 ^ 4 := by
  rw [cyclotomic₂_prime R (by norm_num : Nat.Prime 5)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Nat.reduceSub, mul_one]
  ring

/-- `Φ_6(X, Y) = X₀² − X₀X₁ + X₁²` (шестой циклотомический; ср. `cyclotomic_six`). -/
theorem cyclotomic₂_six (R : Type*) [CommRing R] :
    cyclotomic₂ 6 R = (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2
      - MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by
  have h6 : Nat.totient 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.totient_mul (by norm_num : (2 : ℕ).Coprime 3), Nat.totient_two,
      Nat.totient_prime (by norm_num : Nat.Prime 3)]
  simp [cyclotomic₂, Polynomial.cyclotomic_six, h6]

-- ============================================================
-- §5. МОСТИК К БАЗЕ b = 1 (a^n − 1)
-- ============================================================

/-- Числовая форма произведения для `b = 1`: `∏_{d ∣ n} Φ_d(x) = x^n − 1`
(следствие `prod_cyclotomic_eq_X_pow_sub_one`). Это классическая база
разложения `a^n − 1`, на которой стоит вся серия. -/
theorem prod_cyclotomic_eval_eq (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R] (x : R) :
    ∏ d ∈ n.divisors, (Polynomial.cyclotomic d R).eval x = x ^ n - 1 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn R)
  simpa [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X] using h

-- ============================================================
-- §6. ВИТРИНЫ (проверки ядром; norm_num/simp)
-- ============================================================

/-- Φ_2(a, b) = a + b: в точке (2, 3) это 5. -/
theorem demo_two_two_three :
    MvPolynomial.eval ![(2 : ℤ), 3] (cyclotomic₂ 2 ℤ) = 5 := by
  rw [cyclotomic₂_two]
  norm_num

/-- Φ_3(2, 1) = 2² + 2 + 1 = 7. -/
theorem demo_three_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 3 ℤ) = 7 := by
  rw [cyclotomic₂_three]
  norm_num

/-- Φ_3(3, 2) = 9 + 6 + 4 = 19. -/
theorem demo_three_three_two :
    MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 3 ℤ) = 19 := by
  rw [cyclotomic₂_three]
  norm_num

/-- Φ_4(2, 1) = 4 + 1 = 5. -/
theorem demo_four_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 4 ℤ) = 5 := by
  rw [cyclotomic₂_four]
  norm_num

/-- Φ_5(2, 1) = 16 + 8 + 4 + 2 + 1 = 31. -/
theorem demo_five_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 5 ℤ) = 31 := by
  rw [cyclotomic₂_five]
  norm_num

/-- Φ_6(2, 1) = 4 − 2 + 1 = 3. -/
theorem demo_six_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 6 ℤ) = 3 := by
  rw [cyclotomic₂_six]
  norm_num

/-- Φ_6(3, 1) = 9 − 3 + 1 = 7. -/
theorem demo_six_three_one :
    MvPolynomial.eval ![(3 : ℤ), 1] (cyclotomic₂ 6 ℤ) = 7 := by
  rw [cyclotomic₂_six]
  norm_num

/-- Витрина БВ-разложения: `Φ_1 Φ_2 Φ_3 Φ_6` в точке (2, 1) даёт `2⁶ − 1 = 63`. -/
theorem demo_prod_six :
    (∏ d ∈ (6 : ℕ).divisors, MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ d ℤ)) = 63 := by
  rw [eval_prod_cyclotomic₂ 6 (by norm_num) ℤ 2 1]
  norm_num

/-- Витрина БВ-разложения: `∏_{d ∣ 10} Φ_d(2, 1) = 2¹⁰ − 1 = 1023`. -/
theorem demo_prod_ten :
    (∏ d ∈ (10 : ℕ).divisors, MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ d ℤ)) = 1023 := by
  rw [eval_prod_cyclotomic₂ 10 (by norm_num) ℤ 2 1]
  norm_num

/-- Делимость в действии: `Φ_4(2, 1) = 5` делит `2⁴ − 1 = 15`. -/
theorem demo_dvd_four : (5 : ℤ) ∣ 2 ^ 4 - 1 := by
  have h := eval_cyclotomic₂_dvd 4 (by norm_num) ℤ 2 1
  have h5 : MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 4 ℤ) = 5 := demo_four_two_one
  rwa [h5] at h

/-- Делимость в действии: `Φ_3(3, 1) = 13` делит `3³ − 1 = 26`. -/
theorem demo_dvd_three : (13 : ℤ) ∣ 3 ^ 3 - 1 := by
  have h := eval_cyclotomic₂_dvd 3 (by norm_num) ℤ 3 1
  have h13 : MvPolynomial.eval ![(3 : ℤ), 1] (cyclotomic₂ 3 ℤ) = 13 := by
    rw [cyclotomic₂_three]
    norm_num
  rwa [h13] at h

/-- Однородность в действии: `Φ_4` — однородный степени 2. -/
theorem demo_isHomogeneous : (cyclotomic₂ 4 ℤ).IsHomogeneous 2 :=
  isHomogeneous_cyclotomic₂ 4 ℤ

/-- Согласованность с булевым `⊤`: `map` переводит `cyclotomic₂` в `cyclotomic₂`. -/
theorem demo_map : MvPolynomial.map (Int.castRingHom ℚ) (cyclotomic₂ 3 ℤ) = cyclotomic₂ 3 ℚ :=
  map_cyclotomic₂ (Int.castRingHom ℚ) 3

/-- База `b = 1`: `Φ_1(2) Φ_2(2) Φ_3(2) Φ_6(2) = 1 · 3 · 7 · 3 = 63 = 2⁶ − 1`. -/
theorem demo_prod_eval_one :
    (∏ d ∈ (6 : ℕ).divisors, (Polynomial.cyclotomic d ℤ).eval 2) = 63 := by
  rw [prod_cyclotomic_eval_eq 6 (by norm_num) ℤ 2]
  norm_num

-- ============================================================
-- §7. ЧЕСТНЫЙ СТАТУС (комментарий)
-- ============================================================
--
-- Закрыто этой компонентой (слой Ш1):
--   * определение `cyclotomic₂` (гомогенизация по полной степени φ(n));
--   * однородность, ненулевость, согласованность с `map`;
--   * вычисления `eval₂/eval` при Y = 1 и общее (над полем) `Φ_n(x,y)`; 
--   * полиномиальное и числовое БВ-разложение ∏_{d∣n} Φ_d = X^n − Y^n;
--   * делимость Φ_n ∣ X^n − Y^n и её числовая форма;
--   * малые n = 0..6, простое p, простые степени p^{n+1} («p-лестница»);
--   * мостик b = 1: ∏ Φ_d(x) = x^n − 1;
--   * 14 витрин (числовые значения, произведения, делимости, map, однородность).
--
-- Не закрыто (следующие шаги ядра, см. `ath/docs/ZSIGMONDY_SERIES_REPORT.md`):
--   * Ш2 — мост к порядку: q простое, q ∤ xy, q ∤ n ⟹ (q ∣ Φ_n(x,y) ⟺ ord = n);
--   * Ш3 — показатели v_q(Φ_n) (телескоп + LTE; случаи q ∣ n, q = 2, q ∣ x ± y);
--   * Ш4 — оценки Φ_n(x,y) ≥ (x−y)^{φ(n)} и положительность;
--   * Ш5 — сборка противоречия Биркгофа–Вандивера и исключения; теорема Банга
--     (`BangStatement` пилота) эта компонента не утверждает.
--
-- Особенности: используем гомогенизацию ровно по φ(n) (а не по n), иначе
-- тождество произведения не выполнялось бы (лишний множитель X₁^{n−φ(n)});
-- степень `natDegree_cyclotomic_le` доступна для любого кольца, поэтому
-- произведение строится без перехода в ℤ. В тулчейне `rw [← ...]` не видит
-- сквозь `def cyclotomic₂` — перед перезаписью идёт `simp only [cyclotomic₂]`.

end ZsigmondyBang7
