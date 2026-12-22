import Mathlib
import zsigmondy_bang7

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 8: ядро Ш1, продолжение (степени, старший коэффициент, телескопы)

Восьмая компонента серии (`zsigmondy_bang_pilot.lean` … `zsigmondy_bang7.lean`).
Компонента 7 открыла слой **Ш1** (циклотомическое ядро): определение
`cyclotomic₂ n R := (cyclotomic n R).homogenize n.totient`, БВ-разложение
`∏_{d ∣ n} Φ_d = X₀^n − X₁^n`, делимость и малые `n`. Явно отложенными в Ш1
остались две группы (см. `zsigmondy_pr7_report.md` §0.9):

* **степенные свойства и старший коэффициент** `Φ_n(X, Y)` (нужны для Ш4):
  `totalDegree (Φ_n) = φ(n)`, формула коэффициента при `X₀^k X₁^{φ(n)−k}`,
  старший коэффициент `1` (аналог моник-ности циклотомического);
* **телескопические тождества** (нужны для Ш3; ср. draft-PR #28895):
  `Φ_{np} = expand_p Φ_n` при `p ∣ n` и `Φ_{np} · Φ_n = expand_p Φ_n` при `p ∤ n`.

Эта компонента их закрывает. Порядок:
* §1 — степень и коэффициенты;
* §2 — `expand`-слой: `IsWeightedHomogeneous`/`IsHomogeneous` при `expand`,
  ключевая лемма `homogenize_expand_mul` (гомогенизация и `expand` коммутируют);
* §3 — четыре телескопа для `cyclotomic₂` (в форме «`p`-лестницы»);
* §4 — следствия: `Φ_{2^{k+1}} = X^{2^k} + Y^{2^k}`, `Φ_8`, `Φ_9`, `Φ_12`,
  `Φ_10 · Φ_5 = Σ X₀^{2i} X₁^{8−2i}`;
* §5 — числовые витрины (ядро/norm_num);
* §6 — честный статус (комментарий).

Честный статус: Ш2–Ш5 (мост `orderOf`, показатели `v_q`, оценки, сборка БВ)
не затрагиваются; теорема Банга здесь не утверждается.
Отчёт: `ath/research/zsigmondy_pr8_report.md`.
-/

namespace ZsigmondyBang8

open Polynomial MvPolynomial ZsigmondyBang7

-- ============================================================
-- §1. СТЕПЕНЬ И СТАРШИЙ КОЭФФИЦИЕНТ Φ_n(X, Y)
-- ============================================================

/-- Коэффициент при мономе `X₀^k · X₁^{φ(n)−k}` в `Φ_n(X, Y)` равен
коэффициенту при `X^k` в `cyclotomic n R` — прямая выкладка
через `Polynomial.coeff_homogenize`. -/
theorem coeff_cyclotomic₂ (n k : ℕ) (R : Type*) [CommRing R] (hk : k ≤ n.totient) :
    (cyclotomic₂ n R).coeff
        (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (n.totient - k)) =
      (Polynomial.cyclotomic n R).coeff k := by
  have h0 : (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (n.totient - k))
      (0 : Fin 2) = k := by
    simp
  have h1 : (Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (n.totient - k))
      (1 : Fin 2) = n.totient - k := by
    simp
  simp only [cyclotomic₂, Polynomial.coeff_homogenize, h0, h1, Nat.add_sub_of_le hk]
  simp

/-- **Старший коэффициент** `Φ_n(X, Y)` (коэффициент при `X₀^{φ(n)}`) равен `1`:
`Φ_n` — «моник» в смысле гомогенизации циклотомического. Нужен для Ш4. -/
theorem coeff_cyclotomic₂_X0_pow (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (cyclotomic₂ n R).coeff (Finsupp.single 0 n.totient) = 1 := by
  have h := coeff_cyclotomic₂ n n.totient R le_rfl
  simp only [Nat.sub_self, Finsupp.single_zero, add_zero] at h
  rw [h, ← Polynomial.natDegree_cyclotomic n R]
  exact (Polynomial.cyclotomic.monic n R).leadingCoeff

/-- **Полная степень** `Φ_n(X, Y)` равна `φ(n)` (однородность + ненулевость;
образец — `IsHomogeneous.totalDegree`). -/
theorem totalDegree_cyclotomic₂ (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (cyclotomic₂ n R).totalDegree = n.totient :=
  (isHomogeneous_cyclotomic₂ n R).totalDegree (cyclotomic₂_ne_zero n R)

-- ============================================================
-- §2. EXPAND-СЛОЙ (гомогенизация и expand коммутируют)
-- ============================================================

/-- Однородность сохраняется операцией `expand` (замена `Xᵢ ↦ Xᵢ^p` умножает
все веса на `p`); порт леммы из draft-PR #28895 на текущий API mathlib. -/
theorem isWeightedHomogeneous_expand {σ R M : Type*} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} {n : M} (h : φ.IsWeightedHomogeneous w n) (p : ℕ) :
    (φ.expand p).IsWeightedHomogeneous w (p • n) := by
  classical
  intro m hm
  rw [← MvPolynomial.mem_support_iff] at hm
  grw [MvPolynomial.support_expand_subset, Finset.mem_image] at hm
  rcases hm with ⟨m', hm', rfl⟩
  rw [map_nsmul, h (MvPolynomial.mem_support_iff.mp hm')]

/-- Однородная версия: `expand p` переводит степень `n` в степень `p * n`. -/
theorem isHomogeneous_expand {σ R : Type*} [CommSemiring R] {φ : MvPolynomial σ R} {n : ℕ}
    (h : φ.IsHomogeneous n) (p : ℕ) : (φ.expand p).IsHomogeneous (p * n) := by
  have h' : (φ.expand p).IsWeightedHomogeneous (1 : σ → ℕ) (p • n) :=
    isWeightedHomogeneous_expand (w := 1) h p
  simpa only [MvPolynomial.IsHomogeneous, smul_eq_mul] using h'

/-- ⭐ **Гомогенизация и `expand` коммутируют** (ключевая лемма телескопов Ш3):
`homogenize (expand_m p) (n·m) = expand_m (homogenize p n)` при `natDegree p ≤ n`. -/
theorem homogenize_expand_mul {R : Type*} [CommSemiring R] (p : R[X]) (m n : ℕ)
    (h : p.natDegree ≤ n) :
    Polynomial.homogenize (Polynomial.expand R m p) (n * m) =
      (Polynomial.homogenize p n).expand m := by
  apply Polynomial.homogenize_eq_of_isHomogeneous
  · rw [mul_comm]
    exact isHomogeneous_expand (Polynomial.isHomogeneous_homogenize p) m
  · rw [MvPolynomial.aeval_expand, Polynomial.aeval_homogenize_of_eq_one]
    · simp [← Polynomial.expand_aeval]
    · exact h
    · simp

-- ============================================================
-- §3. ТЕЛЕСКОПЫ: Φ_{np} И Φ_n (в форме p-лестницы)
-- ============================================================

/-- ⭐ Телескоп при `p ∣ n`: `Φ_{n·p}(X, Y) = Φ_n(X^p, Y^p)`
(гомогенизация `cyclotomic_expand_eq_cyclotomic`; случай «p-лестницы»). -/
theorem cyclotomic₂_mul_prime_of_dvd (R : Type*) [CommRing R] {n p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) :
    cyclotomic₂ (n * p) R = (cyclotomic₂ n R).expand p := by
  have hφ : (n * p).totient = n.totient * p := by
    rw [mul_comm n p, Nat.totient_mul_of_prime_of_dvd hp hpn, mul_comm]
  simp only [cyclotomic₂, hφ]
  rw [← Polynomial.cyclotomic_expand_eq_cyclotomic (R := R) hp hpn]
  exact homogenize_expand_mul (Polynomial.cyclotomic n R) p n.totient
    Polynomial.natDegree_cyclotomic_le

/-- Итерация телескопа при `p ∣ n`: `Φ_{n·p^k} = Φ_n(X^{p^k}, Y^{p^k})`. -/
theorem cyclotomic₂_mul_prime_pow_of_dvd (R : Type*) [CommRing R] {n p k : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) :
    cyclotomic₂ (n * p ^ k) R = (cyclotomic₂ n R).expand (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc,
      cyclotomic₂_mul_prime_of_dvd (R := R) (n := n * p ^ k) (p := p) hp
        (dvd_mul_of_dvd_left hpn (p ^ k)), ih,
      ← MvPolynomial.expand_mul (p := p) (q := p ^ k) (φ := cyclotomic₂ n R)]
    rw [show p * p ^ k = p ^ k * p from mul_comm p (p ^ k)]

/-- ⭐ Телескоп при `p ∤ n`: `Φ_{n·p}(X, Y) · Φ_n(X, Y) = Φ_n(X^p, Y^p)`
(гомогенизация `cyclotomic_expand_eq_cyclotomic_mul`). -/
theorem cyclotomic₂_mul_prime_mul_cyclotomic₂_of_not_dvd (R : Type*) [CommRing R] {n p : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n) :
    cyclotomic₂ (n * p) R * cyclotomic₂ n R = (cyclotomic₂ n R).expand p := by
  have hp0 : 0 < p := hp.pos
  have hφ : (n * p).totient = n.totient * (p - 1) := by
    rw [mul_comm n p, Nat.totient_mul_of_prime_of_not_dvd hp hpn, mul_comm]
  have harith : n.totient * (p - 1) + n.totient = n.totient * p := by
    calc n.totient * (p - 1) + n.totient
        = n.totient * (p - 1) + n.totient * 1 := by rw [mul_one]
      _ = n.totient * ((p - 1) + 1) := by rw [← mul_add]
      _ = n.totient * p := by
          congr 1
          omega
  simp only [cyclotomic₂, hφ]
  rw [← homogenize_expand_mul (Polynomial.cyclotomic n R) p n.totient
    Polynomial.natDegree_cyclotomic_le]
  rw [Polynomial.cyclotomic_expand_eq_cyclotomic_mul (R := R) hp hpn]
  rw [show n.totient * p = (n * p).totient + n.totient by rw [hφ]; exact harith.symm]
  rw [Polynomial.homogenize_mul (Polynomial.cyclotomic (n * p) R) (Polynomial.cyclotomic n R)
    (m := (n * p).totient) (n := n.totient)
    Polynomial.natDegree_cyclotomic_le Polynomial.natDegree_cyclotomic_le]
  rw [hφ]

/-- Итерация телескопа при `p ∤ n`:
`Φ_{n·p^{k+1}} · Φ_n(X^{p^k}, Y^{p^k}) = Φ_n(X^{p^{k+1}}, Y^{p^{k+1}})`. -/
theorem cyclotomic₂_mul_prime_pow_mul_of_not_dvd (R : Type*) [CommRing R] {n p k : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n) :
    cyclotomic₂ (n * p ^ (k + 1)) R * (cyclotomic₂ n R).expand (p ^ k) =
      (cyclotomic₂ n R).expand (p ^ (k + 1)) := by
  rw [pow_succ', ← mul_assoc,
    cyclotomic₂_mul_prime_pow_of_dvd (R := R) (n := n * p) (p := p) (k := k) hp
      (dvd_mul_left p n)]
  rw [← map_mul]
  rw [cyclotomic₂_mul_prime_mul_cyclotomic₂_of_not_dvd (R := R) (n := n) (p := p) hp hpn]
  rw [← MvPolynomial.expand_mul (p := p ^ k) (q := p) (φ := cyclotomic₂ n R)]
  rw [show p ^ k * p = p * p ^ k from mul_comm (p ^ k) p]

-- ============================================================
-- §4. СЛЕДСТВИЯ: 2-ЛЕСТНИЦА И МАЛЫЕ n
-- ============================================================

/-- `Φ_{2^{k+1}}(X, Y) = X^{2^k} + Y^{2^k}` — 2-лестница (индукция по телескопу
при `2 ∣ 2^k`). -/
theorem cyclotomic₂_two_pow_add_one (R : Type*) [CommRing R] (n : ℕ) :
    cyclotomic₂ (2 ^ (n + 1)) R = (X 0 : MvPolynomial (Fin 2) R) ^ 2 ^ n + X 1 ^ 2 ^ n := by
  induction n with
  | zero => simpa using cyclotomic₂_two R
  | succ n ih =>
    have h := cyclotomic₂_mul_prime_of_dvd (R := R) (n := 2 ^ (n + 1)) (p := 2) Nat.prime_two
      (dvd_pow_self 2 (Nat.succ_ne_zero n))
    rw [show 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 by rw [← pow_succ]]
    rw [h, ih]
    simp only [map_add, map_pow, MvPolynomial.expand_X, ← pow_mul]
    rw [show 2 * 2 ^ n = 2 ^ (n + 1) by rw [pow_succ']]

/-- `Φ_8(X, Y) = X⁴ + Y⁴` (телескоп при `2 ∣ 4`). -/
theorem cyclotomic₂_eight (R : Type*) [CommRing R] :
    cyclotomic₂ 8 R = (X 0 : MvPolynomial (Fin 2) R) ^ 4 + X 1 ^ 4 := by
  have h : cyclotomic₂ (4 * 2) R = (cyclotomic₂ 4 R).expand 2 :=
    cyclotomic₂_mul_prime_of_dvd (R := R) (n := 4) (p := 2) Nat.prime_two (by norm_num)
  rw [show (8 : ℕ) = 4 * 2 by norm_num, h, cyclotomic₂_four]
  simp only [map_add, map_pow, MvPolynomial.expand_X, ← pow_mul]

/-- `Φ_9(X, Y) = X⁶ + X³Y³ + Y⁶` (телескоп при `3 ∣ 3`). -/
theorem cyclotomic₂_nine (R : Type*) [CommRing R] :
    cyclotomic₂ 9 R = (X 0 : MvPolynomial (Fin 2) R) ^ 6 + X 0 ^ 3 * X 1 ^ 3 + X 1 ^ 6 := by
  have h : cyclotomic₂ (3 * 3) R = (cyclotomic₂ 3 R).expand 3 :=
    cyclotomic₂_mul_prime_of_dvd (R := R) (n := 3) (p := 3) Nat.prime_three (by norm_num)
  rw [show (9 : ℕ) = 3 * 3 by norm_num, h, cyclotomic₂_three]
  simp only [map_add, map_mul, map_pow, MvPolynomial.expand_X, ← pow_mul]

/-- `Φ_12(X, Y) = X⁴ − X²Y² + Y⁴` (телескоп при `2 ∣ 6`). -/
theorem cyclotomic₂_twelve (R : Type*) [CommRing R] :
    cyclotomic₂ 12 R = (X 0 : MvPolynomial (Fin 2) R) ^ 4 - X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 := by
  have h : cyclotomic₂ (6 * 2) R = (cyclotomic₂ 6 R).expand 2 :=
    cyclotomic₂_mul_prime_of_dvd (R := R) (n := 6) (p := 2) Nat.prime_two (by norm_num)
  rw [show (12 : ℕ) = 6 * 2 by norm_num, h, cyclotomic₂_six]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.expand_X, ← pow_mul]

/-- `Φ_10(X, Y) · Φ_5(X, Y) = X⁸ + X⁶Y² + X⁴Y⁴ + X²Y⁶ + Y⁸`
(телескоп при `2 ∤ 5`, «p-лестница» для простого `5`). -/
theorem cyclotomic₂_ten (R : Type*) [CommRing R] :
    cyclotomic₂ 10 R * cyclotomic₂ 5 R =
      (X 0 : MvPolynomial (Fin 2) R) ^ 8 + X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 4 * X 1 ^ 4
        + X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 8 := by
  have h : cyclotomic₂ (5 * 2) R * cyclotomic₂ 5 R = (cyclotomic₂ 5 R).expand 2 :=
    cyclotomic₂_mul_prime_mul_cyclotomic₂_of_not_dvd (R := R) (n := 5) (p := 2) Nat.prime_two
      (by norm_num)
  rw [show (10 : ℕ) = 5 * 2 by norm_num, h, cyclotomic₂_five]
  simp only [map_add, map_mul, map_pow, MvPolynomial.expand_X, ← pow_mul]

-- ============================================================
-- §5. ВИТРИНЫ (проверки ядром; norm_num/simp)
-- ============================================================

/-- Φ_8(2, 1) = 2⁴ + 1 = 17. -/
theorem demo_eight_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 8 ℤ) = 17 := by
  rw [cyclotomic₂_eight]
  simp only [map_add, map_pow, MvPolynomial.eval_X]
  norm_num

/-- Φ_8(3, 2) = 3⁴ + 2⁴ = 97. -/
theorem demo_eight_three_two :
    MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 8 ℤ) = 97 := by
  rw [cyclotomic₂_eight]
  simp only [map_add, map_pow, MvPolynomial.eval_X]
  norm_num

/-- Φ_9(2, 1) = 64 + 8 + 1 = 73. -/
theorem demo_nine_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 9 ℤ) = 73 := by
  rw [cyclotomic₂_nine]
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X]
  norm_num

/-- Φ_9(3, 2) = 729 + 216 + 64 = 1009. -/
theorem demo_nine_three_two :
    MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 9 ℤ) = 1009 := by
  rw [cyclotomic₂_nine]
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X]
  norm_num

/-- Φ_12(2, 1) = 16 − 4 + 1 = 13. -/
theorem demo_twelve_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 12 ℤ) = 13 := by
  rw [cyclotomic₂_twelve]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
  norm_num

/-- Φ_12(3, 2) = 81 − 36 + 16 = 61. -/
theorem demo_twelve_three_two :
    MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 12 ℤ) = 61 := by
  rw [cyclotomic₂_twelve]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
  norm_num

/-- Φ_16(2, 1) = 2⁸ + 1 = 257 (2-лестница при `k = 3`). -/
theorem demo_sixteen_two_one :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 16 ℤ) = 257 := by
  have h := cyclotomic₂_two_pow_add_one ℤ 3
  norm_num at h
  rw [h]
  simp only [map_add, map_pow, MvPolynomial.eval_X]
  norm_num

/-- Телескоп в действии: `Φ_10(2,1) · Φ_5(2,1) = Φ_5(4,1) = 341`. -/
theorem demo_ten_eval :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 10 ℤ) * 31 = 341 := by
  have h := congrArg (MvPolynomial.eval ![(2 : ℤ), 1]) (cyclotomic₂_ten ℤ)
  simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X, demo_five_two_one] at h
  norm_num at h
  exact h

/-- Старший коэффициент в действии: `Φ_12` — «моник» степени `φ(12)`. -/
theorem demo_leadingCoeff :
    (cyclotomic₂ 12 ℤ).coeff (Finsupp.single 0 (12 : ℕ).totient) = 1 :=
  coeff_cyclotomic₂_X0_pow 12 ℤ

/-- Полная степень в действии: `totalDegree Φ_12 = φ(12)`. -/
theorem demo_totalDegree : (cyclotomic₂ 12 ℤ).totalDegree = (12 : ℕ).totient :=
  totalDegree_cyclotomic₂ 12 ℤ

/-- Формула коэффициента в действии (при `k = φ(12)`): коэффициент совпадает
с `leadingCoeff` циклотомического, то есть с `1`. -/
theorem demo_coeff_leading :
    (cyclotomic₂ 12 ℤ).coeff
      (Finsupp.single 0 (12 : ℕ).totient + Finsupp.single 1 ((12 : ℕ).totient - (12 : ℕ).totient))
      = (Polynomial.cyclotomic 12 ℤ).coeff (12 : ℕ).totient :=
  coeff_cyclotomic₂ 12 (12 : ℕ).totient ℤ le_rfl

-- ============================================================
-- §6. ЧЕСТНЫЙ СТАТУС (комментарий)
-- ============================================================
--
-- Закрыто этой компонентой (продолжение слоя Ш1):
--   * `coeff_cyclotomic₂` — коэффициент при `X₀^k X₁^{φ(n)−k}`;
--   * `coeff_cyclotomic₂_X0_pow` — старший коэффициент `1` (для Ш4);
--   * `totalDegree_cyclotomic₂` — полная степень `φ(n)` (для Ш4);
--   * `isWeightedHomogeneous_expand` / `isHomogeneous_expand` — однородность
--     при `expand` (порт из draft-PR #28895 на текущий mathlib);
--   * `homogenize_expand_mul` — коммутация гомогенизации и `expand`;
--   * четыре телескопа: `Φ_{np} = expand_p Φ_n` (p ∣ n), итерация,
--     `Φ_{np}·Φ_n = expand_p Φ_n` (p ∤ n), итерация (для Ш3);
--   * следствия: `Φ_{2^{k+1}} = X^{2^k} + Y^{2^k}`, `Φ_8`, `Φ_9`, `Φ_12`, `Φ_10·Φ_5`;
--   * 11 витрин (числовые значения, телескоп, старший коэффициент, степень).
--
-- Не закрыто (следующие шаги ядра, см. `ath/docs/ZSIGMONDY_SERIES_REPORT.md`):
--   * Ш2 — мост к порядку: q простое, q ∤ xy, q ∤ n ⟹ (q ∣ Φ_n(x,y) ⟺ ord = n);
--   * Ш3 — показатели v_q(Φ_n) (телескоп + LTE; случаи q ∣ n, q = 2, q ∣ x ± y);
--   * Ш4 — оценки Φ_n(x,y) ≥ (x−y)^{φ(n)} и положительность;
--   * Ш5 — сборка противоречия Биркгофа–Вандивера и исключения; теорема Банга
--     (`BangStatement` пилота) эта компонента не утверждает.
--
-- Инженерные заметки: телескопы получены без перехода в ℤ — сразу через
-- `natDegree_cyclotomic_le` и `Polynomial.homogenize_expand_mul`; арифметика
-- суммарной степени `φ(n)*(p−1) + φ(n) = φ(n)*p` сделана вручную (calc),
-- так как `omega` не видит умножение переменных.

end ZsigmondyBang8
