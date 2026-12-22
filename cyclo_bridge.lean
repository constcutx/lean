import Mathlib
import ramanujan_dft

-- ============================================================
-- cyclo_bridge.lean — CYCLO-BRIDGE (план LEANIFY №61; агент CYCLO-BRIDGE).
-- namespace CycloBridge; БЕЗ sorry/axiom/native_decide.
--
-- ЦИКЛОТОМИЧЕСКИЙ МОСТ (тождество для сумм Рамануджана c_q):
--
--     G_q(X) := Σ_{n=1}^{q} c_q(n)·X^{n−1}
--             = Φ_q'(X) · ∏_{d | q, d < q} Φ_d(X)                       (BRIDGE)
--             = Φ_q'(X) · (X^q − 1)/Φ_q(X),                             (BRIDGE-rat)
--
-- где c_q — сумма Рамануджана (форма Клюйвера c_q(n) = Σ_{d | gcd(q,n)} d·μ(q/d),
-- определение `RamanujanDFT.cq` из ramanujan_dft.lean §4), Φ_q = cyclotomic q ℤ,
-- произведение — по СОБСТВЕННЫМ делителям q (d | q, d < q; при q = 1 пусто = 1).
--
-- Эквивалентная бесделительная (division-free) форма:
--     G_q(X)·Φ_q(X) = Φ_q'(X)·(X^q − 1).                                 (BRIDGE-mul)
--
-- Численная сверка (sympy, целочисленные полиномы, q ≤ 36): 0 расхождений —
--     см. ath/research/cyclo_bridge_check.py и ath/research/cyclo_bridge_report.md.
--
-- СТАТУС ЭТОЙ ВОЛНЫ:
--   * точные формулировки BRIDGE/BRIDGE-mul (defs `BridgeStatement`, `MulStatement`);
--   * эквивалентность BRIDGE ↔ BRIDGE-mul (`bridge_iff_mul`) — для всех q ≥ 1;
--   * коэффициентная лемма `coeff_rap`: coeff (G_q) j = c_q(j+1) (j+1 ≤ q);
--   * ПОЛНОЕ доказательство для всех ПРОСТЫХ q (`bridge_prime`, p — любое простое);
--   * витрины q = 1, 2, 7, 12, 13 (`showcase_*`), включая развёрнутый полином
--     `rap_12` и вычисления Φ_4, Φ_12;
--   * общий случай (все q) — §7 (открытый пункт; точный план доказательства).
-- ============================================================

open Polynomial Finset

namespace CycloBridge

noncomputable section

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Полином Рамануджана (левая часть моста):
`G_q(X) = Σ_{n=1}^{q} c_q(n)·X^{n−1}`, где `c_q(n)` — сумма Рамануджана
в форме Клюйвера (`RamanujanDFT.cq`). -/
noncomputable def rap (q : ℕ) : ℤ[X] :=
  ∑ n ∈ Finset.Icc 1 q, Polynomial.C (RamanujanDFT.cq q n) * Polynomial.X ^ (n - 1)

/-- Формулировка циклотомического моста (BRIDGE): `G_q = Φ_q'·∏_{d|q, d<q}Φ_d`. -/
def BridgeStatement (q : ℕ) : Prop :=
  rap q = Polynomial.derivative (Polynomial.cyclotomic q ℤ)
    * ∏ d ∈ q.properDivisors, Polynomial.cyclotomic d ℤ

/-- Бесделительная форма (BRIDGE-mul): `G_q·Φ_q = Φ_q'·(X^q − 1)`. -/
def MulStatement (q : ℕ) : Prop :=
  rap q * Polynomial.cyclotomic q ℤ
    = Polynomial.derivative (Polynomial.cyclotomic q ℤ) * (Polynomial.X ^ q - 1)

-- ============================================================
-- §2. КОЭФФИЦИЕНТЫ G_q
-- ============================================================

/-- Коэффициент при `X^j` полинома Рамануджана: `coeff (G_q) j = c_q(j+1)`,
если `j + 1 ≤ q`, и `0` иначе. -/
theorem coeff_rap (q j : ℕ) :
    (rap q).coeff j = if j + 1 ≤ q then RamanujanDFT.cq q (j + 1) else 0 := by
  rw [rap, Polynomial.finsetSum_coeff]
  have hterm : ∀ n ∈ Finset.Icc 1 q,
      (Polynomial.C (RamanujanDFT.cq q n) * Polynomial.X ^ (n - 1)).coeff j
        = if n = j + 1 then RamanujanDFT.cq q n else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : n = j + 1
    · subst h
      simp
    · have hne : j ≠ n - 1 := fun hc => h (by omega)
      rw [if_neg hne, if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hj : j + 1 ≤ q
  · rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, hj⟩), if_pos hj]
  · rw [if_neg (fun hmem => hj (Finset.mem_Icc.mp hmem).2), if_neg hj]

/-- Коэффициент при `X^j` геометрической суммы `1 + X + … + X^{p−1}`:
`1`, если `j < p`, и `0` иначе. -/
theorem coeff_geom_sum (p j : ℕ) :
    (∑ i ∈ Finset.range p, (Polynomial.X ^ i : ℤ[X])).coeff j
      = if j < p then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

-- ============================================================
-- §3. ПРОИЗВЕДЕНИЕ ПО СОБСТВЕННЫМ ДЕЛИТЕЛЯМ И ЭКВИВАЛЕНТНОСТЬ ФОРМ
-- ============================================================

/-- `(∏_{d | q, d < q} Φ_d) · Φ_q = X^q − 1` — произведение циклотомических по
собственным делителям, дополненное Φ_q (следствие `prod_cyclotomic_eq_X_pow_sub_one`
и `Nat.cons_self_properDivisors`). -/
theorem prod_properDivisors_mul_cyclotomic (q : ℕ) (hq : 0 < q) :
    (∏ d ∈ q.properDivisors, Polynomial.cyclotomic d ℤ) * Polynomial.cyclotomic q ℤ
      = Polynomial.X ^ q - 1 := by
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hq ℤ,
    ← Nat.cons_self_properDivisors hq.ne', Finset.prod_cons]
  ring

/-- Эквивалентность двух форм тождества (для `q ≥ 1`):
`G_q = Φ_q'·∏_{d<q}Φ_d`  ⟺  `G_q·Φ_q = Φ_q'·(X^q − 1)`.
(Перенос: `X^q − 1 = (∏_{d<q}Φ_d)·Φ_q`; сокращение на `Φ_q ≠ 0`.) -/
theorem bridge_iff_mul (q : ℕ) (hq : 0 < q) :
    BridgeStatement q ↔ MulStatement q := by
  have hM := prod_properDivisors_mul_cyclotomic q hq
  constructor
  · intro h
    rw [BridgeStatement] at h
    rw [MulStatement, h, ← hM, mul_assoc]
  · intro h
    rw [MulStatement] at h
    rw [BridgeStatement]
    have h2 : rap q * Polynomial.cyclotomic q ℤ
        = (Polynomial.derivative (Polynomial.cyclotomic q ℤ)
            * ∏ d ∈ q.properDivisors, Polynomial.cyclotomic d ℤ)
          * Polynomial.cyclotomic q ℤ := by
      rw [h, ← hM, mul_assoc]
    exact mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero q ℤ) h2

-- ============================================================
-- §4. СЛУЧАЙ ПРОСТОГО q
-- ============================================================

/-- Суммы Рамануджана для простого `p`: `c_p(n) = p − 1` при `p | n` и `−1` иначе.
(Из `cq`-формы: делители `gcd(p,n)` — это `1` либо `{1,p}`; `μ p = −1`, `μ 1 = 1`.) -/
theorem cq_prime_apply (p n : ℕ) (hp : p.Prime) :
    RamanujanDFT.cq p n = if p ∣ n then (p : ℤ) - 1 else -1 := by
  unfold RamanujanDFT.cq
  have hp2 : 2 ≤ p := hp.two_le
  by_cases h : p ∣ n
  · rw [Nat.gcd_eq_left h, hp.divisors,
      Finset.sum_insert (by simp [Finset.mem_singleton, hp.ne_one.symm]),
      Finset.sum_singleton, Nat.div_one, Nat.div_self hp.pos,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      if_pos h]
    ring
  · rw [Nat.coprime_iff_gcd_eq_one.mp ((hp.coprime_iff_not_dvd).2 h), Nat.divisors_one,
      Finset.sum_singleton, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp,
      if_neg h]
    norm_num

/-- Случай простого `q`: полное доказательство моста для `q = p` простого.
`G_p(X) = (p−1)X^{p−1} − (1 + X + … + X^{p−2}) = Φ_p'(X)·Φ_1(X)`, поскольку
`properDivisors p = {1}` и (`cyclotomic_prime_mul_X_sub_one` после дифференцирования)
`Φ_p'·(X − 1) = pX^{p−1} − Φ_p = pX^{p−1} − (1 + X + … + X^{p−1})`. -/
theorem bridge_prime (p : ℕ) (hp : p.Prime) : BridgeStatement p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hproper : p.properDivisors = {1} := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, hlt⟩
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · exact h
      · omega
    · rintro rfl
      exact ⟨one_dvd p, hp.one_lt⟩
  rw [BridgeStatement, hproper, Finset.prod_singleton, Polynomial.cyclotomic_one]
  -- hder: Φ_p'·(X − 1) = C p · X^{p−1} − Φ_p  (из производной X^p − 1 = Φ_p·(X−1))
  have hder : Polynomial.derivative (Polynomial.cyclotomic p ℤ) * (Polynomial.X - 1)
      = Polynomial.C (p : ℤ) * Polynomial.X ^ (p - 1) - Polynomial.cyclotomic p ℤ := by
    have h1 := congrArg Polynomial.derivative
      (Polynomial.cyclotomic_prime_mul_X_sub_one ℤ p)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_X_pow, sub_zero, mul_one] at h1
    linear_combination h1
  rw [hder]
  apply Polynomial.ext
  intro j
  rw [coeff_rap, cq_prime_apply p (j + 1) hp, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.cyclotomic_prime ℤ p, coeff_geom_sum]
  rcases lt_trichotomy j (p - 1) with hlt | heq | hgt
  · have hj1 : j + 1 ≤ p := by omega
    have hndvd : ¬ p ∣ j + 1 := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hjne : j ≠ p - 1 := by omega
    have hjp : j < p := by omega
    rw [if_pos hj1, if_neg hndvd, if_neg hjne, if_pos hjp]
    ring
  · subst heq
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1, if_pos (le_refl p), if_pos (dvd_refl p), if_pos rfl,
      if_pos (by omega : p - 1 < p)]
    ring
  · have hj1 : ¬ j + 1 ≤ p := by omega
    have hjne : j ≠ p - 1 := by omega
    have hjp : ¬ j < p := by omega
    rw [if_neg hj1, if_neg hjne, if_neg hjp]
    ring

-- ============================================================
-- §5. ЗНАЧЕНИЯ ЦИКЛОТОМИЧЕСКИХ ПОЛИНОМОВ Φ_4, Φ_12
-- ============================================================

/-- `Φ_4 = X^2 + 1` (формула `cyclotomic_prime_pow_eq_geom_sum` при p = 2, n = 1). -/
theorem cyclotomic_four : Polynomial.cyclotomic 4 ℤ = Polynomial.X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1)
    Nat.prime_two
  rw [show (2 : ℕ) ^ (1 + 1) = 4 by norm_num] at h
  rw [h]
  rw [show (2 : ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one]
  rw [show (2 : ℕ) ^ 1 = 2 by norm_num]
  ring

/-- `Φ_12 = X^4 − X^2 + 1` (характеризация `eq_cyclotomic_iff`:
`(X^4 − X^2 + 1)·∏_{d|12, d<12}Φ_d = X^12 − 1`). -/
theorem cyclotomic_12 :
    Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1 = Polynomial.cyclotomic 12 ℤ := by
  refine (Polynomial.eq_cyclotomic_iff (R := ℤ) (n := 12) (by norm_num) _).mpr ?_
  rw [show (12 : ℕ).properDivisors = {1, 2, 3, 4, 6} by decide,
    Finset.prod_insert (show (1 : ℕ) ∉ ({2, 3, 4, 6} : Finset ℕ) by decide),
    Finset.prod_insert (show (2 : ℕ) ∉ ({3, 4, 6} : Finset ℕ) by decide),
    Finset.prod_insert (show (3 : ℕ) ∉ ({4, 6} : Finset ℕ) by decide),
    Finset.prod_insert (show (4 : ℕ) ∉ ({6} : Finset ℕ) by decide),
    Finset.prod_singleton, Polynomial.cyclotomic_one, Polynomial.cyclotomic_two,
    Polynomial.cyclotomic_three, Polynomial.cyclotomic_six, cyclotomic_four]
  ring

-- ============================================================
-- §6. ВИТРИНЫ q = 1, 2, 7, 12, 13
-- ============================================================

-- --- 6.1. Значения функции Мёбиуса (для численных витрин) ---

theorem moebius_one : ArithmeticFunction.moebius 1 = 1 :=
  ArithmeticFunction.moebius_apply_one

theorem moebius_two : ArithmeticFunction.moebius 2 = -1 :=
  ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem moebius_three : ArithmeticFunction.moebius 3 = -1 :=
  ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.moebius_apply_prime_pow (by norm_num : Nat.Prime 2)
      (by norm_num : (2 : ℕ) ≠ 0)]
  norm_num

theorem moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (by norm_num : Nat.Coprime 2 3)
  rw [show (6 : ℕ) = 2 * 3 by norm_num, h, moebius_two, moebius_three]
  norm_num

theorem moebius_twelve : ArithmeticFunction.moebius 12 = 0 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (by norm_num : Nat.Coprime 4 3)
  rw [show (12 : ℕ) = 4 * 3 by norm_num, h, moebius_four, moebius_three]
  norm_num

-- --- 6.2. Раскрытие сумм по делителям малых чисел ---

theorem sum_divisors_one (f : ℕ → ℤ) : (∑ d ∈ (1 : ℕ).divisors, f d) = f 1 := by
  rw [Nat.divisors_one, Finset.sum_singleton]

theorem sum_divisors_two (f : ℕ → ℤ) :
    (∑ d ∈ (2 : ℕ).divisors, f d) = f 1 + f 2 := by
  rw [show (2 : ℕ).divisors = {1, 2} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide),
    Finset.sum_singleton]

theorem sum_divisors_three (f : ℕ → ℤ) :
    (∑ d ∈ (3 : ℕ).divisors, f d) = f 1 + f 3 := by
  rw [show (3 : ℕ).divisors = {1, 3} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({3} : Finset ℕ) by decide),
    Finset.sum_singleton]

theorem sum_divisors_four (f : ℕ → ℤ) :
    (∑ d ∈ (4 : ℕ).divisors, f d) = f 1 + f 2 + f 4 := by
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2, 4} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({4} : Finset ℕ) by decide),
    Finset.sum_singleton]
  ring

theorem sum_divisors_six (f : ℕ → ℤ) :
    (∑ d ∈ (6 : ℕ).divisors, f d) = f 1 + f 2 + f 3 + f 6 := by
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({3, 6} : Finset ℕ) by decide),
    Finset.sum_insert (show (3 : ℕ) ∉ ({6} : Finset ℕ) by decide),
    Finset.sum_singleton]
  ring

theorem sum_divisors_twelve (f : ℕ → ℤ) :
    (∑ d ∈ (12 : ℕ).divisors, f d) = f 1 + f 2 + f 3 + f 4 + f 6 + f 12 := by
  rw [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3, 4, 6, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({3, 4, 6, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (3 : ℕ) ∉ ({4, 6, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (4 : ℕ) ∉ ({6, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (6 : ℕ) ∉ ({12} : Finset ℕ) by decide),
    Finset.sum_singleton]
  ring

-- --- 6.3. Значения c_q(n) для витрин ---

theorem cq_1_1 : RamanujanDFT.cq 1 1 = 1 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 1 1 = 1 by norm_num, sum_divisors_one]
  norm_num [moebius_one]

theorem cq_2_1 : RamanujanDFT.cq 2 1 = -1 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 2 1 = 1 by norm_num, sum_divisors_one]
  norm_num [moebius_two]

theorem cq_2_2 : RamanujanDFT.cq 2 2 = 1 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 2 2 = 2 by norm_num, sum_divisors_two]
  norm_num [moebius_two, moebius_one]

theorem cq_12_1 : RamanujanDFT.cq 12 1 = 0 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 1 = 1 by norm_num, sum_divisors_one]
  norm_num [moebius_twelve]

theorem cq_12_2 : RamanujanDFT.cq 12 2 = 2 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 2 = 2 by norm_num, sum_divisors_two]
  norm_num [moebius_twelve, moebius_six]

theorem cq_12_3 : RamanujanDFT.cq 12 3 = 0 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 3 = 3 by norm_num, sum_divisors_three]
  norm_num [moebius_twelve, moebius_four]

theorem cq_12_4 : RamanujanDFT.cq 12 4 = -2 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 4 = 4 by norm_num, sum_divisors_four]
  norm_num [moebius_twelve, moebius_six, moebius_three]

theorem cq_12_5 : RamanujanDFT.cq 12 5 = 0 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 5 = 1 by norm_num, sum_divisors_one]
  norm_num [moebius_twelve]

theorem cq_12_6 : RamanujanDFT.cq 12 6 = -4 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 6 = 6 by norm_num, sum_divisors_six]
  norm_num [moebius_twelve, moebius_six, moebius_four, moebius_two]

theorem cq_12_7 : RamanujanDFT.cq 12 7 = 0 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 7 = 1 by norm_num, sum_divisors_one]
  norm_num [moebius_twelve]

theorem cq_12_8 : RamanujanDFT.cq 12 8 = -2 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 8 = 4 by norm_num, sum_divisors_four]
  norm_num [moebius_twelve, moebius_six, moebius_three]

theorem cq_12_9 : RamanujanDFT.cq 12 9 = 0 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 9 = 3 by norm_num, sum_divisors_three]
  norm_num [moebius_twelve, moebius_four]

theorem cq_12_10 : RamanujanDFT.cq 12 10 = 2 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 10 = 2 by norm_num, sum_divisors_two]
  norm_num [moebius_twelve, moebius_six]

theorem cq_12_11 : RamanujanDFT.cq 12 11 = 0 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 11 = 1 by norm_num, sum_divisors_one]
  norm_num [moebius_twelve]

theorem cq_12_12 : RamanujanDFT.cq 12 12 = 4 := by
  unfold RamanujanDFT.cq
  rw [show Nat.gcd 12 12 = 12 by norm_num, sum_divisors_twelve]
  norm_num [moebius_twelve, moebius_six, moebius_four, moebius_three, moebius_two,
    moebius_one]

-- --- 6.4. Витрины ---

/-- Витрина q = 1: `G_1 = 1 = Φ_1'` (произведение по собственным делителям пусто). -/
theorem showcase_1 : BridgeStatement 1 := by
  rw [BridgeStatement, show (1 : ℕ).properDivisors = ∅ by decide, Finset.prod_empty,
    Polynomial.cyclotomic_one, mul_one]
  have hdr : Polynomial.derivative (Polynomial.X - 1 : ℤ[X]) = 1 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]
  rw [hdr, rap, show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
    cq_1_1]
  norm_num

/-- Витрина q = 2: `G_2 = X − 1 = Φ_2'·Φ_1`. -/
theorem showcase_2 : BridgeStatement 2 := by
  rw [BridgeStatement, show (2 : ℕ).properDivisors = {1} by decide, Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two]
  have hdr : Polynomial.derivative (Polynomial.X + 1 : ℤ[X]) = 1 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
  rw [hdr, one_mul, rap, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton,
    cq_2_1, cq_2_2]
  norm_num
  try ring

/-- Витрина q = 7: мост (частный случай `bridge_prime`, p = 7). -/
theorem showcase_7 : BridgeStatement 7 := bridge_prime 7 (by norm_num)

/-- Витрина q = 7 в бесделительной форме (через эквивалентность `bridge_iff_mul`). -/
theorem showcase_7_mul : MulStatement 7 := (bridge_iff_mul 7 (by norm_num)).1 showcase_7

/-- Витрина q = 12: `G_12 = 4X^11 + 2X^9 − 2X^7 − 4X^5 − 2X^3 + 2X` (развёрнутая форма). -/
theorem rap_12 : rap 12
    = 4 * Polynomial.X ^ 11 + 2 * Polynomial.X ^ 9 - 2 * Polynomial.X ^ 7
      - 4 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 3 + 2 * Polynomial.X := by
  rw [rap, show Finset.Icc 1 12
      = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (3 : ℕ) ∉ ({4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (4 : ℕ) ∉ ({5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (5 : ℕ) ∉ ({6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (6 : ℕ) ∉ ({7, 8, 9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (7 : ℕ) ∉ ({8, 9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (8 : ℕ) ∉ ({9, 10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (9 : ℕ) ∉ ({10, 11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (10 : ℕ) ∉ ({11, 12} : Finset ℕ) by decide),
    Finset.sum_insert (show (11 : ℕ) ∉ ({12} : Finset ℕ) by decide),
    Finset.sum_singleton,
    cq_12_1, cq_12_2, cq_12_3, cq_12_4, cq_12_5, cq_12_6, cq_12_7, cq_12_8, cq_12_9,
    cq_12_10, cq_12_11, cq_12_12]
  norm_num
  ring

/-- Производная `Φ_12' = 4X^3 − 2X`. -/
theorem derivative_cyclotomic_12 :
    Polynomial.derivative (Polynomial.cyclotomic 12 ℤ)
      = 4 * Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [← cyclotomic_12]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_X_pow]
  norm_num
  try ring

/-- Разложение `∏_{d|12, d<12} Φ_d = (X−1)(X+1)(X^2+X+1)(X^2+1)(X^2−X+1)`. -/
theorem prod_properDivisors_12 :
    (∏ d ∈ ({1, 2, 3, 4, 6} : Finset ℕ), Polynomial.cyclotomic d ℤ)
      = (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1)
        * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 - Polynomial.X + 1) := by
  rw [Finset.prod_insert (show (1 : ℕ) ∉ ({2, 3, 4, 6} : Finset ℕ) by decide),
    Finset.prod_insert (show (2 : ℕ) ∉ ({3, 4, 6} : Finset ℕ) by decide),
    Finset.prod_insert (show (3 : ℕ) ∉ ({4, 6} : Finset ℕ) by decide),
    Finset.prod_insert (show (4 : ℕ) ∉ ({6} : Finset ℕ) by decide),
    Finset.prod_singleton, Polynomial.cyclotomic_one, Polynomial.cyclotomic_two,
    Polynomial.cyclotomic_three, Polynomial.cyclotomic_six, cyclotomic_four]
  ring

/-- Витрина q = 12: `G_12 = Φ_12'·∏_{d|12, d<12}Φ_d` (полное развёрнутое вычисление). -/
theorem showcase_12 : BridgeStatement 12 := by
  rw [BridgeStatement, show (12 : ℕ).properDivisors = {1, 2, 3, 4, 6} by decide,
    derivative_cyclotomic_12, prod_properDivisors_12, rap_12]
  ring

/-- Витрина q = 13: мост (частный случай `bridge_prime`, p = 13). -/
theorem showcase_13 : BridgeStatement 13 := bridge_prime 13 (by norm_num)

-- ============================================================
-- §7. ОБЩИЙ СЛУЧАЙ: ЧТО ОСТАЛОСЬ (открытый пункт, без sorry)
-- ============================================================
--
-- Полная формализация `BridgeStatement q` для ВСЕХ q (включая составные) требует
-- тождества коэффициентов, эквивалентного (см. вывод в отчёте §4):
--
--   (DIV)  G_q(X) = Σ_{d | q} μ(q/d)·d·X^{d−1}·(X^q − 1)/(X^d − 1)
--
-- (чисто делительная перегруппировка: c_q(n) = Σ_{d | gcd(q,n)} d·μ(q/d),
--  Σ_{n ≤ q, d|n} X^{n−1} = X^{d−1}(X^q−1)/(X^d−1)),
-- плюс логарифмическая производная произведения Мёбиуса:
--
--   (LOG)  Φ_q' = Σ_{d | q} μ(q/d)·d·X^{d−1}·Φ_q/(X^d − 1)   (в ℚ(X)),
--
-- из которой (DIV) немедленно даёт мост: Φ_q'M_q = (X^q−1)·(LOG) = G_q.
-- Два пути формализации (LOG):
--  (a) ℂ-путь: Φ_q(X) = ∏_{ρ ∈ primitiveRoots q ℂ}(X − C ρ)
--      (`cyclotomic_eq_prod_X_sub_primitiveRoots`), и для `L_ρ = Σ_{n=1}^q C(ρ^n)X^{n−1}`
--      выполнено `(X − C ρ⁻¹)·L_ρ = X^q − 1` (телескоп);
--      тогда `Σ_ρ L_ρ·Φ_q = Σ_ρ (X^q−1)·E_{ρ⁻¹} = (X^q−1)·Φ_q'`
--      (`derivative_prod_finset`), и остаётся отождествить коэффициенты
--      `c_q(n) = Σ_{ρ ∈ primitiveRoots q ℂ} ρ^n` (сумма по примитивным корням,
--      через `nthRoots_one_eq_biUnion_primitiveRoots` + обращение Мёбиуса
--      `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq` и `geom_sum_mul`);
--  (b) ℤ-путь: произведение Мёбиуса `Φ_q·B = A` (A/B — произведения (X^d − 1)
--      по знаку μ(q/d)) — из `cyclotomic_eq_prod_X_pow_sub_one_pow_moebius` в `RatFunc ℤ`;
--      далее правило производной частного даёт (LOG) без анализа.
-- Численная сверка DIV и LOG для q ≤ 36 — в cyclo_bridge_check.py (0 расхождений).

end

end CycloBridge
