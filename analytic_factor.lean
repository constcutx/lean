import analytic_ground
import analytic_L

/-! Сборка (проект ath/lean; нужны olean'ы E-A/E-B в ath/lean, уже собраны):
```
lake env lean -R . -o analytic_ground.olean analytic_ground.lean
lake env lean -R . -o analytic_L.olean analytic_L.lean
LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . analytic_factor.lean
```
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-!
# analytic_factor.lean — блок E-A/W-D: ФАКТОРИЗАЦИЯ ζ_{K11}(s) = ζ(s)·L(s,χ₁₁) на Re s > 1
(namespace `AnalyticFactor`; цель `AnalyticL.zetaFactorGoal`, W-D2/W-D3)

## РАЗВЕДКА: как дзета Дедекинда связана с LSeries/коэффициентами (ответ)

Mathlib определяет **дзету Дедекинда прямо как L-ряд по числу идеалов**:
  `NumberField/DedekindZeta.lean:49`:  `dedekindZeta K s = LSeries (fun n ↦
     Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s`,
т.е. a_n(ζ_K) = #{целые идеалы 𝓞 K нормы n}. Отдельной теоремы «dedekindZeta = LSeries»
в mathlib НЕТ — это определение. Готового разложения ζ_K на L-функции Дирихле в mathlib
ТОЖЕ НЕТ (единственные ζ-связки: `LSeries_one_eq_riemannZeta` /
`ArithmeticFunction.LSeries_zeta_eq_riemannZeta` для ζ Римана и
`DirichletCharacter.LFunction_eq_LSeries` для L(χ,s) на Re s > 1).

## Аналитическая редукция (ДОКАЗАНА здесь, §3)

Если коэффициенты совпадают: a_n(ζ_K11) = Σ_{d|n} χ₁₁(d) (т.е. a = 1 ⍟ χ₁₁ — свёртка
Дирихле), то равенство функций на Re s > 1 получается МЕХАНИЧЕСКИ:
  ζ_K11(s) = LSeries a = LSeries (1 ⍟ χ₁₁) = LSeries 1 · LSeries χ₁₁ = ζ(s)·L(s,χ₁₁),
где * `LSeries_congr` (коэффициенты), * `LSeries_convolution'` (L-ряд свёртки = произведение
L-рядов; суммируемость при Re s > 1: `LSeriesSummable_one_iff`,
`DirichletCharacter.LSeriesSummable_of_one_lt_re`), * `LSeries_one_eq_riemannZeta`,
`DirichletCharacter.LFunction_eq_LSeries` (связки с ζ и L).

## Коэффициентная лемма (цель W-D2/E-A; формулировки и редукции в §4)

a_n = Σ_{d|n} χ₁₁(d) — чисто арифметическое утверждение (Kummer–Dedekind классификация
простых над q: расщепляется/инертен/разветвлён ⟺ χ(q)=1/−1/0). Доказаны: (а) сведение
общей a_n-леммы к локальным факторам простых степеней: a_{q^k} = 1+χ(q)+…+χ(q)^k
(`localFactor_K11_of_coeffIdentity`, ровно геометрическая форма через
`Nat.sum_divisors_prime_pow` — делители q^k суть q^0,…,q^k); (б) значения χ₁₁:
(2/11)=−1, (3/11)=1, (5/11)=1, (7/11)=−1 (критерий Эйлера: q^5 mod 11), χ₁₁(11)=0 —
W-D1-таблица: 2,7 инертны; 3,5 расщепляются; 11 разветвлён; (в) БЕЗУСЛОВНО a₁(K11) = 1
и n = 1-случай коэффициентной леммы (`Ideal.absNorm_eq_one_iff`: единственный идеал
нормы 1 — единичный). Полное доказательство через идеалы — открытая цель (план: W-D1
для каждого q через `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` +
`inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply`, мультипликативность a_n —
единственность разложения идеала на простые).

## Итоговая сборка (§7)

`zetaK11_eq_riemannZeta_mul_LFunction_of_coeff` — ζ_K11(s) = ζ(s)·L(s,χ₁₁) при Re s > 1
из hcoeff (W-D3: гипотеза — только коэффициентное тождество); инстанциация в цель
`zetaFactorGoal_K11_of_coeff` (`AnalyticL.zetaFactorGoal 11 K11`; E-B(а)/E-A; гипотеза
discr K11 = −11 доказана в analytic_ground: `AnalyticGround.discr_K11`).
-/

noncomputable section

open scoped BigOperators
open scoped LSeries.notation
open scoped Polynomial NumberField
open Complex
open AnalyticGround

namespace AnalyticFactor

/-- p = 11 простое (для `AnalyticL.chi_p 11`; в mathlib нет готового инстанса). -/
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- =====================================================================
-- §1. Коэффициенты: a_n(K) = #{целые идеалы нормы n}, ζ_K = LSeries a
-- =====================================================================

/-- a_n(K) = число целых идеалов 𝓞 K нормы n (Nat.card; 0, если таких нет). -/
def aK (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- ℂ-значный коэффициент дзеты Дедекинда: ↑a_n(K). -/
def zetaCoeff (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  (aK K n : ℂ)

/-- χ_p(n) как функция ℕ → ℂ: n ↦ χ_p(n mod p) (χ_p(d) = 0 при p | d). -/
def chiNat (p : ℕ) [Fact p.Prime] (n : ℕ) : ℂ :=
  AnalyticL.chi_p p (n : ZMod p)

/-- коэффициент ζ(s)·L(s,χ_p): свёртка Дирихле 1 ⍟ χ_p, (1⍟χ)(n) = Σ_{d | n} χ(d). -/
def dirichletConv (p : ℕ) [Fact p.Prime] : ℕ → ℂ :=
  (1 : ℕ → ℂ) ⍟ chiNat p

/-- дзета Дедекинда — LSeries коэффициентов a_n (это определение mathlib,
DedekindZeta.lean:49). -/
lemma dedekindZeta_eq_LSeries_zetaCoeff (K : Type*) [Field K] [NumberField K] :
    NumberField.dedekindZeta K = LSeries (zetaCoeff K) := by
  rfl

/-- (1 ⍟ χ)(n) = Σ_{q ∈ divisorsAntidiagonal n} χ(q.2). -/
lemma dirichletConv_apply (p : ℕ) [Fact p.Prime] (n : ℕ) :
    dirichletConv p n = ∑ q ∈ n.divisorsAntidiagonal, chiNat p q.2 := by
  unfold dirichletConv
  rw [LSeries.convolution_def]
  simp

/-- свёртка 1 ⍟ χ есть сумма по делителям: (1⍟χ)(n) = Σ_{d | n} χ(d)
(переиндексация divisorsAntidiagonal → divisors, `Nat.sum_divisorsAntidiagonal'`). -/
lemma dirichletConv_eq_divisorSum (p : ℕ) [Fact p.Prime] (n : ℕ) :
    dirichletConv p n = ∑ d ∈ n.divisors, chiNat p d := by
  rw [dirichletConv_apply]
  simpa using (Nat.sum_divisorsAntidiagonal' (M := ℂ) (fun a b => chiNat p b) (n := n))

-- =====================================================================
-- §2. Значения χ₁₁ на первых простых (Лежандр, критерий Эйлера; W-D1-таблица)
-- =====================================================================

/-- критерий Эйлера: (a/11) = −1, если a^5 ≡ −1 (mod 11). -/
lemma legendreSym_11_neg_one_of_pow {a : ℕ} (ha : (a : ZMod 11) ≠ 0)
    (hpow : (a : ZMod 11) ^ 5 = (-1 : ZMod 11)) : legendreSym 11 (a : ℤ) = -1 := by
  have hc : ((legendreSym 11 (a : ℤ) : ℤ) : ZMod 11) = (a : ZMod 11) ^ (11 / 2) :=
    legendreSym.eq_pow (p := 11) (a := (a : ℤ))
  rw [show 11 / 2 = 5 by norm_num, hpow] at hc
  rcases legendreSym.eq_one_or_neg_one (p := 11) (a := (a : ℤ)) ha with h1 | hm1
  · rw [h1] at hc
    norm_num at hc
    exact False.elim ((by decide : (1 : ZMod 11) ≠ (-1 : ZMod 11)) hc)
  · exact hm1

/-- критерий Эйлера: (a/11) = +1, если a^5 ≡ 1 (mod 11), a ≠ 0. -/
lemma legendreSym_11_one_of_pow {a : ℕ} (ha : (a : ZMod 11) ≠ 0)
    (hpow : (a : ZMod 11) ^ 5 = (1 : ZMod 11)) : legendreSym 11 (a : ℤ) = 1 := by
  have hc : ((legendreSym 11 (a : ℤ) : ℤ) : ZMod 11) = (a : ZMod 11) ^ (11 / 2) :=
    legendreSym.eq_pow (p := 11) (a := (a : ℤ))
  rw [show 11 / 2 = 5 by norm_num, hpow] at hc
  rcases legendreSym.eq_one_or_neg_one (p := 11) (a := (a : ℤ)) ha with h1 | hm1
  · exact h1
  · rw [hm1] at hc
    norm_num at hc
    exact False.elim ((by decide : (1 : ZMod 11) ≠ (-1 : ZMod 11)) hc.symm)

/-- (2/11) = −1: 2^5 = 32 ≡ −1 (mod 11) — 2 невычет по модулю 11 (2 инертен в K11). -/
lemma legendreSym_11_two : legendreSym 11 (2 : ℤ) = -1 :=
  legendreSym_11_neg_one_of_pow (a := 2) (by decide) (by decide)

/-- (3/11) = +1: 3^5 = 243 ≡ 1 (mod 11) — 3 вычет (5² ≡ 3; 3 расщепляется в K11). -/
lemma legendreSym_11_three : legendreSym 11 (3 : ℤ) = 1 :=
  legendreSym_11_one_of_pow (a := 3) (by decide) (by decide)

/-- (5/11) = +1: 5^5 = 3125 ≡ 1 (mod 11) — 5 вычет (4² ≡ 5; расщепляется). -/
lemma legendreSym_11_five : legendreSym 11 (5 : ℤ) = 1 :=
  legendreSym_11_one_of_pow (a := 5) (by decide) (by decide)

/-- (7/11) = −1: 7^5 = 16807 ≡ −1 (mod 11) — 7 невычет (7 инертен в K11). -/
lemma legendreSym_11_seven : legendreSym 11 (7 : ℤ) = -1 :=
  legendreSym_11_neg_one_of_pow (a := 7) (by decide) (by decide)

/-- χ_p(a) = (a/p) (Лежандр) для натуральных a (мост χ ↔ Legendre-символ). -/
lemma chiNat_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ℕ) :
    chiNat p a = (legendreSym p (a : ℤ) : ℂ) := by
  unfold chiNat
  rw [AnalyticL.chi_p_apply]
  change (quadraticChar (ZMod p) (a : ZMod p) : ℂ) =
    (quadraticChar (ZMod p) ((a : ℤ) : ZMod p) : ℂ)
  congr 1
  rw [Int.cast_natCast]

/-- χ₁₁(2) = −1. -/
lemma chiNat11_two : chiNat 11 2 = (-1 : ℂ) := by
  calc
    chiNat 11 2 = (legendreSym 11 ((2 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 11) (a := 2)
    _ = (-1 : ℂ) := by
      norm_num [legendreSym_11_two]

/-- χ₁₁(3) = +1. -/
lemma chiNat11_three : chiNat 11 3 = (1 : ℂ) := by
  calc
    chiNat 11 3 = (legendreSym 11 ((3 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 11) (a := 3)
    _ = (1 : ℂ) := by
      norm_num [legendreSym_11_three]

/-- χ₁₁(5) = +1. -/
lemma chiNat11_five : chiNat 11 5 = (1 : ℂ) := by
  calc
    chiNat 11 5 = (legendreSym 11 ((5 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 11) (a := 5)
    _ = (1 : ℂ) := by
      norm_num [legendreSym_11_five]

/-- χ₁₁(7) = −1. -/
lemma chiNat11_seven : chiNat 11 7 = (-1 : ℂ) := by
  calc
    chiNat 11 7 = (legendreSym 11 ((7 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 11) (a := 7)
    _ = (-1 : ℂ) := by
      norm_num [legendreSym_11_seven]

/-- χ₁₁(11) = 0 (11 ≡ 0 mod 11; χ обнуляется на нуле). -/
lemma chiNat11_eleven : chiNat 11 11 = (0 : ℂ) := by
  unfold chiNat
  rw [AnalyticL.chi_p_apply]
  have h0 : ((11 : ℕ) : ZMod 11) = 0 := by decide
  rw [h0]
  simp

/-- мультипликативность: χ(n^k) = χ(n)^k (χ — гомоморфизм моноидов). -/
lemma chiNat_pow (p : ℕ) [Fact p.Prime] (n : ℕ) (k : ℕ) :
    chiNat p (n ^ k) = (chiNat p n) ^ k := by
  unfold chiNat
  rw [Nat.cast_pow]
  exact map_pow (AnalyticL.chi_p p) (n : ZMod p) k

-- =====================================================================
-- §3. АНАЛИТИЧЕСКАЯ СБОРКА: совпадение коэффициентов ⟹ ζ_K = ζ·L(χ_p) на Re s > 1
-- =====================================================================

/-- Аналитическая часть W-D3 (общая по p и K): если a_n(ζ_K) = (1⍟χ_p)(n) для всех
n ≠ 0, то ζ_K(s) = ζ(s)·L(s,χ_p) при Re s > 1 (свёртка L-рядов + связки с ζ и L). -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff
    {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (hcoeff : ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K n = dirichletConv p n)
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s := by
  rw [dedekindZeta_eq_LSeries_zetaCoeff]
  calc
    LSeries (zetaCoeff K) s = LSeries (dirichletConv p) s := by
      refine LSeries_congr ?_ s
      intro n hn
      exact hcoeff hn
    _ = LSeries (1 : ℕ → ℂ) s * LSeries (chiNat p) s := by
      refine LSeries_convolution' ?_ ?_
      · exact (LSeriesSummable_one_iff).mpr hs
      · rw [show chiNat p = fun n : ℕ => (AnalyticL.chi_p p (n : ZMod p) : ℂ) by
          funext n
          rfl]
        exact (DirichletCharacter.LSeriesSummable_of_one_lt_re (AnalyticL.chi_p p) hs)
    _ = riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s := by
      have hz : LSeries (1 : ℕ → ℂ) s = riemannZeta s := LSeries_one_eq_riemannZeta hs
      have hL : LSeries (chiNat p) s = DirichletCharacter.LFunction (AnalyticL.chi_p p) s := by
        rw [show chiNat p = fun n : ℕ => (AnalyticL.chi_p p (n : ZMod p) : ℂ) by
          funext n
          rfl]
        exact (DirichletCharacter.LFunction_eq_LSeries (AnalyticL.chi_p p) hs).symm
      rw [hz, hL]

/-- КОНКРЕТИЗАЦИЯ p = 11, K = K11 (цель W-D3 для K11). -/
theorem zetaK11_eq_riemannZeta_mul_LFunction_of_coeff
    (hcoeff : ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K11 n = dirichletConv 11 n)
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K11 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s :=
  dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff (p := 11) (K := K11) hcoeff hs

/-- инстанциация формулировки-цели `AnalyticL.zetaFactorGoal` (E-B(а)/E-A) для p = 11,
K = K11 (discr K11 = −11 доказан в analytic_ground — `AnalyticGround.discr_K11`). -/
theorem zetaFactorGoal_K11_of_coeff
    (hcoeff : ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K11 n = dirichletConv 11 n) :
    AnalyticL.zetaFactorGoal 11 K11 := by
  intro _hd s hs
  exact zetaK11_eq_riemannZeta_mul_LFunction_of_coeff hcoeff hs

-- =====================================================================
-- §4. Коэффициентная лемма: формулировки и РЕДУКЦИИ (W-D2)
-- =====================================================================

/-- КОЭФФИЦИЕНТНАЯ ЛЕММА (цель W-D2/E-A): a_n(ζ_K11) = Σ_{d | n} χ₁₁(d) для n ≠ 0.
(Для n = 0 левая часть равна 1 — нулевой идеал, правая 0; член ряда n = 0 в LSeries
равен 0, поэтому в теоремах §3 достаточно n ≠ 0.) -/
def coeffIdentityK11 : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K11 n = ∑ d ∈ n.divisors, chiNat 11 d

/-- вариант в форме свёртки Дирихле (равносилен `coeffIdentityK11`). -/
def coeffIdentityK11_conv : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K11 n = dirichletConv 11 n

/-- равносильность двух формулировок коэффициентной леммы
(`dirichletConv_eq_divisorSum`: свёртка 1⍟χ — в точности сумма по делителям). -/
lemma coeffIdentityK11_iff_conv : coeffIdentityK11 ↔ coeffIdentityK11_conv := by
  unfold coeffIdentityK11 coeffIdentityK11_conv
  constructor
  · intro h n hn
    rw [dirichletConv_eq_divisorSum (p := 11) n]
    exact h hn
  · intro h n hn
    rw [← dirichletConv_eq_divisorSum (p := 11) n]
    exact h hn

/-- ζ_K11 = ζ·L(χ₁₁) на Re s > 1 из коэффициентной леммы (форма Σ_{d|n}). -/
theorem zetaK11_factor_of_coeffIdentity (h : coeffIdentityK11) {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K11 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s := by
  exact zetaK11_eq_riemannZeta_mul_LFunction_of_coeff (coeffIdentityK11_iff_conv.mp h) hs

/-- локальные факторы из коэффициентной леммы: a_{q^k} = 1 + χ(q) + … + χ(q)^k
для простого q (Σ_{d | q^k} χ(d) = Σ_{i=0}^k χ(q)^i через `Nat.sum_divisors_prime_pow`:
делители q^k — ровно q^0,…,q^k). -/
theorem localFactor_K11_of_coeffIdentity (h : coeffIdentityK11)
    {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    zetaCoeff K11 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 11 q) ^ i := by
  have hk : q ^ k ≠ 0 := pow_ne_zero k hq.ne_zero
  rw [h hk]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact chiNat_pow 11 q i

/-- расщеплённое простое (χ(q) = 1): a_{q^k} = k + 1. -/
theorem localFactor_split_K11_of_coeffIdentity (h : coeffIdentityK11)
    {q : ℕ} (hq : Nat.Prime q) (hχ : chiNat 11 q = (1 : ℂ)) (k : ℕ) :
    zetaCoeff K11 (q ^ k) = (k + 1 : ℂ) := by
  rw [localFactor_K11_of_coeffIdentity h hq k]
  simp [hχ]

/-- знакопеременная сумма: Σ_{i=0}^k (−1)^i = (1 + (−1)^k)/2. -/
lemma sum_negOne_pow_range (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i) = (1 + (-1 : ℂ) ^ k) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hp : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
        rw [pow_succ]
        ring
      rw [hp]
      ring

/-- инертное простое (χ(q) = −1): a_{q^k} = Σ_{i=0}^k (−1)^i = (1+(−1)^k)/2
(1 при чётном k, 0 при нечётном: у инертного q идеалы нормы q^k существуют
только для чётных k — единственный простой идеал над q нормы q²). -/
theorem localFactor_inert_K11_of_coeffIdentity (h : coeffIdentityK11)
    {q : ℕ} (hq : Nat.Prime q) (hχ : chiNat 11 q = (-1 : ℂ)) (k : ℕ) :
    zetaCoeff K11 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i := by
  rw [localFactor_K11_of_coeffIdentity h hq k]
  simp [hχ]

/-- разветвлённое q = 11 (χ(11) = 0): a_{11^k} = 1 (единственный простой идеал
P над 11, N(P) = 11; идеалы нормы 11^k — ровно P^k). -/
theorem localFactor_ramified_K11_of_coeffIdentity (h : coeffIdentityK11) (k : ℕ) :
    zetaCoeff K11 (11 ^ k) = (1 : ℂ) := by
  rw [localFactor_K11_of_coeffIdentity h (by decide : Nat.Prime 11) k]
  rw [chiNat11_eleven]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [pow_succ]

-- =====================================================================
-- §5. БЕЗУСЛОВНЫЙ случай коэффициентной леммы: n = 1
-- =====================================================================

/-- a_1(K) = 1 для любого числового поля: единственный целый идеал нормы 1 —
единичный (`Ideal.absNorm_eq_one_iff`, `Ideal.absNorm_top`). -/
theorem zetaCoeff_one (K : Type*) [Field K] [NumberField K] : zetaCoeff K 1 = (1 : ℂ) := by
  unfold zetaCoeff aK
  have hs : Subsingleton {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} := by
    refine ⟨fun I J => Subtype.ext ?_⟩
    exact (Ideal.absNorm_eq_one_iff.mp I.2).trans (Ideal.absNorm_eq_one_iff.mp J.2).symm
  haveI : Subsingleton {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} := hs
  haveI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
    Fintype.ofSubsingleton ⟨⊤, Ideal.absNorm_top⟩
  rw [Nat.card_eq_fintype_card]
  have hc : Fintype.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⊤, Ideal.absNorm_top⟩, fun I => Subtype.ext ?_⟩
    exact Ideal.absNorm_eq_one_iff.mp I.2
  rw [hc]
  norm_num

/-- Σ_{d | 1} χ₁₁(d) = 1 (правые части при n = 1). -/
lemma divisorSumChiNat11_one : ∑ d ∈ (1 : ℕ).divisors, chiNat 11 d = (1 : ℂ) := by
  simp [chiNat]

/-- ПЕРВЫЙ доказанный случай коэффициентной леммы: n = 1. -/
theorem coeffIdentityK11_at_one {n : ℕ} (hn : n = 1) :
    zetaCoeff K11 n = ∑ d ∈ n.divisors, chiNat 11 d := by
  subst n
  rw [zetaCoeff_one, divisorSumChiNat11_one]

-- =====================================================================
-- §6. Цели W-D1/W-D2 (формулировки локальной классификации для K11)
-- =====================================================================

/-- W-D1 для простого q (форма a_q): a_q(K11) = #{идеалы нормы q} = 1 + χ₁₁(q).
Содержательно: q расщепляется (χ=1: два простых идеала нормы q), инертен (χ=−1:
нет идеалов нормы q), разветвлён q=11 (χ=0: один). Значения χ: 2,7 → a_q = 0; 3,5 → 2;
11 → 1 (см. §2). -/
def localCoeffGoal_K11 (q : ℕ) : Prop :=
  Nat.Prime q → zetaCoeff K11 q = 1 + chiNat 11 q

/-- W-D2 для простых степеней: a_{q^k} = 1 + χ(q) + … + χ(q)^k
(≡ `localFactor_K11_of_coeffIdentity`, который выводит это из coeffIdentityK11). -/
def localPowerCoeffGoal_K11 (q : ℕ) : Prop :=
  Nat.Prime q → ∀ k : ℕ,
    zetaCoeff K11 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 11 q) ^ i

/-- план W-D1: (q) ⊂ 𝓞 K11 раскладывается по Kummer–Dedekind: простые над q ↔
монические неприводимые множители f11 mod q (f11 = X²−X+3), норма простого идеала,
отвечающего множителю степени d, равна q^d
(`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` и
`inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply`, применённые к K11:
𝓞 K11 = ℤ[ω11], ω11 = корень f11 — ℤ-базис (1, ω11) доказан в analytic_ground:
`integral_basis11`). Модули: f11 mod 2 = X²+X+1 (неприводим → инертен, a_2 = 0),
f11 mod 3 = X(X−1) (расщепляется), f11 mod 5 = (X−2)(X−4) (расщепляется),
f11 mod 7 неприводим (инертен), f11 mod 11 = (X−6)² (разветвлён). -/

-- =====================================================================
-- §7. Полная ζ-сборка: связь с финальными теоремами (комментарии + пример)
-- =====================================================================

/-
### После доказательства `coeffIdentityK11` (W-D2) собирается E-A (W-D3):

1. `theorem zetaK11_eq_zeta_mul_L (s : ℂ) (hs : 1 < s.re) :
     NumberField.dedekindZeta K11 s = riemannZeta s *
       DirichletCharacter.LFunction (AnalyticL.chi_p 11) s`
   — из `zetaK11_factor_of_coeffIdentity` подстановкой доказательства coeffIdentityK11.

2. `AnalyticL.zetaFactorGoal 11 K11` — из `zetaFactorGoal_K11_of_coeff`; гипотеза
   discr = −11 закрывается `AnalyticGround.discr_K11`.

3. E-C (analytic_special.lean): ζ-факторизация ⟹ L(1,χ₁₁) = π·h(K11)/√11
   (`specialValue_K11_of_factorization` ждёт hfac вида теоремы 1).
-/

-- проверка типизируемости финальной сборки (Prop-форма цели E-B(а)):
example (h : coeffIdentityK11) : AnalyticL.zetaFactorGoal 11 K11 :=
  zetaFactorGoal_K11_of_coeff (coeffIdentityK11_iff_conv.mp h)

end AnalyticFactor
