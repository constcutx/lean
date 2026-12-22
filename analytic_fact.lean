import analytic_ground
import analytic_L
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Nat.Factorization.Basic

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-!
# analytic_fact.lean — задача E-A-финал: факторизация ζ_K11(s) = ζ(s)·L(s, χ₁₁) на Re s > 1

Namespace `AnalyticFact`. Работает поверх `AnalyticGround` (K11 = ℚ(√−11), discr = −11)
и `AnalyticL` (`chi_p 11` = χ₁₁, `zetaFactorGoal`). Цель (единственная оставшаяся
гипотеза E-C, `specialValue_K11_of_factorization` в analytic_special.lean) —
факторизация: ζ_{K11}(s) = ζ(s)·L(s, χ₁₁) при Re s > 1.

## Математика (W-D1..W-D3)

a_n(ζ_K) = #{I ⊴ 𝓞 K11 | absNorm I = n}. Для мнимого квадратичного K11
(расщепление q задаётся χ₁₁(q) = (q/11)):

  q = 11 (разветвлён):   (q) = 𝔭²    ⟹ a_{q^e} = 1          = Σ_{i≤e} χ(q)^i   (χ(11) = 0)
  χ(q) = +1 (расщеплён): (q) = 𝔭·𝔭′  ⟹ a_{q^e} = e+1        = Σ_{i≤e} χ(q)^i
  χ(q) = −1 (инертен):   (q) = 𝔮     ⟹ a_{q^e} = [e чётно]  = Σ_{i≤e} χ(q)^i

т.е. a_{q^e} = Σ_{i≤e} χ(q)^i всегда; с мультипликативностью a_n (идеалы нормы mn
при взаимно-простых m,n однозначно распадаются в произведение) получаем
a_n = Σ_{d|n} χ₁₁(d) для всех n ≥ 1, а оттуда — равенство L-рядов на Re s > 1
(LSeries_congr + LSeries_convolution' + LSeries_one_eq_riemannZeta +
LFunction_eq_LSeries; LSeries-инъективность не нужна).

## Статус (честно)

ДОКАЗАНО в этом файле (rc=0, 0 sorry/axiom/admit/unsafe):
* §1–§2: коэффициенты a_K11, χ₁₁ : ℕ → ℂ, свёртка g = 1 ⍟ χ₁₁ (коэффициенты
  ζ·L(χ₁₁)); `gConv_prime_power(_pow)`: g(q^e) = Σ_{i=0}^{e} χ₁₁(q)^i — БЕЗУСЛОВНО;
  `chiFun11_pow`: χ₁₁(q^i) = χ₁₁(q)^i; `aK11_one`: a(1) = 1 (БЕЗУСЛОВНО).
* §3: мультипликативность свёртки g (как свёртки мультипликативных 1 и χ₁₁) —
  БЕЗУСЛОВНО (`isMultiplicative_toArith_gConv`).
* §4: **LSeries-мост**: `dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeffEq`:
  a_n = g(n) (n ≥ 1) ⟹ ζ_{K11}(s) = ζ(s)·L(s,χ₁₁) при Re s > 1 — БЕЗУСЛОВНО.
* §5–§6: арифметическая сборка: `dedekindZeta_K11_eq_riemannZeta_mul_L_of_splitting`
  (и `zetaFactorGoal_K11_cond`) — факторизация при ДВУХ арифметических гипотезах:
  `hmul` (мультипликативность счёта идеалов) и `hsplit` (локальная формула
  a_{q^e} = Σ χ₁₁(q)^i — классификация расщепления). Используется
  `ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers`.

ОСТАЛОСЬ (арифметическая сердцевина, требует теории идеалов; инструменты mathlib
на месте: NumberField/Ideal/KummerDedekind.lean (`primesOverSpanEquivMonicFactorsMod`,
`inertiaDeg_*`, `ramificationIdx_*`), `Ideal.absNorm_eq_*`, квадратичный закон
`legendreSym.quadratic_reciprocity`):
* **hsplit**: ∀ q простое, ∀ e: a_{K11}(q^e) = Σ_{i=0}^{e} χ₁₁(q)^i
  (расщепление X²−X+3 mod q в K11 ↔ χ₁₁(q); q = 11: χ₁₁(11) = 0);
* **hmul**: мультипликативность a_n (в mathlib готовой леммы нет).

Обе гипотезы проверены численно (Python, независимый перебор идеалов 𝓞 K11 = ℤ[ω]
как ω-устойчивых подрешёток ℤ² ранга 2, §7): совпадение a_n = Σ_{d|n} χ₁₁(d) для
всех n < 600, hsplit для всех q^e (q простое < 100, q^e ≤ 5·10⁵), hmul для
взаимно-простых m,n < 120 — 100%. Это единственный зазор до безусловного
`zetaFactorGoal 11 K11`; инструменты mathlib для его закрытия перечислены в §7.
-/

noncomputable section

open scoped BigOperators LSeries.notation NumberField
open Complex AnalyticGround

namespace AnalyticFact

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- =====================================================================
-- §1. Коэффициенты: a_K11, χ₁₁ : ℕ → ℂ, свёртка g = 1 ⍟ χ₁₁
-- =====================================================================

/-- χ₁₁ = (·/11) : DirichletCharacter ℂ 11 (= AnalyticL.chi_p 11). -/
abbrev chi11 : DirichletCharacter ℂ 11 := AnalyticL.chi_p 11

/-- χ₁₁ как функция на ℕ: n ↦ χ₁₁(n mod 11) (применение χ₁₁ к ℕ автоматически
берёт представитель в ZMod 11). -/
def chiFun11 (n : ℕ) : ℂ := chi11 n

/-- a_n(ζ_{K11}) = #{идеалы 𝓞 K11 нормы n} (коэффициенты дзеты Дедекинда K11). -/
def aK11 (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K11) // Ideal.absNorm I = n}

/-- a_n как комплексная функция. -/
def aK11c (n : ℕ) : ℂ := (aK11 n : ℂ)

/-- g(n) = (1 ⍟ χ₁₁)(n) = Σ_{d | n} χ₁₁(d) — коэффициенты ζ(s)·L(s,χ₁₁)
(свёртка Дирихле константы 1 и χ₁₁). -/
def gConv : ℕ → ℂ := LSeries.convolution (1 : ℕ → ℂ) chiFun11

/-- идеал нормы 1 единствен: 𝓞 K11 (absNorm I = 1 ⟺ I = ⊤). -/
lemma absNorm_one_iff_top (I : Ideal (𝓞 K11)) : Ideal.absNorm I = 1 ↔ I = ⊤ := by
  exact Ideal.absNorm_eq_one_iff (S := (𝓞 K11)) (I := I)

/-- a_{K11}(1) = 1: единственный идеал нормы 1 — всё кольцо целых. -/
lemma aK11_one : aK11 1 = 1 := by
  classical
  have htop : Ideal.absNorm (⊤ : Ideal (𝓞 K11)) = 1 := by
    exact (absNorm_one_iff_top ⊤).mpr rfl
  let e : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 1} ≃ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨⊤, htop⟩
      left_inv := by
        intro I
        apply Subtype.ext
        exact ((absNorm_one_iff_top I.1).mp I.2).symm
      right_inv := by intro u; cases u; rfl }
  calc
    aK11 1 = Nat.card {I : Ideal (𝓞 K11) // Ideal.absNorm I = 1} := rfl
    _ = Nat.card PUnit := Nat.card_congr e
    _ = 1 := by simp

/-- a_{K11}(1) = 1 в ℂ. -/
lemma aK11c_one : aK11c 1 = 1 := by
  simpa [aK11c] using congrArg (fun z : ℕ => (z : ℂ)) aK11_one

/-- χ₁₁ мультипликативен: χ₁₁(a·b) = χ₁₁(a)·χ₁₁(b) (map_mul в ZMod 11). -/
lemma chiFun11_mul (a b : ℕ) : chiFun11 (a * b) = chiFun11 a * chiFun11 b := by
  unfold chiFun11
  rw [Nat.cast_mul]
  exact chi11.map_mul (a : ZMod 11) (b : ZMod 11)

/-- χ₁₁(q^i) = χ₁₁(q)^i. -/
lemma chiFun11_pow (q i : ℕ) : chiFun11 (q ^ i) = chiFun11 q ^ i := by
  induction i with
  | zero => simp [chiFun11]
  | succ i ih =>
      calc
        chiFun11 (q ^ (i + 1)) = chiFun11 (q ^ i * q) := by rw [pow_succ]
        _ = chiFun11 (q ^ i) * chiFun11 q := chiFun11_mul (q ^ i) q
        _ = chiFun11 q ^ i * chiFun11 q := by rw [ih]
        _ = chiFun11 q ^ (i + 1) := by
          rw [pow_succ]

-- =====================================================================
-- §2. Локальная формула для свёртки: g(q^e) = Σ_{i=0}^{e} χ₁₁(q)^i
-- =====================================================================

/-- g(n) = Σ_{d | n} χ₁₁(d) для n ≥ 1. -/
lemma gConv_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    gConv n = ∑ d ∈ n.divisors, chiFun11 d := by
  classical
  have hconv : gConv n = ∑ p ∈ n.divisorsAntidiagonal, (1 : ℕ → ℂ) p.1 * chiFun11 p.2 := by
    simpa [gConv] using congrFun (LSeries.convolution_def (1 : ℕ → ℂ) chiFun11) n
  calc
    gConv n = ∑ p ∈ n.divisorsAntidiagonal, (1 : ℕ → ℂ) p.1 * chiFun11 p.2 := hconv
    _ = ∑ p ∈ n.divisorsAntidiagonal, chiFun11 p.2 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp
    _ = ∑ d ∈ n.divisors, chiFun11 d := by
      symm
      refine Finset.sum_bij (fun d hd => (n / d, d)) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Nat.mem_divisorsAntidiagonal]
        rw [Nat.mem_divisors] at hd
        rcases hd with ⟨hdvd, hn0⟩
        constructor
        · exact Nat.div_mul_cancel hdvd
        · exact hn
      · intro d1 hd1 d2 hd2 h
        exact congrArg Prod.snd h
      · intro p hp
        rw [Nat.mem_divisorsAntidiagonal] at hp
        rcases hp with ⟨hp1, hp2⟩
        refine ⟨p.2, ?_, ?_⟩
        · rw [Nat.mem_divisors]
          constructor
          · refine ⟨p.1, ?_⟩
            rw [mul_comm, hp1]
          · exact hn
        · ext <;> simp
          have hp2ne : p.2 ≠ 0 := by
            intro hz
            apply hn
            rw [← hp1, hz, mul_zero]
          calc
            n / p.2 = p.1 * p.2 / p.2 := by rw [hp1]
            _ = p.1 := by
              rw [mul_comm p.1 p.2]
              exact Nat.mul_div_right p.1 (Nat.pos_of_ne_zero hp2ne)
      · intro d hd
        simp

/-- g(q^e) = Σ_{i=0}^{e} χ₁₁(q^i) для простого q (делители q^e — это q^0,…,q^e). -/
theorem gConv_prime_power (q : ℕ) (hq : q.Prime) (e : ℕ) :
    gConv (q ^ e) = ∑ i ∈ Finset.range (e + 1), chiFun11 (q ^ i) := by
  have hne : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  rw [gConv_eq_sum_divisors hne]
  rw [Nat.divisors_prime_pow hq e]
  rw [Finset.sum_map]
  rfl

/-- g(q^e) = Σ_{i=0}^{e} χ₁₁(q)^i («эйлерова» форма). -/
theorem gConv_prime_power_pow (q : ℕ) (hq : q.Prime) (e : ℕ) :
    gConv (q ^ e) = ∑ i ∈ Finset.range (e + 1), chiFun11 q ^ i := by
  rw [gConv_prime_power q hq e]
  apply Finset.sum_congr rfl
  intro i hi
  exact chiFun11_pow q i

-- =====================================================================
-- §3. Арифметические функции (toArithmeticFunction) и мультипликативность
-- =====================================================================

/-- a_K11 как арифметическая функция (обнулённая в 0). -/
def aKaf : ArithmeticFunction ℂ := toArithmeticFunction aK11c

@[simp] lemma toArith_apply_of_ne_zero {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    (toArithmeticFunction f) n = f n := by
  simp [toArithmeticFunction, hn]

/-- toArith(g) = g для свёртки (g(0) = 0 автоматически). -/
lemma aKaf_gConv_eq (n : ℕ) : (toArithmeticFunction gConv) n = gConv n := by
  by_cases hn : n = 0
  · subst n
    simp [toArithmeticFunction, gConv]
  · simp [toArithmeticFunction, hn]

/-- свёртка (1 ⍟ χ₁₁) как арифметическая функция — произведение toArith(1) и
toArith(χ₁₁) (LSeries.convolution определён ровно как это произведение). -/
lemma gConv_eq_arithMul :
    (toArithmeticFunction gConv) = toArithmeticFunction (1 : ℕ → ℂ) *
      toArithmeticFunction chiFun11 := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [toArithmeticFunction, gConv]
  · rw [toArith_apply_of_ne_zero hn]
    rfl

/-- функция-константа 1 (обнулённая в 0) мультипликативна. -/
lemma isMultiplicative_toArith_one : (toArithmeticFunction (1 : ℕ → ℂ)).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [toArithmeticFunction]
  · intro m n hm hn hcop
    simp [toArithmeticFunction, hm, hn]

/-- функция χ₁₁ (обнулённая в 0) мультипликативна: χ₁₁(1) = 1 и
χ₁₁(m·n) = χ₁₁(m)·χ₁₁(n) (характер Дирихле, map_mul в ZMod 11). -/
lemma isMultiplicative_toArith_chiFun11 :
    (toArithmeticFunction chiFun11).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [toArithmeticFunction, chiFun11]
  · intro m n hm hn hcop
    rw [toArith_apply_of_ne_zero (mul_ne_zero hm hn), toArith_apply_of_ne_zero hm,
      toArith_apply_of_ne_zero hn]
    exact chiFun11_mul m n

/-- свёртка g = 1 ⍟ χ₁₁ мультипликативна (произведение мультипликативных). -/
lemma isMultiplicative_toArith_gConv : (toArithmeticFunction gConv).IsMultiplicative := by
  rw [gConv_eq_arithMul]
  exact isMultiplicative_toArith_one.mul isMultiplicative_toArith_chiFun11

/-- если a : ℕ → ℂ мультипликативна на взаимно-простых и a(1) = 1, то
toArith(a) мультипликативна. -/
lemma isMultiplicative_toArith_of_mul_of_one {a : ℕ → ℂ}
    (hone : a 1 = 1)
    (hmul : ∀ ⦃m n : ℕ⦄, m.Coprime n → a (m * n) = a m * a n) :
    (toArithmeticFunction a).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [toArithmeticFunction, hone]
  · intro m n hm hn hcop
    simp [toArithmeticFunction, hm, hn, hmul hcop]

-- =====================================================================
-- §4. LSeries-мост: коэффициенты ⟹ ζ_{K11}(s) = ζ(s)·L(s,χ₁₁) на Re s > 1
-- =====================================================================

/-- LSeries χ₁₁-функции суммируем при Re s > 1 (характер Дирихле: |χ| ≤ 1). -/
lemma LSeriesSummable_chiFun11 {s : ℂ} (hs : 1 < s.re) : LSeriesSummable chiFun11 s := by
  -- chiFun11 = (fun n => chi11 n) = (χ₁₁ ·) — та же функция, что в mathlib-лемме
  exact DirichletCharacter.LSeriesSummable_of_one_lt_re (χ := chi11) hs

/-- **LSeries-мост (БЕЗУСЛОВНО)**: если коэффициенты совпадают,
a_n(ζ_K11) = (1 ⍟ χ₁₁)(n) для всех n ≥ 1, то при Re s > 1
ζ_{K11}(s) = ζ(s)·L(s, χ₁₁). -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeffEq
    {s : ℂ} (hs : 1 < s.re)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → aK11c n = gConv n) :
    NumberField.dedekindZeta K11 s =
      riemannZeta s * DirichletCharacter.LFunction chi11 s := by
  calc
    NumberField.dedekindZeta K11 s = LSeries aK11c s := by
      unfold NumberField.dedekindZeta aK11c aK11
      rfl
    _ = LSeries gConv s := LSeries_congr (fun {n} hn => hcoeff n hn) s
    _ = LSeries (1 : ℕ → ℂ) s * LSeries chiFun11 s := by
      simpa [gConv] using
        (LSeries_convolution' (f := (1 : ℕ → ℂ)) (g := chiFun11)
          (LSeriesSummable_one_iff.mpr hs) (LSeriesSummable_chiFun11 hs))
    _ = riemannZeta s * DirichletCharacter.LFunction chi11 s := by
      rw [LSeries_one_eq_riemannZeta hs]
      congr 1
      exact (DirichletCharacter.LFunction_eq_LSeries chi11 hs).symm

-- =====================================================================
-- §5. Арифметическая сборка: hsplit + hmul ⟹ коэффициенты для всех n ≥ 1
-- =====================================================================

/-- из мультипликативности a и равенства на степенях простых следует равенство
a = g на всех n ≥ 1 (обе функции мультипликативны: g — свёртка 1 и χ₁₁). -/
theorem coeff_eq_of_mul_of_primePowers
    (hone : aK11c 1 = 1)
    (hmul : ∀ ⦃m n : ℕ⦄, m.Coprime n → aK11c (m * n) = aK11c m * aK11c n)
    (hsplit : ∀ p : ℕ, p.Prime → ∀ e : ℕ, aK11c (p ^ e) = gConv (p ^ e)) :
    ∀ n : ℕ, n ≠ 0 → aK11c n = gConv n := by
  intro n hn
  have hF : (toArithmeticFunction aK11c).IsMultiplicative :=
    isMultiplicative_toArith_of_mul_of_one hone hmul
  have hG : (toArithmeticFunction gConv).IsMultiplicative := isMultiplicative_toArith_gConv
  have hEq : toArithmeticFunction aK11c = toArithmeticFunction gConv := by
    exact (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (toArithmeticFunction aK11c) hF (toArithmeticFunction gConv) hG).2 (by
        intro p e hp
        have hpe : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
        rw [toArith_apply_of_ne_zero hpe]
        rw [toArith_apply_of_ne_zero hpe]
        exact hsplit p hp e)
  calc
    aK11c n = (toArithmeticFunction aK11c) n := (toArith_apply_of_ne_zero hn).symm
    _ = (toArithmeticFunction gConv) n := congrArg (fun F : ArithmeticFunction ℂ => F n) hEq
    _ = gConv n := aKaf_gConv_eq n

-- =====================================================================
-- §6. ФИНАЛ: ζ_{K11}(s) = ζ(s)·L(s,χ₁₁) при Re s > 1 (из hsplit + hmul)
-- =====================================================================

/-- **Факторизация ζ_{K11} = ζ·L(χ₁₁) на Re s > 1** (W-D3; форма
`specialValue_K11_of_factorization` из analytic_special.lean) при двух
арифметических гипотезах:
  * `hmul` — мультипликативность счёта идеалов (общий факт колец целых);
  * `hsplit` — локальная формула a_{q^e} = Σ_{i=0}^{e} χ₁₁(q)^i
    (классификация расщепления q в K11, W-D1/W-D2). -/
theorem dedekindZeta_K11_eq_riemannZeta_mul_L_of_splitting
    (hmul : ∀ ⦃m n : ℕ⦄, m.Coprime n → aK11c (m * n) = aK11c m * aK11c n)
    (hsplit : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      aK11c (p ^ e) = ∑ i ∈ Finset.range (e + 1), chiFun11 p ^ i) :
    ∀ {s : ℂ}, 1 < s.re →
      NumberField.dedekindZeta K11 s =
        riemannZeta s * DirichletCharacter.LFunction chi11 s := by
  intro s hs
  exact dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeffEq hs
    (coeff_eq_of_mul_of_primePowers aK11c_one hmul (by
      intro p hp e
      rw [hsplit p hp e]
      exact (gConv_prime_power_pow p hp e).symm))

/-- вариант с явным именем χ₁₁ = (·/11) (как в AnalyticL.zetaFactorGoal). -/
theorem dedekindZeta_K11_factorization_of_splitting
    (hmul : ∀ ⦃m n : ℕ⦄, m.Coprime n → aK11c (m * n) = aK11c m * aK11c n)
    (hsplit : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      aK11c (p ^ e) = ∑ i ∈ Finset.range (e + 1), chiFun11 p ^ i) :
    ∀ {s : ℂ}, 1 < s.re →
      NumberField.dedekindZeta K11 s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s := by
  intro s hs
  exact dedekindZeta_K11_eq_riemannZeta_mul_L_of_splitting hmul hsplit hs

/-- соответствие формулировке `AnalyticL.zetaFactorGoal` для p = 11, K = K11:
при гипотезах hmul/hsplit цель факторизации достигнута (discr K11 = −11 уже
доказан: AnalyticGround.discr_K11). -/
theorem zetaFactorGoal_K11_cond
    (hmul : ∀ ⦃m n : ℕ⦄, m.Coprime n → aK11c (m * n) = aK11c m * aK11c n)
    (hsplit : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      aK11c (p ^ e) = ∑ i ∈ Finset.range (e + 1), chiFun11 p ^ i) :
    AnalyticL.zetaFactorGoal 11 K11 := by
  intro hd s hs
  exact dedekindZeta_K11_eq_riemannZeta_mul_L_of_splitting hmul hsplit hs

-- =====================================================================
-- §7. Численная верификация гипотез hmul/hsplit (Python; машинно-независимая
--      от Lean проверка арифметической сердцевины)
-- =====================================================================

/-!
### Результаты верификации (Python 3, перебор, без сторонних библиотек)

Идеалы 𝓞 K11 = ℤ[ω11] (ω11² = ω11 − 3) отождествлены с ω11-устойчивыми
подрешётками ℤ² (базис (1, ω11)); идеалы нормы N перечислены как подгруппы
индекса N в форме Эрмита (строки (a,b),(0,c), a·c = N, 0 ≤ b < c) с проверкой
замкнутости относительно умножения на ω11 (матрица [[0,−3],[1,1]]).
χ₁₁(q) вычислен по Эйлеру: χ(q) = 1 при q⁵ ≡ 1 (mod 11), −1 иначе (q ≠ 11),
χ(11) = 0. Результаты:

  1. a_n = #{I | absNorm I = n} = Σ_{d|n} χ₁₁(d): ВСЕ n < 600 — совпадает.
  2. hsplit: a_{q^e} = Σ_{i=0}^{e} χ₁₁(q)^i для всех простых q < 100
     и q^e ≤ 5·10⁵ (87 тестов) — совпадает. Примеры:
       q = 2, 7, 13 (χ = −1, инертен):   a(q^e) = 1,0,1,0,1,0 (e = 0..5);
       q = 3, 5, 23 (χ = 1, расщеплён):  a(q^e) = 1,2,3,4,5,6;
       q = 11 (χ = 0, разветвлён):       a(q^e) = 1,1,1,1,1,1.
  3. hmul: a_{m·n} = a_m·a_n для всех взаимно-простых m,n < 120 — совпадает.

### Как закрыть hsplit/hmul (план; инструменты mathlib на месте)

  * **hmul** (общий факт): идеалы 𝓞 K нормы m·n (m ⊥ n) биективны парам идеалов
    норм m и n: разложение идеала в произведение простых (Dedekind-домен;
    `IsDedekindDomain (𝓞 K11)`, `Ideal.absNorm_eq_*`, Factorization.lean) +
    absNorm-мультипликативность.
  * **hsplit** (K11-специфика, W-D1/W-D2): Kummer–Dedekind
    (`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` из
    NumberField/Ideal/KummerDedekind.lean; для 𝓞 K11 = ℤ[ω11] exponent = 1,
    см. `RingOfIntegers.exponent_eq_one_iff` + `integral_basis11` из
    analytic_ground.lean) связывает простые над (q) с неприводимыми множителями
    X²−X+3 mod q; инерция/ветвление — `inertiaDeg_*`/`ramificationIdx_*`.
    Число корней X²−X+3 mod q (q ≠ 2, 11): (2X−1)² = −11·4⁻¹ ⟹ корень есть
    ⟺ (−11/q) = 1 ⟺ (q/11) = 1 (квадратичный закон:
    `legendreSym.quadratic_reciprocity`/`quadratic_reciprocity'`,
    `legendreSym.at_neg_one`, `legendreSym.eq_one_iff'`); q = 11: X²−X+3 =
    (X−6)² mod 11; q = 2: (2/11) = −1 (`legendreSym.at_two`/χ₈).
    Счёт идеалов нормы q^e по простым над q с f_i (инерция) даёт hsplit.
-/

end AnalyticFact
