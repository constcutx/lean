import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Real.Sqrt

/-!
# analytic_L.lean — задача E-B: L-функции Дирихле для χ_{−p} (namespace `AnalyticL`)

Розведка + формулировки дорожной карты E-B → E-C → E-D (ath/docs/ROADMAP_MULTIMACHINE.md,
блок E; ath/docs/SWARM_HANDOFF_v2_20260908.md §5б, заготовки W-B1..W-B6, W-E1..W-E5).
Все #check, определения и леммы файла компилируются (rc = 0); НЕдоказанные цели
E-B/E-C/E-D даны **как Prop-определения** (`feGoal`, `zetaFactorGoal`, `residueGoal`,
`specialValueGoal`, `glueGoal`, `glueGoalFinal`) — тип-корректные формулировки-заготовки,
тело которых проверяется Lean'ом, но утверждения не доказаны (доказательства — в
рабочих файлах E-блока, сюда НЕ включены).

## Что сделано (0 sorry / axiom / admit / unsafe)

1. **#check-отчёт** (§1): подтверждены сигнатуры mathlib-фундамента L-функций Дирихле:
   * `DirichletCharacter.LFunction`, `completedLFunction`, `gammaFactor`, `rootNumber`
     (Mathlib/NumberTheory/LSeries/DirichletContinuation.lean);
   * **функциональное уравнение**: `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`
     (DirichletContinuation.lean:284): для примитивного χ mod N
     `completedLFunction χ (1 - s) = N ^ (s - 1/2) * rootNumber χ * completedLFunction χ⁻¹ s`;
   * наивный ряд: `LSeries (f : ℕ → ℂ) (s : ℂ)` (LSeries/Basic.lean:164), сходимость
     `LSeriesSummable`, связка `LFunction_eq_LSeries` (Re s > 1);
   * дзета: `riemannZeta`, `riemannZeta_zero` (= −1/2), `riemannZeta_two` (= π²/6),
     `riemannZeta_four`, `riemannZeta_neg_nat_eq_bernoulli`, связка с тривиальным
     характером `LFunction_modOne_eq` / `LFunctionTrivChar_eq_mul_riemannZeta`
     (эйлеровы множители), `LSeries_one_eq_riemannZeta` / `ArithmeticFunction.LSeries_zeta_eq_riemannZeta`;
   * тривиальные нули L-функций: `DirichletCharacter.Even.LFunction_neg_two_mul_nat`,
     `DirichletCharacter.Odd.LFunction_neg_two_mul_nat_sub_one`;
   * Лежандр/квадратичный характер: `legendreSym`, `quadraticChar : MulChar F ℤ`
     (конечное поле), `quadraticChar_neg_one`, `quadraticChar_sq_one`,
     `quadraticChar_isQuadratic`, `ZMod.χ₄`, `ZMod.χ₄_nat_three_mod_four`,
     `legendreSym.at_neg_one`, подъём в ℂ: `MulChar.ringHomComp`,
     `MulChar.IsQuadratic.comp/inv`;
   * Дзета Дедекинда: `NumberField.dedekindZeta`, `dedekindZeta_residue` (явная формула
     `dedekindZeta_residue_def`), `tendsto_sub_one_mul_dedekindZeta_nhdsGT`,
     `classNumber`, `discr`, `InfinitePlace.nrRealPlaces/nrComplexPlaces`,
     `Units.regulator/torsionOrder`.

2. **χ_{−p} как DirichletCharacter ℂ p** (§2, задача W-B1): `chi_p p` —
   (·/p) = `quadraticChar (ZMod p)` (ℤ-значный), поднятый в ℂ вдоль
   `Int.castRingHom ℂ` через `MulChar.ringHomComp`. ДОКАЗАНЫ леммы:
   * `chi_p_apply`: χ_p a = ↑(quadraticChar (ZMod p) a);
   * `chi_p_isQuadratic`: χ_p ∈ MulChar.IsQuadratic (значения {0, ±1});
   * `chi_p_inv`: (χ_p)⁻¹ = χ_p (квадратичный ⟹ самосопряжённый; упрощает ФУ);
   * `chi_p_neg_one`: при p % 4 = 3: χ_p(−1) = −1 (нечётность; через
     `quadraticChar_neg_one` + `ZMod.ringChar_zmod_n` + `ZMod.χ₄_nat_three_mod_four`);
   * `chi_p_odd`: p ≡ 3 mod 4 ⟹ `DirichletCharacter.Odd (chi_p p)`;
   * `LFunction_chi_p_neg_odd_values`: **пример значения/вычислимости L-функции**:
     для p ≡ 3 mod 4 при всех n: L(χ_p, −(2n) − 1) = 0 (тривиальные нули нечётного
     характера, из mathlib-леммы о нулях + chi_p_odd);
   * пример: L(s, χ_p) = LSeries (χ_p ·) s при Re s > 1 (конкретизация
     `DirichletCharacter.LFunction_eq_LSeries`);
   * примеры значений для тривиального характера mod 1: L(1-char, 0) = −1/2 и
     L(1-char, 2) = π²/6 (LFunction_modOne_eq + riemannZeta_zero/riemannZeta_two).

3. **Формулировки-цели E-B/E-C/E-D** (§3, Prop-def'ы — типы проверены):
   * `feGoal` — E-B(в): ФУ для χ_p: примитивность ⟹ completedLFunction χ_p (1−s) =
     p^(s−1/2) · rootNumber χ_p · completedLFunction (χ_p⁻¹) s (χ_p⁻¹ = χ_p — уже доказано);
   * `zetaFactorGoal` — E-B(а)/E-A/W-D3: ζ_{K}(s) = ζ(s)·L(s, χ_p) на Re s > 1
     для K = ℚ(√−p) (NumberField K, discr K = −p);
   * `residueGoal` — E-C(1)/W-E1: из данных мнимого квадратичного поля
     (r1 = 0, r2 = 1, reg = 1, torsion = 2, discr = −p) residue ζ_K = π·h(K)/√p;
   * `specialValueGoal` — E-C(2)/W-E2..E4: L(1, χ_p) = π·h(K)/√p;
   * `glueGoal` — E-D: h₋(p) = (√p/π)·L(1, χ_p), где h₋(p) = −(1/p)·Σ χ_p(a)·a
     (`hminusDirichlet`, ср. `genBernoulli1` в probe_generalized_bernoulli: h₋ = −B₁,χ);
   * `glueGoalFinal` — E-D финал: h₋(p) = classNumber K.
-/

noncomputable section

open scoped Real Topology
open Complex

namespace AnalyticL

-- =====================================================================
-- §1. #CHECK-ОТЧЁТ: фундамент в mathlib (файлы LSeries/* и NumberTheory/*)
-- =====================================================================

-- ---- L-функции Дирихле и завершённые L-функции (LSeries/DirichletContinuation.lean) ----
#check DirichletCharacter.LFunction
#check DirichletCharacter.completedLFunction
#check DirichletCharacter.gammaFactor
#check DirichletCharacter.rootNumber
-- L(χ,s) = наивный LSeries при Re s > 1 (там же, строки 75-77)
#check DirichletCharacter.LFunction_eq_LSeries
-- тривиальный характер mod 1: L(χ,s) = riemannZeta (там же, 67-69)
#check DirichletCharacter.LFunction_modOne_eq
-- тривиальный характер mod N: L(χ_triv_N, s) = (∏_{p | N} (1 − p^(−s)))·ζ(s) (там же, 169-177)
#check DirichletCharacter.LFunctionTrivChar
#check DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
-- тривиальные нули (там же, 102-119): чётный χ → L(−2n) = 0; нечётный χ → L(−(2n)−1) = 0
#check DirichletCharacter.Even.LFunction_neg_two_mul_nat
#check DirichletCharacter.Odd.LFunction_neg_two_mul_nat_sub_one
-- примитивность (DirichletCharacter/Basic.lean:292: IsPrimitive χ := conductor χ = n)
#check DirichletCharacter.IsPrimitive
-- ФУНКЦИОНАЛЬНОЕ УРАВНЕНИЕ (DirichletContinuation.lean:284-285):
#check DirichletCharacter.IsPrimitive.completedLFunction_one_sub
-- чётность/нечётность характера (DirichletCharacter/Basic.lean:533-536)
#check DirichletCharacter.Odd
#check DirichletCharacter.Even

-- ---- наивные L-ряды и дзета Римана (LSeries/Basic.lean, RiemannZeta.lean, HurwitzZetaValues.lean) ----
#check LSeries
#check LSeriesSummable
#check riemannZeta
#check riemannZeta_zero
#check riemannZeta_two
#check riemannZeta_four
#check riemannZeta_neg_nat_eq_bernoulli
-- связки с дзетой на Re s > 1 (LSeries/Dirichlet.lean:307-308, 278)
#check LSeries_one_eq_riemannZeta
#check ArithmeticFunction.LSeries_zeta_eq_riemannZeta

-- ---- Лежандр/квадратичный характер (LegendreSymbol/*) ----
#check quadraticChar
#check quadraticChar_neg_one
#check quadraticChar_sq_one
#check quadraticChar_isQuadratic
#check legendreSym
#check legendreSym.at_neg_one
#check ZMod.χ₄
#check ZMod.χ₄_nat_three_mod_four
-- перенос MulChar вдоль кольцевого гомоморфизма (MulChar/Basic.lean:453) и квадратичность
#check MulChar.ringHomComp
#check MulChar.IsQuadratic
#check MulChar.IsQuadratic.inv
#check MulChar.IsQuadratic.comp
-- сумма Гаусса (используется в rootNumber; DirichletCharacter/GaussSum.lean)
#check gaussSum

-- ---- Дзета Дедекинда и формула классов (NumberField/DedekindZeta.lean, ClassNumber.lean) ----
#check NumberField.dedekindZeta
#check NumberField.dedekindZeta_residue
#check NumberField.dedekindZeta_residue_def
#check NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT
#check NumberField.classNumber
#check NumberField.discr
#check NumberField.InfinitePlace.nrRealPlaces
#check NumberField.InfinitePlace.nrComplexPlaces
#check NumberField.Units.regulator
#check NumberField.Units.torsionOrder

-- инстансы: из [Fact p.Prime] выводятся [NeZero p] и [Fintype (ZMod p)] (проверено):
example (p : ℕ) [Fact p.Prime] : NeZero p := inferInstance
example (p : ℕ) [Fact p.Prime] : Fintype (ZMod p) := inferInstance

-- =====================================================================
-- §2. χ_p = (·/p) : Legendre-характер как DirichletCharacter ℂ p (W-B1)
-- =====================================================================

/-- `chi_p p` = χ_{−p} : квадратичный (Лежандров) характер (·/p) на ZMod p со значениями
в ℂ. Конструкция: `quadraticChar (ZMod p) : MulChar (ZMod p) ℤ` (значения {0, ±1}),
затем перенос вдоль `Int.castRingHom ℂ` (функториальность `MulChar.ringHomComp`).

При p ≡ 3 (mod 4) это ровно характер Дирихле χ_{−p} поля ℚ(√−p): значение χ_p(−1) = −1
(см. `chi_p_neg_one`), поэтому L(s, χ_p) — L-функция мнимого квадратичного поля. -/
def chi_p (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- Значение: χ_p(a) = ↑(quadraticChar (ZMod p) a) = ↑(a/p) (Лежандр на представителе). -/
@[simp] lemma chi_p_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    chi_p p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [chi_p]

/-- Квадратичность: значения χ_p лежат в {0, ±1} (следствие `quadraticChar_isQuadratic`
и `MulChar.IsQuadratic.comp`). -/
lemma chi_p_isQuadratic (p : ℕ) [Fact p.Prime] : (chi_p p).IsQuadratic := by
  unfold chi_p
  exact MulChar.IsQuadratic.comp (quadraticChar_isQuadratic (ZMod p)) (Int.castRingHom ℂ)

/-- Самосопряжённость: (χ_p)⁻¹ = χ_p (`MulChar.IsQuadratic.inv`).
Следствие для ФУ: `completedLFunction χ⁻¹ s` из функционального уравнения совпадает с
`completedLFunction χ s`, т.е. ФУ для χ_p принимает вид
`completed χ (1−s) = p^(s−1/2) · rootNumber χ_p · completed χ_p s`. -/
lemma chi_p_inv (p : ℕ) [Fact p.Prime] : (chi_p p)⁻¹ = chi_p p := by
  exact MulChar.IsQuadratic.inv (chi_p_isQuadratic p)

/-- Нечётность при p ≡ 3 (mod 4): χ_p(−1) = −1 (W-C3). Доказательство: (−1/p) = χ₄(p)
(`legendreSym.at_neg_one` / `quadraticChar_neg_one`), а при p % 4 = 3 будет χ₄(p) = −1
(`ZMod.χ₄_nat_three_mod_four`). -/
lemma chi_p_neg_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    chi_p p (-1 : ZMod p) = (-1 : ℂ) := by
  rw [chi_p_apply]
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact hp2
  have hqc := quadraticChar_neg_one (F := ZMod p) hrc
  rw [ZMod.card p] at hqc
  rw [hqc, ZMod.χ₄_nat_three_mod_four hp]
  norm_num

/-- p ≡ 3 (mod 4) ⟹ χ_p — нечётный характер (`DirichletCharacter.Odd`). -/
lemma chi_p_odd (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : DirichletCharacter.Odd (chi_p p) := by
  change chi_p p (-1 : ZMod p) = (-1 : ℂ)
  exact chi_p_neg_one p hp

-- ---------------------------------------------------------------------
-- (3) ЛЁГКИЕ ДОКАЗАННЫЕ СЛЕДСТВИЯ: значения/вычислимость L-функций
-- ---------------------------------------------------------------------

/-- ПРИМЕР (значение L-функции нашего характера): для p ≡ 3 (mod 4) L(χ_p, s) имеет
тривиальные нули в отрицательных нечётных целых: L(χ_p, −(2n) − 1) = 0 при всех n.
(Mathlib: `DirichletCharacter.Odd.LFunction_neg_two_mul_nat_sub_one` + `chi_p_odd`.) -/
theorem LFunction_chi_p_neg_odd_values (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (n : ℕ) :
    DirichletCharacter.LFunction (chi_p p) (-(2 * n) - 1) = 0 := by
  exact DirichletCharacter.Odd.LFunction_neg_two_mul_nat_sub_one (chi_p_odd p hp) n

/-- ПРИМЕР (связка с наивным рядом, W-B2): при Re s > 1: L(s, χ_p) = Σ_n χ_p(n)/n^s
(конкретизация `DirichletCharacter.LFunction_eq_LSeries`). -/
example (p : ℕ) [Fact p.Prime] {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction (chi_p p) s = LSeries (chi_p p ·) s :=
  DirichletCharacter.LFunction_eq_LSeries (chi_p p) hs

/-- ПРИМЕР (значение для тривиального характера mod 1): L(χ₀ mod 1, 0) = −1/2
(`LFunction_modOne_eq` + `riemannZeta_zero`). -/
example : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0 = -1 / 2 := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact riemannZeta_zero

/-- ПРИМЕР (вычислимое значение для тривиального характера mod 1): L(χ₀ mod 1, 2) = π²/6
(`LFunction_modOne_eq` + `riemannZeta_two`). -/
example : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 2 = (π : ℂ) ^ 2 / 6 := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact riemannZeta_two

-- =====================================================================
-- §3. ФОРМУЛИРОВКИ-ЦЕЛИ E-B → E-C → E-D (Prop-def'ы, тела проверены Lean'ом;
--      доказательства НЕ включены — это каркас для рабочих файлов E-блока)
-- =====================================================================

/-- **E-B(в) — функциональное уравнение для L(s, χ_p)** (W-B3/W-B4).
Шаг 1: примитивность χ_p (p простое ⟹ IsPrimitive; математика: conductor квадратичного
характера простого модуля равен p; в mathlib есть весь аппарат conductor/changeLevel).
Шаг 2: применить `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`.
Примечание: благодаря `chi_p_inv` слагаемое `completedLFunction (chi_p p)⁻¹ s` далее
упрощается до `completedLFunction (chi_p p) s`; rootNumber = gaussSum/√p-комбинация. -/
def feGoal (p : ℕ) [Fact p.Prime] : Prop :=
  DirichletCharacter.IsPrimitive (chi_p p) →
    ∀ s : ℂ,
      DirichletCharacter.completedLFunction (chi_p p) (1 - s) =
        (p : ℂ) ^ (s - (1 / 2 : ℂ)) * DirichletCharacter.rootNumber (chi_p p) *
          DirichletCharacter.completedLFunction (chi_p p)⁻¹ s

/-- **E-B(а)/E-A/W-D3 — факторизация**: ζ_{K}(s) = ζ(s)·L(s, χ_p) при Re s > 1,
где K = ℚ(√−p) (NumberField K с discr K = −p). Математика: эйлеровы произведения —
локальный фактор ζ_K в q равен (1 − N(q)^(−s))⁻¹ = (1 − χ_p(q)·q^(−s))⁻¹ (инертен ⟺
χ_p(q) = −1, расщепляется ⟺ 1, разветвлён ⟺ 0), откуда совпадение рядов на Re s > 1
(см. `LSeries_convolution`/коэффициентную форму a_n = Σ_{d|n} χ_p(d), W-D2). -/
def zetaFactorGoal (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  NumberField.discr K = -((p : ℤ)) →
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction (chi_p p) s

/-- **E-C(1)/W-E1 — residue в явных константах**: для мнимого квадратичного K = ℚ(√−p)
(r₁ = 0 вещественных мест, r₂ = 1 комплексное, regulator = 1, torsionOrder = 2,
discr = −p) residue ζ_K при s = 1 равен π·h(K)/√p.
Доказательство — подстановка этих данных в `NumberField.dedekindZeta_residue_def`:
residue = 2^0·(2π)^1·1·h/(2·√|−p|) = π·h/√p. -/
def residueGoal (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  NumberField.InfinitePlace.nrRealPlaces K = 0 ∧ NumberField.InfinitePlace.nrComplexPlaces K = 1 ∧
    NumberField.Units.regulator K = 1 ∧ NumberField.Units.torsionOrder K = 2 ∧
    NumberField.discr K = -((p : ℤ)) →
      NumberField.dedekindZeta_residue K =
        (Real.pi * (NumberField.classNumber K : ℝ)) / Real.sqrt (p : ℝ)

/-- **E-C(2)/W-E2..W-E4 — специальное значение**: L(1, χ_p) = π·h(K)/√p для
K = ℚ(√−p). Маршрут: `zetaFactorGoal` ⟹ (s−1)·ζ_K(s) → 1·L(1,χ_p) при s → 1⁺
(умножение пределов; `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` для ζ_K и
`riemannZeta_residue_one` для ζ(s)·(s−1) → 1), сравнить с `residueGoal`
(пределы равны residue ζ_K). -/
def specialValueGoal (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  NumberField.discr K = -((p : ℤ)) →
    DirichletCharacter.LFunction (chi_p p) 1 =
      ((Real.pi : ℂ) * (NumberField.classNumber K : ℂ)) / (Real.sqrt (p : ℝ) : ℂ)

/-- h₋(p) = −(1/p)·Σ_{a mod p} χ_p(a)·a : арифметическая сумма Дирихле
(наша «h₋»; ср. genBernoulli1 в probe_generalized_bernoulli.lean: h₋ = −B₁,χ). -/
def hminusDirichlet (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) : ℂ :=
  -((p : ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ))

/-- **E-D — сшивка**: h₋(p) = (√p/π)·L(1, χ_p) (эквивалентно specialValueGoal:
умножить на √p/π). Здесь L(1, χ_p) понимается как значение аналитического продолжения
(тип ℂ; вещественность и положительность L(1,χ_p) — отдельные леммы W-C6). -/
def glueGoal (p : ℕ) [Fact p.Prime] : Prop :=
  hminusDirichlet p (chi_p p) =
    (Real.sqrt (p : ℝ) : ℂ) / (Real.pi : ℂ) * DirichletCharacter.LFunction (chi_p p) 1

/-- **E-D финал**: h₋(p) = classNumber K для K = ℚ(√−p) (собирается из `specialValueGoal`
+ `glueGoal`; это машино-проверяемая версия формулы Дирихле h(−p) = −(1/p)·Σχ(a)a). -/
def glueGoalFinal (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  NumberField.discr K = -((p : ℤ)) →
    hminusDirichlet p (chi_p p) = (NumberField.classNumber K : ℂ)

end AnalyticL

/-!
# ИТОГ (4): дорожная карта E-B → E-C → E-D, леммы mathlib, что осталось

## Что уже даёт mathlib (проверено #check-ами выше, файлы mathlib @5aedf732)
* **E-B (этот файл)**: весь аналитический аппарат L-функций Дирихле в сборе:
  `DirichletCharacter.LFunction` (аналитическое продолжение ряда Σχ(n)/n^s; при
  Re s > 1 совпадает с наивным рядом — `LFunction_eq_LSeries`), `completedLFunction`,
  `gammaFactor`, `rootNumber`, **ФУ для примитивных χ**:
  `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`. Тривиальные нули
  (`Even/ Odd.LFunction_neg_*`), значения дзеты (`riemannZeta_zero/two/four`,
  `riemannZeta_neg_nat_eq_bernoulli`), связки с дзетой для тривиального характера
  (`LFunction_modOne_eq`, `LFunctionTrivChar_eq_mul_riemannZeta`).
  В этом файле построен χ_p = (·/p) : DirichletCharacter ℂ p (через `quadraticChar`
  + `MulChar.ringHomComp`) и доказаны: χ_p(−1) = −1 при p ≡ 3 (mod 4)
  (`chi_p_neg_one`, `chi_p_odd`), квадратичность и самосопряжённость
  (`chi_p_isQuadratic`, `chi_p_inv`), и **пример значения**: L(χ_p, −(2n)−1) = 0
  (`LFunction_chi_p_neg_odd_values`).

## Осталось доказать в рабочих файлах E-блока
* **E-B-шаг 1 (W-B3)**: `IsPrimitive (chi_p p)` для простого p (conductor-аппарат:
  `DirichletCharacter.conductor`, `changeLevel`, GaussSum-леммы — в mathlib есть;
  кандидат: у квадратичного характера простого модуля нет собственных делителей
  уровня, кроме 1, а mod 1 он тривиален, χ_p ≠ 1 при p > 2).
* **E-B-шаг 2 (W-B4)**: применить ФУ — даёт `feGoal`; упростить χ⁻¹ = χ (`chi_p_inv` ✓)
  и, для явных констант (W-B6), разложить `rootNumber χ_p` через сумму Гаусса
  (`gaussSum`, `AddChar.stdAddChar`; для p ≡ 3 mod 4: τ(χ_p)² = −p, W-C1).
* **E-A/W-D (факторизация)**: `zetaFactorGoal` — эйлеровы произведения ζ_{K} = ζ·L(χ_p)
  на Re s > 1 (коэффициентная форма a_n = #{идеалы нормы n} = Σ_{d|n} χ_p(d); локальная
  классификация простых: инертен/расщепляется/разветвлён ⟺ χ_p(q) = −1/1/0).
* **E-C (W-E1..W-E5)**: `residueGoal` — подстановка r₁=0, r₂=1, reg=1, torsion=2,
  discr=−p в `dedekindZeta_residue_def`; `specialValueGoal` — умножение пределов
  (`tendsto_sub_one_mul_dedekindZeta_nhdsGT` + `riemannZeta_residue_one`) по
  `zetaFactorGoal`. Данные r₁/r₂/reg/torsion для конкретных K7/K11/K19/K23 — заготовки
  W-A2/A3/A4 (для K11 nrRealPlaces/nrComplexPlaces уже доказаны в analytic_ground.lean;
  discr_K11 = −11 — там же; discr_K7/K19/K23 — в witness_p7/p19/p23).
* **E-D (W-E5)**: `glueGoal`/`glueGoalFinal` — арифметическая сумма Дирихле
  h₋ = −(1/p)Σχ(a)a ↔ L(1,χ_p); сумма по a : ZMod p со значениями (a.val : ℂ) уже
  типизирована здесь (`hminusDirichlet`; базовые леммы о сумме представителей — план в
  probe_generalized_bernoulli.lean §(а): ZMod.val_injective + Finset.sum_range_id_mul_two).
  Вещественность/знак L(1,χ_p) (W-C6) — через сопряжение (χ_p — вещественный характер).

## Замечания по импортам/производительности
* Тяжёлые импорты (LSeries.DirichletContinuation, NumberField.DedekindZeta, ClassNumber,
  LegendreSymbol.*) в ath/lean уже собраны (олеаны есть) — компиляция файла ~4 с.
* Значения L(1,χ) НЕ лежат в mathlib готовыми формулами (для L(1,χ_p) нет леммы вида
  π·h/√p — это и есть цель E-C; для тривиального χ есть LFunctionTrivChar_residue_one и
  значения дзеты). Для χ₄-модуля 4 готовых L-значений не нашлось (только χ₄ как MulChar).
* Имя файла/namespace: analytic_L.lean / AnalyticL; конфликтов с witness_*/x_alt_* нет.
-/
