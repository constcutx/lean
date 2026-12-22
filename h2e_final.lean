import h2d_limit
import h2e_assembly
import h2b_psi
import hurwitz_s1
import analytic_L

/-!
# h2e_final.lean — W-E5 ФИНАЛ-МОСТ: Hurwitz-регуляризация → LFunction-в-1
(namespace `H2EFinal`; 0 sorry/axiom/admit/unsafe; rc = 0)

ЗАКРЫТИЕ «ПОСЛЕДНЕГО МОСТА» W-E5 (Hurwitz-регуляризация). Все H2-кирпичи уже доказаны
в ath/lean (h2d_limit.lean — H2D, h2b_psi.lean — H2BPsi, h2e_assembly.lean — H2E,
hurwitz_s1.lean — HurwitzS1); этот файл собирает их и связывает с LFunction-значением в 1.

## ЧТО ДОКАЗАНО ЗДЕСЬ (0 sorry/axiom/admit/unsafe)

1. **Мост форм H2d → H2E** (`h2e_zetaDiffLimit_of_h2d`): кирпич H2D
   `H2D.h2d_limit_gt` (предел разности ζ(s,a) − ζ(s) к `∑' n, h2dDiff a 1 n`)
   переписывается вдоль `H2D.h2d_value_unfolded` (выделение n = 0-члена 1/a)
   и почленного совпадения хвостовых сумм с `H2E.zetaDiffTail` в форму кирпича
   `H2E.zetaDiffLimit a` (предел к `1/a + zetaDiffTail a`).

2. **СБОРКА H2E ПОЛНОСТЬЮ** (`h2e_digamma_closed (a) (ha0) (ha1) : H2E.h2eGoal a`):
   `H2E.h2e_main` (H2d-форма → h1Limit → сложение с γ-пределом) с гипотезами:
   * h_raw := мост-форма H2D-кирпича (п.1),  * h_psi := `H2BPsi.h2e_psi_closed`;
   итог: lim_{s→1⁺}[ζ(s,a) − 1/(s−1)] = −ψ(a) при 0 < a ≤ 1.

3. **hurwitzDigammaGoal-форма** (`hurwitz_digamma_closed (a) : HurwitzS1.hurwitzDigammaGoal a`)
   — в точности def-цель из hurwitz_s1.lean (0 < a → a ≤ 1 → предел = −ψ(a)).

4. ⭐ **ЗАМКНУТАЯ ФОРМА ПРИСВОЕННОГО ЗНАЧЕНИЯ** (`hurwitzZeta_one_digamma`):
   `hurwitzZeta a 1 = −ψ(a) − (γ + log(4π))/2` (0 < a ≤ 1; присвоенное mathlib-значение
   в полюсе s = 1). Доказательство — вычитание двух real-GT пределов:
   (B) hZ a s − 1/(s−1) → −ψ(a)   (наш `h2e_digamma_closed`)  минус
   (A) hZ a s − 1/((s−1)·Γℝ s) → hZ a 1   (mathlib
   `HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one`, real-GT форма),
   разность = −(Γℝ-aux-предел `ZetaAsymptotics.tendsto_Gamma_term_aux`,
   1/(s−1) − 1/Γℝ s/(s−1) → −(γ+log4π)/2), т.е. → (γ+log4π)/2; единственность предела.
   Sanity a = 1: hZ(класс 1) 1 = ζ(1) = (γ − log4π)/2 = −ψ(1) − (γ+log4π)/2 ✓
   (совпадает с `riemannZeta_one`).

5. **LFunction-в-1: разложение до Гурвиц-суммы** (`lfunction_one_hurwitz_sum`, rfl-уровень):
   `L(χ,1) = p^{−1}·Σ_{j : ZMod p} χ(j)·hurwitzZeta (toAddCircle j) 1`
   — это **определение** `DirichletCharacter.LFunction = ZMod.LFunction`
   (в отличие от наивного LSeries, который при Re s ≤ 1 равен 0).

6. ⭐ **СВЕДЕНИЕ L(1,χ_p) К СУММЕ ДИГАММЫ**
   (`LFunction_one_chi_p_eq_neg_sum_digamma`, §5a): для p ≡ 3 (mod 4)
   `L(χ_p,1) = −(1/p)·Σ_{j mod p} χ_p(j)·ψ((j.val)/p)`.
   Сборка: разложение п.5 + почленное значение присвоенного hZ на классе
   `toAddCircle j` (`hurwitzZeta_toAddCircle_one_digamma` — п.4 при a = (j.val)/p ∈ (0,1],
   j ≠ 0; при j = 0 обе части нулевые, χ_p(0) = 0) + гашение константы регуляризации:
   `Σ_j χ_p(j) = 0` (`chi_p_sum_zero`, χ_p ≠ 1 из χ_p(−1) = −1 при p ≡ 3 mod 4).
   Тем самым левая часть `lfunctionBridge` полностью сведена к конечной сумме
   значений дигаммы в рациональных точках — «последний миллиметр» до классической
   формулы Дирихле (π·h₋/√p) — это ЗНАЧЕНИЯ ψ(a/p) (план [III]/[IV] ниже).

## lfunctionBridge: ЧТО ОСТАЛОСЬ (честный анализ, def-цель остаётся открытой)

`DirichletL1Final.lfunctionBridge p` требует:
`DirichletCharacter.LFunction (chi_p p) 1 = L1`, где L1 — сумма условного ряда
`Σ_{k≥0} χ_p(k+1)/(k+1)` (классические частичные суммы), которая Фурье-методом
(glue_l1_assembly/fourier_bridge/hl1_convergence) равна −(π/(p√p))·Σ_a χ_p(a)·a.

Собранный здесь Hurwitz-аппарат сводит левую часть к сумме значений дигаммы:
  L(χ_p,1) = p^{−1}·Σ_j χ_p(j)·hZ(class j, 1)
           = −(1/p)·Σ_j χ_p(j)·ψ((j.val)/p)        (п.4 + Σ_j χ_p(j) = 0)
(формально: χ_p(j)·hZ(class j,1) = χ_p(j)·(−ψ_j − C) почленно, вклад C·Σχ = 0).
Классическая формула Дирихле для НЕТРИВИАЛЬНОГО χ:
  −(1/p)·Σ_j χ_p(j)·ψ((j.val)/p) = −(π/(p√p))·Σ_j χ_p(j)·(j.val)   (p ≡ 3 mod 4)
равносильна (для нечётного χ: ψ(1 − x) = ψ(x) + π·cot(πx), разбиение на пары
{a, p−a}, ∏ sin(π·a/p) по квадратичным вычетам = √p-формулам — значения ψ(a/p)
Гаусса). **В mathlib @5aedf732 этого НЕТ**: Digamma.lean не содержит значений ψ(a/p)
в рациональных точках (нет интегрального представления Гаусса, `digamma_one_sub`
— только отражение), а sinZeta при s = 1 (`sinZeta_two_mul_nat_add_one` при k = 0)
не доказано (условно-сходящиеся ряды Фурье). Поэтому равенство аналитического
значения L(1,χ_p) условному ряду (= π·h₋/√p) — ровно содержание классической
формулы Дирихле — НЕ выводимо из текущего mathlib без новой серии лемм
(значения ψ(a/p) Гаусса или условные ряды Фурье при s = 1).

ТОЧНЫЙ ПЛАН ЗАМЫКАНИЯ `lfunctionBridge` (что нужно добавить):
  [I]  (✅ готово, п.4) hurwitzZeta_one_digamma: hZ(a,1) = −ψ(a) − (γ+log4π)/2;
  [II] (✅ готово, п.5+§5a) L(χ,1) = p^{−1}Σ_j χ(j)·hZ(class j, 1) и, далее,
       = −(1/p)·Σ_j χ_p(j)·ψ((j.val)/p)  (`LFunction_one_chi_p_eq_neg_sum_digamma`);
  [III] (нужно) значения дигаммы ψ(a/p) в рациональных точках (Gauss):
        ψ(a/p) = −γ − log(2p) − (π/2)·cot(πa/p) + 2·Σ_{k=1}^{⌊(p−1)/2⌋}
        cos(2πka/p)·log(2·sin(πk/p)) — mathlib TODO (нет интеграла Гаусса);
        ИЛИ прямое доказательство `sinZeta x 1 = −π·B₁(x)` (docstring
        sinZeta_two_mul_nat_add_one: «верно и при k = 0, НЕ доказано»);
  [IV] (нужно) из [III] сумма −(1/p)Σχ(j)ψ(j/p) для нечётного χ_p (p ≡ 3 mod 4)
        равна −(π/(p√p))Σχ(j)·j: чистая комбинаторика пар {a, p−a} +
        отражение digamma_one_sub + оценка ∏_{вычеты} sin(πa/p) = √p;
  [V] (нужно) Абель-предел: lim_{s→1⁺} Σ_n χ(n)/n^s = L1 (условный ряд) —
        признак Дирихле равномерно по s (по образцу hl1_convergence.lean),
        тогда L(χ,1) = lim_{s→1⁺}L(χ,s) = lim ряда = L1 по непрерывности LFunction
        в 1 (`DirichletCharacter.differentiableAt_LFunction`, χ_p ≠ 1 при p ≡ 3 mod 4).
  Тогда `DirichletL1Final.glueGoal_of_lfunctionBridge` даёт `AnalyticL.glueGoal p`.
  Замечание: шаги [III]+[IV] вместе эквивалентны классической формуле Дирихле
  L(1,χ_p) = π·h₋/√p — глубокий результат; после него [V] автоматически следует
  из единственности значения (обе стороны — предел/значение одного ряда).

## Компиляция
  cwd = ath/lean:  /usr/bin/env LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean h2e_final.lean
(нужны .olean: h2d_limit/h2b_psi/h2e_assembly/hurwitz_s1 — сборка через
`lean -o <stem>.olean <stem>.lean` в ath/lean, см. compile_one.py).
-/

noncomputable section

open scoped Topology Real
open Filter
open Complex

namespace H2EFinal

-- =====================================================================
-- §1. КОНСТАНТЫ РЕГУЛЯРИЗАЦИИ
-- =====================================================================

/-- `γ` Эйлера — Маскерони как ℂ (та же величина, что `H2E.gammaComplex`). -/
def gammaEulerC : ℂ := (Real.eulerMascheroniConstant : ℂ)

/-- Константа Γℝ-регуляризации: `C = (γ + log(4π))/2` ∈ ℂ
(Γℝ'(1) = −C; сдвиг между классическим пределом −ψ(a) и присвоенным
`hurwitzZeta a 1`). -/
def regConst : ℂ :=
  ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * (Real.pi : ℂ))) / 2

-- =====================================================================
-- §2. МОСТ ФОРМ: H2D.h2d_limit_gt (предел к tsum-членов) → H2E.zetaDiffLimit
-- =====================================================================

/-- Почленное равенство: `∑' n, h2dDiff a 1 n = 1/a + H2E.zetaDiffTail (a:ℂ)`
(выделение n = 0-члена 1/(a:ℂ) — из `H2D.h2d_value_unfolded` — и отождествление
хвостовых членов `1/((↑(n+1):ℝ)+a) − 1/(↑(n+1):ℝ)` с `H2E.zetaDiffTail`-членами
`1/(((n:ℂ)+1)+(a:ℂ)) − 1/((n:ℂ)+1)`). -/
lemma h2d_value_eq_zetaDiffTail (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑' n : ℕ, H2D.h2dDiff a 1 n) = (1 : ℂ) / (a : ℂ) + H2E.zetaDiffTail (a : ℂ) := by
  rw [H2D.h2d_value_unfolded a ha0 ha1]
  congr 1
  unfold H2E.zetaDiffTail
  apply tsum_congr
  intro n
  have hx : (((↑(n + 1) : ℝ) + a : ℝ) : ℂ) = ((↑n : ℂ) + 1) + (a : ℂ) := by
    rw [Complex.ofReal_add]
    have h1 : ((↑(n + 1) : ℝ) : ℂ) = ((↑(n + 1) : ℕ) : ℂ) := by simp
    rw [h1]
    rw [Nat.cast_add]
    congr 1
    simp
  have hy : ((↑(n + 1) : ℝ) : ℂ) = (↑n : ℂ) + 1 := by
    norm_num
  simp_rw [hx, hy]

/-- **Мост H2d → H2E**: `H2D.h2d_limit_gt` (предел ζ(s,a) − ζ(s) к
`∑' n, h2dDiff a 1 n`) ⟹ `H2E.zetaDiffLimit a` (тот же предел к
`1/a + zetaDiffTail a`); перенос точки через `h2d_value_eq_zetaDiffTail`. -/
theorem h2e_zetaDiffLimit_of_h2d (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    H2E.zetaDiffLimit a := by
  dsimp [H2E.zetaDiffLimit]
  have h2d := H2D.h2d_limit_gt a ha0 ha1
  have hval : (∑' n : ℕ, H2D.h2dDiff a 1 n) =
      (1 : ℂ) / (a : ℂ) + H2E.zetaDiffTail (a : ℂ) :=
    h2d_value_eq_zetaDiffTail a ha0 ha1
  simpa [hval] using h2d

-- =====================================================================
-- §3. ⭐ ПОЛНАЯ СБОРКА H2E (h2e_main с реальными кирпичами) + hurwitzDigammaGoal
-- =====================================================================

/-- **ГЛАВНАЯ СБОРКА (кирпичи H2d+H2b+ZetaAsymp)**: для 0 < a ≤ 1
`lim_{s→1⁺} [hurwitzZeta a s − 1/(s−1)] = −ψ(a)` — `H2E.h2eGoal a`.
Гипотезы `H2E.h2e_main` закрыты: (h_raw) мост-форма H2D-кирпича
`h2e_zetaDiffLimit_of_h2d`, (h_psi) `H2BPsi.h2e_psi_closed`. -/
theorem h2e_digamma_closed (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) : H2E.h2eGoal a :=
  H2E.h2e_main a (h2e_zetaDiffLimit_of_h2d a ha0 ha1) (H2BPsi.h2e_psi_closed ha0 ha1)

/-- Тот же результат в точной def-форме цели из hurwitz_s1.lean:
`HurwitzS1.hurwitzDigammaGoal a` (0 < a → a ≤ 1 → предел = −ψ(a)). -/
theorem hurwitz_digamma_closed (a : ℝ) : HurwitzS1.hurwitzDigammaGoal a := by
  intro ha0 ha1
  exact h2e_digamma_closed a ha0 ha1

-- =====================================================================
-- §3a. ИМЕНА ПОСТАНОВКИ H2e-ФИНАЛЬНОЙ СКЛЕЙКИ (h2e_final.lean, namespace H2EFinal)
-- =====================================================================

/-- **(1) Мост H2d → H2E** (имя из постановки): для 0 < a ≤ 1 кирпич
`H2D.h2d_limit_gt` (предел разности к `∑' n, h2dDiff a 1 n`, n-от-0:
n = 0-член = 1/a) ⟹ `H2E.zetaDiffLimit a` (форма H2E: предел к `1/a + zetaDiffTail a`);
переиндексация хвоста через `h2d_value_eq_zetaDiffTail` (`H2D.h2d_value_unfolded`:
Σ'ₙ h2dDiff a 1 = 1/a + Σ'_{k≥0}[1/((k+1)+a) − 1/(k+1)]; h2dDiff a 1 0 = 1/a,
нулевые члены 1/(0:ℂ) в римановой части рядов Гурвица отсутствуют — учтено в H2D). -/
theorem h2e_zetaDiff_from_h2d (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) : H2E.zetaDiffLimit a :=
  h2e_zetaDiffLimit_of_h2d a ha0 ha1

/-- **(2) ИТОГ H2e** (имя из постановки): при 0 < a ≤ 1
`HurwitzS1.hurwitzDigammaGoal a` — def-цель из hurwitz_s1.lean:
`lim_{s→1⁺} [hurwitzZeta a s − 1/(s−1)] = −ψ(a)` (гипотезы 0 < a, a ≤ 1 даны явно,
внутри цели они повторяются импликациями — см. def). -/
theorem h2e_final (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) : HurwitzS1.hurwitzDigammaGoal a := by
  intro ha0' ha1'
  exact H2E.h2e_main a (h2e_zetaDiff_from_h2d a ha0 ha1) (H2BPsi.h2e_psi_closed ha0 ha1)

/-- **(2') ИТОГ в raw-Tendsto-форме** (как в постановке): при 0 < a ≤ 1
`lim_{s→1⁺} [hurwitzZeta a s − 1/(s−1)] = −ψ(a)` напрямую (без def-обёртки цели). -/
theorem h2e_final_tendsto (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun s : ℝ => (HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 (-(Complex.digamma (a : ℂ)))) :=
  h2e_digamma_closed a ha0 ha1

-- =====================================================================
-- §3b. SANITY: a = 1/2 (знак и константа предела)
-- =====================================================================

/-- **(3) sanity a = 1/2**: `−ψ(1/2) = γ + 2·log 2` (классическое значение предела
`lim_{s→1⁺}[ζ(s,1/2) − 1/(s−1)]`; из mathlib `Complex.digamma_one_half`:
`ψ(1/2) = −γ − 2·log 2` — знак согласован). -/
lemma h2e_sanity_a_half :
    -Complex.digamma (((1 / 2 : ℝ) : ℂ)) = gammaEulerC + 2 * Complex.log 2 := by
  have hcast : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [hcast, Complex.digamma_one_half]
  dsimp [gammaEulerC]
  ring


-- =====================================================================
-- §4. ⭐ ПРИСВОЕННОЕ ЗНАЧЕНИЕ `hurwitzZeta a 1` (Γℝ-регуляризационный сдвиг)
-- =====================================================================

/-- (A-предел, real-GT форма mathlib-леммы): `hZ a s − 1/((s−1)·Γℝ s) → hZ a 1`
(присвоенное значение в полюсе; mathlib
`HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one` вдоль ℝ → ℂ). -/
lemma tendsto_hurwitz_reg_gt (a : ℝ) :
    Tendsto (fun s : ℝ =>
        (HurwitzZeta.hurwitzZeta a (s : ℂ) -
          1 / ((s : ℂ) - (1 : ℂ)) / Complex.Gammaℝ (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (HurwitzZeta.hurwitzZeta a (1 : ℂ))) := by
  exact (HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one a).comp
    (HurwitzS1.tendsto_ofReal_nhdsGT_one)

/-- разность регуляризаций (B − A): `→ −ψ(a) − hZ a 1` (вычитание п.3-предела и
A-предела). -/
lemma tendsto_diff_reg_gt (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun s : ℝ =>
        (HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - (1 : ℂ))) -
        (HurwitzZeta.hurwitzZeta a (s : ℂ) -
          1 / ((s : ℂ) - (1 : ℂ)) / Complex.Gammaℝ (s : ℂ)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-Complex.digamma (a : ℂ) - HurwitzZeta.hurwitzZeta a (1 : ℂ))) := by
  exact (h2e_digamma_closed a ha0 ha1).sub (tendsto_hurwitz_reg_gt a)

/-- (aux-предел в real-GT форме): `1/(s−1) − 1/Γℝ s/(s−1) → −(γ + log(4π))/2`
(перенос `ZetaAsymptotics.tendsto_Gamma_term_aux`, 𝓝[≠] 1 в ℂ, вдоль ℝ → ℂ
в проколотую окрестность). -/
lemma tendsto_Gammaℝ_aux_gt :
    Tendsto (fun s : ℝ =>
        1 / ((s : ℂ) - (1 : ℂ)) - 1 / Complex.Gammaℝ (s : ℂ) / ((s : ℂ) - (1 : ℂ)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * (Real.pi : ℂ))) / 2)) := by
  exact (ZetaAsymptotics.tendsto_Gamma_term_aux).comp
    (HurwitzS1.tendsto_ofReal_nhdsGT_one_ne)

/-- ⭐ **ЗАМКНУТАЯ ФОРМА ПРИСВОЕННОГО ЗНАЧЕНИЯ**: при 0 < a ≤ 1
`hurwitzZeta a 1 = −ψ(a) − regConst`, где `regConst = (γ + log(4π))/2`.
Мост между классическим H2E-пределом (−ψ(a)) и Γℝ-регуляризованным
(присвоенным) значением: разность пределов = −Γℝ'(1) = regConst. -/
theorem hurwitzZeta_one_digamma (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    HurwitzZeta.hurwitzZeta a (1 : ℂ) = -Complex.digamma (a : ℂ) - regConst := by
  have hD : Tendsto (fun s : ℝ =>
        (HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - (1 : ℂ))) -
        (HurwitzZeta.hurwitzZeta a (s : ℂ) -
          1 / ((s : ℂ) - (1 : ℂ)) / Complex.Gammaℝ (s : ℂ)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-Complex.digamma (a : ℂ) - HurwitzZeta.hurwitzZeta a (1 : ℂ))) :=
    tendsto_diff_reg_gt a ha0 ha1
  have hF : Tendsto (fun s : ℝ =>
        -((1 / ((s : ℂ) - (1 : ℂ)) -
          1 / Complex.Gammaℝ (s : ℂ) / ((s : ℂ) - (1 : ℂ)))))
      (𝓝[>] (1 : ℝ)) (𝓝 regConst) := by
    have h := tendsto_Gammaℝ_aux_gt.neg
    convert h using 1
    dsimp [regConst]
    ring
  have hEq : (fun s : ℝ =>
        (HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - (1 : ℂ))) -
        (HurwitzZeta.hurwitzZeta a (s : ℂ) -
          1 / ((s : ℂ) - (1 : ℂ)) / Complex.Gammaℝ (s : ℂ))) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ =>
        -((1 / ((s : ℂ) - (1 : ℂ)) -
          1 / Complex.Gammaℝ (s : ℂ) / ((s : ℂ) - (1 : ℂ))))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hx : (s : ℂ) - (1 : ℂ) ≠ 0 := by
      intro h
      have hs' : s ≠ 1 := ne_of_gt hs
      apply hs'
      exact Complex.ofReal_inj.mp (sub_eq_zero.mp h)
    have hL : Complex.Gammaℝ (s : ℂ) ≠ 0 := by
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.ofReal_re]
      exact lt_trans zero_lt_one hs
    field_simp [hL, hx]
    ring
  have hD' : Tendsto (fun s : ℝ =>
        (HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - (1 : ℂ))) -
        (HurwitzZeta.hurwitzZeta a (s : ℂ) -
          1 / ((s : ℂ) - (1 : ℂ)) / Complex.Gammaℝ (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 regConst) :=
    (Filter.tendsto_congr' hEq).2 hF
  have huniq := tendsto_nhds_unique hD hD'
  calc
    HurwitzZeta.hurwitzZeta a (1 : ℂ) =
        -Complex.digamma (a : ℂ) - (-Complex.digamma (a : ℂ) -
          HurwitzZeta.hurwitzZeta a (1 : ℂ)) := by ring
    _ = -Complex.digamma (a : ℂ) - regConst := by rw [huniq]

-- =====================================================================
-- §5. LFunction-в-1: разложение до Гурвиц-суммы (определение!) + #check-протокол
-- =====================================================================

/-- **L(χ,1) = p^{−1}·Σ_{j : ZMod p} χ(j)·hZ(toAddCircle j, 1)** — РАЗВЁРНУТОЕ
ОПРЕДЕЛЕНИЕ (`DirichletCharacter.LFunction χ s := ZMod.LFunction χ s`;
`ZMod.LFunction Φ s := N ^ (-s) * ∑ j, Φ j * hurwitzZeta (toAddCircle j) s`),
никакого аналитического продолжения не требуется — так L-функция ЗАДАНА во всех s. -/
lemma lfunction_one_hurwitz_sum (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) :
    DirichletCharacter.LFunction χ (1 : ℂ) =
      (p : ℂ) ^ (-(1 : ℂ)) * ∑ j : ZMod p,
        χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (1 : ℂ) := by
  rfl

/-- Уточнение: `p^{−(1:ℂ)} = (p:ℂ)⁻¹` (переход к обычной обратной величине). -/
lemma cpow_neg_one_of_natCast (p : ℕ) : (p : ℂ) ^ (-(1 : ℂ)) = (p : ℂ)⁻¹ := by
  rw [cpow_neg_one]

/-- нетривиальность χ_p при p ≡ 3 (mod 4): χ_p(−1) = −1 ≠ 1 = 1(−1) ⟹ χ_p ≠ 1. -/
lemma chi_p_ne_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : AnalyticL.chi_p p ≠ 1 := by
  intro h1
  have hv := congrArg (fun ψ : DirichletCharacter ℂ p => ψ (-1 : ZMod p)) h1
  rw [AnalyticL.chi_p_neg_one p hp] at hv
  have hu : IsUnit (-1 : ZMod p) := by
    exact ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
  have hone : (1 : DirichletCharacter ℂ p) (-1 : ZMod p) = 1 := by
    exact MulChar.one_apply (x := (-1 : ZMod p)) hu
  rw [hone] at hv
  norm_num at hv

/-- сумма значений χ_p по всем классам равна 0 (χ_p ≠ 1; `MulChar.sum_eq_zero_of_ne_one`;
слагаемое χ(0) = 0 уже включено). -/
theorem chi_p_sum_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (∑ j : ZMod p, AnalyticL.chi_p p j) = 0 := by
  exact MulChar.sum_eq_zero_of_ne_one (chi_p_ne_one p hp)

/-- значение χ_p в нуле равно нулю (квадратичный характер). -/
lemma chi_p_zero (p : ℕ) [Fact p.Prime] : AnalyticL.chi_p p 0 = 0 := by
  rw [AnalyticL.chi_p_apply]
  rw [MulChar.map_zero (quadraticChar (ZMod p))]
  simp

/-- реальная точка класса: `(j.val : ℝ) / (p : ℝ) ∈ (0, 1]` для j ≠ 0 (p простое). -/
lemma val_div_mem_Ioc {p : ℕ} [Fact p.Prime] {j : ZMod p} (hj : j ≠ 0) :
    (j.val : ℝ) / (p : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
  have hjv_ne : j.val ≠ 0 := by
    intro hv
    apply hj
    have : (j.val : ZMod p) = j := by simp
    rw [← this, hv]
    simp
  have hjv_pos : 0 < j.val := Nat.pos_of_ne_zero hjv_ne
  have hjv_lt : j.val < p := ZMod.val_lt j
  constructor
  · exact div_pos (by exact_mod_cast hjv_pos) hp0
  · have hjR : (j.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hjv_lt)
    rw [div_le_iff₀ hp0]
    simpa using hjR

-- =====================================================================
-- §5a. ⭐ СВЕДЕНИЕ L(1,χ_p) К СУММЕ ДИГАММЫ (Hurwitz-мост для lfunctionBridge)
-- =====================================================================

/-- Значение присвоенного hZ на классе `toAddCircle j` (j ≠ 0):
`hZ(toAddCircle j, 1) = −ψ((j.val)/p) − regConst` — из `hurwitzZeta_one_digamma`
применённой к вещественной точке `a = (j.val : ℝ) / (p : ℝ) ∈ (0, 1]`.
(Аргумент дигаммы — вложение вещественного `(j.val : ℝ) / (p : ℝ)` в ℂ, в точности
та же форма, что в `hurwitzZeta_one_digamma`.) -/
lemma hurwitzZeta_toAddCircle_one_digamma (p : ℕ) [Fact p.Prime] (j : ZMod p)
    (hj : j ≠ 0) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (1 : ℂ) =
      -Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ) - regConst := by
  have hjI : (j.val : ℝ) / (p : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := val_div_mem_Ioc (p := p) hj
  have hm := hurwitzZeta_one_digamma ((j.val : ℝ) / (p : ℝ)) hjI.1 hjI.2
  rw [ZMod.toAddCircle_apply]
  rw [hm]
  -- hm даёт аргумент дигаммы как одиночное вложение ↑((j.val:ℝ)/(p:ℝ)); в цели —
  -- «распределённое» ℂ-деление ↑(j.val:ℝ)/↑(p:ℝ); мост — Complex.ofReal_div
  rw [← Complex.ofReal_div]

/-- Почленное (по j : ZMod p) тождество: `χ(j)·hZ(class j, 1) = χ(j)·(−ψ_j − C)`
(при j = 0 обе стороны равны 0, т.к. χ(0) = 0). -/
lemma chi_mul_hurwitzZeta_one (p : ℕ) [Fact p.Prime] (j : ZMod p) :
    (AnalyticL.chi_p p) j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (1 : ℂ) =
      (AnalyticL.chi_p p) j *
        (-Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ) - regConst) := by
  by_cases hj : j = 0
  · subst j
    rw [chi_p_zero p]
    ring
  · rw [hurwitzZeta_toAddCircle_one_digamma p j hj]

/-- **Hurwitz-сведение суммы**: `Σ_j χ_p(j)·hZ(class j, 1) = −Σ_j χ_p(j)·ψ((j.val)/p)`
(вклад константы регуляризации исчезает: regConst·Σ_j χ_p(j) = 0). -/
lemma chi_sum_hurwitzZeta_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (∑ j : ZMod p,
        (AnalyticL.chi_p p) j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (1 : ℂ)) =
      -(∑ j : ZMod p,
        (AnalyticL.chi_p p) j * Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ)) := by
  calc
    (∑ j : ZMod p,
        (AnalyticL.chi_p p) j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (1 : ℂ))
        = ∑ j : ZMod p, (AnalyticL.chi_p p) j *
            (-Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ) - regConst) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact chi_mul_hurwitzZeta_one p j
    _ = (∑ j : ZMod p,
            (AnalyticL.chi_p p) j * -Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ)) -
          ∑ j : ZMod p, (AnalyticL.chi_p p) j * regConst := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            ring
    _ = -(∑ j : ZMod p,
            (AnalyticL.chi_p p) j * Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ)) -
          ∑ j : ZMod p, (AnalyticL.chi_p p) j * regConst := by
            have hrew : (∑ j : ZMod p,
                (AnalyticL.chi_p p) j * -Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ)) =
                ∑ j : ZMod p, -((AnalyticL.chi_p p) j *
                  Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
            rw [hrew, Finset.sum_neg_distrib]
    _ = -(∑ j : ZMod p,
            (AnalyticL.chi_p p) j * Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ)) -
          regConst * (∑ j : ZMod p, (AnalyticL.chi_p p) j) := by
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
    _ = -(∑ j : ZMod p,
            (AnalyticL.chi_p p) j * Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ)) := by
            rw [chi_p_sum_zero p hp]
            ring

/-- ⭐ **L(1,χ_p) = −(1/p)·Σ_{j mod p} χ_p(j)·ψ((j.val)/p)** — значение L-функции
Дирихле в s = 1 (АНАЛИТИЧЕСКОЕ, = p^{−1}·Σ_h Гурвиц-сумм по ОПРЕДЕЛЕНИЮ) сведено
к конечной сумме значений дигаммы в рациональных точках. Сборка: разложение
`lfunction_one_hurwitz_sum` + почленное `chi_mul_hurwitzZeta_one` (из
`hurwitzZeta_one_digamma`) + `chi_sum_hurwitzZeta_one` (Σχ = 0 гасит константу
регуляризации). Дальнейшее сведение к −(π/(p√p))Σχ(a)·a требует значений ψ(a/p)
(формулы Гаусса) — не в mathlib (см. docstring файла, план [III]/[IV]). -/
theorem LFunction_one_chi_p_eq_neg_sum_digamma (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      -((p : ℂ)⁻¹) * ∑ j : ZMod p,
        (AnalyticL.chi_p p) j * Complex.digamma (((j.val : ℝ) / (p : ℝ)) : ℂ) := by
  rw [lfunction_one_hurwitz_sum]
  have hsum := chi_sum_hurwitzZeta_one p hp
  rw [hsum]
  have hpown : (p : ℂ) ^ (-(1 : ℂ)) = (p : ℂ)⁻¹ := by
    rw [cpow_neg_one]
  rw [hpown]
  ring

-- =====================================================================
-- §5b. #check-ПРОТОКОЛ: LFunction-в-1 фундамент mathlib + ath (все имена компилируются)
-- =====================================================================

#check DirichletCharacter.LFunction
#check ZMod.LFunction
#check DirichletCharacter.LFunction_eq_LSeries
#check ZMod.LFunction_eq_LSeries
#check ZMod.differentiableAt_LFunction
#check DirichletCharacter.differentiableAt_LFunction
#check ZMod.LFunction_residue_one
#check ZMod.toAddCircle
#check ZMod.toAddCircle_apply
#check MulChar.sum_eq_zero_of_ne_one
#check HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one
#check ZetaAsymptotics.tendsto_Gamma_term_aux
#check Complex.Gammaℝ_one
#check riemannZeta_one
#check AnalyticL.chi_p
#check AnalyticL.chi_p_neg_one
#check AnalyticL.glueGoal
#check H2EFinal.h2e_zetaDiffLimit_of_h2d
#check H2EFinal.h2e_zetaDiff_from_h2d
#check H2EFinal.h2e_final
#check H2EFinal.h2e_final_tendsto
#check H2EFinal.h2e_sanity_a_half
#check H2EFinal.h2e_digamma_closed
#check H2EFinal.hurwitz_digamma_closed
#check H2EFinal.hurwitz_digamma_closed
#check H2EFinal.hurwitzZeta_one_digamma
#check H2EFinal.lfunction_one_hurwitz_sum
#check H2EFinal.chi_p_ne_one
#check H2EFinal.chi_p_sum_zero
#check H2EFinal.chi_p_zero
#check H2EFinal.val_div_mem_Ioc
#check H2EFinal.hurwitzZeta_toAddCircle_one_digamma
#check H2EFinal.chi_mul_hurwitzZeta_one
#check H2EFinal.chi_sum_hurwitzZeta_one
#check H2EFinal.LFunction_one_chi_p_eq_neg_sum_digamma

end H2EFinal
