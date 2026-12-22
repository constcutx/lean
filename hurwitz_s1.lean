import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# hurwitz_s1.lean — КИРПИЧ: HurwitzZeta при s = 1 (для glueGoal W-E5)

Сопровождает `ath/docs/glue_goal_notes.md` (§4.3: «HurwitzZeta при s = 1 … нет» — ЧАСТИЧНО
УСТАРЕЛО, см. ниже) и `glue_goal_probe.lean` §5 (#check-протокол). Все имена проверены
компиляцией `#check`-ами ниже в этом снапшоте (mathlib @5aedf732, Lean 4.34.0-rc2).

Сборка (как для прочих файлов ath/lean):
```
cd ath/lean && LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . hurwitz_s1.lean
```
rc = 0; в доказанных леммах нет sorry/axiom/admit/unsafe.

## ГЛАВНЫЙ ИТОГ (кратко)

1. **(H1) полюс 1-го порядка с вычетом 1 — УЖЕ ЕСТЬ В MATHLIB**:
   `HurwitzZeta.hurwitzZeta_residue_one (a : UnitAddCircle) :
     Tendsto (fun s ↦ (s - 1) * hurwitzZeta a s) (𝓝[≠] 1) (𝓝 1)`
   (комплексная проколотая окрестность 1; файл NumberTheory/LSeries/HurwitzZeta.lean,
   David Loeffler). В glue_goal_notes.md §4.3/п.4.3 это НЕ было замечено (там проверялся
   только HurwitzZetaValues.lean — файл ЗНАЧЕНИЙ, который действительно не покрывает s = 1).
   Кирпич-применение в стиле analytic_special.lean §5 (вещественная переменная, s → 1⁺):
   доказано здесь: `HurwitzS1.tendsto_sub_one_mul_hurwitzZeta_gt` (и -circle-вариант).

2. **(H2) разложение ζ(s,a) = 1/(s−1) − ψ(a) + o(1) при s → 1⁺ — В MATHLIB НЕТ**
   (нет ни одной леммы hurwitzZeta ↔ digamma). Ближайшее, что есть:
   * `HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div` и
     `HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one` — Γℝ-регуляризованная
     форма `hurwitzZeta a s − 1/((s−1)·Γℝ s) → hurwitzZeta a 1` (полная окрестность 1,
     предел = ПРИСВОЕННОЕ значение в полюсе). Real-GT версия доказана здесь:
     `tendsto_hurwitzZeta_sub_one_div_Gammaℝ_gt`.
   * Для риманова случая (a ≡ 0): `tendsto_riemannZeta_sub_one_div` (𝓝[≠], ℂ, → γ) и
     `ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right` (𝓝[>], ℝ, → γ);
     `riemannZeta_one : riemannZeta 1 = (γ − log(4π))/2` (присвоенное значение).
     Real-GT форма пере-доказана здесь: `tendsto_riemannZeta_sub_one_div_gt`.
   * Цель зафиксирована def-формой: `HurwitzS1.hurwitzDigammaGoal a`:
     lim_{s→1⁺} (hurwitzZeta a s − 1/(s−1)) = −ψ(a)  (при 0 < a ≤ 1; гипотезы внутри Prop).
     Численная сверка (python3.10, 08.09.2026): a = 1/2: предел = γ + 2·ln 2 ≈ 1.96351
     = −ψ(1/2); a = 1: предел = γ = −ψ(1) (совпадает с mathlib-леммами выше).

3. **(H3) значения — что есть**: `HurwitzZeta.hurwitzZeta_neg_nat` (s = −k, k ≠ 0, через
   полиномы Бернулли), `cosZeta_two_mul_nat` / `sinZeta_two_mul_nat_add_one` (значения
   cos/sin-частей в положительных целых), плюс riemannZeta-значения. Сигнатуры — в
   #check-протоколе §1. НЕ покрыты: s = 0 и s = 1 (TODO HurwitzZetaValues.lean; формула
   `sinZeta_two_mul_nat_add_one` верна и при k = 0, т.е. при s = 1 — явно оговорено в
   docstring теоремы, но не доказано: нужны условно-сходящиеся ряды Фурье).

4. **riemannZeta = hurwitzZeta 0**: `HurwitzZeta.hurwitzZeta_zero : hurwitzZeta 0 = riemannZeta`
   (+ `hurwitzZetaEven_zero`, `cosZeta_zero`, `expZeta_zero`) — #check-протокол §1.

5. **Связь с путём W-E5 (iii)**: в mathlib L-функция УЖЕ определена как сумма Гурвиц-дзет:
   `LFunction Φ s = N ^ (-s) * ∑ j : ZMod N, Φ j * hurwitzZeta (ZMod.toAddCircle j) s`
   (ZMod.lean; для Φ = χ-характера — `DirichletCharacter.LFunction`, #check-нуто в
   analytic_L/glue_goal_probe). Есть `LFunction_residue_one` (→ ΣΦ(j)/N) и
   `differentiableAt_LFunction`. Для нетривиального χ (Σχ(j) = 0) значение L(1,χ) сводится к
   значениям hurwitzZeta (toAddCircle a, 1), которые НЕ доказаны; через H2 они дают классику
   L(1,χ_p) = −(1/p)·Σ_{a=1}^{p−1} χ_p(a)·ψ(a/p) (численно сверено для p = 7: π/√7,
   python 08.09.2026). Для полного glueGoal остаются недостающими в mathlib: (H2-)связь
   hurwitzZeta↔digamma, значения дигаммы ψ(a/p) в рациональных точках (Gauss), либо
   sinZeta-при-s=1 + условно-сходящиеся ряды Фурье.

## Файлы mathlib (для справки)

* `Mathlib/NumberTheory/LSeries/HurwitzZeta.lean` — def `hurwitzZeta`,
  residue-лемма, аналитичность вне s = 1, hasSum в области сходимости, ФУ.
* `HurwitzZetaEven.lean` / `HurwitzZetaOdd.lean` — чётная/нечётная части (hurwitzZetaEven/Odd,
  cosZeta/sinZeta, expZeta = cosZeta + I·sinZeta), Gammaℝ-механика (Complex.Gammaℝ,
  Analysis/SpecialFunctions/Gamma/Deligne.lean).
* `HurwitzZetaValues.lean` — значения (см. H3).  `RiemannZeta.lean` — riemannZeta.
* `NumberTheory/Harmonic/ZetaAsymp.lean` — ζ(s) − 1/(s−1) → γ, ζ 1, ζ'(0).
* `Analysis/SpecialFunctions/Gamma/Digamma.lean` — Complex.digamma (отражение,
  рекуррентность, значения в натуральных; TODO: интегральное представление Гаусса).
-/

noncomputable section

open scoped Topology Real
open Filter
open Complex

namespace HurwitzS1

-- =====================================================================
-- §1. #check-ПРОТОКОЛ: полный API hurwitzZeta @5aedf732 (все имена компилируются;
--      тексты типов зафиксированы в результатах компиляции; см. также
--      glue_goal_probe.lean §5). Ниже — только hurwitz/riemann/digamma-блоки.
-- =====================================================================

-- --- определения (namespace HurwitzZeta; первый аргумент — a : UnitAddCircle = ℝ ⧸ ℤ) ---
#check HurwitzZeta.hurwitzZeta
#check HurwitzZeta.hurwitzZetaEven
#check HurwitzZeta.hurwitzZetaOdd
#check HurwitzZeta.cosZeta
#check HurwitzZeta.sinZeta
#check HurwitzZeta.expZeta
#check Complex.Gammaℝ
-- hurwitzZeta a s = hurwitzZetaEven a s + hurwitzZetaOdd a s; для Re s > 1 и a ∈ [0,1]
-- совпадает с рядом Σ 1/(n+a)^s (hasSum_hurwitzZeta_of_one_lt_re, ниже).

-- --- H1: residue s = 1 (есть!, 𝓝[≠], комплексная проколотая) ---
#check HurwitzZeta.hurwitzZeta_residue_one
#check HurwitzZeta.hurwitzZetaEven_residue_one
#check HurwitzZeta.completedHurwitzZetaEven_residue_one
#check HurwitzZeta.completedHurwitzZetaEven_residue_zero
#check HurwitzZeta.completedCosZeta_residue_zero

-- --- H2-инфраструктура: регулярная часть в s = 1 (Γℝ-регуляризация) ---
#check HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div
#check HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one
#check HurwitzZeta.tendsto_hurwitzZetaEven_sub_one_div_nhds_one

-- --- аналитичность / ряды / функциональное уравнение ---
#check HurwitzZeta.differentiableAt_hurwitzZeta
#check HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta
#check HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
#check HurwitzZeta.hasSum_expZeta_of_one_lt_re
#check HurwitzZeta.hurwitzZeta_one_sub
#check HurwitzZeta.expZeta_one_sub
#check HurwitzZeta.hurwitzZetaEven_one_sub
#check HurwitzZeta.hurwitzZetaOdd_one_sub
#check HurwitzZeta.sinZeta_one_sub

-- --- H3: значения (HurwitzZetaValues.lean) ---
-- ζ(x, −k) = −B_{k+1}(x)/(k+1)  (k ≠ 0, x ∈ [0,1]; формула верна и при k = 0 — не доказано)
#check HurwitzZeta.hurwitzZeta_neg_nat
-- cosZeta x (2k) = (−1)^{k+1} (2π)^{2k} / 2 / (2k)! · B_{2k}(x)  (k ≠ 0)
#check HurwitzZeta.cosZeta_two_mul_nat
-- sinZeta x (2k+1) = (−1)^{k+1} (2π)^{2k+1} / 2 / (2k+1)! · B_{2k+1}(x) (k ≠ 0;
-- docstring: верно и при k = 0 т.е. s = 1, НЕ доказано — условно-сходящиеся ряды Фурье)
#check HurwitzZeta.sinZeta_two_mul_nat_add_one
#check HurwitzZeta.cosZeta_two_mul_nat'
#check HurwitzZeta.sinZeta_two_mul_nat_add_one'
#check HurwitzZeta.hurwitzZetaEven_one_sub_two_mul_nat
#check HurwitzZeta.hurwitzZetaOdd_neg_two_mul_nat

-- --- riemannZeta-связки (RiemannZeta.lean): riemannZeta = hurwitzZeta 0 ---
#check HurwitzZeta.hurwitzZeta_zero
#check HurwitzZeta.hurwitzZetaEven_zero
#check HurwitzZeta.cosZeta_zero
#check HurwitzZeta.expZeta_zero
#check riemannZeta_residue_one
#check riemannZeta_zero
#check riemannZeta_two
#check riemannZeta_neg_nat_eq_bernoulli
#check riemannZeta_two_mul_nat
#check riemannZeta_two_mul_nat'
#check riemannZeta_four

-- --- riemannZeta при s → 1 (ZetaAsymp.lean; γ = Real.eulerMascheroniConstant) ---
#check riemannZeta_one
#check tendsto_riemannZeta_sub_one_div
#check ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right

-- --- digamma (Digamma.lean): Complex.digamma = logDeriv Gamma; TODO файла: Gauss-integral ---
#check Complex.digamma
#check Complex.digamma_def
#check Complex.digamma_zero
#check Complex.digamma_one
#check Complex.digamma_one_half
#check Complex.digamma_apply_add_one
#check Complex.digamma_apply_add_nat
#check Complex.digamma_nat_add_one
#check Complex.digamma_one_sub
#check Real.eulerMascheroniConstant

-- =====================================================================
-- §2. Вложение ℝ → ℂ (технические леммы; как analytic_special.lean §5)
-- =====================================================================

/-- вложение ℝ → ℂ: предел при s → 1⁺ равен 1 -/
lemma tendsto_ofReal_nhdsGT_one :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  rw [← Complex.ofReal_one]
  exact ((continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

/-- вложение ℝ → ℂ: предел при s → 1⁺ в ПРОКОЛОТОЙ окрестности 1 -/
lemma tendsto_ofReal_nhdsGT_one_ne :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  rw [← Complex.ofReal_one]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ => (s : ℂ)) ?h1 ?h2
  · exact tendsto_ofReal_nhdsGT_one
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro h
    have hs' : 1 < s := by simpa using hs
    have hre : (s : ℂ).re = ((1 : ℝ) : ℂ).re := congrArg Complex.re h
    have hs1 : s = 1 := by simpa using hre
    exact (ne_of_gt hs') hs1

-- =====================================================================
-- §3. H1: (s−1)·hurwitzZeta a s → 1 при s → 1⁺ (вещественная переменная)
--      [применение mathlib `HurwitzZeta.hurwitzZeta_residue_one`]
-- =====================================================================

/-- (H1, форма для `a : UnitAddCircle`) предел (s−1)·ζ(s,a) при s → 1⁺ равен 1:
перенос `HurwitzZeta.hurwitzZeta_residue_one` (ℂ, 𝓝[≠]) вдоль вложения ℝ → ℂ.
Это ровно та форма, что нужна для умножения пределов на вещественной оси
(ср. `tendsto_sub_one_mul_riemannZeta_gt` / `tendsto_sub_one_mul_dedekindZeta_nhdsGT`
в analytic_special.lean §5). -/
theorem tendsto_sub_one_mul_hurwitzZeta_gt_circle (a : UnitAddCircle) :
    Tendsto (fun s : ℝ => (((s : ℂ) - 1) * HurwitzZeta.hurwitzZeta a (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  exact (HurwitzZeta.hurwitzZeta_residue_one a).comp tendsto_ofReal_nhdsGT_one_ne

/-- (H1, форма для вещественного параметра `a : ℝ`: `hurwitzZeta a` понимается для класса
`a mod 1`; для `a ∈ [0,1]` это продолжение ряда Σ_{n≥0} 1/(n+a)^s — см.
`HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re`). Прежде в glue_goal_notes.md §4.3 числилось
отсутствующим; на деле прямое следствие имеющейся в mathlib residue-леммы. -/
theorem tendsto_sub_one_mul_hurwitzZeta_gt (a : ℝ) :
    Tendsto (fun s : ℝ => (((s : ℂ) - 1) * HurwitzZeta.hurwitzZeta a (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  exact tendsto_sub_one_mul_hurwitzZeta_gt_circle (a : UnitAddCircle)

/-- Случай a = 0 (риманова дзета): сведение к `riemannZeta_residue_one` — согласованность
H1-кирпича с `HurwitzZeta.hurwitzZeta_zero : hurwitzZeta 0 = riemannZeta`. -/
theorem tendsto_sub_one_mul_riemannZeta_gt :
    Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ))) (𝓝[>] (1 : ℝ))
      (𝓝 (1 : ℂ)) := by
  exact riemannZeta_residue_one.comp tendsto_ofReal_nhdsGT_one_ne

-- =====================================================================
-- §4. H2: константный член разложения при s = 1
-- =====================================================================

/-- Γℝ-регуляризованный предел при s → 1⁺ (вещественная форма mathlib-леммы
`HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one`; предел — ПРИСВОЕННОЕ значение
`hurwitzZeta a 1` в полюсе). Это единственная доказанная в снапшоте «регуляризованная
дигамма-форма»; классическое разложение (см. `hurwitzDigammaGoal` ниже) в mathlib НЕ доказано. -/
theorem tendsto_hurwitzZeta_sub_one_div_Gammaℝ_gt (a : ℝ) :
    Tendsto (fun s : ℝ =>
        (HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - 1) / Gammaℝ (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (HurwitzZeta.hurwitzZeta a (1 : ℂ))) := by
  exact (HurwitzZeta.tendsto_hurwitzZeta_sub_one_div_nhds_one a).comp tendsto_ofReal_nhdsGT_one

/-- Частный случай H2 при a ≡ 0 (риманова дзета): предел ζ(s) − 1/(s−1) при s → 1⁺ равен
γ = −ψ(1) (mathlib: `tendsto_riemannZeta_sub_one_div`, комплексная проколотая версия;
`ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right` — уже real-GT, но с неявными
коэрциями; здесь — явная ℂ-форма). -/
theorem tendsto_riemannZeta_sub_one_div_gt :
    Tendsto (fun s : ℝ => (riemannZeta (s : ℂ) - 1 / ((s : ℂ) - 1))) (𝓝[>] (1 : ℝ))
      (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) := by
  exact tendsto_riemannZeta_sub_one_div.comp tendsto_ofReal_nhdsGT_one_ne

/-- (H2, def-цель; классика: ζ(s,a) = 1/(s−1) − ψ(a) + o(1) при s → 1⁺, 0 < a ≤ 1).

В mathlib @5aedf732 НЕ доказано (нет ни одной леммы hurwitzZeta ↔ digamma). Ближайшая
доказанная форма — `tendsto_hurwitzZeta_sub_one_div_Gammaℝ_gt` (Γℝ-регуляризация).
Из неё цель выводится так: разность регуляризаций
  [hZ a s − 1/(s−1)] − [hZ a s − 1/((s−1)·Γℝ s)] = (1/(s−1))·(1/Γℝ s − 1) → −Γℝ'(1)
и `hasDerivAt_Gammaℝ_one` даёт −Γℝ'(1) = (γ + log(4π))/2 (для a = 0 это делает
`ZetaAsymptotics.tendsto_Gamma_term_aux`), т.е. классическая константа равна
`hurwitzZeta a 1 + (γ + log(4π))/2`; остаётся ОТОЖДЕСТВИТЬ присвоенное значение
`hurwitzZeta a 1` с −ψ(a) − (γ + log(4π))/2 — глубокое новое утверждение (для a = 0
это `riemannZeta_one` из ZetaAsymp: ζ(1) = (γ − log(4π))/2). Санity: a = 1/2 даёт
γ + 2·ln 2 ≈ 1.96351 = −ψ(1/2); a = 1 даёт γ = −ψ(1) (численно, python 08.09.2026).

Замечание для W-E5: из H2 и Σ_{a=0}^{p−1} χ_p(a) = 0 сразу следует классическая
L(1,χ_p) = −(1/p)·Σ_{a=1}^{p−1} χ_p(a)·ψ(a/p) (сверено для p = 7: π/√7 ≈ 1.18741), — но
для неё нужны ещё значения ψ(a/p) (Gauss; в mathlib нет). -/
def hurwitzDigammaGoal (a : ℝ) : Prop :=
  0 < a → a ≤ 1 →
    Tendsto (fun s : ℝ => (HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 (-(Complex.digamma (a : ℂ))))

-- =====================================================================
-- §5. ЧТО ОСТАЛОСЬ ДОСТРОИТЬ В MATHLIB (точный список для H1/H2/glueGoal W-E5)
-- =====================================================================
--
-- [A] (для H1) — НИЧЕГО: residue-лемма есть; real-GT форма доказана выше.
--
-- [B] (для H2, минимальный) классическое разложение: `hurwitzDigammaGoal` (def-цель выше).
--     План: (1) Γℝ-регуляризация уже в mathlib (`tendsto_hurwitzZeta_sub_one_div_nhds_one` +
--     дифференцируемость `Complex.Gammaℝ` в 1, `hasDerivAt_Gammaℝ_one`); (2) нужно НОВОЕ:
--     формула присвоенного значения `hurwitzZeta a 1` для 0 < a ≤ 1 (или прямое
--     доказательство предела); (3) для a = 0 это сделано в ZetaAsymp (`riemannZeta_one`),
--     общий случай — аналог для hurwitzZetaEven/hurwitzZetaOdd (это уже было бы почти
--     готово при [C]).
--
-- [C] значения дигаммы ψ(a/p) в рациональных точках a/p ∈ (0,1) (Gauss-формулы через
--     γ, log, cot) — TODO файла Digamma.lean (нет интегрального представления Гаусса).
--
-- [D] (путь glueGoal (iii)): ZMod-разложение L(s,χ) = N^{−s}·Σ_j χ(j)·ζ(s, j/N) В mathlib
--     ЕСТЬ как определение (`ZMod.LFunction`, `DirichletCharacter.LFunction`; #check в
--     analytic_L/glue_goal_probe), но значение L(1,χ) для нетривиального χ из него
--     не выводится без [B] + [C]. Альтернатива (путь «синус-формула при s = 1»):
--     `sinZeta_two_mul_nat_add_one` при k = 0 (т.е. sinZeta x 1 = −π·(x − 1/2)·(2π)⁰…
--     = −π·B₁(x), docstring самой теоремы) — тоже НЕ доказано (условная сходимость).
--
-- [E] riemannZeta-сторона (для консистентности): уже полна (residue, γ-константа,
--     ζ(1)-значение, ζ(2k), ζ(1−2k), ζ'(0) — ZetaAsymp/HurwitzZetaValues).
--
-- [F] значения hurwitzZeta при s ∈ ℤ, s = 0: не доказано (TODO HurwitzZetaValues.lean).
--
-- Итоговая рекомендация для W-E5: H1 (вычет) доступен уже СЕЙЧАС; для H2 нужен PR в
-- mathlib «hurwitzZeta-digamma constant term at s = 1» (пункты [B]+[C]), после чего
-- glueGoal-путь (iii) замыкается классической формулой Дирихле L(1,χ_p) = −(1/p)Σχ(a)ψ(a/p).
-- =====================================================================

end HurwitzS1
