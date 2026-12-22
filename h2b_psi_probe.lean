import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# h2b_psi_probe.lean — H2b-ПРОВЕРКА: Γ-Вейерштрасс-произведение и дигамма-ряд ψ(1+a)

mathlib @5aedf732; файл — #check-протокол + def-цели, БЕЗ тяжёлых доказательств (0 sorry).
Сборка: `cd ath/lean && lake env lean h2b_psi_probe.lean` (rc = 0).

## ИТОГ РАЗВЕДКИ (кратко)

**(1) Γ-Вейерштрасс-произведение: НЕТ.** Ни в `Mathlib/Analysis/SpecialFunctions/Gamma/*`
(Basic, Beta, BohrMollerup, Deligne, Deriv, Digamma; файла Reflecting в этой версии НЕТ —
отражение живёт в `Beta.lean`), ни где-либо ещё в Mathlib нет леммы вида
`Γ(z) = (e^{−γz}/z)·∏_{n≥1} (1+z/n)⁻¹·e^{z/n}` (нет имён с weierstrass/tprod около Gamma;
grep по всему Mathlib: 0 совпадений). Ближайшее, что ЕСТЬ:
* определение Γ интегралом Эйлера (Mellin): `Complex.Gamma_eq_integral`;
* **предельная формула Эйлера**: `Complex.GammaSeq_tendsto_Gamma` —
  `Γ(z) = lim_n n^z·n! / ∏_{j=0}^{n} (z+j)` (pointwise `Tendsto`);
* произведение для sin (эталонный образец всей механики!): `Complex.tendsto_euler_sin_prod`,
  `HasProdLocallyUniformlyOn_euler_sin_prod` — через неё в `Beta.lean` доказано отражение
  `Complex.Gamma_mul_Gamma_one_sub : Γ z · Γ(1−z) = π / sin (π·z)`.

**(2) дигамма-ряд: НЕТ.** `Complex.digamma := logDeriv Gamma` (`digamma_def`); есть только:
функциональное уравнение `digamma_apply_add_one`, итерация `digamma_apply_add_nat`,
значения `digamma_one` (= −γ), `digamma_one_half`, целые `digamma_nat_add_one`,
отражение `digamma_one_sub`, дублирование `digamma_two_mul`, мероморфность.
Никакой series/tsum/интегральной формы нет (TODO файла Digamma.lean: «Prove Gauss' integral
representation of the digamma function»).

**(3) γ-предел: ЕСТЬ (Real).** `Real.eulerMascheroniConstant` +
`tendsto_harmonic_sub_log : H_n − log n → γ`, `tendsto_harmonic_sub_log_add_one`,
границы 1/2 < γ < 2/3, `Real.eulerMascheroniConstant_eq_neg_deriv`. Константы
`Complex.eulerMascheroniConstant` НЕ существует — везде пишется явная коэрция
`(Real.eulerMascheroniConstant : ℂ)` (так сделано и в самом Digamma.lean).

**(4) Механика «лог-производная произведения → ряд» ЕСТЬ** (это ровно инструмент, которым
в mathlib получен ряд котангенса в `Trigonometric/Cotangent.lean`):
`logDeriv_tprod_eq_tsum` (Calculus/LogDerivUniformlyOn.lean) — для локально равномерно
сходящегося произведения `logDeriv (∏' f) = ∑' logDeriv f`; `logDeriv_tendsto`
(Complex/LocallyUniformLimit.lean). В Cotangent.lean по этому образцу:
произведение sin → `tendsto_logDeriv_euler_sin_div` → частичные суммы
`logDeriv_prod_sineTerm_eq_sum_cotTerm` → ряд `cot_series_rep`.
Для ψ-ряда не хватает ТОЛЬКО первого звена: Γ-Вейерштрасс-произведения.

## ОЦЕНКА ОБЪЁМА H2b (до ψ-ряда)

От найденного API до цели `psi_series_goal` (см. §3) недостаёт одного содержательного
нового куска + обвязки (оценка: ~300–600 строк mathlib-уровня, 2–4 сессии):
* **(A) Γ-Вейерштрасс-произведение (главный новый кусок, ~150–300 строк).** Вывод из
  имеющейся предельной формулы Эйлера `Complex.GammaSeq_tendsto_Gamma` стандартным
  преобразованием: частичное произведение `∏_{j=1}^{n}(1+z/j)⁻¹·e^{z/j}`
  = `(s/n^s)·e^{sH_n}·GammaSeq s n` (алгебра с `Complex.exp`, `Complex.log`, cpow);
  `e^{s(H_n − ln n)} → e^{sγ}` из `Real.tendsto_harmonic_sub_log` (перенос ℝ→ℂ, непрерывность
  exp — рутина). Затем локально-равномерная версия: `MultipliableUniformlyOn`-машина из
  `Analysis/Normed/Module/MultipliableUniformlyOn.lean` + мажоранты
  `‖z‖/((n+1)·(n+1−‖z‖))`-типа (образец: `sineTerm_bound_aux` в Cotangent.lean; суммируемость
  `1/n²` даёт `summable_pow_div_add` из `Analysis/PSeries.lean`).
  (Возможный обход A: интегральное представление Гаусса ψ(z) = ∫₀^∞(e^{−t}/t − e^{−zt}/(1−e^{−t}))dt
  + почленное интегрирование — тоже НОВОЕ, не легче.)
* **(B) лог-дифференцирование произведения (~100–200 строк).** Применить
  `logDeriv_tprod_eq_tsum` к Вейерштрасс-произведению на открытом множестве
  `{z | ∀ n, z ≠ −n}` (образец — дословно Cotangent.lean: `tendsto_logDeriv_euler_sin_div`,
  `logDeriv_sineTerm_eq_cotTerm`, `logDeriv_prod_sineTerm_eq_sum_cotTerm`,
  `tendsto_logDeriv_euler_cot_sub`, `summable_cotTerm`, `cot_series_rep'`):
  `logDeriv (1 + z/(n+1))⁻¹·e^{z/(n+1)} = 1/(n+1) − 1/(n+1+z)` — прямо члены ряда.
* **(C) доводка знаков/индексов и Real-версия (h2b_psi_real): рутина.** Связка
  `∑_{n≥0}(1/(n+1) − 1/(n+1+z)) = −1/z + ∑_{n≥1}(1/n − 1/(n+z))` не нужна: def-цели ниже уже
  записаны в согласованной индексации (n от 0, знаменатели (n:ℂ)+1).

Итог: H2b-кирпич «ψ(1+a) = −γ + Σ_{n≥1}(1/n − 1/(n+a))» в mathlib ОТСУТСТВУЕТ; частичная
готовность высокая (γ-предел, digamma-база, произведение-механика — есть; не хватает
Γ-Вейерштрасса).
-/

namespace H2BProbe

open scoped Topology BigOperators
open Filter

-- =====================================================================
-- §1. #check-протокол
-- =====================================================================

-- ---- (а) Gamma: определение и базис ---------------------------------
#check Complex.Gamma
#check Real.Gamma
#check Complex.Gamma_eq_integral            -- (hs : 0 < s.re) : Gamma s = GammaIntegral s
#check Real.Gamma_eq_integral               -- (hs : 0 < s) : Gamma s = GammaIntegral s
#check Complex.GammaIntegral                -- интеграл Эйлера (Mellin), им определена Γ
#check Complex.Gamma_add_one                -- (s : ℂ) (h2 : s ≠ 0) : Gamma (s + 1) = s * Gamma s
#check Real.Gamma_add_one
#check Complex.Gamma_one
#check Complex.Gamma_nat_eq_factorial       -- Gamma (n + 1) = n!
#check Complex.Gamma_ofReal                 -- Complex.Gamma (s : ℂ) = Gamma s
#check Complex.Gamma_zero
#check Complex.Gamma_neg_nat_eq_zero
#check Complex.Gamma_conj
#check Complex.Gamma_one_half_eq            -- значение Γ(1/2) = √π (исп. в digamma_one_half)
#check Real.Gamma_pos_of_pos
#check Real.Gamma_eq_zero_iff               -- Real-версия нулей (s = -m)

-- ---- (а) Gamma: нули/полюса/мероморфность ---------------------------
#check Complex.Gamma_ne_zero                -- (hs : ∀ m : ℕ, s ≠ -m) : Gamma s ≠ 0
#check Complex.Gamma_eq_zero_iff            -- Gamma s = 0 ↔ ∃ m : ℕ, s = -m
#check Complex.Gamma_ne_zero_of_re_pos      -- (hs : 0 < re s) : Gamma s ≠ 0
#check Complex.Gamma_mul_Gamma_one_sub      -- ОТРАЖЕНИЕ: Gamma z * Gamma (1-z) = π / sin (π*z)
#check Real.Gamma_mul_Gamma_one_sub
#check Complex.Gamma_mul_Gamma_add_half     -- Лежандр/удвоение Γ(z)Γ(z+1/2) = 2^{1-2z}√π·Γ(2z)
#check Complex.Gamma_add_nat_div_Gamma_eq   -- Γ(z+n)/Γ(z) = (z)_n (восходящий Похгаммер)
#check Complex.differentiableAt_Gamma       -- (s) (hs : ∀ m : ℕ, s ≠ -m) : DifferentiableAt ℂ Gamma s
#check Complex.continuousAt_Gamma
#check Complex.tendsto_self_mul_Gamma_nhds_zero
#check Complex.not_differentiableAt_Gamma_zero
#check Complex.deriv_Gamma_add_one          -- (s) (hs : s ≠ 0) : deriv Gamma (s+1) = ...
#check Complex.hasDerivAt_Gamma_one         -- HasDerivAt Gamma (-γ) 1 (Complex; γ : ℝ → ℂ)
#check Complex.hasDerivAt_Gamma_one_half
#check Complex.deriv_Gamma_nat              -- (n) : deriv Gamma (n+1) = n! * (-γ + harmonic n)
#check Real.hasDerivAt_Gamma_one
#check Real.hasDerivAt_Gamma_one_half
#check Real.deriv_Gamma_nat
#check Real.differentiableAt_Gamma

-- ---- (а) Γ: предельная формула Эйлера (ЕСТЬ; basis для Вейерштрасса) --
#check Complex.GammaSeq                    -- (s : ℂ) (n : ℕ) := (n:ℂ)^s * n! / ∏ j∈range(n+1), (s+j)
#check Complex.GammaSeq_tendsto_Gamma      -- (s) : Tendsto (GammaSeq s) atTop (𝓝 (Gamma s))
#check Complex.GammaSeq_add_one_left       -- рекуррентность GammaSeq (индукционный шаг)
#check Complex.approx_Gamma_integral_tendsto_Gamma_integral
#check Real.GammaSeq
#check Real.GammaSeq_tendsto_Gamma

-- ---- (б) digamma: определения и свойства ----------------------------
#check Complex.digamma                      -- := logDeriv Gamma  (ℂ → ℂ)
#check Complex.digamma_def                  -- digamma = logDeriv Gamma := rfl
#check Complex.digamma_zero
#check Complex.digamma_one                  -- digamma 1 = -Real.eulerMascheroniConstant
#check Complex.digamma_one_half             -- digamma (1/2) = -2*log 2 - γ
#check Complex.digamma_apply_add_one        -- (s) (hs : ∀ m : ℕ, s ≠ -m) : digamma (s+1) = digamma s + s⁻¹
#check Complex.digamma_apply_add_nat        -- (hs : ∀ m : ℕ, s ≠ -m) (n) : digamma (s+n) = digamma s + ∑ k∈range n, (s+k)⁻¹
#check Complex.digamma_nat_add_one          -- (n) : digamma (n+1) = harmonic n - γ
#check Complex.digamma_one_sub              -- ОТРАЖЕНИЕ: (hs : ∀ n : ℤ, s ≠ n) : digamma (1-s) = digamma s + π*cot(π*s)
#check Complex.digamma_two_mul              -- дублирование ψ(2s) = ½(ψ s + ψ(s+½)) + log 2
#check Complex.meromorphic_digamma          -- Meromorphic digamma
#check HasDerivAt.logDeriv_Gamma            -- logDeriv (fun z ↦ Gamma (g z)) s = a * digamma (g s)
-- TODO Digamma.lean: интегральное представление Гаусса НЕ доказано; рядов НЕТ.

-- ---- (в) eulerMascheroniConstant ------------------------------------
#check Real.eulerMascheroniConstant         -- γ : ℝ (limUnder atTop eulerMascheroniSeq)
#check Real.eulerMascheroniSeq              -- (n) := harmonic n - log (n+1)
#check Real.eulerMascheroniSeq'
#check Real.tendsto_eulerMascheroniSeq      -- eulerMascheroniSeq → γ
#check Real.tendsto_harmonic_sub_log        -- H_n − log n → γ  (главная «γ = lim»-форма)
#check Real.tendsto_harmonic_sub_log_add_one-- H_n − log (n+1) → γ
#check Real.one_half_lt_eulerMascheroniConstant
#check Real.eulerMascheroniConstant_lt_two_thirds
#check Real.eulerMascheroniConstant_eq_neg_deriv  -- γ = -deriv Real.Gamma 1
#check (Real.eulerMascheroniConstant : ℂ)   -- ℂ-формы нет; используется явная коэрция
-- ⚠️ Complex.eulerMascheroniConstant НЕ СУЩЕСТВУЕТ (grep по Mathlib: только Real).

-- ---- (г) harmonic ----------------------------------------------------
#check harmonic                             -- harmonic : ℕ → ℚ := ∑ i ∈ range n, (i+1)⁻¹
#check harmonic_zero
#check harmonic_succ

-- ---- (д) logDeriv-API (лог-производная; digamma = logDeriv Gamma) ----
#check logDeriv                             -- (f : 𝕜 → 𝕜') := deriv f / f
#check logDeriv_apply
#check logDeriv_mul
#check logDeriv_fun_div
#check logDeriv_comp
#check logDeriv_fun_prod                    -- лог-производная конечного произведения = сумма
#check logDeriv_eq_zero_of_not_differentiableAt
#check Complex.logDeriv_tendsto             -- лог-производная предела произв. = предел (loc. uniform)
#check logDeriv_tprod_eq_tsum               -- ★ logDeriv (∏' i, f i) = ∑' logDeriv (f i)
#check Complex.logDeriv_sin

-- ---- (е) эталон: произведение sin → ряд котангенса (Cotangent.lean) --
#check Complex.tendsto_euler_sin_prod
#check Real.tendsto_euler_sin_prod
#check HasProdLocallyUniformlyOn_euler_sin_prod
#check HasProdUniformlyOn_sineTerm_prod_on_compact
#check sineTerm                             -- (x) (n) := -x^2 / (n+1)^2  (член произв. sin)
#check cotTerm                              -- (x) (n) := 1/(x-(n+1)) + 1/(x+(n+1))
#check summable_cotTerm
#check cot_series_rep'                      -- π·cot(πx) − 1/x = ∑' n, cotTerm x n
#check cot_series_rep                       -- π·cot(πx) = 1/x + ∑' n : ℕ+, ...
#check summable_pow_div_add                 -- суммируемость Σ ‖x‖^k/(n+1)^q (q > 1) — для мажорант

-- =====================================================================
-- §2. def-термины (члены рядов/произведений; типобезопасные, без утверждений
--      о сходимости — она будет частью будущих теорем)
-- =====================================================================

/-- Член дигамма-ряда (n от 0): `1/(n+1) − 1/(n+1+z)`. По индексации
`Σ_{n≥0} = Σ_{m≥1} (1/m − 1/(m+z))` — ровно члены ψ-ряда из Γ-Вейерштрасса. -/
noncomputable def digammaSeriesTerm (z : ℂ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) + 1) - 1 / (((n : ℂ) + 1) + z)

/-- Дигамма-ряд (значение tsum по ℕ; для pole-free z ряд абсолютно сходится,
для прочих z tsum даёт мусорное значение — как обычно). -/
noncomputable def digammaSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, digammaSeriesTerm z n

/-- Член Γ-Вейерштрасс-произведения (n от 0): `(1 + z/(n+1))⁻¹ · e^{z/(n+1)}`. -/
noncomputable def gammaWeierstrassTerm (z : ℂ) (n : ℕ) : ℂ :=
  (1 + z / ((n : ℂ) + 1))⁻¹ * Complex.exp (z / ((n : ℂ) + 1))

/-- Γ-Вейерштрасс-произведение (значение tprod; сходимость — предмет будущей теоремы). -/
noncomputable def gammaWeierstrass (z : ℂ) : ℂ :=
  ∏' n : ℕ, gammaWeierstrassTerm z n

/-- Суммируемость членов ψ-ряда (pole-free): отдельная Prop-цель (в будущей теореме —
лемма `Summable (digammaSeriesTerm z)`; доказывается как `summable_cotTerm`:
`1/(n+1) − 1/(n+1+z) = z/((n+1)·(n+1+z))`, мажоранта ‖z‖/(n+1)²·const → `summable_pow_div_add`). -/
def psiSeriesSummable (z : ℂ) : Prop :=
  Summable (digammaSeriesTerm z)

-- =====================================================================
-- §3. def-цели (формат как в hurwitz_s1.lean: Prop-def = именованная цель;
--      для теоремы скопировать тело в `theorem ... : <тело> := by ...`)
-- =====================================================================

/-- (главная ℂ-цель; pole-free z: ∀ n : ℕ, z ≠ -n — ровно гипотеза API Gamma/Digamma)
ψ(z) = −γ − 1/z + Σ_{n≥0} (1/(n+1) − 1/(n+1+z)).
Эквивалентная классическая запись: ψ(z) = −γ − 1/z + Σ_{n≥1}(1/n − 1/(n+z)).
Гипотеза оформлена импликацией (стиль hurwitz_s1.lean `hurwitzDigammaGoal`); параметрическая
форма (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) : Prop — β-эквивалентна. -/
def psi_series_goal (z : ℂ) : Prop :=
  (∀ n : ℕ, z ≠ -(n : ℂ)) →
    Complex.digamma z = - (Real.eulerMascheroniConstant : ℂ) - 1 / z + digammaSeries z

/-- (Γ-Вейерштрасс-произведение, def-цель; pole-free z)
Γ(z) = (e^{−γz}/z)·∏'_{n≥0} (1 + z/(n+1))⁻¹·e^{z/(n+1)}.
В mathlib НЕТ; выводится из `Complex.GammaSeq_tendsto_Gamma` + `Real.tendsto_harmonic_sub_log`
(преобразование Эйлер-предела в Вейерштрасс-произведение). -/
def gamma_weierstrass_goal (z : ℂ) : Prop :=
  (∀ n : ℕ, z ≠ -(n : ℂ)) →
    Complex.Gamma z = 1 / z * Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) * gammaWeierstrass z

/-- (H2b, Real a ∈ (0,1]; ψ(a)-форма, как в ТЗ: термы 1/((n:ℂ)+1) − 1/((n:ℂ)+1+(a:ℂ)))
ψ(a) = −γ − 1/a + Σ_{n≥0} (1/(n+1) − 1/(n+1+a)),  0 < a ≤ 1. -/
def h2b_psi_real (a : ℝ) : Prop :=
  0 < a → a ≤ 1 →
    Complex.digamma (a : ℂ) =
      - (Real.eulerMascheroniConstant : ℂ) - 1 / (a : ℂ) +
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((n : ℂ) + 1) + (a : ℂ)))

/-- (H2b, ψ(1+a)-форма из шапки ТЗ: ψ(1+a) = −γ + Σ_{n≥1}(1/n − 1/(n+a)), 0 < a ≤ 1;
индексация приведена к n от 0: Σ_{n≥0}(1/(n+1) − 1/(n+1+a)) = Σ_{m≥1}(1/m − 1/(m+a))).
Согласовано с digamma-рекурсией: ψ(1+a) = ψ(a) + 1/a (обе части совпадают после
телескопирования; sanities: a=0 → ψ(1) = −γ; a=1 → ψ(2) = 1 − γ = digamma_nat_add_one 1). -/
def h2b_psi_one_add_real (a : ℝ) : Prop :=
  0 < a → a ≤ 1 →
    Complex.digamma ((a : ℂ) + 1) = - (Real.eulerMascheroniConstant : ℂ) + digammaSeries (a : ℂ)

-- =====================================================================
-- §4. скелеты будущих теорем (комментарии; тела — копия def-целей §3)
-- =====================================================================
--
-- theorem gamma_weierstrass {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
--     Complex.Gamma z =
--       1 / z * Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) * gammaWeierstrass z := by ...
--
-- theorem psi_series {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
--     Complex.digamma z =
--       - (Real.eulerMascheroniConstant : ℂ) - 1 / z + digammaSeries z := by ...
--   -- план: psiSeriesSummable z; затем из gamma_weierstrass через logDeriv_tprod_eq_tsum
--   -- (образец: tendsto_logDeriv_euler_sin_div → cot_series_rep' в Cotangent.lean),
--   -- logDeriv члена произведения = 1/(n+1) − 1/(n+1+z), −γ и −1/z от e^{−γz} и 1/z.
--
-- theorem h2b_psi_one_add_real {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
--     Complex.digamma ((a : ℂ) + 1) =
--       - (Real.eulerMascheroniConstant : ℂ) + digammaSeries (a : ℂ) := by ...
--   -- Real-версия для H2b: частный случай psi_series при z = (a:ℂ)+1; связка индексов:
--   -- B := Σ_{n≥0}(1/(n+1) − 1/(n+2+a)), A := Σ_{n≥0}(1/(n+1) − 1/(n+1+a));
--   -- телескоп B − A = Σ(1/(n+1+a) − 1/(n+2+a)) = 1/(1+a), т.е. из
--   -- ψ(1+a) = −γ − 1/(1+a) + B = −γ + A. (Альтернатива: psi_series при z = (a:ℂ)
--   -- + digamma_apply_add_one.)

end H2BProbe
