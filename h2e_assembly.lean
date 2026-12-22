import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# h2e_assembly.lean — H2E: СБОРКА предела `lim_{s→1⁺} [hurwitzZeta a s − 1/(s−1)] = −ψ(a)`

Задача H2e (аналитическая ТЧ, project ath/lean, mathlib @5aedf732): собрать классический
предел (цель `HurwitzS1.hurwitzDigammaGoal` из hurwitz_s1.lean)

    `H2E.h2eGoal a`:  lim_{s→1⁺} (ζ(s,a) − 1/(s−1)) = −ψ(a)          (0 < a ≤ 1)

через РАЗЛОЖЕНИЕ с **n-сдвигом** (НЕ (n+1)-сдвиг! — проверено в постановке задачи):

    ζ(s,a) − 1/(s−1) = [ζ(s,a) − ζ(s)] + [ζ(s) − 1/(s−1)],
    ζ(s,a) − ζ(s)  →  −ψ(a) − γ        (кирпич H2d: lim = 1/a + Σ_{n≥1}[1/(n+a) − 1/n],
                                          кирпич H2b: Σ_{n≥1}[1/(n+a) − 1/n] = −ψ(a) − γ − 1/a)
    ζ(s) − 1/(s−1) →  γ                (ZetaAsymp — В MATHLIB ЕСТЬ; §2 доказывает real-GT форму)

Матёматика (пересчёт из постановки): при s → 1⁺
  ζ(s,a) − ζ(s) = a^{-s} + Σ_{n≥1}[(n+a)^{-s} − n^{-s}]  →  1/a + Σ_{n≥1}[1/(n+a) − 1/n]
и из ряда дигаммы ψ(a) = −γ − 1/a + Σ_{n≥1}[1/n − 1/(n+a)] (кирпич H2b) следует
  Σ_{n≥1}[1/(n+a) − 1/n] = −ψ(a) − γ − 1/a,  т.е.  ζ(s,a) − ζ(s) → −ψ(a) − γ;
сложение с ζ(s) − 1/(s−1) → γ даёт ζ(s,a) − 1/(s−1) → −ψ(a).  ✓

## Структура файла (namespace H2E; rc = 0; 0 sorry/axiom/admit/unsafe)

* **§1** — определения-«кирпичи» (Prop-цели, закрывают СУБАГЕНТЫ):
  * `gammaComplex` — γ как ℂ (вложение `Real.eulerMascheroniConstant`);
  * `zetaDiffTail a` — хвост ряда разности: `Σ_{k=0}^∞ [1/((k+1)+a) − 1/(k+1)]`
    = `Σ_{n≥1}[1/(n+a) − 1/n]` (в ℂ через `tsum`);
  * `zetaDiffLimit a` — **кирпич H2d** (субагент H2d):
    `lim_{s→1⁺}[ζ(s,a) − ζ(s)] = 1/a + zetaDiffTail a`;
  * `psiTailValue a` — **кирпич H2b** (субагент H2b, форма для H2E):
    `zetaDiffTail a = −ψ(a) − γ − 1/a`
    (= ряд дигаммы `ψ(a) = −γ − 1/a + Σ_{n≥1}[1/n − 1/(n+a)]` с точностью до знака
    слагаемых; в постановке: «Σ[1/(n+a) − 1/n] = −ψ(a) − γ − 1/a»);
  * `h1Limit a` — собранный кирпич h1: `lim[ζ(s,a) − ζ(s)] = −ψ(a) − γ` (H2d+H2b);
  * `gammaLimit` — кирпич h2: `lim[ζ(s) − 1/(s−1)] = γ` при `𝓝[>] 1` (в §2 ДОКАЗАН);
  * `h2eGoal a` / `h2eGoalProp a` — итоговая цель (форма hurwitzDigammaGoal).
* **§2** — `h2e_gamma_gt : gammaLimit` — **РЕАЛЬНОЕ доказательство** (перенос
  `ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right` из ZetaAsymp.lean).
* **§3** — `h2e_final_of_hyp (a) (h1 : h1Limit a) (h2 : gammaLimit) : h2eGoal a` —
  **РЕАЛЬНО**: `Tendsto.add` (сложение пределов при `𝓝[>]`) + ring-тождество
  `hurwitzZeta a s − 1/(s−1) = (hurwitzZeta a s − riemannZeta s) + (riemannZeta s − 1/(s−1))`
  и `(−ψ(a) − γ) + γ = −ψ(a)`.
* **§4** — `h2e_diff_of_hyp (a) (h_raw : zetaDiffLimit a) (h_psi : psiTailValue a) : h1Limit a`
  — **РЕАЛЬНО**: перенос предела вдоль равенства значений
  `1/a + zetaDiffTail a = −ψ(a) − γ` (из `h_psi` чистой ring-подстановкой).
* **§5** — итоговая сборка: `h2e_final`, `h2e_main`, `h2e_main_prop`
  (`h2e_main (a) (h_raw) (h_psi) : h2eGoal a` — с двумя кирпичами-гипотезами H2d/H2b).
* **§6** — sanity: `-digamma 1 = γ` (mathlib `Complex.digamma_one`).

Замечания для координации:
* гипотеза H2a (ряд ζ(s,a) = Σ(n+a)^{-s}, закрывает субагент H2a) НЕ нужна для сборки
  пределов: она поглощена кирпичом H2d (`zetaDiffLimit`); условия `0 < a`, `a ≤ 1`
  — внутри кирпичей (см. `h2eGoalProp`), в самой tendsto-сборке не участвуют;
* субагент H2b закрывает `psiTailValue` (или эквивалент с ψ-рядом — родитель координирует);
* субагент H2d закрывает `zetaDiffLimit` (ряд-предел из series-представления ζ(s,a) − ζ(s)
  с n-сдвигом: 1/a + Σ_{n≥1}[1/(n+a) − 1/n]).
-/

noncomputable section

open scoped Topology Real BigOperators
open Filter
open Complex

namespace H2E

-- =====================================================================
-- §1. «Кирпичи» (определения-цели; закрывают субагенты H2d/H2b/H2a)
-- =====================================================================

/-- константа Эйлера — Маскерони `γ` в ℂ: вложение `Real.eulerMascheroniConstant`
(в mathlib digamma-файлы работают именно с Real-версией: `Complex.digamma_one` и т.п.). -/
def gammaComplex : ℂ := (Real.eulerMascheroniConstant : ℂ)

/-- «хвост» ряда разности ζ(s,a) − ζ(s) при s → 1⁺ (n-сдвиг, Σ_{n≥1}, n = k+1):
`zetaDiffTail a = Σ_{k=0}^∞ [1/((k+1)+a) − 1/(k+1)] = Σ_{n≥1} [1/(n+a) − 1/n]`.
Ряд абсолютно сходится при Re a > 0 (члены ~ −a/n²); значение — через `tsum` в ℂ. -/
def zetaDiffTail (a : ℂ) : ℂ :=
  ∑' k : ℕ, (1 / (((k : ℂ) + 1) + a) - 1 / ((k : ℂ) + 1))

/-- **кирпич H2d** (результат субагента H2d; ζ(s,a) = Σ_{n≥0}(n+a)^{-s} на Re s > 1):
при s → 1⁺ разность ζ(s,a) − ζ(s) стремится к `1/a + Σ_{n≥1}[1/(n+a) − 1/n]`
(выделен n = 0-член `a^{-s}`; остаток сходится к хвосту поточечно/по теореме о пределе
ряда — это и есть содержание H2d). -/
def zetaDiffLimit (a : ℝ) : Prop :=
  Tendsto (fun s : ℝ => HurwitzZeta.hurwitzZeta a (s : ℂ) - riemannZeta (s : ℂ))
    (𝓝[>] (1 : ℝ)) (𝓝 (1 / (a : ℂ) + zetaDiffTail (a : ℂ)))

/-- **кирпич H2b** (результат субагента H2b; эквивалент ряда дигаммы
`ψ(a) = −γ − 1/a + Σ_{n≥1}[1/n − 1/(n+a)]`, умноженного на −1 и переставленного так,
чтобы сумма стояла в той же форме `zetaDiffTail a`, что и в `zetaDiffLimit`):
`Σ_{n≥1}[1/(n+a) − 1/n] = −ψ(a) − γ − 1/a`. -/
def psiTailValue (a : ℝ) : Prop :=
  zetaDiffTail (a : ℂ) = -Complex.digamma (a : ℂ) - gammaComplex - 1 / (a : ℂ)

/-- собранный кирпич h1 (H2d + H2b): `lim_{s→1⁺} [ζ(s,a) − ζ(s)] = −ψ(a) − γ`. -/
def h1Limit (a : ℝ) : Prop :=
  Tendsto (fun s : ℝ => HurwitzZeta.hurwitzZeta a (s : ℂ) - riemannZeta (s : ℂ))
    (𝓝[>] (1 : ℝ)) (𝓝 (-Complex.digamma (a : ℂ) - gammaComplex))

/-- кирпич h2 (ZetaAsymp): `lim_{s→1⁺} [ζ(s) − 1/(s−1)] = γ` (real-GT форма). -/
def gammaLimit : Prop :=
  Tendsto (fun s : ℝ => riemannZeta (s : ℂ) - 1 / ((s : ℂ) - (1 : ℂ)))
    (𝓝[>] (1 : ℝ)) (𝓝 gammaComplex)

/-- ИТОГОВАЯ ЦЕЛЬ H2E (та же форма, что у `HurwitzS1.hurwitzDigammaGoal` без условий):
`lim_{s→1⁺} [ζ(s,a) − 1/(s−1)] = −ψ(a)`. -/
def h2eGoal (a : ℝ) : Prop :=
  Tendsto (fun s : ℝ => HurwitzZeta.hurwitzZeta a (s : ℂ) - 1 / ((s : ℂ) - (1 : ℂ)))
    (𝓝[>] (1 : ℝ)) (𝓝 (-Complex.digamma (a : ℂ)))

/-- полная цель с условиями задачи H2e (0 < a ≤ 1; форма hurwitzDigammaGoal). -/
def h2eGoalProp (a : ℝ) : Prop := 0 < a → a ≤ 1 → h2eGoal a

-- =====================================================================
-- §2. γ-кирпич РЕАЛЬНО (из ZetaAsymp.lean; перенос real-GT формы)
-- =====================================================================

/-- `lim_{s→1⁺} (riemannZeta s − 1/(s−1)) = γ` — прямое применение
`ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right` (уже real-`𝓝[>]`-форма
в mathlib; здесь — явные коэрции ℝ → ℂ). -/
theorem h2e_gamma_gt : gammaLimit := by
  exact ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right

-- =====================================================================
-- §3. СЛОЖЕНИЕ ПРЕДЕЛОВ (каркас с гипотезами-кирпичами h1, h2)
-- =====================================================================

/-- Каркас сборки: если
  h1 : lim_{s→1⁺} [ζ(s,a) − ζ(s)] = −ψ(a) − γ   (кирпич H2d+H2b, см. §4/§5)  и
  h2 : lim_{s→1⁺} [ζ(s) − 1/(s−1)] = γ           (кирпич ZetaAsymp, `h2e_gamma_gt`),
то lim_{s→1⁺} [ζ(s,a) − 1/(s−1)] = −ψ(a).
Доказательство: `Tendsto.add` (сумма пределов при `𝓝[>]`) + ring-тождество
ζ(s,a) − 1/(s−1) = (ζ(s,a) − ζ(s)) + (ζ(s) − 1/(s−1)) и (−ψ(a) − γ) + γ = −ψ(a). -/
theorem h2e_final_of_hyp (a : ℝ) (h1 : h1Limit a) (h2 : gammaLimit) : h2eGoal a := by
  dsimp [h2eGoal, h1Limit, gammaLimit] at *
  -- сложение пределов: (ζ(s,a) − ζ(s)) + (ζ(s) − 1/(s−1)) → (−ψ(a) − γ) + γ
  have hsum_raw := h1.add h2
  -- нормализация точки: (−ψ(a) − γ) + γ = −ψ(a)
  have hpoint : (-Complex.digamma (a : ℂ) - (Real.eulerMascheroniConstant : ℂ)) +
        (Real.eulerMascheroniConstant : ℂ) = -Complex.digamma (a : ℂ) := by
    ring
  have hsum :
      Tendsto (fun s : ℝ =>
          (HurwitzZeta.hurwitzZeta a (s : ℂ) - riemannZeta (s : ℂ)) +
            (riemannZeta (s : ℂ) - 1 / ((s : ℂ) - (1 : ℂ))))
        (𝓝[>] (1 : ℝ)) (𝓝 (-Complex.digamma (a : ℂ))) := by
    simpa [hpoint] using hsum_raw
  -- функция суммы пределов равна целевой: (A − R) + (R − 1/(s−1)) = A − 1/(s−1)
  exact hsum.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    ring)

/-- h1-кирпич + доказанный γ-кирпич (`h2e_gamma_gt`): итог с одной гипотезой. -/
theorem h2e_final (a : ℝ) (h1 : h1Limit a) : h2eGoal a :=
  h2e_final_of_hyp a h1 h2e_gamma_gt

-- =====================================================================
-- §4. СБОРКА КИРПИЧА h1 (H2d + H2b): перенос предела вдоль ring-равенства значений
-- =====================================================================

/-- Из кирпичей H2d (`zetaDiffLimit`: lim = 1/a + хвост) и H2b (`psiTailValue`:
хвост = −ψ(a) − γ − 1/a) следует `h1Limit a` (lim = −ψ(a) − γ):
предел переносится вдоль равенства точек `1/a + хвост = −ψ(a) − γ`, которое есть
чистая ring-подстановка `h_psi` (никаких перестановок рядов — форма `psiTailValue`
подобрана так, чтобы ряд в кирпичах совпадал дословно). -/
theorem h2e_diff_of_hyp (a : ℝ) (h_raw : zetaDiffLimit a) (h_psi : psiTailValue a) :
    h1Limit a := by
  dsimp [h1Limit, zetaDiffLimit] at *
  unfold psiTailValue at h_psi
  -- точка предела: 1/a + хвост = −ψ(a) − γ (чистая ring-подстановка h_psi:
  -- хвост = −ψ(a) − γ − 1/a)
  have hp : 1 / (a : ℂ) + zetaDiffTail (a : ℂ) =
      -Complex.digamma (a : ℂ) - gammaComplex := by
    rw [h_psi]
    ring
  rw [← hp]
  exact h_raw

-- =====================================================================
-- §5. Итоговая сборка (две гипотезы-кирпича H2d/H2b → цель H2e)
-- =====================================================================

/-- Полная сборка H2E из двух кирпичей (субагенты H2d/H2b закрывают гипотезы):
если lim[ζ(s,a) − ζ(s)] = 1/a + Σ[1/(n+a) − 1/n] (H2d) и
Σ[1/(n+a) − 1/n] = −ψ(a) − γ − 1/a (H2b, ряд дигаммы), то
lim_{s→1⁺} [ζ(s,a) − 1/(s−1)] = −ψ(a). -/
theorem h2e_main (a : ℝ) (h_raw : zetaDiffLimit a) (h_psi : psiTailValue a) : h2eGoal a :=
  h2e_final_of_hyp a (h2e_diff_of_hyp a h_raw h_psi) h2e_gamma_gt

/-- h2e_main в форме цели задачи (0 < a → a ≤ 1 → цель). -/
theorem h2e_main_prop (a : ℝ) (h_raw : zetaDiffLimit a) (h_psi : psiTailValue a) :
    h2eGoalProp a := by
  intro _ha0 _ha1
  exact h2e_main a h_raw h_psi

-- =====================================================================
-- §6. Sanity-сверки (независимые, из mathlib)
-- =====================================================================

/-- sanity: −ψ(1) = γ — согласует знак предела при a = 1 с γ-кирпичом
(mathlib `Complex.digamma_one`; ζ(s,1) = ζ(s), так что цель при a = 1 — ровно γ). -/
lemma h2e_sanity_digamma_one : -Complex.digamma (1 : ℂ) = gammaComplex := by
  dsimp [gammaComplex]
  rw [Complex.digamma_one]
  simp

end H2E
