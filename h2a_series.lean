import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# h2a_series.lean — H2a: РЯД Гурвиц-дзеты при Re s > 1 (namespace H2A)

**Вопрос задачи**: `hurwitzZeta a s = Σ_{n≥0} 1/(n+a)^s` для `1 < re s`
(какой параметр `a`?).

**Ответ (найден в mathlib @5aedf732, David Loeffler, файл
`Mathlib/NumberTheory/LSeries/HurwitzZeta.lean`)**: ряд-представление УЖЕ ЕСТЬ
в hasSum-форме:

```
HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re {a : ℝ} (ha : a ∈ Icc 0 1) {s : ℂ}
    (hs : 1 < re s) :
    HasSum (fun n : ℕ ↦ 1 / (n + a : ℂ) ^ s) (hurwitzZeta a s)
```

(строки 72–81 файла; `a : ℝ` — представитель класса в `UnitAddCircle = ℝ ⧸ ℤ`,
гипотеза `0 ≤ a ≤ 1`). Сама `hurwitzZeta` определена как аналитическое/мероморфное
продолжение (через чётную + нечётную части, `hurwitzZetaEven`/`hurwitzZetaOdd` —
Γℝ-механика, см. `HurwitzZetaEven.lean`/`HurwitzZetaOdd.lean`), НЕ как ряд; ряд —
теорема в области сходимости `1 < re s`.

**Этот файл** (namespace H2A) переиспользует mathlib-лемму и фиксирует её
в нужных для родительской задачи формах:
  * `hasSum`-форма с термином `1 / (n + a) ^ s` (точная копия mathlib);
  * `tsum`-форма  `hurwitzZeta a s = ∑' n, 1 / (n + a : ℂ) ^ s`;
  * эквивалентные формы с отрицательной степенью `((n : ℂ) + a) ^ (-s)`
    (через `Complex.cpow_neg : x ^ (-y) = (x ^ y)⁻¹`, безусловную).

Замечание о термине: `x ^ s` для `x : ℂ, s : ℂ` — это `Complex.cpow`
(файл `Analysis/SpecialFunctions/Pow/Complex.lean`); при `0 ≤ a ≤ 1` имеем
`n + a ≥ 0`, и для `n + a > 0` это совпадает с вещественной степенью, но в самой
лемме никакой регулярности не нужно — `cpow` тотален на `ℂ`.

Всё доказано без sorry/axiom/admit/unsafe; rc = 0 (проверено `lake env lean`).
-/

noncomputable section

open scoped Topology BigOperators
open Set Filter Complex

namespace H2A

-- =====================================================================
-- §1. hasSum/tsum: ряд  Σ 1/(n+a)^s = hurwitzZeta a s  при 1 < re s, 0 ≤ a ≤ 1
--      (термин в точности как в mathlib: `1 / (n + a : ℂ) ^ s`)
-- =====================================================================

/-- (H2a-1) hasSum-форма: при `0 ≤ a ≤ 1` и `1 < re s` ряд `Σ 1/(n+a)^s` суммируется
к `hurwitzZeta a s`. Прямое переиспользование
`HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re` (это ровно строка 74 mathlib-файла;
форма термина сохранена дословно). -/
theorem hasSum_hurwitzZeta_of_one_lt_re {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < re s) :
    HasSum (fun n : ℕ => 1 / (n + a : ℂ) ^ s) (HurwitzZeta.hurwitzZeta a s) :=
  HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs

/-- (H2a-2) tsum-форма: `hurwitzZeta a s = ∑' (n : ℕ), 1 / (n + a) ^ s`
при `0 ≤ a ≤ 1`, `1 < re s`. (Постановка H2a: `hurwitzZeta a s = Σ_{n≥0} 1/(n+a)^s`.) -/
theorem hurwitzZeta_eq_tsum_of_one_lt_re {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < re s) :
    HurwitzZeta.hurwitzZeta a s = ∑' n : ℕ, (1 / (n + a : ℂ) ^ s) :=
  (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs).tsum_eq.symm

-- =====================================================================
-- §2. Эквивалентная форма: `(n + a) ^ (-s)` вместо `1 / (n + a) ^ s`
--      (через `Complex.cpow_neg`; термин из постановки задачи:
--       `Σ_{n≥0} ((n:ℂ)+a)^(-s)` с `a : ℝ`, `0 ≤ a ≤ 1`)
-- =====================================================================

/-- hasSum-форма с отрицательной степенью: `Σ ((n : ℂ) + a) ^ (-s)` суммируется
к `hurwitzZeta a s` при `0 ≤ a ≤ 1`, `1 < re s`. -/
theorem hasSum_hurwitzZeta_cpow_neg_of_one_lt_re {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < re s) :
    HasSum (fun n : ℕ => ((n : ℂ) + a) ^ (-s)) (HurwitzZeta.hurwitzZeta a s) := by
  simpa [Complex.cpow_neg, one_div] using
    (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs)

/-- tsum-форма с отрицательной степенью: `hurwitzZeta a s = ∑' n, ((n:ℂ)+a)^(-s)`
при `0 ≤ a ≤ 1`, `1 < re s`. -/
theorem hurwitzZeta_eq_tsum_cpow_neg_of_one_lt_re {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < re s) :
    HurwitzZeta.hurwitzZeta a s = ∑' n : ℕ, ((n : ℂ) + a) ^ (-s) := by
  rw [hurwitzZeta_eq_tsum_of_one_lt_re ha hs]
  refine tsum_congr ?_
  intro n
  rw [Complex.cpow_neg, one_div]

-- =====================================================================
-- §3. Частный случай a = 0 (риманова дзета): согласованность с mathlib
--      `HurwitzZeta.hurwitzZeta_zero : hurwitzZeta 0 = riemannZeta`
-- =====================================================================

/-- При `a = 0` и `1 < re s` ряд Гурвица `Σ (n:ℂ)^(-s)` (n ≥ 0; при n = 0 терм
`0 ^ (-s) = 0`, т.к. `-s ≠ 0`) сходится к `riemannZeta s`. -/
theorem hasSum_nat_cpow_neg_of_one_lt_re {s : ℂ} (hs : 1 < re s) :
    HasSum (fun n : ℕ => (n : ℂ) ^ (-s)) (riemannZeta s) := by
  have hs' : -s ≠ 0 := by
    intro h
    have : re s = 0 := by simpa using congrArg Complex.re h
    linarith
  have hz : HurwitzZeta.hurwitzZeta (0 : ℝ) s = riemannZeta s := by
    simpa using (congrFun HurwitzZeta.hurwitzZeta_zero s)
  rw [← hz]
  simpa [Complex.cpow_neg, one_div] using
    (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (by simp : (0 : ℝ) ∈ Icc 0 1) hs)

-- =====================================================================
-- §4. #check-ПРОТОКОЛ (все имена компилируются; mathlib @5aedf732)
-- =====================================================================

-- --- определение hurwitzZeta (a : UnitAddCircle = ℝ ⧸ ℤ; мероморфное продолжение) ---
#check HurwitzZeta.hurwitzZeta
#check HurwitzZeta.hurwitzZetaEven
#check HurwitzZeta.hurwitzZetaOdd
#check HurwitzZeta.differentiableAt_hurwitzZeta
#check HurwitzZeta.hurwitzZeta_residue_one
#check HurwitzZeta.hurwitzZeta_zero

-- --- ряд-представление при Re s > 1: УЖЕ ЕСТЬ в mathlib (hasSum-форма) ---
#check HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
#check HurwitzZeta.hasSum_expZeta_of_one_lt_re
-- (tsum-версии нет отдельной леммой; выводится HasSum.tsum_eq — см. §1–2 выше)

-- --- cpow: термин (n+a)^s / (n+a)^(-s) ---
#check Complex.cpow
#check Complex.cpow_neg
#check Complex.cpow_zero

-- --- наши переформулировки (namespace H2A) ---
#check H2A.hasSum_hurwitzZeta_of_one_lt_re
#check H2A.hurwitzZeta_eq_tsum_of_one_lt_re
#check H2A.hasSum_hurwitzZeta_cpow_neg_of_one_lt_re
#check H2A.hurwitzZeta_eq_tsum_cpow_neg_of_one_lt_re
#check H2A.hasSum_nat_cpow_neg_of_one_lt_re

-- --- инфраструктура сумм ---
#check HasSum.tsum_eq
#check tsum_congr
#check riemannZeta

-- =====================================================================
-- §5. Выводы для родительской задачи
-- =====================================================================
--
-- * Ряд-представление Гурвиц-дзеты при Re s > 1 **уже доказано в mathlib**:
--   `HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re` — НИЧЕГО нового доказывать не нужно;
--   выше зафиксированы нужные переформулировки (tsum; отрицательные степени).
-- * Параметр: `hurwitzZeta` определён на `UnitAddCircle` (периодичность mod 1);
--   ряд-лемма берёт представитель `a : ℝ` с гипотезой `0 ≤ a ≤ 1`
--   (т.е. «сумма по n ≥ 0 положительных слагаемых n + a»).
-- * Термин: `(n + a : ℂ) ^ s` = `Complex.cpow`; вариант `((n:ℂ)+a)^(-s)` —
--   эквивалентен по безусловной лемме `Complex.cpow_neg`.
-- * Ограничение `1 < re s` в лемме — существенно (область сходимости ряда);
--   вне её действует аналитическое продолжение (hurwitzZetaEven + hurwitzZetaOdd).
--
-- def-цель НЕ требуется: искомая теорема существует в mathlib; файл лишь
-- предоставляет H2A-версии (tsum / cpow_neg) и #check-протокол. 0 sorry/axiom/admit.
-- =====================================================================

end H2A
