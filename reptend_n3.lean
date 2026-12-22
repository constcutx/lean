import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralDomain
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

-- ============================================================
-- reptend_n3.lean — 3RD REPTEND (k = 3): «третий рептенд»
-- ============================================================
-- Определение проекта (ath/docs/nth_reptend_prime.tex):
--     P — k-й рептенд в базе b  ⟺  ord_P(b) = (P−1)/k,
-- т.е. период разложения 1/P в базе b равен ровно (P−1)/k.
--
-- Численно подтверждено (ath/research/reptend_n3_check.py: все простые P < 20000,
-- 0 расхождений): 3-й рептенд существует ⟺ 3 | (P−1)/2 ⟺ (для простых) 3 | P−1.
-- Минимальные базы-примеры (P,b): (7,6), (13,5), (19,8), (31,15), (37,8), (43,2),
-- (61,8), (67,3), (73,7), (79,12), (97,19), (103,3).
--
-- ВАЖНО: Nat-деление усекает, поэтому «ord = (P−1)/3» кодируется БЕЗ деления:
--     orderOf b * 3 = p − 1
-- (эквивалентно исходному определению при 3 | p−1 — см. §6 third_reptend_forms;
-- при 3 ∤ p−1 такого b нет вовсе — third_reptend_impossible).
--
-- Содержание:
--   §1. HasThirdReptend — определение (базы — единицы (ZMod p)ˣ);
--   §2. third_reptend_necessary — необходимость: 3 | p−1;
--   §3. third_reptend_13/19/31/37/43/67 — свидетели (ord считается явно);
--   §4. not_third_reptend_5/11 — контрпримеры отсутствия;
--   §5. third_reptend_exists — достаточность для простого p и 3 | p−1
--       (цикличность (ZMod p)ˣ ⟹ b = g³ имеет порядок (p−1)/3);
--   §6. third_reptend_forms / third_reptend_impossible — связь форм.
--
-- В файле нет заглушек-доказательств, пользовательских аксиом, переопределения
-- доверенной проверки ядра и небезопасного кода: все переборы — через `decide`.
-- ============================================================

namespace ReptendN3

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ
-- ============================================================

/-- `HasThirdReptend p` — «у p существует 3-й рептенд»: найдётся такая база `b`
(элемент группы единиц `(ZMod p)ˣ`), что `orderOf b * 3 = p − 1`, т.е. период
разложения `1/p` в базе `b` равен `(p − 1) / 3`.

Почему именно единицы `(ZMod p)ˣ`, а не просто `ZMod p`:
1) период `1/p` в базе `b` определён только при `gcd(b, p) = 1` (иначе
   `b^k ≡ 0` и разложение непериодично); множество таких `b` — ровно `(ZMod p)ˣ`;
2) `orderOf` единицы совпадает с порядком её образа в `ZMod p` (`orderOf_units`),
   так что определение согласовано с «ord_P(b)» из ath/docs/nth_reptend_prime.tex;
3) для простого `p` группа `(ZMod p)ˣ` имеет порядок `p−1`, и `orderOf b ∣ p−1`
   (Лагранж) — вся арифметика идёт в группе, а не в кольце.
Эквивалентная форма через `ZMod p`: `∃ b : ZMod p, IsUnit b ∧ orderOf b * 3 = p − 1`
(каждый элемент ненулевого порядка в `ZMod p` при простом `p` обратим); форма с
единицами выбрана как более прямая и не требующая условия `IsUnit` в определении.

Форма `orderOf b * 3 = p − 1` (вместо `orderOf b = (p − 1) / 3`) выбрана
специально: `Nat`-деление усекает; произведение однозначно кодирует `ord = (p−1)/3`
и не даёт «случайных» решений при `3 ∤ p−1`. -/
def HasThirdReptend (p : ℕ) : Prop := ∃ b : (ZMod p)ˣ, orderOf b * 3 = p - 1

-- ============================================================
-- §2. НЕОБХОДИМОСТЬ (P0): 3-й рептенд ⟹ 3 | p−1
-- ============================================================

/-- Необходимость условия `3 | p−1`: если у `p` есть 3-й рептенд
(`orderOf b * 3 = p−1`), то `3` делит `p−1` (свидетель делимости — сам `orderOf b`). -/
theorem third_reptend_necessary (p : ℕ) (h : HasThirdReptend p) : 3 ∣ p - 1 := by
  obtain ⟨b, hb⟩ := h
  exact ⟨orderOf b, by rw [mul_comm]; exact hb.symm⟩

-- ============================================================
-- §3. СВИДЕТЕЛИ (P0): явные 3-и рептенды для p = 13, 19, 31, 37, 43, 67
-- ============================================================
-- Для каждой пары (p, b) порядок доказывается через `orderOf_eq_iff`:
-- предъявляем b^n = 1 и проверяем b^m ≠ 1 для всех 0 < m < n (конечный перебор —
-- `decide`, т.е. вычисление ядром Lean; доверенная проверка не переопределяется).
-- Равенство порядков в единицах и в ZMod p связывает `orderOf_units`.

/-- p = 13, база b = 5: 5² = 25 ≡ −1 (mod 13) ⟹ 5⁴ ≡ 1, ord = 4; 4·3 = 12. -/
theorem third_reptend_13 : HasThirdReptend 13 := by
  have h5 : orderOf (5 : ZMod 13) = 4 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 4)]
    refine ⟨by decide, ?_⟩
    intro m hm4 hm0
    interval_cases m <;> decide
  refine ⟨ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 13), ?_⟩
  rw [← orderOf_units]
  change orderOf (5 : ZMod 13) * 3 = 13 - 1
  norm_num [h5]

/-- p = 19, база b = 8: 8³ = 512 ≡ −1 (mod 19) ⟹ 8⁶ ≡ 1, ord = 6; 6·3 = 18. -/
theorem third_reptend_19 : HasThirdReptend 19 := by
  have h8 : orderOf (8 : ZMod 19) = 6 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 6)]
    refine ⟨by decide, ?_⟩
    intro m hm6 hm0
    interval_cases m <;> decide
  refine ⟨ZMod.unitOfCoprime 8 (by decide : Nat.Coprime 8 19), ?_⟩
  rw [← orderOf_units]
  change orderOf (8 : ZMod 19) * 3 = 19 - 1
  norm_num [h8]

/-- p = 31, база b = 15: 15² ≡ 8, 15⁴ ≡ 2, 15⁵ ≡ −1 (mod 31) ⟹ ord = 10; 10·3 = 30. -/
theorem third_reptend_31 : HasThirdReptend 31 := by
  have h15 : orderOf (15 : ZMod 31) = 10 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 10)]
    refine ⟨by decide, ?_⟩
    intro m hm10 hm0
    interval_cases m <;> decide
  refine ⟨ZMod.unitOfCoprime 15 (by decide : Nat.Coprime 15 31), ?_⟩
  rw [← orderOf_units]
  change orderOf (15 : ZMod 31) * 3 = 31 - 1
  norm_num [h15]

/-- p = 37, база b = 8: 8³ ≡ −6, 8⁶ ≡ −1 (mod 37) ⟹ ord = 12; 12·3 = 36. -/
theorem third_reptend_37 : HasThirdReptend 37 := by
  have h8 : orderOf (8 : ZMod 37) = 12 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 12)]
    refine ⟨by decide, ?_⟩
    intro m hm12 hm0
    interval_cases m <;> decide
  refine ⟨ZMod.unitOfCoprime 8 (by decide : Nat.Coprime 8 37), ?_⟩
  rw [← orderOf_units]
  change orderOf (8 : ZMod 37) * 3 = 37 - 1
  norm_num [h8]

/-- p = 43, база b = 2: 2⁷ = 128 ≡ −1 (mod 43) ⟹ ord = 14; 14·3 = 42. -/
theorem third_reptend_43 : HasThirdReptend 43 := by
  have h2 : orderOf (2 : ZMod 43) = 14 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 14)]
    refine ⟨by decide, ?_⟩
    intro m hm14 hm0
    interval_cases m <;> decide
  refine ⟨ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 43), ?_⟩
  rw [← orderOf_units]
  change orderOf (2 : ZMod 43) * 3 = 43 - 1
  norm_num [h2]

/-- p = 67, база b = 3: 3¹¹ ≡ −1 (mod 67) ⟹ ord = 22; 22·3 = 66. -/
theorem third_reptend_67 : HasThirdReptend 67 := by
  have h3 : orderOf (3 : ZMod 67) = 22 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 22)]
    refine ⟨by decide, ?_⟩
    intro m hm22 hm0
    interval_cases m <;> decide
  refine ⟨ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 67), ?_⟩
  rw [← orderOf_units]
  change orderOf (3 : ZMod 67) * 3 = 67 - 1
  norm_num [h3]

-- ============================================================
-- §4. КОНТРПРИМЕРЫ ОТСУТСТВИЯ (P0): p = 5, 11
-- ============================================================

/-- p = 5: 3 ∤ 4 = 5−1, поэтому 3-го рептенда нет (следствие §2). -/
theorem not_third_reptend_5 : ¬ HasThirdReptend 5 := by
  intro h
  have h3 := third_reptend_necessary 5 h
  norm_num at h3

/-- p = 11: 3 ∤ 10 = 11−1, поэтому 3-го рептенда нет (следствие §2). -/
theorem not_third_reptend_11 : ¬ HasThirdReptend 11 := by
  intro h
  have h3 := third_reptend_necessary 11 h
  norm_num at h3

-- ============================================================
-- §5. ДОСТАТОЧНОСТЬ (P1, ГЛАВНАЯ ЦЕЛЬ)
-- ============================================================
-- Математика: `(ZMod p)ˣ` для простого p — конечная ЦИКЛИЧЕСКАЯ группа порядка p−1.
-- Цикличность даёт mathlib: `instance [Finite Rˣ] : IsCyclic Rˣ`
-- (Mathlib.RingTheory.IntegralDomain — единицы конечного интегрального кольца
-- цикличны); ZMod p — поле (Mathlib.Algebra.Field.ZMod), значит область целостности,
-- конечность — из Fintype. В циклической группе порядка N есть элемент порядка N
-- (`IsCyclic.exists_ofOrder_eq_natCard`): генератор g, `orderOf g = Nat.card (ZMod p)ˣ`.
-- Кардинальность: `Nat.card (ZMod p)ˣ = Nat.card (ZMod p) − 1 = p − 1`
-- (`Nat.card_units`, `Nat.card_zmod`).
-- Берём b = g³; по `orderOf_pow`:
--     orderOf (g³) = orderOf g / gcd(orderOf g, 3) = (p−1)/gcd(p−1,3),
-- а так как 3 | p−1, то gcd(p−1,3) = 3 (`Nat.gcd_eq_right`), откуда
--     orderOf b = (p−1)/3,  т.е. orderOf b * 3 = p−1 (`Nat.div_mul_cancel`).

/-- Достаточность (главная цель): для простого p из `3 | p−1` следует
существование 3-го рептенда. Свидетель — куб генератора группы единиц. -/
theorem third_reptend_exists (p : ℕ) [Fact p.Prime] (h3 : 3 ∣ p - 1) :
    HasThirdReptend p := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_units, Nat.card_zmod]
  have hg' : orderOf g = p - 1 := by rw [hg, hcard]
  refine ⟨g ^ 3, ?_⟩
  rw [orderOf_pow, hg', Nat.gcd_eq_right h3]
  exact Nat.div_mul_cancel h3

/-- Критерий для простых p: 3-й рептенд существует ⟺ 3 | p−1 (§2 + §5). -/
theorem third_reptend_iff (p : ℕ) [Fact p.Prime] :
    HasThirdReptend p ↔ 3 ∣ p - 1 :=
  ⟨third_reptend_necessary p, third_reptend_exists p⟩

-- ============================================================
-- §6. СВЯЗЬ ФОРМ (P2)
-- ============================================================

/-- При `3 | p−1` форма-произведение и форма-деление эквивалентны:
`orderOf b * 3 = p−1 ↔ orderOf b = (p−1)/3` (в обратную сторону — `Nat.div_mul_cancel`;
в прямую — `Nat.mul_div_cancel`, т.к. `(orderOf b * 3)/3 = orderOf b`). -/
lemma third_reptend_forms {p : ℕ} (b : (ZMod p)ˣ) (h3 : 3 ∣ p - 1) :
    orderOf b * 3 = p - 1 ↔ orderOf b = (p - 1) / 3 := by
  constructor
  · intro h
    rw [← h, Nat.mul_div_cancel (orderOf b) (by norm_num : 0 < 3)]
  · intro h
    rw [h]
    exact Nat.div_mul_cancel h3

/-- Если `3 ∤ p−1`, то элемента `b` с `orderOf b * 3 = p−1` не существует —
«3-го рептенда нет» (для всех p, не только простых; прямое следствие §2). -/
lemma third_reptend_impossible {p : ℕ} (h : ¬ 3 ∣ p - 1) :
    ¬ ∃ b : (ZMod p)ˣ, orderOf b * 3 = p - 1 := by
  rintro ⟨b, hb⟩
  exact h (third_reptend_necessary p ⟨b, hb⟩)

end ReptendN3
