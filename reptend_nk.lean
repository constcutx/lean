import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.IntervalCases

-- ============================================================
-- reptend_nk.lean — ОБЩАЯ ТЕОРЕМА О k-х РЕПТЕНДАХ (nth reptend prime).
--
-- Определение (см. ath/docs/nth_reptend_prime.tex): простое P называется
-- k-м рептендом в базе b, если мультипликативный порядок b по модулю P
-- равен (P − 1)/k, т.е. 1/P в базе b имеет период (P − 1)/k.
--
-- Здесь доказывается ОБЩИЙ факт (гипотеза (0) пользователя):
--
--     для простого P и любого k ≠ 0 база периода (P − 1)/k существует
--     в точности тогда, когда k ∣ P − 1;
--
-- откуда немедленно следуют заявленные частные случаи:
--   * 2nd reptend: для любого простого P ≠ 2 существует база периода
--     (P − 1)/2   (гипотеза (1) пользователя);
--   * 4th reptend: если 4 ∣ P − 1, то существует база периода (P − 1)/4
--     (гипотеза (2) пользователя).
--
-- Ключевой вход mathlib: цикличность группы (ZMod p)ˣ для простого p
-- (ZMod.isCyclic_units_prime) + существование образующего
-- (isCyclic_iff_exists_orderOf_eq_natCard) + взятие степени нужного порядка
-- (orderOf_pow_orderOf_div).
--
-- Содержание:
--   §1. HasReptendK — определение «P есть k-й рептенд в некоторой базе»;
--   §2. reptend_exists — ГЛАВНАЯ ТЕОРЕМА: k ∣ P − 1 ⟹ база порядка (P−1)/k (P0);
--   §3. следствия: second_reptend_exists, fourth_reptend_exists,
--       reptend_exists_mul, primitive_root_exists (P0);
--   §4. явные свидетели: 13 (k=2), 7 (k=2), 17 (k=4), 13 (k=4) (P0);
--   §5. reptend_necessary — необходимость k ∣ P − 1 (P1);
--   §6. reptend_iff — полная эквивалентность (P1).
-- ============================================================

namespace ReptendNK

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ
-- ============================================================

/-- «P есть k-й рептенд (nth reptend prime) в некоторой базе»:
существует единица `b` кольца `ZMod p` (т.е. база, взаимно простая с `p`),
мультипликативный порядок которой равен `(p − 1)/k`, что равносильно
`orderOf b * k = p − 1`. -/
def HasReptendK (p k : ℕ) : Prop := ∃ b : (ZMod p)ˣ, orderOf b * k = p - 1

-- ============================================================
-- §2. ГЛАВНАЯ ТЕОРЕМА (P0): существование базы периода (p − 1)/k
-- ============================================================

/-- **Главная теорема.** Для простого `p` и любого `k ∣ p − 1` в группе
`(ZMod p)ˣ` найдётся элемент порядка `(p − 1)/k`.

Доказательство: группа `(ZMod p)ˣ` циклична (`ZMod.isCyclic_units_prime`),
берём её образующий `g` порядка `p − 1`; тогда `g ^ ((p−1)/((p−1)/k))`
имеет порядок `(p − 1)/k` по `orderOf_pow_orderOf_div`. -/
theorem reptend_exists (p k : ℕ) [Fact p.Prime] (hk : k ∣ p - 1) :
    ∃ b : (ZMod p)ˣ, orderOf b = (p - 1) / k := by
  have hp : p.Prime := Fact.out
  -- k ≠ 0: иначе 0 ∣ p − 1 влекло бы p − 1 = 0, т.е. p = 1 < 2.
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h : p - 1 = 0 := Nat.eq_zero_of_zero_dvd hk
    have hp2 : 2 ≤ p := hp.two_le
    omega
  -- образующий группы единиц
  obtain ⟨g, hg⟩ :=
    isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  -- Nat.card (ZMod p)ˣ = p − 1
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hg' : orderOf g = p - 1 := hg.trans hcard
  -- (p − 1)/k делит порядок образующего
  have hdvd : (p - 1) / k ∣ orderOf g := by
    rw [hg']
    exact Nat.div_dvd_of_dvd hk
  -- степень образующего нужного порядка
  exact ⟨g ^ (orderOf g / ((p - 1) / k)),
    orderOf_pow_orderOf_div (orderOf_pos g).ne' hdvd⟩

-- ============================================================
-- §3. СЛЕДСТВИЯ (P0)
-- ============================================================

/-- **2nd reptend.** Для любого простого `p ≠ 2` существует база, у которой
`1/p` имеет период `(p − 1)/2` (два цикла длины `(p − 1)/2`).

Для `p ≠ 2` простое `p` нечётно, значит `p − 1` чётно, т.е. `2 ∣ p − 1`. -/
theorem second_reptend_exists (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ b : (ZMod p)ˣ, orderOf b = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  -- p = 2 или p нечётно; второй случай даёт 2 ∣ p − 1.
  obtain ⟨m, hm⟩ := hp.eq_two_or_odd'.resolve_left hp2
  exact reptend_exists p 2 ⟨m, by omega⟩

/-- **4th reptend.** Если `4 ∣ p − 1` (в частности, для простого `p ≡ 1 (mod 4)`),
то существует база, у которой `1/p` имеет период `(p − 1)/4`. -/
theorem fourth_reptend_exists (p : ℕ) [Fact p.Prime] (h4 : 4 ∣ p - 1) :
    ∃ b : (ZMod p)ˣ, orderOf b = (p - 1) / 4 :=
  reptend_exists p 4 h4

/-- Форма главной теоремы «через произведение»: существует база `b`,
для которой `orderOf b * k = p − 1`. -/
theorem reptend_exists_mul (p k : ℕ) [Fact p.Prime] (hk : k ∣ p - 1) :
    ∃ b : (ZMod p)ˣ, orderOf b * k = p - 1 := by
  obtain ⟨b, hb⟩ := reptend_exists p k hk
  exact ⟨b, by rw [hb, Nat.div_mul_cancel hk]⟩

/-- Частный случай `k = 1` — классика: по модулю простого `p` существует
первообразный корень (элемент порядка `p − 1`). -/
theorem primitive_root_exists (p : ℕ) [Fact p.Prime] :
    ∃ b : (ZMod p)ˣ, orderOf b = p - 1 := by
  simpa using reptend_exists p 1 (one_dvd (p - 1))

-- ============================================================
-- §4. ЯВНЫЕ СВИДЕТЕЛИ (P0)
-- ============================================================

/-- 13 — 2nd reptend в базе 4: 4³ = 64 ≡ −1 (mod 13), значит порядок 6 = 12/2. -/
theorem second_reptend_13 : ∃ b : (ZMod 13)ˣ, orderOf b = 6 := by
  refine ⟨ZMod.unitOfCoprime 4 (by decide), ?_⟩
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨?_, ?_⟩
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- 7 — 2nd reptend в базе 2: 2³ = 8 ≡ 1 (mod 7), 2 ≠ 1, значит порядок 3 = 6/2. -/
theorem second_reptend_7 : ∃ b : (ZMod 7)ˣ, orderOf b = 3 := by
  refine ⟨ZMod.unitOfCoprime 2 (by decide), ?_⟩
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨?_, ?_⟩
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- 17 — 4th reptend в базе 4: 4² = 16 ≡ −1 (mod 17), значит порядок 4 = 16/4. -/
theorem fourth_reptend_17 : ∃ b : (ZMod 17)ˣ, orderOf b = 4 := by
  refine ⟨ZMod.unitOfCoprime 4 (by decide), ?_⟩
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨?_, ?_⟩
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- 13 — 4th reptend в базе 3: 3³ = 27 ≡ 1 (mod 13), 3 ≠ 1, значит порядок 3 = 12/4. -/
theorem fourth_reptend_13 : ∃ b : (ZMod 13)ˣ, orderOf b = 3 := by
  refine ⟨ZMod.unitOfCoprime 3 (by decide), ?_⟩
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨?_, ?_⟩
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

-- ============================================================
-- §5. НЕОБХОДИМОСТЬ (P1)
-- ============================================================

set_option linter.unusedVariables false in
/-- Если `p` — k-й рептенд в некоторой базе, то `k ∣ p − 1`:
порядок `orderOf b` и есть нужный делитель.

Гипотеза `hk0 : k ≠ 0` в этом направлении фактически не нужна
(она нужна только в `reptend_iff` и для обратного направления);
сохранена для точного соответствия формулировке критерия. -/
theorem reptend_necessary (p k : ℕ) [Fact p.Prime] (h : HasReptendK p k) (hk0 : k ≠ 0) :
    k ∣ p - 1 := by
  obtain ⟨b, hb⟩ := h
  exact ⟨orderOf b, by rw [← hb, Nat.mul_comm]⟩

-- ============================================================
-- §6. ПОЛНАЯ ЭКВИВАЛЕНТНОСТЬ (P1)
-- ============================================================

/-- **Критерий.** Для простого `p` и `k ≠ 0`: `p` является k-м рептендом
в некоторой базе тогда и только тогда, когда `k ∣ p − 1`. -/
theorem reptend_iff (p k : ℕ) [Fact p.Prime] (hk0 : k ≠ 0) :
    HasReptendK p k ↔ k ∣ p - 1 := by
  constructor
  · intro h
    exact reptend_necessary p k h hk0
  · intro hk
    obtain ⟨b, hb⟩ := reptend_exists p k hk
    exact ⟨b, by rw [hb, Nat.div_mul_cancel hk]⟩

end ReptendNK
