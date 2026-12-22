import Mathlib

open scoped BigOperators

-- ============================================================
-- grams.lean — ТЕОРЕМА F4 (12nnn): ℓ-ГРАММЫ ПОЧТИ РАВНОМЕРНЫ
-- (задача F4 пула, машина M1)
--
-- МАТЕМАТИКА: для full-reptend простого p в базе b остатки длинного
-- деления r_i = b^i mod p пробегают ВСЕ значения 1..p−1 (биекция
-- доказана в conv_s3_real.lean, §6 r3_bijection — здесь не нужна:
-- мы считаем частоты по всем x ∈ [1, p−1]). Значение ℓ-граммы цифр,
-- начинающейся на позиции i (ℓ идущих подряд цифр периода), равно
-- ⌊b^ℓ·r_i/p⌋, поэтому частота значения m (0 ≤ m < b^ℓ) среди всех
-- ℓ-грамм периода есть
--     gr_freq p b ℓ m = # { x ∈ [1, p−1] : (b^ℓ·x)/p = m }.
--
-- КЛЮЧЕВОЙ ФАКТ (свойство floor): (b^ℓ·x)/p = m ⟺ m·p ≤ b^ℓ·x < (m+1)·p
-- (gr_floor_eq_iff: a/c = m ⟺ m·c ≤ a ∧ a < (m+1)·c при c > 0), т.е.
-- x ∈ [m·p/b^ℓ, (m+1)·p/b^ℓ) — полуинтервал вещественной длины p/b^ℓ.
-- Отсюда:
--   * gr_sum_freq: Σ_{m < b^ℓ} gr_freq p b ℓ m = p − 1  — интервалы
--     разбивают {1..p−1}: каждое x даёт ровно одно значение
--     (b^ℓ·x)/p < b^ℓ (gr_digit_lt);
--   * gr_freq_bound: gr_freq p b ℓ m ≤ p/b^ℓ + 1  — «P/b^ℓ + 1»
--     (span-аргумент без ceil: для x₁<x₂ из одной корзины
--     b^ℓ·(x₂−x₁) ≤ p−1, значит x₂−x₁ ≤ (p−1)/b^ℓ, корзина содержит
--     не более (p−1)/b^ℓ + 1 ≤ p/b^ℓ + 1 точек).
-- Вместе: средняя частота (p−1)/b^ℓ ≈ p/b^ℓ, отклонение каждой ≤ +1
-- («почти равномерно»). ВСЁ в ℕ-арифметике; без sorry и без ceil.
--
-- САМОДОСТАТОЧНОСТЬ: import Mathlib; namespace Grams; префикс gr_.
-- rc = 0, 0 sorry. Файл ничего не импортирует из других ath/lean.
-- ============================================================

namespace Grams

-- ============================================================
-- ОПРЕДЕЛЕНИЕ: частота значения m среди ℓ-грамм периода
-- ============================================================

/-- Частота значения m (0 ≤ m < b^ℓ) среди ℓ-грамм полного периода 1/p
в базе b: #{x ∈ [1, p−1] : (b^ℓ·x)/p = m} (x пробегает все 1..p−1 —
остатки r_i; значение ℓ-граммы ⌊b^ℓ·r_i/p⌋ = (b^ℓ·r_i)/p в ℕ). -/
def gr_freq (p b ℓ m : ℕ) : ℕ :=
  ((Finset.Icc 1 (p - 1)).filter (fun x : ℕ => b ^ ℓ * x / p = m)).card

-- ============================================================
-- 1. СВОЙСТВО floor: a/c = m ⟺ m·c ≤ a ∧ a < (m+1)·c (при c > 0)
-- ============================================================

/-- ⌊a/c⌋ = m ⟺ m·c ≤ a ∧ a < (m+1)·c (в ℕ: a/c = m).
(→): a = c·(a/c) + a%c = c·m + a%c (Nat.div_add_mod), a%c < c;
(←): Nat.div_eq_of_lt_le.) -/
theorem gr_floor_eq_iff (a c m : ℕ) (hc : 0 < c) :
    a / c = m ↔ m * c ≤ a ∧ a < (m + 1) * c := by
  constructor
  · intro h
    have hnat : c * m + a % c = a := by
      simpa [h] using (Nat.div_add_mod a c)
    have hmod : a % c < c := Nat.mod_lt a hc
    constructor
    · rw [← hnat]
      rw [mul_comm m c]
      exact Nat.le_add_right (c * m) (a % c)
    · rw [← hnat]
      have hmul : (m + 1) * c = c * m + c := by
        rw [Nat.add_mul, one_mul, mul_comm m c]
      rw [hmul]
      exact Nat.add_lt_add_left hmod (c * m)
  · intro h
    exact Nat.div_eq_of_lt_le h.1 h.2

-- ============================================================
-- 2. ЗНАЧЕНИЕ ℓ-ГРАММЫ < b^ℓ (для x < p; b^ℓ > 0, p > 0)
-- ============================================================

/-- (b^ℓ·x)/p < b^ℓ при x < p: b^ℓ·x < b^ℓ·p ⟹ частное меньше b^ℓ
(Nat.div_lt_iff_lt_mul). -/
theorem gr_digit_lt (p b ℓ x : ℕ) (hp : 0 < p) (he : 0 < b ^ ℓ) (hx : x < p) :
    b ^ ℓ * x / p < b ^ ℓ := by
  have hmul : b ^ ℓ * x < b ^ ℓ * p := Nat.mul_lt_mul_of_pos_left hx he
  exact (Nat.div_lt_iff_lt_mul (x := b ^ ℓ * x) (k := p) (y := b ^ ℓ) hp).mpr hmul

-- ============================================================
-- 3. ПЕРЕФОРМУЛИРОВКА ЧАСТОТЫ ЧЕРЕЗ m·p ≤ b^ℓ·x < (m+1)·p
-- ============================================================

/-- gr_freq = #{x ∈ [1, p−1] : m·p ≤ b^ℓ·x < (m+1)·p} — частота значения
m равна числу x из корзины ⌊b^ℓ·x/p⌋ = m (применение gr_floor_eq_iff). -/
theorem gr_freq_eq_filter (p b ℓ m : ℕ) (hp : 0 < p) :
    gr_freq p b ℓ m =
      ((Finset.Icc 1 (p - 1)).filter
        (fun x : ℕ => m * p ≤ b ^ ℓ * x ∧ b ^ ℓ * x < (m + 1) * p)).card := by
  unfold gr_freq
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  exact gr_floor_eq_iff (b ^ ℓ * x) p m hp

-- ============================================================
-- 4. ВСПОМОГАТЕЛЬНАЯ АРИФМЕТИКА (линейная, omega)
-- ============================================================

/-- a < b ⟹ a ≤ b − 1 (линейно, для любых a b). -/
lemma gr_le_pred_of_lt {a b : ℕ} (h : a < b) : a ≤ b - 1 := by
  omega

/-- ((m+1)·p − 1) − m·p = p − 1 при 0 < p ((m+1)·p = m·p + p; вычитание
m·p сокращается: сначала (m·p + p) − 1 = m·p + (p−1), затем n+m−n = m). -/
lemma gr_sub1 (m p : ℕ) (hp : 0 < p) : ((m + 1) * p - 1) - m * p = p - 1 := by
  have hp1 : 1 ≤ p := by omega
  calc
    ((m + 1) * p - 1) - m * p = (m * p + p - 1) - m * p := by
      rw [Nat.add_mul, one_mul]
    _ = (m * p + (p - 1)) - m * p := by
      rw [Nat.add_sub_assoc hp1]
    _ = p - 1 := by
      rw [Nat.add_sub_cancel_left]

/-- Σ_{m < e} [c = m] = 1 при c < e: среди m ∈ range e ровно один член
(m = c) равен 1 (Finset.sum_eq_single). -/
lemma gr_indicator_sum (e c : ℕ) (hc : c < e) :
    (∑ m ∈ Finset.range e, if c = m then (1 : ℕ) else 0) = 1 := by
  have h0 : ∀ b ∈ Finset.range e, b ≠ c → (if c = b then (1 : ℕ) else 0) = 0 := by
    intro b hb hne
    have hbc : c ≠ b := fun h => hne h.symm
    simp [hbc]
  have h1 : c ∉ Finset.range e → (if c = c then (1 : ℕ) else 0) = 0 := by
    intro hcn
    exact False.elim (hcn (Finset.mem_range.mpr hc))
  simpa using Finset.sum_eq_single c h0 h1

-- ============================================================
-- 5. СУММА ЧАСТОТ ПО ВСЕМ m < b^ℓ РАВНА p − 1 (разбиение корзин)
-- ============================================================

/-- Σ_{m < b^ℓ} gr_freq p b ℓ m = p − 1: каждое x ∈ [1, p−1] даёт ровно
одно значение (b^ℓ·x)/p < b^ℓ, поэтому индикаторные суммы по m
собираются в единицу (двойная сумма + sum_comm + gr_indicator_sum). -/
theorem gr_sum_freq (p b ℓ : ℕ) (hp : 0 < p) (he : 0 < b ^ ℓ) :
    (∑ m ∈ Finset.range (b ^ ℓ), gr_freq p b ℓ m) = p - 1 := by
  let S : Finset ℕ := Finset.Icc 1 (p - 1)
  have hxp : ∀ {x : ℕ}, x ∈ S → x < p := by
    intro x hx
    have hx' : x ∈ Finset.Icc 1 (p - 1) := by simpa [S] using hx
    rw [Finset.mem_Icc] at hx'
    omega
  have hcardS : ∀ m : ℕ,
      gr_freq p b ℓ m = (S.filter (fun x : ℕ => b ^ ℓ * x / p = m)).card := by
    intro m
    unfold gr_freq
    simp [S]
  calc
    (∑ m ∈ Finset.range (b ^ ℓ), gr_freq p b ℓ m)
        = ∑ m ∈ Finset.range (b ^ ℓ),
            (S.filter (fun x : ℕ => b ^ ℓ * x / p = m)).card := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [hcardS]
    _ = ∑ m ∈ Finset.range (b ^ ℓ),
            ∑ x ∈ S, if b ^ ℓ * x / p = m then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [Finset.sum_boole]
            simp
    _ = ∑ x ∈ S, ∑ m ∈ Finset.range (b ^ ℓ),
            if b ^ ℓ * x / p = m then (1 : ℕ) else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ x ∈ S, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro x hx
            simpa using
              gr_indicator_sum (e := b ^ ℓ) (c := b ^ ℓ * x / p)
                (gr_digit_lt p b ℓ x hp he (hxp hx))
    _ = S.card := by
            rw [Finset.sum_const]
            simp
    _ = p - 1 := by
            change (Finset.Icc 1 (p - 1)).card = p - 1
            rw [Nat.card_Icc]
            omega

-- ============================================================
-- 6. ЧАСТОТЫ ЗНАЧЕНИЙ m ≥ b^ℓ РАВНЫ 0 (значений вне диапазона нет)
-- ============================================================

/-- gr_freq p b ℓ m = 0 при m ≥ b^ℓ: все значения (b^ℓ·x)/p (x < p)
меньше b^ℓ (gr_digit_lt), поэтому фильтр пуст. -/
theorem gr_freq_eq_zero_of_ge (p b ℓ m : ℕ) (hp : 0 < p) (he : 0 < b ^ ℓ)
    (hm : b ^ ℓ ≤ m) : gr_freq p b ℓ m = 0 := by
  unfold gr_freq
  rw [Finset.card_eq_zero]
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hx1, hx2⟩
    have hxlt : x < p := by
      rw [Finset.mem_Icc] at hx1
      omega
    have hval : b ^ ℓ * x / p < b ^ ℓ := gr_digit_lt p b ℓ x hp he hxlt
    omega
  · intro hx
    simp at hx

-- ============================================================
-- 7. ВЕРХНЯЯ ГРАНИЦА КАЖДОЙ ЧАСТОТЫ: gr_freq ≤ p/b^ℓ + 1 («±1»)
-- ============================================================

/-- gr_freq p b ℓ m ≤ p/b^ℓ + 1. Идея (без ceil, span-аргумент): все x
корзины лежат между её минимумом mn и максимумом mx (Finset.min'/max'),
а b^ℓ·(mx−mn) ≤ p−1 (оба конца в [m·p, (m+1)·p)), значит
#корзины ≤ (mx−mn)+1 ≤ (p−1)/b^ℓ + 1 ≤ p/b^ℓ + 1. -/
theorem gr_freq_bound (p b ℓ m : ℕ) (hp : 0 < p) (he : 0 < b ^ ℓ) :
    gr_freq p b ℓ m ≤ p / b ^ ℓ + 1 := by
  let U : Finset ℕ :=
    (Finset.Icc 1 (p - 1)).filter
      (fun x : ℕ => m * p ≤ b ^ ℓ * x ∧ b ^ ℓ * x < (m + 1) * p)
  have hsub : (Finset.Icc 1 (p - 1)).filter
        (fun x : ℕ => b ^ ℓ * x / p = m) ⊆ U := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hx1, hx2⟩
    change x ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => m * p ≤ b ^ ℓ * y ∧ b ^ ℓ * y < (m + 1) * p)
    rw [Finset.mem_filter]
    exact ⟨hx1, (gr_floor_eq_iff (b ^ ℓ * x) p m hp).mp hx2⟩
  have hfreq : gr_freq p b ℓ m ≤ U.card := by
    unfold gr_freq
    exact Finset.card_le_card hsub
  by_cases hU : U = ∅
  · have hf : gr_freq p b ℓ m ≤ 0 := by simpa [hU] using hfreq
    exact le_trans hf (Nat.zero_le _)
  · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
    let mn : ℕ := U.min' hne
    let mx : ℕ := U.max' hne
    have hmnU : mn ∈ U := by
      dsimp [mn]
      exact Finset.min'_mem U hne
    have hmxU : mx ∈ U := by
      dsimp [mx]
      exact Finset.max'_mem U hne
    have hmnp : m * p ≤ b ^ ℓ * mn := by
      have hx : mn ∈ Finset.Icc 1 (p - 1) ∧ m * p ≤ b ^ ℓ * mn ∧
          b ^ ℓ * mn < (m + 1) * p := by
        simpa [U, Finset.mem_filter] using hmnU
      exact hx.2.1
    have hmxp : b ^ ℓ * mx < (m + 1) * p := by
      have hx : mx ∈ Finset.Icc 1 (p - 1) ∧ m * p ≤ b ^ ℓ * mx ∧
          b ^ ℓ * mx < (m + 1) * p := by
        simpa [U, Finset.mem_filter] using hmxU
      exact hx.2.2
    have hspan : U ⊆ Finset.Icc mn mx := by
      intro x hx
      rw [Finset.mem_Icc]
      constructor
      · dsimp [mn]
        exact Finset.min'_le U x hx
      · dsimp [mx]
        exact Finset.le_max' U x hx
    have hleU : U.card ≤ (Finset.Icc mn mx).card := Finset.card_le_card hspan
    have hle1 : gr_freq p b ℓ m ≤ (Finset.Icc mn mx).card := le_trans hfreq hleU
    have hspan_le : mx - mn ≤ (p - 1) / b ^ ℓ := by
      have hmain : b ^ ℓ * (mx - mn) ≤ p - 1 := by
        have hbpred : b ^ ℓ * mx ≤ (m + 1) * p - 1 := gr_le_pred_of_lt hmxp
        calc
          b ^ ℓ * (mx - mn) = b ^ ℓ * mx - b ^ ℓ * mn := by
            rw [Nat.mul_sub_left_distrib]
          _ ≤ ((m + 1) * p - 1) - b ^ ℓ * mn :=
            Nat.sub_le_sub_right hbpred (b ^ ℓ * mn)
          _ ≤ ((m + 1) * p - 1) - m * p :=
            Nat.sub_le_sub_left hmnp ((m + 1) * p - 1)
          _ = p - 1 := gr_sub1 m p hp
      exact (Nat.le_div_iff_mul_le (k := b ^ ℓ) (x := mx - mn) (y := p - 1) he).mpr (by
        simpa [mul_comm] using hmain)
    calc
      gr_freq p b ℓ m ≤ mx + 1 - mn := by
        rw [← Nat.card_Icc]
        exact hle1
      _ ≤ (mx - mn) + 1 := by omega
      _ ≤ (p - 1) / b ^ ℓ + 1 := by omega
      _ ≤ p / b ^ ℓ + 1 := by
        have hd : (p - 1) / b ^ ℓ ≤ p / b ^ ℓ := Nat.div_le_div_right (by omega)
        omega

-- ============================================================
-- 8. ФИНАЛ: «ℓ-граммы почти равномерны» (сумма + границы)
-- ============================================================

/-- ФИНАЛ F4: сумма частот всех значений m < b^ℓ равна p − 1 (число
ℓ-грамм в полном периоде), а каждая частота ограничена сверху
p/b^ℓ + 1 — т.е. ℓ-граммы почти равномерны: среднее (p−1)/b^ℓ ≈ p/b^ℓ,
отклонение каждой частоты от среднего не превосходит +1 (а значения
вне диапазона 0 ≤ m < b^ℓ не встречаются: gr_freq_eq_zero_of_ge). -/
theorem gr_almost_uniform (p b ℓ : ℕ) (hp : 0 < p) (he : 0 < b ^ ℓ) :
    (∑ m ∈ Finset.range (b ^ ℓ), gr_freq p b ℓ m) = p - 1 ∧
      (∀ m : ℕ, m < b ^ ℓ → gr_freq p b ℓ m ≤ p / b ^ ℓ + 1) := by
  constructor
  · exact gr_sum_freq p b ℓ hp he
  · intro m hm
    exact gr_freq_bound p b ℓ m hp he

end Grams
