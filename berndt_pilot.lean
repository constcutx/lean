import giri_freq

/-!
# berndt_pilot.lean — BERNDT-LEAN-1: пилот интервальных сумм Берндта (кирпичи к δ_k)

Первый Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22** (1976),
261–304: интервалы k/8 — гл. 7, h/10 — гл. 8; рабочий обзор и план —
`ath/research/berndt_interval_sums.md`, §2 и §6). Взяты самые дешёвые («0/±») кирпичи;
всё доказано полностью: 0 sorry / axiom / admit.

## Формализовано

* `Isum p a b = Σ_{a≤r≤b} χ_p(r)` — интервальная сумма Берндта (его «quadratic excess» q(I));
* `gamma_eq_Isum`    : `γ_{b,k} = Isum p 1 (k·p/b)` — связь с определением (γ) статьи;
* `Isum_reflect`     : `Isum p (p−b) (p−a) = χ₄(p)·Isum p a b` — отражение r ↦ p−r;
* `Isum_neg_reflect` : при `p ≡ 3 (mod 4)` отражённый интервал даёт минус исходный;
* `Isum_symm_zero`   : `a + b = p` ⟹ `Isum p a b = 0` — симметричный интервал (пары r ↔ p−r);
* `delta_eq_Isum`    : `δ_{b,k} = Isum p (kp/b + 1) ((k+1)p/b)` — мост к δ статьи, формула (3);
* `gamma_compl_eq`   : `γ_{b,b−k} = γ_{b,k}` при `p ≡ 3 (mod 4)`
  (следствие антисимметрии δ `GiriFreq.delta_compl_three` + телескоп).

## Витрины p = 7, 11, 19

Все числа посчитаны питоном заранее (см. `ath/research/berndt_lean1_report.md`, §3)
и затем подтверждены ядром Lean (`decide`) — 0 расхождений: симметричные нули,
отражения ±, значения γ/δ и оба моста.

## Следующий шаг (план — в отчёте)

1. предикат-вход `BerndtTh81_b10` (система γ_{10,k} по Th 8.1) и из него
   `delta_ten_lemma2` (δ-вектор Lemma 2 Гирстмайра) — чистая арифметика ring/norm_num;
2. `BerndtTh71_b8` (система γ_{8,k}, Th 7.1) → `delta_eight_h8`, с уже готовыми
   P1/P2 (`octal_quarter.lean`, `octal_quarter2.lean`).

Сборка (cwd = ath/lean):
  python3 m2_compile.py berndt_pilot.lean --olean --timeout 1800
-/

set_option maxHeartbeats 800000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

namespace BerndtPilot

open GiriFreq

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ: ИНТЕРВАЛЬНАЯ СУММА χ (объект Берндта)
-- ============================================================

/-- Интервальная сумма Берндта: `Isum p a b = Σ_{a ≤ r ≤ b} χ_p(r)`
(«квадратичный избыток» q(I) = Σ_{n∈I} χ(n) по целым точкам отрезка [a, b]). -/
def Isum (p : ℕ) [Fact p.Prime] (a b : ℕ) : ℤ := ∑ r ∈ Finset.Icc a b, chi p r

/-- Мост к определению (γ) статьи: `γ_{b,k} = Σ_{1≤r≤kp/b} χ(r) = Isum p 1 (k·p/b)`
(определения совпадают). -/
theorem gamma_eq_Isum (p b k : ℕ) [Fact p.Prime] :
    gamma p b k = Isum p 1 (k * p / b) := rfl

-- ============================================================
-- §2. ОТРАЖЕНИЕ r ↦ p − r: «0/±»-механика Берндта
-- ============================================================

/-- **Отражение интервальной суммы**: `Σ_{[p−b,p−a]} χ = χ₄(p)·Σ_{[a,b]} χ`
(биекция r ↦ p−r и `chi_compl`: χ(p−r) = χ₄(p)·χ(r)). -/
theorem Isum_reflect (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {a b : ℕ}
    (hab : a ≤ b) (hbp : b ≤ p) :
    Isum p (p - b) (p - a) = ZMod.χ₄ p * Isum p a b := by
  have h1 : ZMod.χ₄ p * Isum p a b = ∑ r ∈ Finset.Icc a b, chi p (p - r) := by
    unfold Isum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact (chi_compl p hp2 (by omega)).symm
  have h2 : (∑ r ∈ Finset.Icc a b, chi p (p - r)) =
      ∑ s ∈ Finset.Icc (p - b) (p - a), chi p s := by
    refine Finset.sum_nbij' (fun r => p - r) (fun s => p - s) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs ⊢
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      omega
    · intro r _
      rfl
  calc Isum p (p - b) (p - a)
      = ∑ s ∈ Finset.Icc (p - b) (p - a), chi p s := rfl
    _ = ∑ r ∈ Finset.Icc a b, chi p (p - r) := h2.symm
    _ = ZMod.χ₄ p * Isum p a b := h1.symm

/-- При `p ≡ 3 (mod 4)` отражение меняет знак: `Σ_{[p−b,p−a]} χ = −Σ_{[a,b]} χ`. -/
theorem Isum_neg_reflect (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {a b : ℕ}
    (hab : a ≤ b) (hbp : b ≤ p) :
    Isum p (p - b) (p - a) = -Isum p a b := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  rw [Isum_reflect p hp2 hab hbp, ZMod.χ₄_nat_three_mod_four hp4]
  ring

/-- **Симметричный интервал**: если `a + b = p`, то сумма χ по [a, b] равна нулю
(пары r ↔ p−r с χ(p−r) = −χ(r), фиксированных точек нет: p нечётно). -/
theorem Isum_symm_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {a b : ℕ}
    (hab : a + b = p) : Isum p a b = 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  by_cases hle : a ≤ b
  · have hbp : b ≤ p := by omega
    have h := Isum_reflect p hp2 hle hbp
    have hpa : p - b = a := by omega
    have hpb : p - a = b := by omega
    rw [hpa, hpb, ZMod.χ₄_nat_three_mod_four hp4] at h
    linarith
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_iff.mpr hle
    simp [Isum, hempty]

-- ============================================================
-- §3. МОСТ К δ: интервальная сумма = δ_{b,k}
-- ============================================================

/-- **δ_{b,k} — это интервальная сумма χ**: `δ_{b,k} = Isum p (kp/b + 1) ((k+1)p/b)`.
Прямое следствие `sum_chi_IC` и описания целых точек интервала через деления
(`IC_eq_Icc_of_lt` / `IC_eq_Icc_of_eq`; в конце учитывается χ(p) = 0). -/
theorem delta_eq_Isum (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (hk : k + 1 ≤ b) :
    delta p b k = Isum p (k * p / b + 1) ((k + 1) * p / b) := by
  rw [← sum_chi_IC p b k]
  rcases lt_or_eq_of_le hk with hlt | heq
  · rw [IC_eq_Icc_of_lt p b k hb hpb hlt]
    rfl
  · rw [IC_eq_Icc_of_eq p b k hb heq]
    have htop : (k + 1) * p / b = p := by
      rw [heq]
      exact Nat.mul_div_cancel_left p hb
    rw [htop]
    unfold Isum
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hkp : k * p / b < p := by
      rw [Nat.div_lt_iff_lt_mul hb]
      calc k * p < b * p := Nat.mul_lt_mul_of_pos_right (by omega) (Fact.out : p.Prime).pos
        _ = p * b := by ring
    have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    have hle : k * p / b + 1 ≤ (p - 1) + 1 := by
      rw [hp_eq]
      exact Nat.succ_le_of_lt hkp
    have hstep := Finset.sum_Icc_succ_top (a := k * p / b + 1) (b := p - 1)
      hle (fun r : ℕ => chi p r)
    rw [hp_eq] at hstep
    rw [hstep, chi_self p, add_zero]

-- ============================================================
-- §4. СИММЕТРИЯ γ: γ_{b,b−k} = γ_{b,k}
-- ============================================================

/-- **Симметрия интервальных сумм** при `p ≡ 3 (mod 4)`: `γ_{b,b−k} = γ_{b,k}`
(следствие антисимметрии δ `delta_compl_three` и индукции по телескопу). -/
theorem gamma_compl_eq (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hpb : ¬ p ∣ b) (hp4 : p % 4 = 3) (hk : k ≤ b) :
    gamma p b (b - k) = gamma p b k := by
  have hstep : ∀ j < b, gamma p b j = gamma p b (b - j) →
      gamma p b (j + 1) = gamma p b (b - (j + 1)) := by
    intro j hjlt ih
    have hdel := delta_compl_three p b j hp2 hb (by omega : j ≤ b - 1) hp4
    rw [delta_eq_gamma_diff p b (b - 1 - j) hb hpb (by omega),
        delta_eq_gamma_diff p b j hb hpb (by omega)] at hdel
    have h1 : (b - 1 - j) + 1 = b - j := by omega
    rw [h1] at hdel
    have h2 : b - (j + 1) = b - 1 - j := by omega
    rw [h2]
    linarith
  have hP : ∀ j, j ≤ b → gamma p b j = gamma p b (b - j) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero, gamma_zero, gamma_self p b hp2 hb]
    | succ j ih => intro hj1; exact hstep j (by omega) (ih (by omega))
  exact (hP k hk).symm

-- ============================================================
-- §5. ВИТРИНЫ p = 7, 11, 19 (числа сверены питоном заранее)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

-- (a) симметричные интервалы (a + b = p): сумма χ = 0 -------------------------

/-- Витрина p = 7: `Isum 7 2 5 = χ(2)+χ(3)+χ(4)+χ(5) = 1−1+1−1 = 0`. -/
theorem symm_zero_seven : Isum 7 2 5 = 0 :=
  Isum_symm_zero 7 (by norm_num) (a := 2) (b := 5) (by norm_num)

/-- Витрина p = 11: `Isum 11 4 7 = χ(4..7) = 1+1−1−1 = 0`. -/
theorem symm_zero_eleven : Isum 11 4 7 = 0 :=
  Isum_symm_zero 11 (by norm_num) (a := 4) (b := 7) (by norm_num)

/-- Витрина p = 19: `Isum 19 7 12 = χ(7..12) = 1−1+1−1+1−1 = 0`. -/
theorem symm_zero_nineteen : Isum 19 7 12 = 0 :=
  Isum_symm_zero 19 (by norm_num) (a := 7) (b := 12) (by norm_num)

-- (b) отражение ± (p ≡ 3 mod 4) ----------------------------------------------

/-- Витрина p = 7: `Isum 7 4 6 = −Isum 7 1 3` (1 = −(−1)). -/
theorem reflect_seven : Isum 7 4 6 = -Isum 7 1 3 :=
  Isum_neg_reflect 7 (by norm_num) (a := 1) (b := 3) (by norm_num) (by norm_num)

/-- Витрина p = 11: `Isum 11 6 10 = −Isum 11 1 5` (3 и −3). -/
theorem reflect_eleven : Isum 11 6 10 = -Isum 11 1 5 :=
  Isum_neg_reflect 11 (by norm_num) (a := 1) (b := 5) (by norm_num) (by norm_num)

/-- Витрина p = 19: `Isum 19 10 17 = −Isum 19 2 9` (2 и −2). -/
theorem reflect_nineteen : Isum 19 10 17 = -Isum 19 2 9 :=
  Isum_neg_reflect 19 (by norm_num) (a := 2) (b := 9) (by norm_num) (by norm_num)

-- (c) числовое ядро (decide): значения заявленных витрин ---------------------

/-- Ядро Lean, p = 7: нуль и оба плеча отражения. -/
theorem values_seven :
    Isum 7 2 5 = 0 ∧ Isum 7 1 3 = 1 ∧ Isum 7 4 6 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Ядро Lean, p = 11. -/
theorem values_eleven :
    Isum 11 4 7 = 0 ∧ Isum 11 1 5 = 3 ∧ Isum 11 6 10 = -3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Ядро Lean, p = 19. -/
theorem values_nineteen :
    Isum 19 7 12 = 0 ∧ Isum 19 2 9 = 2 ∧ Isum 19 10 17 = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- (d) γ-значения: γ_{10,5} = (2−χ(2))·h(−p), у этих p h(−p) = 1 -----------

/-- Витрина p = 7, 11, 19: `γ_{10,5} = 1, 3, 3` (= (2−χ(2))·h(−p), h = 1). -/
theorem gamma_values :
    gamma 7 10 5 = 1 ∧ gamma 11 10 5 = 3 ∧ gamma 19 10 5 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- (e) мосты γ ↔ Isum и δ ↔ Isum ---------------------------------------------

/-- Мост γ ↔ Isum при p = 11: `γ_{10,5} = Isum 11 1 5`. -/
theorem gamma_bridge_eleven : gamma 11 10 5 = Isum 11 1 5 :=
  gamma_eq_Isum 11 10 5

/-- Мост δ ↔ Isum, p = 11, b = 10, k = 1: `δ_{10,1} = Isum 11 2 2` (= −1). -/
theorem delta_bridge_eleven :
    delta 11 10 1 = Isum 11 (1 * 11 / 10 + 1) (2 * 11 / 10) :=
  delta_eq_Isum 11 10 1 (by norm_num) (by decide) (by norm_num)

/-- Мост δ ↔ Isum, p = 19, b = 8, k = 2: `δ_{8,2} = Isum 19 5 7` (= 3). -/
theorem delta_bridge_nineteen :
    delta 19 8 2 = Isum 19 (2 * 19 / 8 + 1) (3 * 19 / 8) :=
  delta_eq_Isum 19 8 2 (by norm_num) (by decide) (by norm_num)

/-- Ядро Lean: δ_{10,1}(11) = −1, δ_{8,1}(11) = −1, δ_{8,2}(19) = 3. -/
theorem delta_values :
    delta 11 10 1 = -1 ∧ delta 11 8 1 = -1 ∧ delta 19 8 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- (f) симметрия γ_{b,b−k} = γ_{b,k} ----------------------------------------

/-- Витрина p = 11, b = 10: `γ_{10,9} = γ_{10,1}`. -/
theorem gamma_compl_eleven : gamma 11 10 (10 - 1) = gamma 11 10 1 :=
  gamma_compl_eq 11 10 1 (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num)

/-- Витрина p = 19, b = 8: `γ_{8,5} = γ_{8,3}`. -/
theorem gamma_compl_nineteen : gamma 19 8 (8 - 3) = gamma 19 8 3 :=
  gamma_compl_eq 19 8 3 (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num)

/-- Ядро Lean: γ_{10,9} = γ_{10,1} = 1 (p = 11); γ_{8,5} = γ_{8,3} = 3 (p = 19). -/
theorem gamma_compl_values :
    gamma 11 10 9 = 1 ∧ gamma 11 10 1 = 1 ∧ gamma 19 8 5 = 3 ∧ gamma 19 8 3 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Showcases

end BerndtPilot
