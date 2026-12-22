import giri_freq
import b24_close
import b24_final

/-!
# giri_freq2.lean — F2: `SUZ95Eq6(24)` как именованный вход и специализация (13)

**Роль файла.** Частотный слой №93 (формула (13) статьи Girstmair arXiv:2606.04512,
база b = 24, случай p ≡ 3 (mod 4), «class number case»). Здесь:

* §0 — характеры-лифты квартета mod 24 (`psi8`, `psi12`, `psi24`) и значения;
* §1 — лифт ψ₁₂: значение на нат-касте без фильтра единиц (`psi12_natCast`);
* §2 — весовая сумма `G12` по периоду 24p через два периода 12p (нулевая
  невзвешенная сумма χ_p·χ₁₂ по `K3pFinal.chi3pM` + `K5pFinal.sum_period_chi_zero_M`);
* §3 — МНОЖИТЕЛЬ (10) для лифта ψ₁₂ = 1: `B_{χψ̂₁₂} = B_{χψ₁₂}` (база 12):
  `BchiPsi24_psi12_eq` — тот самый «множитель 1» формулы (13) для ψ₁₂⁺;
* §4 — **именованный внешний вход `SUZ95Eq6(24)`** (специализация (7)/(8) SUZ’95
  Eq. (6) для b = 24, p ≡ 3 mod 4: суммирование по ЧЁТНЫМ ψ ∈ X₂₄ —
  четыре характера {1, ψ₈⁺, ψ₁₂⁺, ψ₂₄⁺}); определение `gamma24Rhs` — его правая часть;
* §5 — **специализация (13)**: из входа `SUZ95Eq6(24)` (и ТОЛЬКО из него — все
  остальные кирпичи безусловны: квартет мостов 4/4 `B24Final.quartet_bridges` +
  множители приведения (10) `B24Close.multipliers_closed` + множитель 1 §3)
  выводится формула (13) статьи в её печатном виде:

  `γ_{24,k} = h(−p) − (χ(6)/8)·[ (1−χ(2))(1−χ(3))·h(−p)
     + ψ₈⁺(kp)(1+χ(3))·h(−2p) + ψ₁₂⁺(kp)·h(−3p) + ψ₂₄⁺(kp)·h(−6p) ]`

  с **реальными** `classNumber` четырёх полей ℚ(√−p), ℚ(√−2p), ℚ(√−3p), ℚ(√−6p).

## Честная граница (что доказывается, что принимается)

* **Доказывается здесь:** (а) тождество лифта ψ₁₂ (множитель 1, §3) — до этого
  файла множитель для ψ₁₂ был только численно подтверждён; (б) в точности переход
  от именованного входа `SUZ95Eq6(24)` к формуле (13) с реальными classNumber.
* **Принимается (вход):** равенство `gamma24Rhs` — это Eq. (6) из
  Szmidt–Urbanowicz–Zagier’95 для b = 24 в форме (8) статьи (чётные ψ при p ≡ 3):
  редукция (7) → (8) (обнуление `B_{χψ}` при чётном χψ — «vanishing по чётности»)
  включена в именованный вход, как и отождествление X₂₄⁺ = {1, ψ₈⁺, ψ₁₂⁺, ψ₂₄⁺}.
  Численно (7)–(10) и (13) подтверждены на 2715 простых p < 10⁵
  (`ath/research/girstmair_b24_check.md`, 0 расхождений) и перепроверены в этой
  волне для p = 19, 43, 47, 71 по всем (k,24) = 1.
* Единственный внешний вход всей формулы (13) после этого файла — `SUZ95Eq6(24)`.

0 sorry / axiom / admit / native_decide / unsafe.
Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py giri_freq2 --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace GiriFreq2

-- =====================================================================
-- §0. ХАРАКТЕРЫ-ЛИФТЫ КВАРТЕТА mod 24
-- =====================================================================

/-- Главный характер mod 24 (0 на необратимых) — ψ = 1 в сумме по X₂₄⁺. -/
abbrev e24 : MulChar (ZMod 24) ℂ := 1

/-- ψ₈⁺ = χ₈ = (2/·), поднятый с mod 8 на mod 24 (0 на необратимых mod 24). -/
abbrev psi8 : MulChar (ZMod 24) ℂ := B24Bridges.psi8Lift24

/-- ψ₁₂⁺ = χ₄·χ₃, поднятый с mod 12 на mod 24 (0 на необратимых mod 24). -/
abbrev psi12 : MulChar (ZMod 24) ℂ :=
  OctalSpike.pull B24Bridges.chi12C (ZMod.castHom (by norm_num : 12 ∣ 24) (ZMod 12)).toMonoidHom

/-- ψ₂₄⁺ = χ₃·χ₈′ (conductor 24) — примитивный характер ℚ(√−6); = `K6pFinal.chi24C`. -/
abbrev psi24 : MulChar (ZMod 24) ℂ := B24Bridges.psi24Plus

-- =====================================================================
-- §1. ЛИФТ ψ₁₂: ЗНАЧЕНИЕ НА НАТ-КАСТЕ БЕЗ ФИЛЬТРА ЕДИНИЦ
-- =====================================================================

/-- **Значение лифта ψ₁₂ на нат-касте**: `ψ̂₁₂(k) = χ₁₂(k mod 12)` для всех k —
фильтр `IsUnit` не нужен, т.к. χ₁₂ зануляется на необратимых mod 12
(не взаимно простых с 24 → не взаимно простых с 12). -/
lemma psi12_natCast (k : ℕ) :
    psi12 ((k : ℕ) : ZMod 24) = B24Bridges.chi12C ((k : ℕ) : ZMod 12) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 24)
  · rw [show psi12 ((k : ℕ) : ZMod 24) =
        B24Bridges.chi12C ((ZMod.castHom (by norm_num : 12 ∣ 24) (ZMod 12))
          ((k : ℕ) : ZMod 24)) from OctalSpike.pull_apply_of_isUnit _ _ h]
    exact congrArg B24Bridges.chi12C (ZMod.cast_natCast (by norm_num : 12 ∣ 24) k)
  · rw [MulChar.apply_eq_zero_iff.mpr h]
    have h12 : ¬ IsUnit ((k : ℕ) : ZMod 12) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hc
      have hc43 : Nat.Coprime k (4 * 3) := by simpa using hc
      obtain ⟨h4, h3⟩ := (Nat.coprime_mul_iff_right).mp hc43
      have h2 : Nat.Coprime k 2 := by
        have h4' : Nat.Coprime k (2 * 2) := by
          rw [show (2 : ℕ) * 2 = 4 by norm_num]
          exact h4
        exact (Nat.coprime_mul_iff_right.mp h4').1
      have h8 : Nat.Coprime k 8 := by
        have hh := h2.pow_right 3
        simpa using hh
      refine h ((ZMod.isUnit_iff_coprime k 24).mpr ?_)
      have h24 : Nat.Coprime k 24 := by
        rw [show (24 : ℕ) = 8 * 3 by norm_num]
        exact (Nat.coprime_mul_iff_right).mpr ⟨h8, h3⟩
      exact h24
    rw [MulChar.apply_eq_zero_iff.mpr h12]

-- =====================================================================
-- §2. ВЕСОВАЯ СУММА ЛИФТА ψ₁₂ ПО ПЕРИОДУ 24p = 2·(12p)
-- =====================================================================

/-- Взвешенная сумма пары (χ_p, χ₁₂): `Σ k·χ_p(k)·χ₁₂(k)` — числитель `B_{χψ₁₂}`. -/
def G12 (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ :=
  (k : ℂ) * (OctalSpike.chiP p ((k : ℕ) : ZMod p) * B24Bridges.chi12C ((k : ℕ) : ZMod 12))

/-- Сдвиг на период 12p: `G12(k + 12p) = G12(k) + 12p·χ_p(k)·χ₁₂(k)`
(периодичность обоих множителей; вес растёт на 12p). -/
lemma G12_add (p : ℕ) [Fact p.Prime] (j : ℕ) :
    G12 p (12 * p + j) = G12 p j + ((12 * p : ℕ) : ℂ)
      * (OctalSpike.chiP p ((j : ℕ) : ZMod p) * B24Bridges.chi12C ((j : ℕ) : ZMod 12)) := by
  have hp0 : (((12 * p : ℕ)) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have h120 : (((12 * p : ℕ)) : ZMod 12) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hpj : (((12 * p + j : ℕ)) : ZMod p) = ((j : ℕ) : ZMod p) := by
    rw [Nat.cast_add, hp0, zero_add]
  have h12j : (((12 * p + j : ℕ)) : ZMod 12) = ((j : ℕ) : ZMod 12) := by
    rw [Nat.cast_add, h120, zero_add]
  simp only [G12]
  rw [hpj, h12j]
  push_cast
  ring

/-- **Нулевая невзвешенная сумма пары χ_p·χ₁₂ по периоду 12p** —
мост к χ_{−12p} (`chi3pM`) и `K5pFinal.sum_period_chi_zero_M`. -/
lemma sum_chiP_chi12_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (∑ j ∈ Finset.range (12 * p),
        OctalSpike.chiP p ((j : ℕ) : ZMod p) * B24Bridges.chi12C ((j : ℕ) : ZMod 12)) = 0 := by
  haveI : NeZero (12 * p) :=
    ⟨Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero⟩
  have hpt : ∀ j : ℕ,
      OctalSpike.chiP p ((j : ℕ) : ZMod p) * B24Bridges.chi12C ((j : ℕ) : ZMod 12)
        = K3pFinal.chi3pM p hp3' ((j : ℕ) : ZMod (12 * p)) := by
    intro j
    rw [B24Final.chi12C_eq_K3p, K3pFinal.chi12C_natCast j,
      K3pFinal.chi3pM_natCast p hp3' j]
    ring
  calc (∑ j ∈ Finset.range (12 * p),
        OctalSpike.chiP p ((j : ℕ) : ZMod p) * B24Bridges.chi12C ((j : ℕ) : ZMod 12))
      = ∑ j ∈ Finset.range (12 * p), K3pFinal.chi3pM p hp3' ((j : ℕ) : ZMod (12 * p)) :=
        Finset.sum_congr rfl (fun j _ => hpt j)
    _ = 0 := K5pFinal.sum_period_chi_zero_M (12 * p) (K3pFinal.chi3pM_nontrivial p hp3')

/-- **Весовой период**: `Σ_{k<2·12p} G12 = 2·Σ_{k<12p} G12` (нулевая сумма §2). -/
lemma G12_period (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (∑ k ∈ Finset.range (24 * p), G12 p k) = 2 * ∑ k ∈ Finset.range (12 * p), G12 p k := by
  have hsplit : (24 : ℕ) * p = 12 * p + 12 * p := by ring
  rw [hsplit, Finset.sum_range_add]
  have hshift : (∑ j ∈ Finset.range (12 * p), G12 p (12 * p + j))
      = (∑ j ∈ Finset.range (12 * p), G12 p j) := by
    rw [Finset.sum_congr rfl (fun j _ => G12_add p j), Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_chiP_chi12_zero p hp3']
    simp
  rw [hshift]
  ring

-- =====================================================================
-- §3. МНОЖИТЕЛЬ (10) ДЛЯ ЛИФТА ψ₁₂: B_{χψ̂₁₂} = B_{χψ₁₂} (база 12)
-- =====================================================================

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N` (локальная копия b24-шаблона). -/
private lemma range_eq_insert_Icc {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N : Finset ℕ) = insert 0 (Finset.Icc 1 (N - 1)) := by
  ext r
  constructor
  · intro hmem
    have hrp : r < N := Finset.mem_range.mp hmem
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst r; simp
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Finset.mem_Icc]; omega
  · intro hmem
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hmem with h0mem | hicc
    · subst r; omega
    · rw [Finset.mem_Icc] at hicc; omega

/-- Мост `Icc 1 (N−1)` → `range N` для функций с нулевым членом `f 0 = 0`. -/
private lemma sum_Icc_eq_sum_range {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℂ) (h0 : f 0 = 0) :
    (∑ k ∈ (Finset.Icc 1 (N - 1) : Finset ℕ), f k) = ∑ k ∈ Finset.range N, f k := by
  rw [range_eq_insert_Icc hN, Finset.sum_insert (by simp [Finset.mem_Icc]), h0, zero_add]

/-- **МОСТ ψ₁₂-ЛИФТА (множитель (10) = 1).** `B_{χψ̂₁₂} = B_{χψ₁₂}`: b=24-координата
лифта ψ₁₂ совпадает с примитивной b=12-координатой (весовой период 24p = 2·12p
с нулевой невзвешенной суммой). -/
theorem BchiPsi24_psi12_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi12 =
      VarianceTh2.BchiPsi p 12 (OctalSpike.chiP p) B24Bridges.chi12C := by
  have h24 : 1 ≤ 24 * p := by have := (Fact.out : p.Prime).two_le; omega
  have h12 : 1 ≤ 12 * p := by have := (Fact.out : p.Prime).two_le; omega
  have hL : VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi12
      = ((24 * p : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (24 * p), G12 p k := by
    unfold VarianceTh2.BchiPsi
    rw [show p * 24 = 24 * p by ring]
    congr 1
    rw [sum_Icc_eq_sum_range h24
      (fun k => (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * psi12 (k : ZMod 24)))
      (by simp)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [G12]
    rw [psi12_natCast k]
  have hR : VarianceTh2.BchiPsi p 12 (OctalSpike.chiP p) B24Bridges.chi12C
      = ((12 * p : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (12 * p), G12 p k := by
    unfold VarianceTh2.BchiPsi
    rw [show p * 12 = 12 * p by ring]
    congr 1
    exact sum_Icc_eq_sum_range h12
      (fun k => (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * B24Bridges.chi12C (k : ZMod 12)))
      (by simp)
  rw [hL, hR, G12_period p hp3']
  have h12p0 : ((12 * p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by norm_num : (12 : ℕ) ≠ 0) (Fact.out : p.Prime).ne_zero
  have h24c : ((24 * p : ℕ) : ℂ) = 2 * ((12 * p : ℕ) : ℂ) := by push_cast; ring
  rw [h24c]
  field_simp

-- =====================================================================
-- §4. ИМЕНОВАННЫЙ ВХОД SUZ95Eq6(24) (формула (8) статьи для b = 24)
-- =====================================================================

/-- **Правая часть формулы (8) статьи при b = 24** (p ≡ 3 mod 4): сумма по четырём
ЧЁТНЫМ характерам X₂₄⁺ = {1, ψ₈⁺, ψ₁₂⁺, ψ₂₄⁺} (значения ψ(kp) — класса kp mod 24;
все ψ вещественные квадратичные, поэтому `ψ̄ = ψ`):

`γ_{24,k} = −B_χ + (χ(24)/8)·[ B_{χ·1} + ψ₈(kp)·B_{χψ̂₈} + ψ₁₂(kp)·B_{χψ̂₁₂} + ψ₂₄(kp)·B_{χψ₂₄} ]`.

Все четыре B-координаты — в нормировке базы 24 (`VarianceTh2.BchiPsi p 24`). -/
noncomputable def gamma24Rhs (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ :=
  -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + (OctalSpike.chiP p ((24 : ℕ) : ZMod p) / 8)
      * (VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) (1 : MulChar (ZMod 24) ℂ)
        + psi8 ((k * p : ℕ) : ZMod 24)
            * VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi8
        + psi12 ((k * p : ℕ) : ZMod 24)
            * VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi12
        + psi24 ((k * p : ℕ) : ZMod 24)
            * VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi24)

/-- **ВНЕШНИЙ ВХОД `SUZ95Eq6(24)`** (для p ≡ 3 (mod 4)): тождество (8) статьи —
специализация Eq. (6) Szmidt–Urbanowicz–Zagier’95 (вход [SUZ95]) к базе b = 24
для случая p ≡ 3 (mod 4): для всех k, взаимно простых с 24,

`γ_{24,k} = −B_χ + (χ(24)/φ(24))·Σ_{ψ ∈ X₂₄⁺} ψ(kp)·B_{χψ}`.

Это единственный внешний вход формулы (13); численно подтверждён (2715 простых
p < 10⁵; перепроверено для p = 19/43/47/71 по всем (k,24) = 1). -/
def SUZ95Eq6_b24 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ k : ℕ, Nat.Coprime k 24 → (GiriFreq.gamma p 24 k : ℂ) = gamma24Rhs p k

-- =====================================================================
-- §5. СПЕЦИАЛИЗАЦИЯ (13): РЕАЛЬНЫЕ classNumber ЧЕТЫРЁХ ПОЛЕЙ
-- =====================================================================

/-- `χ_p(24) = χ_p(6)` (24 = 6·4, χ(4) = χ(2)² = 1). -/
lemma chiP_24_eq_chiP_6 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    OctalSpike.chiP p ((24 : ℕ) : ZMod p) = OctalSpike.chiP p ((6 : ℕ) : ZMod p) := by
  have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro hzero
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hzero
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    have hp2le := (Fact.out : p.Prime).two_le
    omega
  have hsq : (OctalSpike.chiP p ((2 : ℕ) : ZMod p)) ^ 2 = 1 := by
    rw [BerndtPilot4.chiP_apply_legendre p 2]
    have ha : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa using h2ne
    have h : (legendreSym p (2 : ℤ)) ^ 2 = 1 := legendreSym.sq_one (p := p) ha
    exact_mod_cast h
  have h24 : ((24 : ℕ) : ZMod p) = ((6 : ℕ) : ZMod p) * ((4 : ℕ) : ZMod p) := by
    push_cast; ring
  have h4 : OctalSpike.chiP p ((4 : ℕ) : ZMod p) = 1 := by
    have h4' : ((4 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) ^ 2 := by push_cast; ring
    rw [h4', map_pow, hsq]
  rw [h24, map_mul, h4, mul_one]

/-- **ФОРМУЛА (13) СТАТЬИ (из именованного входа).** Для простого p ≡ 3 (mod 4),
p ≠ 3, и любого k, взаимно простого с 24, при гипотезе `SUZ95Eq6_b24 p`:

`γ_{24,k} = h(−p) − (χ(6)/8)·[ (1−χ(2))(1−χ(3))·h(−p)
   + ψ₈⁺(kp)(1+χ(3))·h(−2p) + ψ₁₂⁺(kp)·h(−3p) + ψ₂₄⁺(kp)·h(−6p) ]`,

где h(−p), h(−2p), h(−3p), h(−6p) — ЧЕТЫРЕ РЕАЛЬНЫХ числа классов
(класс-числовые мосты безусловны: `B24Final.quartet_bridges` 4/4;
множители (10) mod 24 — `B24Close.multipliers_closed`; множитель ψ₁₂ = 1 — §3 выше). -/
theorem formula13_of_SUZ95 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    (h : SUZ95Eq6_b24 p) {k : ℕ} (hk : Nat.Coprime k 24) :
    (GiriFreq.gamma p 24 k : ℂ) =
      (NumberField.classNumber (ParamGround.KP p) : ℂ)
        - (OctalSpike.chiP p ((6 : ℕ) : ZMod p) / 8)
          * ((1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p))
              * (1 - OctalSpike.chiP p ((3 : ℕ) : ZMod p))
              * (NumberField.classNumber (ParamGround.KP p) : ℂ)
            + psi8 ((k * p : ℕ) : ZMod 24)
              * (1 + OctalSpike.chiP p ((3 : ℕ) : ZMod p))
              * (NumberField.classNumber (K2pGround.K2P p) : ℂ)
            + psi12 ((k * p : ℕ) : ZMod 24)
              * (NumberField.classNumber (K3pGround.K3P p) : ℂ)
            + psi24 ((k * p : ℕ) : ZMod 24)
              * (NumberField.classNumber (K6pGround.K6P p) : ℂ)) := by
  have hmod : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hmod; norm_num at hmod
  have hp7 : 7 ≤ p := by
    have hp2le := (Fact.out : p.Prime).two_le
    omega
  -- четыре B-координаты через classNumber (безусловные мосты)
  have hB0 : VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) (1 : MulChar (ZMod 24) ℂ)
      = (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p))
        * (1 - OctalSpike.chiP p ((3 : ℕ) : ZMod p))
        * (-(NumberField.classNumber (ParamGround.KP p) : ℂ)) := by
    rw [B24Close.BchiPsi24_zero_eq p hmod, B24Close.Bchi_eq_neg_classNumber p hp7]
  have hB8 : VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi8
      = (1 + OctalSpike.chiP p ((3 : ℕ) : ZMod p))
        * (-(NumberField.classNumber (K2pGround.K2P p) : ℂ)) := by
    rw [B24Close.BchiPsi24_psi8_eq p hmod,
      BerndtPilot4.BchiPsi_eight_eq_neg_classNumber p]
  have hB12 : VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi12
      = -(NumberField.classNumber (K3pGround.K3P p) : ℂ) := by
    rw [BchiPsi24_psi12_eq p hp3', B24Final.BchiPsi_12_eq_neg_classNumber p hp3']
  have hB24 : VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi24
      = -(NumberField.classNumber (K6pGround.K6P p) : ℂ) :=
    B24Bridges.BchiPsi_24_eq_neg_classNumber p hp3'
  rw [h k hk, gamma24Rhs, hB0, hB8, hB12, hB24,
    B24Close.Bchi_eq_neg_classNumber p hp7, chiP_24_eq_chiP_6 p hp2]
  ring

-- =====================================================================
-- §6. АУДИТ ЗАВИСИМОСТЕЙ
-- =====================================================================

#print axioms GiriFreq2.psi12_natCast
#print axioms GiriFreq2.G12_add
#print axioms GiriFreq2.sum_chiP_chi12_zero
#print axioms GiriFreq2.G12_period
#print axioms GiriFreq2.BchiPsi24_psi12_eq
#print axioms GiriFreq2.chiP_24_eq_chiP_6
#print axioms GiriFreq2.formula13_of_SUZ95

end GiriFreq2
