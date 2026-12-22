import berndt_pilot7
import berndt_pilot9
import berndt_pilot6
import octal_gamma_bridge

/-!
# delta_adv3.lean — DELTA-CLOSE: δ₀ (γ_{10,1}) и минимальные интерфейсы γ-наборов b = 8/10

**Дата:** 2026-09-14 (вечер). **Задача:** LEANIFY №90 (δ₀: γ_{10,1} = 0 / h₁) и №91
(полные γ-наборы b = 10, b = 8) — попытка сжать остаток к минимуму точек E-блока.
Отчёт: `ath/research/delta_close_report.md`. 0 sorry / axiom / admit.

## Что доказано здесь

### §A. b = 8, ветвь 3 mod 8 (H8) — профиль ⟺ ОДНА точка

1. `h8_profile_iff_delta_zero` — **безусловно**: при `p ≡ 3 (mod 8)` полный δ-профиль
   `((6h₁−c)/4, −(6h₁−c)/4, (6h₁+c)/4, (6h₁−c)/4)` равносилен ОДНОМУ уравнению
   `δ₀ = (6h₁−c)/4`. Структура (всё уже доказано, без Берндта):
   `δ₀ + δ₁ = 0` (`OctalGammaBridge.sum_delta8_two_3mod8`, P2/MOVE),
   `δ₃ = −δ₁` (`OctalAdv2.delta8_three_eq_neg_one`, все `p ≡ 3 mod 4`),
   `Σ_{k<4} δ_k = 3h₁` (`sum_delta8_four_3mod8`).
2. `h8_profile_of_gamma_one` — из ОДНОГО скаляра `γ_{8,1} = (6h₁−h₂)/4` (телескоп
   `δ₀ = γ₁` + п.1; γ₃-координата **больше не нужна**).
3. `h8_profile_of_EblockB1_b8` — то же из **одного конъюнкта** `EblockB1_b8.1`
   (точка `EB8 1` кирпича 7). Раньше H8 требовала двух точек (`EB8 1` ∧ `EB8 3`,
   ср. `BerndtPilot2.delta_eight_h8` со всем входом `BerndtTh71_b8`) — теперь одной.

### §B. b = 10 — δ₀ (γ_{10,1}) ⟺ ОДНА точка `EBlockB10K1`

4. `EBlockB10K1` — именованная точка E-блока SUZ'95 Eq. (6) при `(b,k) = (10,1)`
   (в точности конъюнкт `.1` кирпича 7; мост `eblockB1_b10_to_K1`).
5. `eblockB10_rhs_eq` / `eblockB10_iff_gamma_one` — RHS точки равен явной
   h-формуле `((3+χ₂+χ₅−χ₁₀)h₁ − (1+χ₂)h₅)/4` (все B-числа сняты мостами 4–5, 7).
6. `delta_ten_zero_*` — δ₀ через точку: общая форма, ветвь 3 mod 8
   `δ₀ = (1+χ₅)h₁/2`, и обе ветви статьи: Th.1 (ord₁₀ = (p−1)/2) ⟹ `δ₀ = 0`;
   Th.2 (ord₁₀ = p−1) ⟹ `δ₀ = h₁`.
7. `delta_ten_one_eq_gamma_five_one_sub` — `δ₁ = γ_{5,1} − γ_{10,1}` (безусловно):
   δ₁ (и потому весь нечётный набор b = 10) требует ВТОРУЮ точку `K51 = EblockB1_b5.1`.
8. `delta_ten_one_th1/th2_of_K1_K51` + сборка `th1/th2_delta_goal_3mod8_of_K1_K51` —
   обе def-цели `GiriOctal` ветви 3 mod 8 замыкаются ДВУМЯ точками (K1, K51).

### §C. Витрины (ядро Lean)

H8-профиль p = 11 = (1, −1, 2, 1); δ₀(b=10): p = 67 (Th.1) = 0, p = 19 (Th.2) = h₁ = 1;
δ₁(b=10) p = 67 = −3 через пару (K1, K51).

## Честный остаток (см. отчёт)

* δ₀ для общего p — ровно 1 research-точка (`EBlockB10K1`); полный γ-набор b = 10 —
  4 точки (K1, K51, K103 = `EblockB1_b10.2`, K52 = `EblockB1_b5.2`); полный b = 8 —
  1 точка на ветвь; все шесть точек вместе = `EBAssembly` (кирпич 6) = аналитический
  барьер (character analogues of Poisson summation + Washington/Hasse). Никакая
  перестановка уже доказанных кирпичей его не снимает — здесь лишь точная карта
  минимальных интерфейсов и замыкание H8-ветви до одной точки.

Сборка (cwd = ath/lean):
  python3 m2_compile.py delta_adv3.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace DeltaAdv3

open GiriFreq

-- ============================================================
-- §A. b = 8, ветвь 3 mod 8 (H8): профиль ⟺ ОДИН скаляр δ₀ = γ_{8,1}
-- ============================================================

/-- **H8-профиль ⟺ ОДИН скаляр** (безусловно, без Берндта и без h₂):
при `p ≡ 3 (mod 8)` полный δ-профиль `((6h₁−c)/4, −(6h₁−c)/4, (6h₁+c)/4, (6h₁−c)/4)`
равносилен ОДНОМУ уравнению `δ₀ = (6h₁−c)/4`. Использованы только доказанные
структурные факты: `δ₀+δ₁ = 0` (P2/MOVE), `δ₃ = −δ₁` (OctalAdv2), `Σδ = 3h₁`. -/
theorem h8_profile_iff_delta_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) (c : ℚ) :
    ((delta p 8 0 : ℚ) = (6 * OctalClose.h1 p - c) / 4 ∧
        (delta p 8 1 : ℚ) = -(6 * OctalClose.h1 p - c) / 4 ∧
        (delta p 8 2 : ℚ) = (6 * OctalClose.h1 p + c) / 4 ∧
        (delta p 8 3 : ℚ) = (6 * OctalClose.h1 p - c) / 4) ↔
      (delta p 8 0 : ℚ) = (6 * OctalClose.h1 p - c) / 4 := by
  have h01 : (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = 0 :=
    OctalGammaBridge.sum_delta8_two_3mod8 p hp8
  have h31 : (delta p 8 3 : ℚ) = -(delta p 8 1 : ℚ) := by
    have h := OctalAdv2.delta8_three_eq_neg_one p
    exact_mod_cast h
  have hsum : ∑ k ∈ Finset.range 4, (delta p 8 k : ℚ) = 3 * OctalClose.h1 p :=
    OctalGammaBridge.sum_delta8_four_3mod8 p hp8 hp7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  constructor
  · intro hprof
    exact hprof.1
  · intro h0
    refine ⟨h0, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · rw [h31]
      linarith

/-- **H8-профиль из ОДНОГО скаляра** `γ_{8,1} = (6h₁−h₂)/4`: `δ₀ = γ₁` (телескоп),
остальные координаты — структура `h8_profile_iff_delta_zero`. Точка `γ₃` (EB8 3)
не нужна вовсе. -/
theorem h8_profile_of_gamma_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p)
    (hg1 : (gamma p 8 1 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4) :
    (delta p 8 0 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 ∧
      (delta p 8 1 : ℚ) = -(6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 ∧
      (delta p 8 2 : ℚ) = (6 * BerndtPilot2.h1 p + BerndtPilot2.h2 p) / 4 ∧
      (delta p 8 3 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 := by
  have h0 : (delta p 8 0 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 :=
    BerndtPilot2.delta_eight_zero_3mod8 p hp8 hg1
  exact (h8_profile_iff_delta_zero p hp8 hp7 (BerndtPilot2.h2 p)).mpr h0

/-- **H8: полный δ-профиль из ОДНОЙ точки E-блока** (конъюнкт `EblockB1_b8.1`,
т.е. точка `EB8 1` кирпичной нумерации). γ₃-точка не нужна: `δ₃ = −δ₁`,
`δ₂ = 3h₁ − δ₀ − δ₁ − δ₃`. -/
theorem h8_profile_of_EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : BerndtPilot7.EblockB1_b8 p) (hp8 : p % 8 = 3) :
    (delta p 8 0 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 ∧
      (delta p 8 1 : ℚ) = -(6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 ∧
      (delta p 8 2 : ℚ) = (6 * BerndtPilot2.h1 p + BerndtPilot2.h2 p) / 4 ∧
      (delta p 8 3 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 :=
  h8_profile_of_gamma_one p hp8 hp7
    (BerndtPilot7.gamma_eight_one_3mod8_of_Eblock p hp7 h hp8)

-- ============================================================
-- §B. b = 10: δ₀ (γ_{10,1}) ⟺ ОДНА точка EBlockB10K1
-- ============================================================

/-- **ИМЕНОВАННАЯ ТОЧКА (b,k) = (10,1)** — тождество SUZ'95 Eq. (6):
`γ_{10,1} = −B_χ + (χ(10)/φ(10))·Σ_{ψ∈X₁₀⁺} ψ̄(p)·B_{χψ}`
(в точности первый конъюнкт `BerndtPilot7.EblockB1_b10`). Всё класс-числовое
содержание правой части уже снято (мосты кирпичей 4–5, 7): она равна
`((3+χ₂+χ₅−χ₁₀)h₁ − (1+χ₂)h₅)/4` (см. `eblockB10_rhs_eq`). -/
def EBlockB10K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (gamma p 10 1 : ℂ) =
    - VarianceTh2.Bchi p (OctalSpike.chiP p)
      + (((chi p 10 : ℤ) : ℂ) / 4)
        * ((1 : MulChar (ZMod 10) ℂ) ((1 * p : ℕ) : ZMod 10)
              * BerndtPilot5.BchiPsi10_zero p
            + BerndtPilot5.chi5lift10 ((1 * p : ℕ) : ZMod 10)
              * BerndtPilot5.BchiPsi10_five p)

/-- `EblockB1_b10 ⇒ EBlockB10K1`: точка K1 — первый конъюнкт кирпича 7. -/
theorem eblockB1_b10_to_K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot7.EblockB1_b10 p) : EBlockB10K1 p :=
  h.1

/-- **RHS точки K1 = h-формула** (безусловно): подстановка мостов
`B_χ = −h₁`, `B_{χψ₀^{(10)}} = (1−χ₂)(1−χ₅)B_χ`, `B_{χψ₅^{(10)}} = (1−χ₂ψ₅(2))B_{χψ₅}`,
`B_{χψ₅} = −h₅` и значений `ψ̄(p)`. -/
theorem eblockB10_rhs_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (- VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 10 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 10) ℂ) ((1 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_zero p
              + BerndtPilot5.chi5lift10 ((1 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_five p))
      = ((((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
          - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 : ℚ) : ℂ) := by
  have hp4 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp4
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp4
  have hBchi := BerndtPilot7.Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi10_zero_eq p hp4
  have hB510 := BerndtPilot5.BchiPsi10_five_eq p hp4
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = ((chi p 2 : ℤ) : ℂ) :=
    BerndtPilot7.chiP_eq_chi_cast p 2
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    BerndtPilot7.chiP_eq_chi_cast p 5
  have hchi10 : ((chi p 10 : ℤ) : ℂ) = ((chi p 2 : ℤ) : ℂ) * ((chi p 5 : ℤ) : ℂ) :=
    BerndtPilot7.chi_ten_eq_mul_C p
  have he10 : (1 : MulChar (ZMod 10) ℂ) ((1 * p : ℕ) : ZMod 10) = 1 := by
    rw [one_mul]
    exact BerndtPilot7.e10c_eq_one (BerndtPilot7.not_two_dvd_of_mod_four p hp4)
      (BerndtPilot7.not_five_dvd_of_ne_five p hp5)
  have hpsi : BerndtPilot5.chi5lift10 ((1 * p : ℕ) : ZMod 10) = ((chi p 5 : ℤ) : ℂ) := by
    rw [one_mul]
    have hu : IsUnit (((p : ℕ)) : ZMod 10) :=
      (BerndtPilot5.isUnit_zmod_ten_iff p).mpr
        ⟨BerndtPilot7.not_two_dvd_of_mod_four p hp4,
          BerndtPilot7.not_five_dvd_of_ne_five p hp5⟩
    rw [BerndtPilot5.chi5lift10_apply hu, BerndtPilot7.chiP_eq_chi_cast 5 p,
      ← BerndtPilot7.chi_five_swap p hp2]
  have hA2 : (((chi p 2 : ℤ) : ℂ)) ^ 2 = 1 := BerndtPilot7.chi_two_sq_C p hp2
  have hB2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := BerndtPilot7.chi_five_sq_C p hp5
  rw [hB0, hB510, hB5, hBchi, hchi2, hchi5, hchi10, BerndtPilot5.chiP_five_two,
    he10, hpsi]
  push_cast
  rcases BerndtPilot7.eq_one_or_neg_one_of_sq_one hA2 with hA1 | hA1 <;>
    rcases BerndtPilot7.eq_one_or_neg_one_of_sq_one hB2 with hB1 | hB1 <;>
    · rw [hchi10, hA1, hB1]
      ring

/-- **Точка K1 ⟺ γ_{10,1}-форма** — аналог `K2pTh3Close.eblock_iff_gammaOne`:
 аналитический вход (b = 10, k = 1) равносилен ровно одному уравнению на `γ_{10,1}`;
 вся разница — доказанные мосты (`eblockB10_rhs_eq`). -/
theorem eblockB10_iff_gamma_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    EBlockB10K1 p ↔
      (gamma p 10 1 : ℚ) =
        ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
          - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 := by
  constructor
  · intro h
    have hc : ((gamma p 10 1 : ℚ) : ℂ)
        = ((((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
            - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 : ℚ) : ℂ) := by
      rw [show ((gamma p 10 1 : ℚ) : ℂ) = (gamma p 10 1 : ℂ) by
        push_cast; ring, h]
      exact eblockB10_rhs_eq p hp7
    exact_mod_cast hc
  · intro h
    have hc : ((gamma p 10 1 : ℚ) : ℂ)
        = ((((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
            - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 : ℚ) : ℂ) :=
      congrArg (fun q : ℚ => (q : ℂ)) h
    show (gamma p 10 1 : ℂ) = _
    rw [show (gamma p 10 1 : ℂ) = ((gamma p 10 1 : ℚ) : ℂ) by
      push_cast; ring, hc, ← eblockB10_rhs_eq p hp7]

/-- `γ_{10,1}` из одной точки K1. -/
theorem gamma_ten_one_of_K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBlockB10K1 p) :
    (gamma p 10 1 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 :=
  (eblockB10_iff_gamma_one p hp7).mp h

/-- **δ₀ = γ_{10,1}** (телескоп, безусловно). -/
theorem delta_ten_zero_eq_gamma_ten_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 10 0 : ℚ) = (gamma p 10 1 : ℚ) := by
  have hb : 0 < 10 := by norm_num
  have hpb : ¬ p ∣ 10 := OctalAdv2.not_dvd_ten p
  have h := delta_eq_gamma_diff p 10 0 hb hpb (by norm_num)
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  rw [h', gamma_zero p 10]
  ring

/-- **δ₀ = (формула Th 8.1) из одной точки K1** — ключевой мост задачи. -/
theorem delta_ten_zero_of_K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBlockB10K1 p) :
    (delta p 10 0 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 := by
  rw [delta_ten_zero_eq_gamma_ten_one p]
  exact gamma_ten_one_of_K1 p hp7 h

/-- **δ₀, ветвь 3 mod 8, из одной точки K1**: `δ₀ = (1+χ₅)h₁/2` (χ₂ = −1, χ₁₀ = χ₂χ₅). -/
theorem delta_ten_zero_3mod8_of_K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBlockB10K1 p) (hp8 : p % 8 = 3) :
    (delta p 10 0 : ℚ) = (1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2 := by
  rw [delta_ten_zero_of_K1 p hp7 h]
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
    BerndtPilot3.chi_ten_eq_mul_q p
  rw [hc10, hc2]
  ring

/-- **δ₀ = 0** (ветвь Th.1, `p ≡ 3 mod 8`, `ord_p(10) = (p−1)/2`; χ₅ = −1 — критерий
Эйлера, `BerndtPilot3.chi_five_th1_three`) из одной точки K1. Это и есть LEANIFY №90. -/
theorem delta_ten_zero_th1_of_K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBlockB10K1 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (delta p 10 0 : ℚ) = 0 := by
  rw [delta_ten_zero_3mod8_of_K1 p hp7 h hp8]
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th1_three p hp8 hord]
    norm_num
  rw [hc5]
  ring

/-- **δ₀ = h₁** (ветвь Th.2, `p ≡ 3 mod 8`, 10 — первообразный корень; χ₅ = +1,
`BerndtPilot3.chi_five_th2_three`) из одной точки K1. -/
theorem delta_ten_zero_th2_of_K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBlockB10K1 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (delta p 10 0 : ℚ) = OctalClose.h1 p := by
  rw [delta_ten_zero_3mod8_of_K1 p hp7 h hp8]
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th2_three p hp8 hord]
    norm_num
  rw [hc5]
  ring

/-- **δ₁ = γ_{5,1} − γ_{10,1}** (безусловно): нечётный слой b = 10 требует ВТОРОЙ
точки (`K51 = EblockB1_b5.1`) — редукция (B4) `γ_{10,2} = γ_{5,1}`. -/
theorem delta_ten_one_eq_gamma_five_one_sub (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 10 1 : ℚ) = (gamma p 5 1 : ℚ) - (gamma p 10 1 : ℚ) := by
  have hb : 0 < 10 := by norm_num
  have hpb : ¬ p ∣ 10 := OctalAdv2.not_dvd_ten p
  have h := delta_eq_gamma_diff p 10 1 hb hpb (by norm_num)
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  rw [h', BerndtPilot3.gamma_ten_two_reduce p]

/-- **δ₁ (ветвь Th.1, 3 mod 8) из ДВУХ точек** (K1, K51): `δ₁ = 3h₁/2 − h₅/4`. -/
theorem delta_ten_one_th1_of_K1_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h1 : EBlockB10K1 p) (h5 : BerndtPilot7.EblockB1_b5 p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (delta p 10 1 : ℚ) = 3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4 := by
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th1_three p hp8 hord]
    norm_num
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = 1 := by
    have hh := BerndtPilot3.chi_ten_eq_one_of_ord_half p
      (BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3))
      (Fact.out : p % 4 = 3) hord
    rw [hh]
    norm_num
  have hg5 := BerndtPilot7.gamma_five_one_of_Eblock p hp7 h5
  have hg10 := gamma_ten_one_of_K1 p hp7 h1
  rw [delta_ten_one_eq_gamma_five_one_sub p, hg5, hg10, hc5, hc2, hc10]
  ring

/-- **δ₁ (ветвь Th.2, 3 mod 8) из ДВУХ точек**: `δ₁ = −h₅/4`. -/
theorem delta_ten_one_th2_of_K1_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h1 : EBlockB10K1 p) (h5 : BerndtPilot7.EblockB1_b5 p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    (delta p 10 1 : ℚ) = -(OctalClose.h2 p / 4) := by
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th2_three p hp8 hord]
    norm_num
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = -1 := by
    have hh := BerndtPilot3.chi_ten_eq_neg_one_of_ord_full p
      (BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3))
      (Fact.out : p % 4 = 3) hord
    rw [hh]
    norm_num
  have hg5 := BerndtPilot7.gamma_five_one_of_Eblock p hp7 h5
  have hg10 := gamma_ten_one_of_K1 p hp7 h1
  rw [delta_ten_one_eq_gamma_five_one_sub p, hg5, hg10, hc5, hc2, hc10]
  ring

-- Сборка def-целей ветви 3 mod 8 из ДВУХ точек -------------------------------

/-- **def-цель Th.1 (b = 10, 3 mod 8) из ДВУХ точек** (K1 ∧ K51): весь профиль
`GiriOctal.th1_delta_goal_3mod8` — редукция `OctalGammaBridge.th1_delta_goal_3mod8_iff`
к двум скалярам. -/
theorem th1_delta_goal_3mod8_of_K1_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h1 : EBlockB10K1 p) (h5 : BerndtPilot7.EblockB1_b5 p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GiriOctal.th1_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) := by
  rw [OctalGammaBridge.th1_delta_goal_3mod8_iff p hp8 hp7 hord (OctalClose.h2 p)]
  exact ⟨delta_ten_zero_th1_of_K1 p hp7 h1 hp8 hord,
    delta_ten_one_th1_of_K1_K51 p hp7 h1 h5 hp8 hord⟩

/-- **def-цель Th.2 (b = 10, 3 mod 8) из ДВУХ точек** (K1 ∧ K51). -/
theorem th2_delta_goal_3mod8_of_K1_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h1 : EBlockB10K1 p) (h5 : BerndtPilot7.EblockB1_b5 p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    GiriOctal.th2_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) := by
  rw [OctalGammaBridge.th2_delta_goal_3mod8_iff p hp8 hp7 hord (OctalClose.h2 p)]
  exact ⟨delta_ten_zero_th2_of_K1 p hp7 h1 hp8 hord,
    delta_ten_one_th2_of_K1_K51 p hp7 h1 h5 hp8 hord⟩

-- ============================================================
-- §C. ВИТРИНЫ (ядро Lean; безусловно для конкретных p)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА: H8-профиль p = 11 из ОДНОЙ точки `EblockB1_b8 11` — (1, −1, 2, 1)
(h₁ = 1, h₂ = 2). -/
theorem h8_profile_eleven_via_one_point :
    (delta 11 8 0 : ℚ) = 1 ∧ (delta 11 8 1 : ℚ) = -1 ∧
      (delta 11 8 2 : ℚ) = 2 ∧ (delta 11 8 3 : ℚ) = 1 := by
  have hprof := h8_profile_of_EblockB1_b8 11 (by norm_num)
    BerndtPilot9.EblockB1_b8_eleven (by norm_num)
  have e0 : (delta 11 8 0 : ℚ) = 1 := by
    rw [hprof.1, BerndtPilot2.h1_val_eleven, BerndtPilot2.h2_val_eleven]
    norm_num
  have e1 : (delta 11 8 1 : ℚ) = -1 := by
    rw [hprof.2.1, BerndtPilot2.h1_val_eleven, BerndtPilot2.h2_val_eleven]
    norm_num
  have e2 : (delta 11 8 2 : ℚ) = 2 := by
    rw [hprof.2.2.1, BerndtPilot2.h1_val_eleven, BerndtPilot2.h2_val_eleven]
    norm_num
  have e3 : (delta 11 8 3 : ℚ) = 1 := by
    rw [hprof.2.2.2, BerndtPilot2.h1_val_eleven, BerndtPilot2.h2_val_eleven]
    norm_num
  exact ⟨e0, e1, e2, e3⟩

/-- ВИТРИНА: H8-профиль p = 19 из ОДНОЙ точки `EblockB1_b8 19` — (0, 0, 3, 0)
(h₁ = 1, h₂ = 6). -/
theorem h8_profile_nineteen_via_one_point :
    (delta 19 8 0 : ℚ) = 0 ∧ (delta 19 8 1 : ℚ) = 0 ∧
      (delta 19 8 2 : ℚ) = 3 ∧ (delta 19 8 3 : ℚ) = 0 := by
  have hprof := h8_profile_of_EblockB1_b8 19 (by norm_num)
    BerndtPilot9.EblockB1_b8_nineteen (by norm_num)
  have e0 : (delta 19 8 0 : ℚ) = 0 := by
    rw [hprof.1, BerndtPilot2.h1_val_nineteen, BerndtPilot2.h2_val_nineteen]
    norm_num
  have e1 : (delta 19 8 1 : ℚ) = 0 := by
    rw [hprof.2.1, BerndtPilot2.h1_val_nineteen, BerndtPilot2.h2_val_nineteen]
    norm_num
  have e2 : (delta 19 8 2 : ℚ) = 3 := by
    rw [hprof.2.2.1, BerndtPilot2.h1_val_nineteen, BerndtPilot2.h2_val_nineteen]
    norm_num
  have e3 : (delta 19 8 3 : ℚ) = 0 := by
    rw [hprof.2.2.2, BerndtPilot2.h1_val_nineteen, BerndtPilot2.h2_val_nineteen]
    norm_num
  exact ⟨e0, e1, e2, e3⟩

/-- ВИТРИНА: δ₀ (b = 10) при p = 67 (Th.1, ord₁₀ = 33) из ОДНОЙ точки
`EblockB1_b10 67`: δ₀ = 0. -/
theorem delta_ten_zero_sixtyseven_via_one_point : (delta 67 10 0 : ℚ) = 0 :=
  delta_ten_zero_th1_of_K1 67 (by norm_num)
    (eblockB1_b10_to_K1 67 BerndtPilot7.EblockB1_b10_sixtyseven)
    (by norm_num) OctalUltimate.orderOf_10_sixtyseven

/-- ВИТРИНА: δ₀ (b = 10) при p = 19 (Th.2, ord₁₀ = 18) из ОДНОЙ точки
`EblockB1_b10 19`: δ₀ = h₁ = 1. -/
theorem delta_ten_zero_nineteen_via_one_point : (delta 19 10 0 : ℚ) = 1 := by
  have h := delta_ten_zero_th2_of_K1 19 (by norm_num)
    (eblockB1_b10_to_K1 19 BerndtPilot9.EblockB1_b10_nineteen)
    (by norm_num) OctalClose.orderOf_10_nineteen
  have h1v : OctalClose.h1 19 = 1 := BerndtPilot2.h1_val_nineteen
  rw [h, h1v]

/-- ВИТРИНА: δ₁ (b = 10) при p = 67 (Th.1) из ДВУХ точек (K1, K51): δ₁ = −3. -/
theorem delta_ten_one_sixtyseven_via_two_points : (delta 67 10 1 : ℚ) = -3 := by
  have h := delta_ten_one_th1_of_K1_K51 67 (by norm_num)
    (eblockB1_b10_to_K1 67 BerndtPilot7.EblockB1_b10_sixtyseven)
    BerndtPilot7.EblockB1_b5_sixtyseven (by norm_num) OctalUltimate.orderOf_10_sixtyseven
  have h1v : OctalClose.h1 67 = 1 := BerndtPilot3.h1_val_sixtyseven
  have h5v : OctalClose.h2 67 = 18 := BerndtPilot3.h5_val_sixtyseven
  rw [h, h1v, h5v]
  norm_num

end Showcases

-- ============================================================
-- §D. АУДИТ ЯДРА
-- ============================================================

#print axioms h8_profile_iff_delta_zero
#print axioms h8_profile_of_EblockB1_b8
#print axioms eblockB10_iff_gamma_one
#print axioms delta_ten_zero_th1_of_K1
#print axioms delta_ten_zero_th2_of_K1
#print axioms th1_delta_goal_3mod8_of_K1_K51
#print axioms th2_delta_goal_3mod8_of_K1_K51
#print axioms h8_profile_eleven_via_one_point

end DeltaAdv3
