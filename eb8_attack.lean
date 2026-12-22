import k2p_th3_close2
import octal_ultimate
import octal_quarter2

/-!
# eb8_attack.lean — EB-ATTACK-8: точка `EB8 1` (№52) сведена к одной конечной идентичности

**Контекст.** Последний рубеж №52 = точка `EB8 1` серии Берндта = SUZ'95 Eq. (6) при
`(b,k) = (8,1)`: для простого `p ≡ 7 (mod 8)`

    γ_{8,1} = h₁ − h₂/4,   h₁ = h(−p), h₂ = h(−2p) = h(−8p).

Серия (кирпичи 1–10) закрыла всю обвязку; аналитическое ядро (B1) для общего p считалось
необходимым. **Атака-8 нашла элементарный маршрут для этой точки** (см. отчёт
`ath/research/eb8_attack_report.md`): ключевая НОВАЯ идентичность — CRT-разложение
B-числа `B_{χψ₈}` по классам mod 8:

    B_{χψ₈} = χ_p(8)·[T(c₁) − T(c₃) − T(c₅) + T(c₇)],  c_s = s·8^{−1} mod p,
    T(c) = Σ_{r<c} χ_p(r);

при `p ≡ 7 (mod 8)` точки `c_s = s(p+1)/8` лежат точно на границах восьмушек, и с учётом
отражения `γ₅ = γ₃`, `γ₇ = γ₁` это даёт

    B_{χψ₈} = 2χ_p(8)·(γ_{8,1} − γ_{8,3})  ⟺  γ₃ − γ₁ = h₂/2  (мост B_{χψ₈} = −h₂).

Вместе с уже безусловными кирпичами проекта (P1: `γ₄ = h₁`; P2: `γ₂ = h₁`; взвешенная
сумма `Σ_{k<4}(7−2k)δ_k = 7h₁`) это ЗАМЫКАЕТ `γ₁ = h₁ − h₂/4` (2×2 линейная система).

**Что формализовано здесь (всё безусловно, 0 sorry):**

* §1 `chi_add_mul_p` — периодичность χ: `χ(x + p·t) = χ(x)` (новый кирпич, нужен везде);
* §2 `S2int` — целочисленная форма `B_{χψ₈}` и тождество `B_{χψ₈} = (8p)⁻¹·S2int`
  (композиция определения и `sum_chi8_eq_zsum` кирпича 4);
* §3 инстансы НОВОЙ идентичности `S2int p = 16p(γ₁ − γ₃)` для p = 23, 31, 47, 71 —
  **ядро Lean** (`decide`), независимая сверка с питоном;
* §4 **условная сборка**: из ОДНОЙ идентичности `B_{χψ₈} = 2(γ₁ − γ₃)` (новая, остаток)
  выводятся `γ₁ = h₁ − h₂/4` (форма R2), `EB8 1` (кирпич 6) и `Th3Remainder` (№52).
  Т.е. доказано: **весь №52 стоит ровно на этой одной конечной идентичности**
  (формулировка — §5/отчёт; общее доказательство — элементарное CRT-вычисление,
  план в отчёте).
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators

namespace Eb8Attack

open GiriFreq

-- ============================================================
-- §1. НОВЫЙ КИРПИЧ: ПЕРИОДИЧНОСТЬ χ ПО МОДУЛЮ p
-- ============================================================

/-- `χ(x + p·t) = χ(x)`: символ Лежандра зависит только от класса mod p
(через `legendreSym.mod`). -/
lemma chi_add_mul_p (p : ℕ) [Fact p.Prime] (x t : ℕ) :
    chi p (x + p * t) = chi p x := by
  unfold chi
  rw [legendreSym.mod p ((x + p * t : ℕ) : ℤ), legendreSym.mod p (x : ℤ)]
  congr 1
  rw [← Int.natCast_emod (x + p * t) p, ← Int.natCast_emod x p]
  congr 1
  exact Nat.add_mul_mod_self_left x p t

-- ============================================================
-- §2. S2int — ЦЕЛОЧИСЛЕННАЯ ФОРМА B_{χψ₈}
-- ============================================================

/-- `S2int p = Σ_{i<8p} χ_{−8p}(i)·i` — числитель B-числа `B_{χψ₈}` (кирпич 4/`K2pFinal`). -/
def S2int (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ i ∈ Finset.range (8 * p), K2pGround.chi2p p (i : ℤ) * (i : ℤ)

/-- **Мост**: `B_{χψ₈} = (8p)⁻¹ · S2int` (композиция определения `BchiPsi` и
`sum_chi8_eq_zsum`; ср. доказательство `BchiPsi_eight_eq_neg_hMinus2P`). -/
lemma BchiPsi8_eq_S2int (p : ℕ) [Fact p.Prime] :
    BerndtPilot4.BchiPsi8 p = ((8 * p : ℕ) : ℂ)⁻¹ * ((S2int p : ℤ) : ℂ) := by
  unfold BerndtPilot4.BchiPsi8 VarianceTh2.BchiPsi S2int
  rw [Nat.mul_comm p 8, BerndtPilot4.sum_chi8_eq_zsum p]

-- ============================================================
-- §3. ЯДРО НОВОЙ ИДЕНТИЧНОСТИ — ИНСТАНСЫ (ядро Lean, `decide`)
--     S2int p = 16·p·(γ_{8,1} − γ_{8,3}),  p ≡ 7 (mod 8)
-- ============================================================

section Instances

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩

/-- p = 23 (7 mod 8): `S2int = 16·23·(γ₁ − γ₃) = −736` (ядро Lean). -/
theorem S2int_23 : S2int 23 = 16 * (23 : ℤ) * (gamma 23 8 1 - gamma 23 8 3) := by
  decide

/-- p = 31 (7 mod 8): `S2int = 16·31·(γ₁ − γ₃) = −1984` (ядро Lean). -/
theorem S2int_31 : S2int 31 = 16 * (31 : ℤ) * (gamma 31 8 1 - gamma 31 8 3) := by
  decide

/-- p = 47 (7 mod 8): `S2int = 16·47·(γ₁ − γ₃) = −3008` (ядро Lean). -/
theorem S2int_47 : S2int 47 = 16 * (47 : ℤ) * (gamma 47 8 1 - gamma 47 8 3) := by
  decide

/-- p = 71 (7 mod 8): `S2int = 16·71·(γ₁ − γ₃) = −2272` (ядро Lean). -/
theorem S2int_71 : S2int 71 = 16 * (71 : ℤ) * (gamma 71 8 1 - gamma 71 8 3) := by
  decide

end Instances

-- ============================================================
-- §4. УСЛОВНАЯ СБОРКА: ИЗ НОВОЙ ИДЕНТИЧНОСТИ — ВЕСЬ №52
-- ============================================================

/-- **Перевод новой идентичности в h₂-соотношение.** Если `B_{χψ₈} = 2(γ₁ − γ₃)` (новая
идентичность), то `2(γ₁ − γ₃) = −h₂` (мост `B_{χψ₈} = −h₂` кирпича 4). -/
lemma h2rel_of_B8rel (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hB8 : BerndtPilot4.BchiPsi8 p
      = ((2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) : ℚ) : ℂ)) :
    2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) = -(K2pTh3.h2 p) := by
  have hbridge : BerndtPilot4.BchiPsi8 p = (((-(K2pTh3.h2 p)) : ℚ) : ℂ) := by
    have h0 : (((-(K2pTh3.h2 p)) : ℚ) : ℂ) = -((K2pTh3.h2 p : ℚ) : ℂ) := by
      rw [Rat.cast_neg]
    rw [h0]
    simpa only [K2pTh3.h2, BerndtPilot2.h2]
      using BerndtPilot4.BchiPsi_eight_eq_neg_h2 p
  have hC : ((2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) : ℚ) : ℂ)
      = (((-(K2pTh3.h2 p)) : ℚ) : ℂ) := by
    rw [← hB8]
    exact hbridge
  exact Rat.cast_injective hC

/-- **Основная условная лемма**: из идентичности «γ₃ − γ₁ = h₂/2» (эквивалент новой
CRT-идентичности) следует форма R2 №52: `γ_{8,1} = h₁ − h₂/4`.
Использует: P1 (`γ₄ = h₁`), P2 (`γ₂ = h₁`), взвешенную сумму `Σ_{k<4}(7−2k)δ_k = 7h₁`
(всё — безусловные кирпичи проекта) и линейную алгебру. -/
lemma gammaOne_of_h2rel (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hrel : 2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) = -(K2pTh3.h2 p)) :
    (gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hpb : ¬ p ∣ 8 := GiriOctal.prime_not_dvd_eight p hp2
  -- (W) взвешенная сумма (octal_ultimate, безусловно)
  have hH := OctalUltimate.half_eight_dirichlet p hp2 (Fact.out : p % 4 = 3)
  -- χ(8) = 1, h1Dirichlet = h₁
  have hchi8 : (chi p 8 : ℚ) = 1 := by
    rw [BerndtPilot7.chi_eight_eq_chi_two p hp2]
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hh1 : OctalClose.h1Dirichlet p = K2pTh3.h1 p := by
    simpa only [K2pTh3.h1] using (OctalClose.h1_eq_dirichlet p hp7).symm
  -- δ-развёртки: δ_k = γ_{k+1} − γ_k
  have hd0 : (GiriFreq.delta p 8 0 : ℚ) = (gamma p 8 1 : ℚ) := by
    have hZ : GiriFreq.delta p 8 0 = GiriFreq.gamma p 8 1 - GiriFreq.gamma p 8 0 := by
      simpa using GiriFreq.delta_eq_gamma_diff p 8 0 (by norm_num) hpb (by norm_num)
    have h := congrArg (fun z : ℤ => (z : ℚ)) hZ
    simpa [GiriFreq.gamma_zero] using h
  have hd1 : (GiriFreq.delta p 8 1 : ℚ)
      = (gamma p 8 2 : ℚ) - (gamma p 8 1 : ℚ) := by
    have hZ : GiriFreq.delta p 8 1 = GiriFreq.gamma p 8 2 - GiriFreq.gamma p 8 1 := by
      simpa using GiriFreq.delta_eq_gamma_diff p 8 1 (by norm_num) hpb (by norm_num)
    exact_mod_cast hZ
  have hd2 : (GiriFreq.delta p 8 2 : ℚ)
      = (gamma p 8 3 : ℚ) - (gamma p 8 2 : ℚ) := by
    have hZ : GiriFreq.delta p 8 2 = GiriFreq.gamma p 8 3 - GiriFreq.gamma p 8 2 := by
      simpa using GiriFreq.delta_eq_gamma_diff p 8 2 (by norm_num) hpb (by norm_num)
    exact_mod_cast hZ
  have hd3 : (GiriFreq.delta p 8 3 : ℚ)
      = (gamma p 8 4 : ℚ) - (gamma p 8 3 : ℚ) := by
    have hZ : GiriFreq.delta p 8 3 = GiriFreq.gamma p 8 4 - GiriFreq.gamma p 8 3 := by
      simpa using GiriFreq.delta_eq_gamma_diff p 8 3 (by norm_num) hpb (by norm_num)
    exact_mod_cast hZ
  -- P2 и P1
  have hg2 : (gamma p 8 2 : ℚ) = K2pTh3.h1 p := by
    have h := OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7
    simpa using h
  have hg4 : (gamma p 8 4 : ℚ) = K2pTh3.h1 p := by
    have h := OctalQuarter.gamma_eight_four_7mod8 p hp8 hp7
    simpa using h
  -- раскрываем сумму и подставляем
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hH
  rw [hd0, hd1, hd2, hd3, hg2, hg4, hchi8, hh1] at hH
  norm_num at hH
  have hsum : (gamma p 8 1 : ℚ) + (gamma p 8 3 : ℚ) = 2 * K2pTh3.h1 p := by
    linarith [hH]
  linarith [hsum, hrel]

/-- **№52 из новой идентичности**: `B_{χψ₈} = 2(γ₁ − γ₃)` ⇒ форма R2 (`γ₁ = h₁−h₂/4`). -/
theorem gammaOne_of_B8rel (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hB8 : BerndtPilot4.BchiPsi8 p
      = ((2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) : ℚ) : ℂ)) :
    (gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4 :=
  gammaOne_of_h2rel p hp8 hp7 (h2rel_of_B8rel p hB8)

/-- **Точка `EB8 1` (кирпич 6) из новой идентичности** — №52 закроется этой строкой. -/
theorem EB8_one_of_B8rel (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hB8 : BerndtPilot4.BchiPsi8 p
      = ((2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) : ℚ) : ℂ)) :
    BerndtPilot6.EB8 1 p :=
  (K2pTh3Close2.gammaOne_iff_EB8one p hp8).mp (gammaOne_of_B8rel p hp8 hp7 hB8)

/-- **`Th3Remainder` (№52) из новой идентичности** — сквозной потребитель. -/
theorem th3_remainder_of_B8rel (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hB8 : BerndtPilot4.BchiPsi8 p
      = ((2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) : ℚ) : ℂ)) :
    K2pTh3.Th3Remainder p :=
  K2pTh3Close2.th3_remainder_of_EB8one p hp8 (EB8_one_of_B8rel p hp8 hp7 hB8)

-- ============================================================
-- §5. АУДИТ
-- ============================================================

#print axioms Eb8Attack.chi_add_mul_p
#print axioms Eb8Attack.BchiPsi8_eq_S2int
#print axioms Eb8Attack.S2int_23
#print axioms Eb8Attack.S2int_31
#print axioms Eb8Attack.S2int_47
#print axioms Eb8Attack.S2int_71
#print axioms Eb8Attack.h2rel_of_B8rel
#print axioms Eb8Attack.gammaOne_of_h2rel
#print axioms Eb8Attack.EB8_one_of_B8rel
#print axioms Eb8Attack.th3_remainder_of_B8rel

end Eb8Attack
