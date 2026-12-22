import berndt_pilot10
import k2p_th3_close2
import delta_adv3
import octal_adv2

/-!
# berndt_pilot11.lean — BERNDT-LEAN-11: кирпич №11 — «СПАЙК-8»: EB8 1 = ОДИН
# скаляр в ОБЕИХ ветвях p mod 8 + транспорт k = 3 + витрины p = 107, 127, 131

Одиннадцатый Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304) и серии SUZ'95 (Szmidt–Urbanowicz–Zagier, Acta Arith. **71** (1995),
Eq. (6)). Продолжение `berndt_pilot10.lean`.

## Шаг к EB8 1: единая скалярная форма SUZ'95 Eq. (6) в ОБЕИХ ветвях

Точка `EB8 1` (= `EBlockB8K1` = остаток №52) — тождество SUZ'95 Eq. (6) при
`(b,k) = (8,1)`. Кирпичи 6/7/9/10 фиксировали её как `Prop`-предикат и сшивали
интерфейсы; `k2p_th3_close2` свёл её к γ-скаляру `γ_{8,1} = h₁ − h₂/4`, но только
для ветви `p ≡ 7 (mod 8)`. Здесь:

1. **§1 — ЕДИНЫЙ СПАЙК** `EBlockB8Spike p := (γ_{8,1} : ℚ) = ((5 − χ_p(8))·h₁ − h₂)/4`.
   Коэффициент `χ_p(8) = ±1` сам различает ветви, поэтому ОДНА формула покрывает
   обе: `p ≡ 7 (mod 8)` даёт `h₁ − h₂/4`, `p ≡ 3 (mod 8)` — `(6h₁ − h₂)/4`.
   Доказана ЭКВИВАЛЕНТНОСТЬ `EBlockB8Spike p ↔ EB8 1 p` для обеих ветвей
   (§1.3 — новая ветвь `3 mod 8`: обратное направление скаляр ⇒ EB8 1, ранее
   известное только в одну сторону), плюс универсальная версия по mod 8.
2. **§2 — ТРАНСПОРТ k = 3**: из ОДНОГО k = 1 выводятся второй конъюнкт
   (k = 3) в обеих ветвях (`eb8three_of_eb8one`), а значит и ВЕСЬ блок
   `EblockB1_b8` ⟺ ОДИН скаляр (`eblockB1_b8_iff_spike`): полный b = 8-вход
   (оба k) равносилен ровно одной класс-числовой идентичности. Использовано
   решёточное соотношение `γ₁ + γ₃ = γ₂ + γ₄` (OctalAdv2) + P1/P2.
3. **§3 — ПОТРЕБИТЕЛИ**: из спайка — остаток №52 (`Th3Remainder p`, 7 mod 8),
   полный H8-профиль (3 mod 8), `EblockB1_b8`, `BerndtTh71_b8` — «корневой узел».
4. **§4 — ВИТРИНЫ**: новые простые p = 107 (3 mod 8 — первая полная H8-ветвь
   с большим p), 127 (7 mod 8; №52-конвейер), 131 (3 mod 8): числа классов
   h(−p), h(−8p) через ядро (`decide` + 🏆 `main_theorem_K2p`), спайки, обе
   компоненты E-блока, полные входы `BerndtTh71_b8`, δ-профили.
5. **§5 — АУДИТ** `#print axioms`: только `propext, Classical.choice, Quot.sound`.

**Численная сверка** (`ath/research/berndt_b11_num.py`): ветви и оба k проверены
для ВСЕХ 39 простых 7 ≤ p < 400 — 0 расхождений; независимые переборы приведённых
форм подтверждают h(−107) = 3, h(−856) = 6, h(−127) = 5, h(−1016) = 16,
h(−131) = 5, h(−1048) = 6.

**Честный статус.** Сам спайк для ОБЩЕГО p не доказан — это по-прежнему
единственный аналитический барьер серии (характерные аналоги суммирования
Пуассона + Washington/Hasse, класс F3). Кирпич 11 не трогает барьер, но снимает
все синтаксические и редукционные различия: EB8 1 теперь ровно ОДНА формула,
одна и та же для обеих ветвей, из которой выводится всё остальное.

0 sorry / 0 axiom / 0 admit / 0 native_decide / 0 unsafe.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 60000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

noncomputable section

open scoped BigOperators

namespace BerndtPilot11

open GiriFreq

-- ============================================================
-- §0. СЛУЖЕБНОЕ: χ_p(8) В ДВУХ ВЕТВЯХ (ℚ-ФОРМЫ)
-- ============================================================

/-- χ_p(8) = χ_p(2) = 1 при p ≡ 7 (mod 8) (доп. закон квадратичной взаимности). -/
theorem chi_eight_seven (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) :
    (GiriFreq.chi p 8 : ℚ) = 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hz : GiriFreq.chi p 8 = 1 := by
    rw [BerndtPilot7.chi_eight_eq_chi_two p hp2,
      OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
  rw [hz]
  norm_num

/-- χ_p(8) = χ_p(2) = −1 при p ≡ 3 (mod 8). -/
theorem chi_eight_three (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 3) :
    (GiriFreq.chi p 8 : ℚ) = -1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hz : GiriFreq.chi p 8 = -1 := by
    rw [BerndtPilot7.chi_eight_eq_chi_two p hp2,
      OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
  rw [hz]
  norm_num

-- ============================================================
-- §1. СПАЙК-8: ЕДИНАЯ СКАЛЯРНАЯ ФОРМА ТОЧКИ EB8 1
-- ============================================================

/-- **СПАЙК-8** — единая скалярная форма тождества SUZ'95 Eq. (6) при
`(b,k) = (8,1)` в класс-числовых координатах:

  `γ_{8,1} = ((5 − χ_p(8))·h₁ − h₂) / 4`,

где `γ_{8,1} = Σ_{r ≤ p/8} χ_p(r)`, `h₁ = h(−p)`, `h₂ = h(−8p)`.
Коэффициент `χ_p(8) = ±1` сам различает ветви: при `p ≡ 7 (mod 8)` это
`γ_{8,1} = h₁ − h₂/4`, при `p ≡ 3 (mod 8)` — `γ_{8,1} = (6h₁ − h₂)/4`.
Эквивалентность обеим формам точки `EB8 1` — `spike_iff_eb8one`. -/
def EBlockB8Spike (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (GiriFreq.gamma p 8 1 : ℚ) =
    (((5 : ℚ) - (GiriFreq.chi p 8 : ℚ)) * K2pTh3.h1 p - K2pTh3.h2 p) / 4

-- ------ §1.1. RHS точки EB8 1 при p ≡ 3 mod 8: (6h₁ − h₂)/4 -----------------

/-- **RHS точки `EB8 1` = (6h₁ − h₂)/4** (ветвь `p ≡ 3 mod 8`, H8): подстановка
мостов `B_χ = −h₁`, `B_{χψ₀} = (1−χ(2))B_χ = −2h₁`, `B_{χψ₈} = −h₂` при
тривиальных весах `e8c = 1`, `χ_p(8) = −1`, `χ₈(p) = −1`:
`h₁ + (−1/4)·(−2h₁ + h₂) = (6h₁ − h₂)/4`.

Ранее (кирпич 6, `gamma_eight_one_h8`) это направление «точка ⇒ скаляр» уже
было; здесь доказано обратное переписывание RHS — основа эквивалентности
`EBlockB8Spike ↔ EB8 1` в ветви 3 mod 8. -/
theorem eb8one_rhs_eq_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
        (BerndtPilot5.e8c (((1 * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
          + K2pFinal.chi8C (((1 * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p)
      = (((6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 : ℚ) : ℂ) := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((1 * p : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.one_mul, BerndtPilot5.e8c_natCast,
      if_pos (BerndtPilot6.not_two_dvd_of_ne p hp2)]
  have hc8 : (OctalSpike.chiP p) ((8 : ℕ) : ZMod p) = -1 := by
    rw [BerndtPilot6.chiP_eight_eq_chiP_two p hp2, BerndtPilot6.chiP_two_three p hp8]
  have h88 : K2pFinal.chi8C (((1 * p : ℕ)) : ZMod 8) = -1 := by
    rw [BerndtPilot6.chi8C_mul, BerndtPilot6.chi8C_one,
      BerndtPilot6.chi8C_p_three p hp8]
    ring
  rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3),
    BerndtPilot4.BchiPsi_eight_eq_neg_h2 p, K2pTh3Close.Bchi_eq_neg_h1 p hp7,
    he8, hc8, h88, BerndtPilot6.chiP_two_three p hp8]
  push_cast
  ring

-- ------ §1.2. Эквивалентности спайка точке EB8 1 ---------------------------

/-- **Скаляр (γ-форма) ⟺ EB8 1 при p ≡ 7 mod 8**: спайк в этой ветви — ровно
`GammaOneForm` (`γ_{8,1} = h₁ − h₂/4`); класс-числовая часть уже снята
`k2p_th3_close2`. -/
theorem spike_iff_gammaOne_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    EBlockB8Spike p ↔ K2pTh3Close.GammaOneForm p := by
  have h8 := chi_eight_seven p hp8
  unfold EBlockB8Spike K2pTh3Close.GammaOneForm
  constructor
  · intro h
    rw [h8] at h
    linarith
  · intro h
    rw [h8]
    linarith

/-- **Спайк ⟺ EB8 1 при p ≡ 7 mod 8** (цепочка: спайк ⟺ γ₁-форма ⟺ EB8 1). -/
theorem spike_iff_eb8one_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    EBlockB8Spike p ↔ BerndtPilot6.EB8 1 p :=
  (spike_iff_gammaOne_seven p hp8).trans (K2pTh3Close2.gammaOne_iff_EB8one p hp8)

/-- **Спайк из EB8 1 при p ≡ 3 mod 8** (прямая ветвь): η-подстановка весов и
переписывание `(6h₁ − h₂)/4` в форму спайка (`5 − (−1) = 6`). -/
theorem spike_of_eb8one_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (h : BerndtPilot6.EB8 1 p) :
    EBlockB8Spike p := by
  have hγ := BerndtPilot6.gamma_eight_one_h8 p hp7 hp8 h
  have h8 := chi_eight_three p hp8
  show (GiriFreq.gamma p 8 1 : ℚ) =
    (((5 : ℚ) - (GiriFreq.chi p 8 : ℚ)) * K2pTh3.h1 p - K2pTh3.h2 p) / 4
  rw [h8]
  have h5 : (5 : ℚ) - (-1) = 6 := by norm_num
  rw [h5]
  exact hγ

/-- **EB8 1 из спайка при p ≡ 3 mod 8** (НОВОЕ обратное направление): из одного
скаляра `γ_{8,1} = (6h₁−h₂)/4` — полная точка EB8 1 (через `eb8one_rhs_eq_three`,
RHS переписан в скаляр). Ранее кирпич 6 давал только «точка ⇒ скаляр». -/
theorem eb8one_of_spike_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (h : EBlockB8Spike p) :
    BerndtPilot6.EB8 1 p := by
  have h8 := chi_eight_three p hp8
  have hγ : (GiriFreq.gamma p 8 1 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 := by
    have hh := h
    unfold EBlockB8Spike at hh
    rw [h8] at hh
    have h5 : (5 : ℚ) - (-1) = 6 := by norm_num
    rw [h5] at hh
    exact hh
  unfold BerndtPilot6.EB8
  calc (GiriFreq.gamma p 8 1 : ℂ)
      = ((GiriFreq.gamma p 8 1 : ℚ) : ℂ) := by push_cast; ring
    _ = (((6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 : ℚ) : ℂ) :=
        congrArg (fun q : ℚ => (q : ℂ)) hγ
    _ = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
          + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
            (BerndtPilot5.e8c (((1 * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
              + K2pFinal.chi8C (((1 * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p) :=
        (eb8one_rhs_eq_three p hp7 hp8).symm

/-- **Спайк ⟺ EB8 1 при p ≡ 3 mod 8** (полная эквивалентность обеих сторон). -/
theorem spike_iff_eb8one_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    EBlockB8Spike p ↔ BerndtPilot6.EB8 1 p :=
  ⟨eb8one_of_spike_three p hp7 hp8, spike_of_eb8one_three p hp7 hp8⟩

-- ------ §1.3. Универсальная форма (обе ветви) -------------------------------

/-- ⭐ **СПАЙК-8 ⟺ EB8 1** для ВСЕХ p ≡ 3 (mod 4), p ≥ 7: одна и та же формула
`γ_{8,1} = ((5 − χ_p(8))h₁ − h₂)/4` равносильна точке EB8 1 в ОБЕИХ ветвях
(mod 8 сам выбирается коэффициентом χ_p(8) = ±1). -/
theorem spike_iff_eb8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    EBlockB8Spike p ↔ BerndtPilot6.EB8 1 p := by
  by_cases h3 : p % 8 = 3
  · exact spike_iff_eb8one_three p hp7 h3
  · have h7 : p % 8 = 7 :=
      OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3
    exact spike_iff_eb8one_seven p h7

/-- Из точки `EB8 1` — спайк (универсальная сторона). -/
theorem spike_of_eb8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : BerndtPilot6.EB8 1 p) : EBlockB8Spike p :=
  (spike_iff_eb8one p hp7).mpr h

/-- Из спайка — точка `EB8 1` (универсальная сторона). -/
theorem eb8one_of_spike (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBlockB8Spike p) : BerndtPilot6.EB8 1 p :=
  (spike_iff_eb8one p hp7).mp h

/-- **γ-форма спайка при p ≡ 7 mod 8**: `γ_{8,1} = h₁ − h₂/4`. -/
theorem spike_seven_form (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : EBlockB8Spike p) :
    (GiriFreq.gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4 :=
  (spike_iff_gammaOne_seven p hp8).mp h

/-- **γ-форма спайка при p ≡ 3 mod 8**: `γ_{8,1} = (6h₁ − h₂)/4`. -/
theorem spike_three_form (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (h : EBlockB8Spike p) :
    (GiriFreq.gamma p 8 1 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 := by
  have h8 := chi_eight_three p hp8
  have hh := h
  unfold EBlockB8Spike at hh
  rw [h8] at hh
  have h5 : (5 : ℚ) - (-1) = 6 := by norm_num
  rw [h5] at hh
  exact hh

-- ============================================================
-- §2. ТРАНСПОРТ k = 3: ИЗ ОДНОГО k = 1 — ВЕСЬ БЛОК b = 8
-- ============================================================

-- ------ §2.1. RHS точки EB8 3 в обеих ветвях --------------------------------

/-- **RHS точки `EB8 3` = h₁ + h₂/4** (ветвь 7 mod 8): веса k = 3 тривиальны
(`e8c(3p) = 1`, `χ_p(8) = 1`, `χ₈(3p) = −1`). -/
theorem eb8three_rhs_eq_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
        (BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
          + K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p)
      = (((K2pTh3.h1 p + K2pTh3.h2 p / 4 : ℚ)) : ℂ) := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) = 1 := by
    rw [BerndtPilot5.e8c_natCast,
      if_pos (BerndtPilot6.not_two_dvd_mul (by norm_num : ¬ (2 ∣ 3))
        (BerndtPilot6.not_two_dvd_of_ne p hp2))]
  have hc8 : (OctalSpike.chiP p) ((8 : ℕ) : ZMod p) = 1 := by
    rw [BerndtPilot6.chiP_eight_eq_chiP_two p hp2, BerndtPilot6.chiP_two_seven p hp8]
  have h88 : K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) = -1 := by
    rw [BerndtPilot6.chi8C_mul, BerndtPilot6.chi8C_three,
      BerndtPilot6.chi8C_p_seven p hp8]
    ring
  rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3),
    BerndtPilot4.BchiPsi_eight_eq_neg_h2 p, K2pTh3Close.Bchi_eq_neg_h1 p hp7,
    he8, hc8, h88, BerndtPilot6.chiP_two_seven p hp8]
  push_cast
  ring

/-- **RHS точки `EB8 3` = (6h₁ + h₂)/4** (ветвь 3 mod 8): веса k = 3
(`e8c(3p) = 1`, `χ_p(8) = −1`, `χ₈(3p) = +1`). -/
theorem eb8three_rhs_eq_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
        (BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
          + K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p)
      = (((6 * K2pTh3.h1 p + K2pTh3.h2 p) / 4 : ℚ) : ℂ) := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) = 1 := by
    rw [BerndtPilot5.e8c_natCast,
      if_pos (BerndtPilot6.not_two_dvd_mul (by norm_num : ¬ (2 ∣ 3))
        (BerndtPilot6.not_two_dvd_of_ne p hp2))]
  have hc8 : (OctalSpike.chiP p) ((8 : ℕ) : ZMod p) = -1 := by
    rw [BerndtPilot6.chiP_eight_eq_chiP_two p hp2, BerndtPilot6.chiP_two_three p hp8]
  have h88 : K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) = 1 := by
    rw [BerndtPilot6.chi8C_mul, BerndtPilot6.chi8C_three,
      BerndtPilot6.chi8C_p_three p hp8]
    ring
  rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3),
    BerndtPilot4.BchiPsi_eight_eq_neg_h2 p, K2pTh3Close.Bchi_eq_neg_h1 p hp7,
    he8, hc8, h88, BerndtPilot6.chiP_two_three p hp8]
  push_cast
  ring

-- ------ §2.2. Транспорт k = 3 из k = 1 --------------------------------------

/-- **EB8 3 из EB8 1** (ветвь 7 mod 8): решётка `γ₁ + γ₃ = γ₂ + γ₄`
(`OctalAdv2`) + P1/P2 `γ₂ = γ₄ = h₁` дают `γ₃ = 2h₁ − γ₁`; вход k = 1 — через
`gamma_eight_one_th3`. -/
theorem eb8three_of_eb8one_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) (h : BerndtPilot6.EB8 1 p) :
    BerndtPilot6.EB8 3 p := by
  have hγ1 := BerndtPilot6.gamma_eight_one_th3 p hp7 hp8 h
  have hγ2 : (GiriFreq.gamma p 8 2 : ℚ) = K2pTh3.h1 p :=
    OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7
  have hγ4 : (GiriFreq.gamma p 8 4 : ℚ) = K2pTh3.h1 p :=
    OctalQuarter.gamma_eight_four_7mod8 p hp8 hp7
  have hlat : (GiriFreq.gamma p 8 1 : ℚ) + (GiriFreq.gamma p 8 3 : ℚ)
      = (GiriFreq.gamma p 8 2 : ℚ) + (GiriFreq.gamma p 8 4 : ℚ) := by
    exact_mod_cast (OctalAdv2.gamma8_one_add_three_eq_two_add_four p)
  have hγ3 : (GiriFreq.gamma p 8 3 : ℚ) = K2pTh3.h1 p + K2pTh3.h2 p / 4 := by
    linarith
  unfold BerndtPilot6.EB8
  calc (GiriFreq.gamma p 8 3 : ℂ)
      = ((GiriFreq.gamma p 8 3 : ℚ) : ℂ) := by push_cast; ring
    _ = ((K2pTh3.h1 p + K2pTh3.h2 p / 4 : ℚ) : ℂ) :=
        congrArg (fun q : ℚ => (q : ℂ)) hγ3
    _ = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
          + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
            (BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
              + K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p) :=
        (eb8three_rhs_eq_seven p hp7 hp8).symm

/-- **EB8 3 из EB8 1** (ветвь 3 mod 8): та же решётка при `γ₂ = 0`, `γ₄ = 3h₁`
(P2/P1), вход k = 1 — через `gamma_eight_one_h8`. -/
theorem eb8three_of_eb8one_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (h : BerndtPilot6.EB8 1 p) :
    BerndtPilot6.EB8 3 p := by
  have hγ1 := BerndtPilot6.gamma_eight_one_h8 p hp7 hp8 h
  have hγ2 : (GiriFreq.gamma p 8 2 : ℚ) = 0 := by
    rw [OctalAdv2.gamma8_two_eq_zero p hp8]
    norm_num
  have hγ4 : (GiriFreq.gamma p 8 4 : ℚ) = 3 * K2pTh3.h1 p :=
    OctalQuarter.gamma_eight_four_3mod8 p hp8 hp7
  have hlat : (GiriFreq.gamma p 8 1 : ℚ) + (GiriFreq.gamma p 8 3 : ℚ)
      = (GiriFreq.gamma p 8 2 : ℚ) + (GiriFreq.gamma p 8 4 : ℚ) := by
    exact_mod_cast (OctalAdv2.gamma8_one_add_three_eq_two_add_four p)
  have hγ3 : (GiriFreq.gamma p 8 3 : ℚ) = (6 * K2pTh3.h1 p + K2pTh3.h2 p) / 4 := by
    linarith
  unfold BerndtPilot6.EB8
  calc (GiriFreq.gamma p 8 3 : ℂ)
      = ((GiriFreq.gamma p 8 3 : ℚ) : ℂ) := by push_cast; ring
    _ = (((6 * K2pTh3.h1 p + K2pTh3.h2 p) / 4 : ℚ) : ℂ) :=
        congrArg (fun q : ℚ => (q : ℂ)) hγ3
    _ = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
          + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
            (BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
              + K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p) :=
        (eb8three_rhs_eq_three p hp7 hp8).symm

/-- **EB8 3 из EB8 1** — универсально (обе ветви): второй конъюнкт E-блока
базы 8 не несёт нового аналитического содержания. -/
theorem eb8three_of_eb8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : BerndtPilot6.EB8 1 p) : BerndtPilot6.EB8 3 p := by
  by_cases h3 : p % 8 = 3
  · exact eb8three_of_eb8one_three p hp7 h3 h
  · have h7 : p % 8 = 7 :=
      OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3
    exact eb8three_of_eb8one_seven p hp7 h7 h

/-- ⭐ **ПОЛНЫЙ b = 8-БЛОК ⟺ ОДИН СКАЛЯР**: `EblockB1_b8 p ↔ EBlockB8Spike p`
для всех p ≡ 3 (mod 4), p ≥ 7. Вперёд — через сшивку кирпича 10
(`EblockB1_b8 ⇒ EB8 1`); обратно — k = 3 из k = 1 (§2.2) и упаковка блока
(`EblockB1_b8_of_EB8`). -/
theorem eblockB1_b8_iff_spike (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    BerndtPilot7.EblockB1_b8 p ↔ EBlockB8Spike p := by
  constructor
  · intro h
    exact spike_of_eb8one p hp7 (BerndtPilot10.EB8_one_of_EblockB1_b8 p h)
  · intro h
    have h1 : BerndtPilot6.EB8 1 p := eb8one_of_spike p hp7 h
    exact BerndtPilot10.EblockB1_b8_of_EB8 p h1 (eb8three_of_eb8one p hp7 h1)

-- ============================================================
-- §3. ПОТРЕБИТЕЛИ: «КОРНЕВОЙ УЗЕЛ» — ЭТО ОДИН СПАЙК
-- ============================================================

/-- **Спайк ⟺ скаляр `EBlockB8K1`** (7 mod 8) — прямая пересборка кирпича 10
в терминах спайка. -/
theorem spike_iff_EBlockB8K1_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    EBlockB8Spike p ↔ K2pTh3Close.EBlockB8K1 p :=
  (spike_iff_eb8one_seven p hp8).trans (K2pTh3Close2.eblockB8K1_iff_EB8one p hp8).symm

/-- **Из спайка — остаток Th.3** (№52): `Th3Remainder p` для p ≡ 7 (mod 8). -/
theorem th3_remainder_of_spike (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : EBlockB8Spike p) : K2pTh3.Th3Remainder p :=
  K2pTh3Close2.th3_remainder_of_EB8one p hp8 ((spike_iff_eb8one_seven p hp8).mp h)

/-- **Из спайка — полный H8-профиль** (ветвь 3 mod 8): весь δ-набор
`((6h₁−h₂)/4, −(6h₁−h₂)/4, (6h₁+h₂)/4, (6h₁−h₂)/4)` следует из одного скаляра
(транспорт через `spike_three_form` и `delta_adv3.h8_profile_of_gamma_one`). -/
theorem h8_profile_of_spike (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (h : EBlockB8Spike p) :
    (delta p 8 0 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 ∧
      (delta p 8 1 : ℚ) = -(6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 ∧
      (delta p 8 2 : ℚ) = (6 * K2pTh3.h1 p + K2pTh3.h2 p) / 4 ∧
      (delta p 8 3 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 :=
  DeltaAdv3.h8_profile_of_gamma_one p hp8 hp7 (spike_three_form p hp8 h)

/-- ⭐ **КОРНЕВОЙ УЗЕЛ**: для p ≡ 3 (mod 4), p ≥ 7 спайк равносилен И точке
`EB8 1`, И полному блоку `EblockB1_b8` — одна скалярная идентичность
обслуживает оба k базы 8. -/
theorem spike_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (EBlockB8Spike p ↔ BerndtPilot6.EB8 1 p)
      ∧ (EBlockB8Spike p ↔ BerndtPilot7.EblockB1_b8 p) :=
  ⟨spike_iff_eb8one p hp7, (eblockB1_b8_iff_spike p hp7).symm⟩

-- ============================================================
-- §4. ВИТРИНЫ (ядро Lean; сверка — berndt_b11_num.py)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 107) := ⟨by norm_num⟩
local instance : Fact (107 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩
local instance : Fact (127 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 131) := ⟨by norm_num⟩
local instance : Fact (131 % 4 = 3) := ⟨by norm_num⟩

-- ------ p = 107 (3 mod 8): первая большая H8-ветвь ---------------------------

/-- S1(107) = Σ_{a<107} χ_{−107}(a)·a = −321 (ядро Lean). -/
theorem ssum_dirichlet_hundredseven : XAltHminus.dirichletSum 107 = -321 := by decide

set_option maxRecDepth 120000 in
/-- S2(107) = Σ_{a<856} χ_{−856}(a)·a = −5136 (ядро Lean). -/
theorem ssum_chi2p_hundredseven :
    (∑ i ∈ Finset.range (8 * 107), K2pGround.chi2p 107 (i : ℤ) * (i : ℤ)) = -5136 := by
  decide

/-- h₁(107) = h(−107) = 3 (форма Дирихле `−S1/107`). -/
theorem h1_hundredseven_cl : OctalClose.h1 107 = 3 := by
  rw [OctalClose.h1_eq_dirichlet 107 (by norm_num)]
  unfold OctalClose.h1Dirichlet
  rw [ssum_dirichlet_hundredseven]
  norm_num

/-- h(−8·107) = h(−856) = −S2/856 = 6 (форма Дирихле). -/
theorem hMinus2P_hundredseven_gen (h : (107 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 107 h = 6 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 107 h, ssum_chi2p_hundredseven]
  norm_num

/-- h₂(107) = h(−8·107) = 6 = classNumber ℚ(√−214) (🏆 `main_theorem_K2p`). -/
theorem h2_hundredseven : BerndtPilot2.h2 107 = 6 := by
  show ((NumberField.classNumber (K2pGround.K2P 107) : ℕ) : ℚ) = 6
  have hC : (NumberField.classNumber (K2pGround.K2P 107) : ℂ) = 6 := by
    rw [K2pFinal.main_theorem_K2p (p := 107)]
    have hbridge : K2pFinal.hMinus2P 107
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 107 % 4 = 3)) =
        K2pFinal.hMinus2P 107 (by norm_num) :=
      congrArg (fun (hp2 : (107 : ℕ) ≠ 2) => K2pFinal.hMinus2P 107 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_hundredseven_gen (by norm_num : (107 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- **СПАЙК p = 107**: γ_{8,1} = 3 = (6·3 − 6)/4 — безусловно (ядро Lean). -/
theorem spike_hundredseven : EBlockB8Spike 107 := by
  unfold EBlockB8Spike
  have hg : (GiriFreq.gamma 107 8 1 : ℚ) = 3 := by
    exact_mod_cast (show GiriFreq.gamma 107 8 1 = (3 : ℤ) by decide)
  rw [hg]
  have h8 : (GiriFreq.chi 107 8 : ℚ) = -1 := by
    rw [show GiriFreq.chi 107 8 = -1 by decide]
    norm_num
  rw [h8]
  simp only [h1_hundredseven_cl, h2_hundredseven]
  norm_num

/-- ВИТРИНА p = 107: точка `EB8 1` — из спайка (НОВОЕ обратное направление). -/
theorem EB8one_hundredseven : BerndtPilot6.EB8 1 107 :=
  eb8one_of_spike_three 107 (by norm_num) (by norm_num) spike_hundredseven

/-- ВИТРИНА p = 107: точка `EB8 3` — из k = 1. -/
theorem EB8three_hundredseven : BerndtPilot6.EB8 3 107 :=
  eb8three_of_eb8one 107 (by norm_num) EB8one_hundredseven

/-- ВИТРИНА p = 107: полный b = 8-блок. -/
theorem EblockB1_b8_hundredseven : BerndtPilot7.EblockB1_b8 107 :=
  BerndtPilot10.EblockB1_b8_of_EB8 107 EB8one_hundredseven EB8three_hundredseven

/-- ВИТРИНА p = 107: полный вход Берндта Th 7.1 `BerndtTh71_b8 107`. -/
theorem BerndtTh71_b8_hundredseven : BerndtPilot2.BerndtTh71_b8 107 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 107 (by norm_num) EblockB1_b8_hundredseven

/-- ВИТРИНА p = 107: H8-профиль (3, −3, 6, 3) — из одного спайка. -/
theorem h8_profile_hundredseven :
    (delta 107 8 0 : ℚ) = 3 ∧ (delta 107 8 1 : ℚ) = -3 ∧
      (delta 107 8 2 : ℚ) = 6 ∧ (delta 107 8 3 : ℚ) = 3 := by
  obtain ⟨q0, q1, q2, q3⟩ :=
    h8_profile_of_spike 107 (by norm_num) (by norm_num) spike_hundredseven
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0]; simp only [h1_hundredseven_cl, h2_hundredseven]; norm_num
  · rw [q1]; simp only [h1_hundredseven_cl, h2_hundredseven]; norm_num
  · rw [q2]; simp only [h1_hundredseven_cl, h2_hundredseven]; norm_num
  · rw [q3]; simp only [h1_hundredseven_cl, h2_hundredseven]; norm_num

-- ------ p = 127 (7 mod 8): конвейер №52 --------------------------------------

/-- S1(127) = Σ_{a<127} χ_{−127}(a)·a = −635 (ядро Lean). -/
theorem ssum_dirichlet_hundredtwentyseven : XAltHminus.dirichletSum 127 = -635 := by
  decide

set_option maxRecDepth 120000 in
/-- S2(127) = Σ_{a<1016} χ_{−1016}(a)·a = −16256 (ядро Lean). -/
theorem ssum_chi2p_hundredtwentyseven :
    (∑ i ∈ Finset.range (8 * 127), K2pGround.chi2p 127 (i : ℤ) * (i : ℤ)) = -16256 := by
  decide

/-- h₁(127) = h(−127) = 5. -/
theorem h1_hundredtwentyseven_cl : OctalClose.h1 127 = 5 := by
  rw [OctalClose.h1_eq_dirichlet 127 (by norm_num)]
  unfold OctalClose.h1Dirichlet
  rw [ssum_dirichlet_hundredtwentyseven]
  norm_num

/-- h(−8·127) = h(−1016) = −S2/1016 = 16. -/
theorem hMinus2P_hundredtwentyseven_gen (h : (127 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 127 h = 16 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 127 h, ssum_chi2p_hundredtwentyseven]
  norm_num

/-- h₂(127) = h(−8·127) = 16 = classNumber ℚ(√−254) (🏆 `main_theorem_K2p`). -/
theorem h2_hundredtwentyseven : BerndtPilot2.h2 127 = 16 := by
  show ((NumberField.classNumber (K2pGround.K2P 127) : ℕ) : ℚ) = 16
  have hC : (NumberField.classNumber (K2pGround.K2P 127) : ℂ) = 16 := by
    rw [K2pFinal.main_theorem_K2p (p := 127)]
    have hbridge : K2pFinal.hMinus2P 127
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 127 % 4 = 3)) =
        K2pFinal.hMinus2P 127 (by norm_num) :=
      congrArg (fun (hp2 : (127 : ℕ) ≠ 2) => K2pFinal.hMinus2P 127 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_hundredtwentyseven_gen (by norm_num : (127 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- Ядро Lean: δ₁(127) = 4. -/
theorem delta1_hundredtwentyseven : K2pTh3.δ1 127 = 4 := by
  show (GiriFreq.delta 127 8 1 : ℚ) = 4
  exact_mod_cast (show GiriFreq.delta 127 8 1 = (4 : ℤ) by decide)

/-- ВИТРИНА p = 127: остаток Th.3 — безусловно. -/
theorem remainder_hundredtwentyseven : K2pTh3.Th3Remainder 127 := by
  show K2pTh3.δ1 127 = K2pTh3.h2 127 / 4
  rw [delta1_hundredtwentyseven]
  simp only [h2_hundredtwentyseven]
  norm_num

/-- ВИТРИНА p = 127: скаляр `EBlockB8K1 127`. -/
theorem eblock_hundredtwentyseven : K2pTh3Close.EBlockB8K1 127 :=
  K2pTh3Close.eblock_of_th3_remainder 127 (by norm_num) remainder_hundredtwentyseven

/-- ВИТРИНА p = 127: точка `EB8 1` — второй маршрут (через скаляр). -/
theorem EB8one_hundredtwentyseven : BerndtPilot6.EB8 1 127 :=
  (K2pTh3Close2.eblockB8K1_iff_EB8one 127 (by norm_num)).mp eblock_hundredtwentyseven

/-- ВИТРИНА p = 127: **СПАЙК** — второй маршрут (через EB8 1). -/
theorem spike_hundredtwentyseven : EBlockB8Spike 127 :=
  spike_of_eb8one 127 (by norm_num) EB8one_hundredtwentyseven

/-- ВИТРИНА p = 127: полный b = 8-блок. -/
theorem EblockB1_b8_hundredtwentyseven : BerndtPilot7.EblockB1_b8 127 :=
  (K2pTh3Close2.eblockB8K1_iff_EblockB1_b8 127 (by norm_num)).mp eblock_hundredtwentyseven

/-- ВИТРИНА p = 127: полный вход Берндта Th 7.1 `BerndtTh71_b8 127`. -/
theorem BerndtTh71_b8_hundredtwentyseven : BerndtPilot2.BerndtTh71_b8 127 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 127 (by norm_num) EblockB1_b8_hundredtwentyseven

/-- ВИТРИНА p = 127: δ₈ = (1, 4, 4, −4) — из одного скаляра + h₁/h₂ ядром. -/
theorem th3_profile_hundredtwentyseven :
    K2pTh3.δ0 127 = 1 ∧ K2pTh3.δ1 127 = 4 ∧ K2pTh3.δ2 127 = 4 ∧ K2pTh3.δ3 127 = -4 := by
  obtain ⟨q0, q1, q2, q3⟩ :=
    K2pTh3Close.th3_profile_of_EBlock 127 (by norm_num) eblock_hundredtwentyseven
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0]; simp only [h1_hundredtwentyseven_cl, h2_hundredtwentyseven]; norm_num
  · rw [q1]; simp only [h2_hundredtwentyseven]; norm_num
  · rw [q2]; simp only [h2_hundredtwentyseven]; norm_num
  · rw [q3]; simp only [h2_hundredtwentyseven]; norm_num

-- ------ p = 131 (3 mod 8): вторая H8-витрина --------------------------------

/-- S1(131) = Σ_{a<131} χ_{−131}(a)·a = −655 (ядро Lean). -/
theorem ssum_dirichlet_hundredthirtyone : XAltHminus.dirichletSum 131 = -655 := by
  decide

set_option maxRecDepth 120000 in
/-- S2(131) = Σ_{a<1048} χ_{−1048}(a)·a = −6288 (ядро Lean). -/
theorem ssum_chi2p_hundredthirtyone :
    (∑ i ∈ Finset.range (8 * 131), K2pGround.chi2p 131 (i : ℤ) * (i : ℤ)) = -6288 := by
  decide

/-- h₁(131) = h(−131) = 5. -/
theorem h1_hundredthirtyone_cl : OctalClose.h1 131 = 5 := by
  rw [OctalClose.h1_eq_dirichlet 131 (by norm_num)]
  unfold OctalClose.h1Dirichlet
  rw [ssum_dirichlet_hundredthirtyone]
  norm_num

/-- h(−8·131) = h(−1048) = −S2/1048 = 6. -/
theorem hMinus2P_hundredthirtyone_gen (h : (131 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 131 h = 6 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 131 h, ssum_chi2p_hundredthirtyone]
  norm_num

/-- h₂(131) = h(−8·131) = 6 = classNumber ℚ(√−262) (🏆 `main_theorem_K2p`). -/
theorem h2_hundredthirtyone : BerndtPilot2.h2 131 = 6 := by
  show ((NumberField.classNumber (K2pGround.K2P 131) : ℕ) : ℚ) = 6
  have hC : (NumberField.classNumber (K2pGround.K2P 131) : ℂ) = 6 := by
    rw [K2pFinal.main_theorem_K2p (p := 131)]
    have hbridge : K2pFinal.hMinus2P 131
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 131 % 4 = 3)) =
        K2pFinal.hMinus2P 131 (by norm_num) :=
      congrArg (fun (hp2 : (131 : ℕ) ≠ 2) => K2pFinal.hMinus2P 131 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_hundredthirtyone_gen (by norm_num : (131 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- **СПАЙК p = 131**: γ_{8,1} = 6 = (6·5 − 6)/4 — безусловно. -/
theorem spike_hundredthirtyone : EBlockB8Spike 131 := by
  unfold EBlockB8Spike
  have hg : (GiriFreq.gamma 131 8 1 : ℚ) = 6 := by
    exact_mod_cast (show GiriFreq.gamma 131 8 1 = (6 : ℤ) by decide)
  rw [hg]
  have h8 : (GiriFreq.chi 131 8 : ℚ) = -1 := by
    rw [show GiriFreq.chi 131 8 = -1 by decide]
    norm_num
  rw [h8]
  simp only [h1_hundredthirtyone_cl, h2_hundredthirtyone]
  norm_num

/-- ВИТРИНА p = 131: точка `EB8 1` — из спайка. -/
theorem EB8one_hundredthirtyone : BerndtPilot6.EB8 1 131 :=
  eb8one_of_spike_three 131 (by norm_num) (by norm_num) spike_hundredthirtyone

/-- ВИТРИНА p = 131: точка `EB8 3` — из k = 1. -/
theorem EB8three_hundredthirtyone : BerndtPilot6.EB8 3 131 :=
  eb8three_of_eb8one 131 (by norm_num) EB8one_hundredthirtyone

/-- ВИТРИНА p = 131: полный вход Берндта Th 7.1 `BerndtTh71_b8 131`. -/
theorem BerndtTh71_b8_hundredthirtyone : BerndtPilot2.BerndtTh71_b8 131 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 131 (by norm_num)
    (BerndtPilot10.EblockB1_b8_of_EB8 131 EB8one_hundredthirtyone EB8three_hundredthirtyone)

/-- ВИТРИНА p = 131: H8-профиль (6, −6, 9, 6) — из одного спайка. -/
theorem h8_profile_hundredthirtyone :
    (delta 131 8 0 : ℚ) = 6 ∧ (delta 131 8 1 : ℚ) = -6 ∧
      (delta 131 8 2 : ℚ) = 9 ∧ (delta 131 8 3 : ℚ) = 6 := by
  obtain ⟨q0, q1, q2, q3⟩ :=
    h8_profile_of_spike 131 (by norm_num) (by norm_num) spike_hundredthirtyone
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0]; simp only [h1_hundredthirtyone_cl, h2_hundredthirtyone]; norm_num
  · rw [q1]; simp only [h1_hundredthirtyone_cl, h2_hundredthirtyone]; norm_num
  · rw [q2]; simp only [h1_hundredthirtyone_cl, h2_hundredthirtyone]; norm_num
  · rw [q3]; simp only [h1_hundredthirtyone_cl, h2_hundredthirtyone]; norm_num

-- ------ сводка трёх спайков --------------------------------------------------

/-- **ТРИ новых безусловных спайка**: p = 107, 127, 131 (107, 131 — ветвь
3 mod 8; 127 — ветвь 7 mod 8). -/
theorem spike_three_instances :
    EBlockB8Spike 107 ∧ EBlockB8Spike 127 ∧ EBlockB8Spike 131 :=
  ⟨spike_hundredseven, spike_hundredtwentyseven, spike_hundredthirtyone⟩

end Showcases

-- ============================================================
-- §5. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms BerndtPilot11.eb8one_rhs_eq_three
#print axioms BerndtPilot11.spike_iff_eb8one_seven
#print axioms BerndtPilot11.spike_iff_eb8one_three
#print axioms BerndtPilot11.spike_iff_eb8one
#print axioms BerndtPilot11.spike_three_form
#print axioms BerndtPilot11.eb8three_rhs_eq_seven
#print axioms BerndtPilot11.eb8three_rhs_eq_three
#print axioms BerndtPilot11.eb8three_of_eb8one
#print axioms BerndtPilot11.eblockB1_b8_iff_spike
#print axioms BerndtPilot11.spike_iff_EBlockB8K1_seven
#print axioms BerndtPilot11.th3_remainder_of_spike
#print axioms BerndtPilot11.h8_profile_of_spike
#print axioms BerndtPilot11.spike_root
#print axioms BerndtPilot11.spike_hundredseven
#print axioms BerndtPilot11.EB8one_hundredseven
#print axioms BerndtPilot11.BerndtTh71_b8_hundredseven
#print axioms BerndtPilot11.h8_profile_hundredseven
#print axioms BerndtPilot11.remainder_hundredtwentyseven
#print axioms BerndtPilot11.BerndtTh71_b8_hundredtwentyseven
#print axioms BerndtPilot11.spike_hundredthirtyone
#print axioms BerndtPilot11.spike_three_instances

end BerndtPilot11
