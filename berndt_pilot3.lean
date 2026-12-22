import berndt_pilot
import octal_quarter2
import octal_ultimate

/-!
# berndt_pilot3.lean — BERNDT-LEAN-3: кирпич №3 — вход Th 8.1 (b = 10),
δ-формулы Lemma 2 и специализации Th.1/Th.2

Третий Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22** (1976),
261–304: интервалы k/8 — гл. 7, h/10 — гл. 8). Продолжение `berndt_pilot2.lean`; это
ЛЕММА 1 из «плана следующих 2 лемм» отчёта `ath/research/berndt_lean2_report.md` §5
(шаги 1–3 плана §6 обзора `ath/research/berndt_interval_sums.md`).

## Что формализовано (0 sorry/axiom/admit)

* `h1`, `h5` — числа классов h(−p) и h(−5p) (ℚ-формы `OctalClose.h1`/`OctalClose.h2`;
  h₅ безусловно через конвейер 🏆 `K5pFinal.main_theorem_K5p`, h₁ — `ParamFullClose`);
* `BerndtTh81_b10` — ИМЕНОВАННЫЙ ВХОД Берндта (Th 8.1, интервалы h/10) для всех
  простых p ≡ 3 (mod 4): система пяти γ_{10,k} через h₁, h₅ и χ(2), χ(5), χ(10);
  содержательный домен p ≥ 7 (при p = 3 формулы ложны: γ_{10,2} = 0 ≠ 1);
* из входа — пять δ-формул **Lemma 2 Гирстмайра** (специализация Th 8.1):
  δ₀ = [(3+χ(2)+χ(5)−χ(10))h₁ − (1+χ(2))h₅]/4, δ₁ = [(2−χ(2))(1−χ(5))h₁ + χ(2)h₅]/4,
  δ₂ = [(2−χ(2))(χ(5)−1)h₁ + (2+χ(2))h₅]/4, δ₃ = [(2−χ(2))(1−χ(5))h₁ − χ(2)h₅]/4,
  δ₄ = [(3−4χ(2)+χ(5))h₁ − h₅]/4;
* покоординатные δ-леммы и редукция (B4): γ_{10,2} = γ_{5,1}, γ_{10,4} = γ_{5,2}
  (безусловно, `GiriFreq.gamma_dvd_gcd`); γ_{10,5} = (2−χ(2))h₁ — наша P1
  (`OctalQuarter.gamma_half_h1`, безусловно при p ≥ 7). Значит, вход реально нужен
  лишь для γ_{10,1}, γ_{10,3} (нечётные k по базе 10) — МИНИМАЛЬНОСТЬ входа;
* специализации полного δ-вектора во всех четырёх ветвях:
  - Th.1 (ord_p(10) = (p−1)/2), ветвь 3 mod 8: δ = (0, (6h₁−h₅)/4, (−6h₁+h₅)/4,
    (6h₁+h₅)/4, (6h₁−h₅)/4); отсюда γ_{10,1} = 0 и δ₁ = 3h₁/2 − h₅/4
    (выкладка §5.2–5.3 обзора — «самый дешёвый берндтовский вход»);
  - Th.1, ветвь 7 mod 8: δ = (h₁−h₅/2, h₅/4, 3h₅/4, −h₅/4, −h₅/4);
  - Th.2 (10 — первообразный корень), ветвь 3 mod 8: δ = (h₁, −h₅/4, h₅/4, h₅/4,
    2h₁−h₅/4); ветвь 7 mod 8: δ = (h₁−h₅/2, h₁/2+h₅/4, −h₁/2+3h₅/4, h₁/2−h₅/4,
    −h₁/2−h₅/4);
  χ(5) выводится из χ(10) = χ(2)·χ(5) (мультипликативность) и критерия Эйлера
  `OctalUltimate.chi_eq_one_of_order_half`/`chi_eq_neg_one_of_order_full`;
* витрины p = 7, 11, 19, 31, 67: вход `BerndtTh81_b10 p` для этих p ДОКАЗАН
  (числа γ_{10,k} сверены питоном заранее, затем ядром Lean `decide`), из входа
  получены конкретные δ-векторы и независимо перепроверены ядром; для p = 31, 67
  применены специализации Th.1 обеих ветвей.

## Честный остаток

`BerndtTh81_b10` — гипотеза-вход (аналог `BerndtTh71_b8`/`SUZ95Eq6`): сама теорема
Берндта 8.1 (character analogues of Poisson summation + Washington Cor. 4.6/Th. 4.9/
Th. 4.17, Hasse p. 68) не формализована. Класс-числовые входы h₁, h₅ безусловны
(`ParamFullClose.main_theorem`, `K5pFinal.main_theorem_K5p`).

Сборка (cwd = ath/lean):
  python3 m2_compile.py berndt_pilot3.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace BerndtPilot3

open GiriFreq

-- ============================================================
-- §0. ЧИСЛА КЛАССОВ h₁ = h(−p), h₅ = h(−5p): ИМЕНА И МОСТЫ
-- ============================================================

/-- h₁(p) = h(−p) — число классов ℚ(√−p) (ℚ-форма `OctalClose.h1`). -/
abbrev h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ := OctalClose.h1 p

/-- h₅(p) = h(−5p) — число классов ℚ(√−5p) (ℚ-форма `OctalClose.h2`;
внутри — конвейер 🏆 `K5pFinal.main_theorem_K5p`). -/
abbrev h5 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ := OctalClose.h2 p

/-- p ≡ 3 (mod 4) ⟹ p ≠ 2. -/
lemma prime_ne_two_of_mod_four (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : p ≠ 2 := by
  rintro rfl
  norm_num at hp4

/-- **Мультипликативность χ**: χ(10) = χ(2)·χ(5) (ℤ-форма). -/
lemma chi_ten_eq_mul (p : ℕ) [Fact p.Prime] :
    chi p 10 = chi p 2 * chi p 5 := by
  have h := OctalQuarter2.chi_mul p 2 5
  simpa using h

/-- **Мультипликативность χ** (ℚ-форма): χ(10) = χ(2)·χ(5). -/
lemma chi_ten_eq_mul_q (p : ℕ) [Fact p.Prime] :
    (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) := by
  exact_mod_cast chi_ten_eq_mul p

-- ============================================================
-- §1. ВХОД БЕРНДТА: Th 8.1 ДЛЯ b = 10 (СИСТЕМА γ_{10,k})
-- ============================================================

/-- **ВХОД БЕРНДТА (Th 8.1, интервалы h/10)** для всех простых p ≡ 3 (mod 4):
система пяти γ_{10,k} через h₁ = h(−p), h₅ = h(−5p) и χ = (·/p):

  γ₁ = [(3+χ(2)+χ(5)−χ(10))·h₁ − (1+χ(2))·h₅]/4
  γ₂ = [(5−χ(5))·h₁ − h₅]/4                     (= γ_{5,1} — редукция (B4))
  γ₃ = [(3+χ(2)+χ(5)−χ(10))·h₁ + (1+χ(2))·h₅]/4
  γ₄ = [(5−χ(5))·h₁ + h₅]/4                     (= γ_{5,2} — редукция (B4))
  γ₅ = (2−χ(2))·h₁                              (= γ_{2,1} = γ_{p/2} — НАША P1)

Это дословная специализация Th 8.1 = Lemma 2 Гирстмайра (arXiv:2510.07873v4, §2),
переписанная в γ-координатах (телескоп δ_k = γ_{k+1} − γ_k). Честная оговорка:
компоненты γ_{10,2}, γ_{10,4} и γ_{10,5} УЖЕ безусловны у нас (редукция (B4)
`gamma_ten_two_reduce`/`gamma_ten_four_reduce` и P1 `gamma_ten_five_p1`), так что
вход реально нужен лишь для γ_{10,1}, γ_{10,3}. Система выписана целиком для
точного соответствия формулировке теоремы. При p = 3 формулы ложны (γ_{10,2} = 0 ≠ 1;
содержательный домен Th 8.1 — p > 3). -/
def BerndtTh81_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (gamma p 10 1 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
        - (1 + (chi p 2 : ℚ)) * h5 p) / 4 ∧
    (gamma p 10 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * h1 p - h5 p) / 4 ∧
    (gamma p 10 3 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
        + (1 + (chi p 2 : ℚ)) * h5 p) / 4 ∧
    (gamma p 10 4 : ℚ) = ((5 - (chi p 5 : ℚ)) * h1 p + h5 p) / 4 ∧
    (gamma p 10 5 : ℚ) = (2 - (chi p 2 : ℚ)) * h1 p

-- ============================================================
-- §2. ТЕЛЕСКОП γ: δ_{10,k} = γ_{10,k+1} − γ_{10,k}
-- ============================================================

/-- Телескоп для b = 10 (в ℚ): `δ_{10,k} = γ_{10,k+1} − γ_{10,k}` (k+1 ≤ 10). -/
lemma delta_ten_cast (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {k : ℕ}
    (hk : k + 1 ≤ 10) :
    (delta p 10 k : ℚ) = (gamma p 10 (k + 1) : ℚ) - (gamma p 10 k : ℚ) := by
  have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have h := delta_eq_gamma_diff p 10 k (by norm_num)
    (GiriOctal.prime_not_dvd_ten p hp2 (Fact.out : p % 4 = 3)) hk
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  exact h'

-- ============================================================
-- §3. ПОКООРДИНАТНЫЕ δ ИЗ ВХОДА (телескоп + арифметика)
-- ============================================================

/-- δ₀ = γ₁ (вход нужен только для γ₁). -/
theorem delta_ten_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hg1 : (gamma p 10 1 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
        - (1 + (chi p 2 : ℚ)) * h5 p) / 4) :
    (delta p 10 0 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
        - (1 + (chi p 2 : ℚ)) * h5 p) / 4 := by
  have h0 : (gamma p 10 0 : ℚ) = 0 := by rw [gamma_zero p 10]; norm_num
  rw [delta_ten_cast p (k := 0) (by norm_num), h0, hg1]
  ring

/-- δ₁ = γ₂ − γ₁ (формула Lemma 2; γ₂ — вход, γ₁ — вход). -/
theorem delta_ten_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hg1 : (gamma p 10 1 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
        - (1 + (chi p 2 : ℚ)) * h5 p) / 4)
    (hg2 : (gamma p 10 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * h1 p - h5 p) / 4) :
    (delta p 10 1 : ℚ) =
      ((2 - (chi p 2 : ℚ)) * (1 - (chi p 5 : ℚ)) * h1 p
        + (chi p 2 : ℚ) * h5 p) / 4 := by
  rw [delta_ten_cast p (k := 1) (by norm_num), hg2, hg1, chi_ten_eq_mul_q p]
  ring

/-- δ₂ = γ₃ − γ₂ (формула Lemma 2). -/
theorem delta_ten_two (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hg2 : (gamma p 10 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * h1 p - h5 p) / 4)
    (hg3 : (gamma p 10 3 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
        + (1 + (chi p 2 : ℚ)) * h5 p) / 4) :
    (delta p 10 2 : ℚ) =
      ((2 - (chi p 2 : ℚ)) * ((chi p 5 : ℚ) - 1) * h1 p
        + (2 + (chi p 2 : ℚ)) * h5 p) / 4 := by
  rw [delta_ten_cast p (k := 2) (by norm_num), hg3, hg2, chi_ten_eq_mul_q p]
  ring

/-- δ₃ = γ₄ − γ₃ (формула Lemma 2). -/
theorem delta_ten_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hg3 : (gamma p 10 3 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
        + (1 + (chi p 2 : ℚ)) * h5 p) / 4)
    (hg4 : (gamma p 10 4 : ℚ) = ((5 - (chi p 5 : ℚ)) * h1 p + h5 p) / 4) :
    (delta p 10 3 : ℚ) =
      ((2 - (chi p 2 : ℚ)) * (1 - (chi p 5 : ℚ)) * h1 p
        - (chi p 2 : ℚ) * h5 p) / 4 := by
  rw [delta_ten_cast p (k := 3) (by norm_num), hg4, hg3, chi_ten_eq_mul_q p]
  ring

/-- δ₄ = γ₅ − γ₄ (формула Lemma 2; γ₅ — наша P1, но входит через вход). -/
theorem delta_ten_four (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hg4 : (gamma p 10 4 : ℚ) = ((5 - (chi p 5 : ℚ)) * h1 p + h5 p) / 4)
    (hg5 : (gamma p 10 5 : ℚ) = (2 - (chi p 2 : ℚ)) * h1 p) :
    (delta p 10 4 : ℚ) =
      ((3 - 4 * (chi p 2 : ℚ) + (chi p 5 : ℚ)) * h1 p - h5 p) / 4 := by
  rw [delta_ten_cast p (k := 4) (by norm_num), hg5, hg4]
  ring

-- ============================================================
-- §4. δ-ФОРМУЛЫ LEMMA 2 (ПЯТЬ) ИЗ ВХОДА — СВОДНАЯ
-- ============================================================

/-- **δ-формулы Lemma 2** (специализация Th 8.1; дословно по Гирстмайру, §2) —
пять δ_{10,k}, k = 0..4, из входа `BerndtTh81_b10`. -/
theorem delta_ten_lemma2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh81_b10 p) :
    (delta p 10 0 : ℚ) =
        ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * h1 p
          - (1 + (chi p 2 : ℚ)) * h5 p) / 4 ∧
      (delta p 10 1 : ℚ) =
        ((2 - (chi p 2 : ℚ)) * (1 - (chi p 5 : ℚ)) * h1 p
          + (chi p 2 : ℚ) * h5 p) / 4 ∧
      (delta p 10 2 : ℚ) =
        ((2 - (chi p 2 : ℚ)) * ((chi p 5 : ℚ) - 1) * h1 p
          + (2 + (chi p 2 : ℚ)) * h5 p) / 4 ∧
      (delta p 10 3 : ℚ) =
        ((2 - (chi p 2 : ℚ)) * (1 - (chi p 5 : ℚ)) * h1 p
          - (chi p 2 : ℚ) * h5 p) / 4 ∧
      (delta p 10 4 : ℚ) =
        ((3 - 4 * (chi p 2 : ℚ) + (chi p 5 : ℚ)) * h1 p - h5 p) / 4 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := h
  exact ⟨delta_ten_zero p hg1, delta_ten_one p hg1 hg2, delta_ten_two p hg2 hg3,
    delta_ten_three p hg3 hg4, delta_ten_four p hg4 hg5⟩

-- ============================================================
-- §5. МИНИМАЛЬНОСТЬ ВХОДА: γ₂, γ₄ — РЕДУКЦИЯ (B4); γ₅ — НАША P1
-- ============================================================

/-- Редукция (B4) для γ_{10,2}: `γ_{10,2} = γ_{5,1}` (d = gcd(10,2) = 2) —
БЕЗУСЛОВНО (`GiriFreq.gamma_dvd_gcd`). Значит, четвёртая координата нечётная
по базе 5: вход Берндта нужен для базы 5, а не 10. -/
theorem gamma_ten_two_reduce (p : ℕ) [Fact p.Prime] :
    gamma p 10 2 = gamma p 5 1 :=
  GiriFreq.gamma_dvd_gcd p 10 2 (by norm_num)

/-- Редукция (B4) для γ_{10,4}: `γ_{10,4} = γ_{5,2}` (d = gcd(10,4) = 2) —
БЕЗУСЛОВНО. -/
theorem gamma_ten_four_reduce (p : ℕ) [Fact p.Prime] :
    gamma p 10 4 = gamma p 5 2 :=
  GiriFreq.gamma_dvd_gcd p 10 4 (by norm_num)

/-- **γ_{10,5} — наша P1** (полупериодная классика Дирихле): γ_{10,5} = γ_{p/2} =
(2 − χ(2))·h(−p) — БЕЗУСЛОВНО при p ≥ 7 (`OctalQuarter.gamma_half_h1`). Тем самым
пятая компонента входа — уже теорема. -/
theorem gamma_ten_five_p1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 10 5 : ℚ) = (2 - (chi p 2 : ℚ)) * h1 p := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (OctalQuarter.gamma_ten_five_eq p)
  rw [h, OctalQuarter.gamma_half_h1 p hp7]

-- ============================================================
-- §6. χ(10), χ(5) ИЗ ПОРЯДКА БАЗЫ (критерий Эйлера)
-- ============================================================

/-- ord_p(10) = (p−1)/2 ⟹ χ(10) = 1 (критерий Эйлера, `OctalUltimate`). -/
theorem chi_ten_eq_one_of_ord_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp4 : p % 4 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    chi p 10 = 1 :=
  OctalUltimate.chi_eq_one_of_order_half p 10 hp2
    (GiriOctal.prime_not_dvd_ten p hp2 hp4) hord

/-- ord_p(10) = p−1 ⟹ χ(10) = −1 (критерий Эйлера, `OctalUltimate`). -/
theorem chi_ten_eq_neg_one_of_ord_full (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp4 : p % 4 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    chi p 10 = -1 :=
  OctalUltimate.chi_eq_neg_one_of_order_full p 10 hp2
    (GiriOctal.prime_not_dvd_ten p hp2 hp4) hord

/-- Th.1, ветвь 3 mod 8: χ(2) = −1, χ(10) = 1 ⟹ χ(5) = −1. -/
theorem chi_five_th1_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    chi p 5 = -1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have h10 : chi p 10 = 1 :=
    chi_ten_eq_one_of_ord_half p hp2 (Fact.out : p % 4 = 3) hord
  have h2 : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have hm := chi_ten_eq_mul p
  rw [h10, h2] at hm
  linarith

/-- Th.1, ветвь 7 mod 8: χ(2) = +1, χ(10) = 1 ⟹ χ(5) = 1. -/
theorem chi_five_th1_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    chi p 5 = 1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have h10 : chi p 10 = 1 :=
    chi_ten_eq_one_of_ord_half p hp2 (Fact.out : p % 4 = 3) hord
  have h2 : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have hm := chi_ten_eq_mul p
  rw [h10, h2] at hm
  linarith

/-- Th.2, ветвь 3 mod 8: χ(2) = −1, χ(10) = −1 ⟹ χ(5) = 1. -/
theorem chi_five_th2_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    chi p 5 = 1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have h10 : chi p 10 = -1 :=
    chi_ten_eq_neg_one_of_ord_full p hp2 (Fact.out : p % 4 = 3) hord
  have h2 : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have hm := chi_ten_eq_mul p
  rw [h10, h2] at hm
  linarith

/-- Th.2, ветвь 7 mod 8: χ(2) = +1, χ(10) = −1 ⟹ χ(5) = −1. -/
theorem chi_five_th2_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hord : orderOf (10 : ZMod p) = p - 1) :
    chi p 5 = -1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have h10 : chi p 10 = -1 :=
    chi_ten_eq_neg_one_of_ord_full p hp2 (Fact.out : p % 4 = 3) hord
  have h2 : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have hm := chi_ten_eq_mul p
  rw [h10, h2] at hm
  linarith

-- ============================================================
-- §7. СПЕЦИАЛИЗАЦИИ: δ-ВЕКТОРЫ ЧЕТЫРЁХ ВЕТВЕЙ
-- ============================================================

/-- **Th.1, ветвь 3 mod 8** (ord_p(10) = (p−1)/2, p ≡ 3 mod 8):
δ-вектор (0, (6h₁−h₅)/4, (−6h₁+h₅)/4, (6h₁+h₅)/4, (6h₁−h₅)/4).
Эквивалентно δ₀ = 0 (γ_{10,1} = 0 — «самый дешёвый берндтовский вход»),
δ₁ = 3h₁/2 − h₅/4 (выкладка §5.2 обзора). -/
theorem delta_ten_th1_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh81_b10 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (delta p 10 0 : ℚ) = 0 ∧
      (delta p 10 1 : ℚ) = (6 * h1 p - h5 p) / 4 ∧
      (delta p 10 2 : ℚ) = (-6 * h1 p + h5 p) / 4 ∧
      (delta p 10 3 : ℚ) = (6 * h1 p + h5 p) / 4 ∧
      (delta p 10 4 : ℚ) = (6 * h1 p - h5 p) / 4 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 p h
  have hc2 : (chi p 2 : ℚ) = -1 := by
    exact_mod_cast OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have hc5 : (chi p 5 : ℚ) = -1 := by
    exact_mod_cast chi_five_th1_three p hp8 hord
  have hc10 : (chi p 10 : ℚ) = 1 := by
    have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
    exact_mod_cast chi_ten_eq_one_of_ord_half p hp2 (Fact.out : p % 4 = 3) hord
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, hc2, hc5, hc10]; ring
  · rw [d1, hc2, hc5]; ring
  · rw [d2, hc2, hc5]; ring
  · rw [d3, hc2, hc5]; ring
  · rw [d4, hc2, hc5]; ring

/-- **Th.1, ветвь 7 mod 8**: δ-вектор (h₁−h₅/2, h₅/4, 3h₅/4, −h₅/4, −h₅/4). -/
theorem delta_ten_th1_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh81_b10 p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (delta p 10 0 : ℚ) = h1 p - h5 p / 2 ∧
      (delta p 10 1 : ℚ) = h5 p / 4 ∧
      (delta p 10 2 : ℚ) = 3 * h5 p / 4 ∧
      (delta p 10 3 : ℚ) = -(h5 p / 4) ∧
      (delta p 10 4 : ℚ) = -(h5 p / 4) := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 p h
  have hc2 : (chi p 2 : ℚ) = 1 := by
    exact_mod_cast OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have hc5 : (chi p 5 : ℚ) = 1 := by
    exact_mod_cast chi_five_th1_seven p hp8 hord
  have hc10 : (chi p 10 : ℚ) = 1 := by
    have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
    exact_mod_cast chi_ten_eq_one_of_ord_half p hp2 (Fact.out : p % 4 = 3) hord
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, hc2, hc5, hc10]; ring
  · rw [d1, hc2, hc5]; ring
  · rw [d2, hc2, hc5]; ring
  · rw [d3, hc2, hc5]; ring
  · rw [d4, hc2, hc5]; ring

/-- **Th.2, ветвь 3 mod 8** (ord_p(10) = p−1): δ-вектор
(h₁, −h₅/4, h₅/4, h₅/4, 2h₁−h₅/4). -/
theorem delta_ten_th2_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh81_b10 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (delta p 10 0 : ℚ) = h1 p ∧
      (delta p 10 1 : ℚ) = -(h5 p / 4) ∧
      (delta p 10 2 : ℚ) = h5 p / 4 ∧
      (delta p 10 3 : ℚ) = h5 p / 4 ∧
      (delta p 10 4 : ℚ) = 2 * h1 p - h5 p / 4 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 p h
  have hc2 : (chi p 2 : ℚ) = -1 := by
    exact_mod_cast OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have hc5 : (chi p 5 : ℚ) = 1 := by
    exact_mod_cast chi_five_th2_three p hp8 hord
  have hc10 : (chi p 10 : ℚ) = -1 := by
    have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
    exact_mod_cast chi_ten_eq_neg_one_of_ord_full p hp2 (Fact.out : p % 4 = 3) hord
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, hc2, hc5, hc10]; ring
  · rw [d1, hc2, hc5]; ring
  · rw [d2, hc2, hc5]; ring
  · rw [d3, hc2, hc5]; ring
  · rw [d4, hc2, hc5]; ring

/-- **Th.2, ветвь 7 mod 8**: δ-вектор (h₁−h₅/2, h₁/2+h₅/4, −h₁/2+3h₅/4,
h₁/2−h₅/4, −h₁/2−h₅/4). -/
theorem delta_ten_th2_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh81_b10 p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (delta p 10 0 : ℚ) = h1 p - h5 p / 2 ∧
      (delta p 10 1 : ℚ) = h1 p / 2 + h5 p / 4 ∧
      (delta p 10 2 : ℚ) = -(h1 p / 2) + 3 * h5 p / 4 ∧
      (delta p 10 3 : ℚ) = h1 p / 2 - h5 p / 4 ∧
      (delta p 10 4 : ℚ) = -(h1 p / 2) - h5 p / 4 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 p h
  have hc2 : (chi p 2 : ℚ) = 1 := by
    exact_mod_cast OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have hc5 : (chi p 5 : ℚ) = -1 := by
    exact_mod_cast chi_five_th2_seven p hp8 hord
  have hc10 : (chi p 10 : ℚ) = -1 := by
    have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
    exact_mod_cast chi_ten_eq_neg_one_of_ord_full p hp2 (Fact.out : p % 4 = 3) hord
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, hc2, hc5, hc10]; ring
  · rw [d1, hc2, hc5]; ring
  · rw [d2, hc2, hc5]; ring
  · rw [d3, hc2, hc5]; ring
  · rw [d4, hc2, hc5]; ring

-- ============================================================
-- §8. ГЛАВНЫЕ СЛЕДСТВИЯ Th.1, ВЕТВЬ 3 mod 8 (план обзора §5.2–5.3)
-- ============================================================

/-- **🎯 γ_{10,1} = 0** (Th.1, ветвь 3 mod 8) — «самый дешёвый берндтовский вход»
(обзор §4: δ₀ = 0; в статье — Th.1 Гирстмайра, специализация Th 8.1). -/
theorem gamma_ten_one_eq_zero_th1_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh81_b10 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (gamma p 10 1 : ℚ) = 0 := by
  have hg1 := h.1
  have hc2 : (chi p 2 : ℚ) = -1 := by
    exact_mod_cast OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have hc5 : (chi p 5 : ℚ) = -1 := by
    exact_mod_cast chi_five_th1_three p hp8 hord
  have hc10 : (chi p 10 : ℚ) = 1 := by
    have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
    exact_mod_cast chi_ten_eq_one_of_ord_half p hp2 (Fact.out : p % 4 = 3) hord
  rw [hg1, hc2, hc5, hc10]
  ring

/-- **🎯 δ_{10,1} = 3h₁/2 − h₅/4** (Th.1, ветвь 3 mod 8) — взятый через Берндта δ
из обзора §5 (численно 30/30 при p < 2000). -/
theorem delta_ten_one_th1_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh81_b10 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (delta p 10 1 : ℚ) = 3 * h1 p / 2 - h5 p / 4 := by
  have hd := (delta_ten_th1_three p h hp8 hord).2.1
  rw [hd]
  ring

-- ============================================================
-- §9. ВИТРИНЫ p = 7, 11, 19, 31, 67 (числа сверены питоном заранее)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

-- ------ числовые входы: h₁ = h(−p), h₅ = h(−5p) ----------------------------

/-- h₁: 1, 1, 1, 3, 1 (p = 7, 11, 19, 31, 67) — наши теоремы о числах классов. -/
theorem h1_val_seven : h1 7 = 1 := OctalClose.h1_seven
theorem h1_val_eleven : h1 11 = 1 := OctalClose.h1_eleven
theorem h1_val_nineteen : h1 19 = 1 := OctalClose.h1_nineteen
theorem h1_val_thirtyone : h1 31 = 3 := OctalClose.h1_thirtyone
theorem h1_val_sixtyseven : h1 67 = 1 := OctalUltimate.h1_sixtyseven

/-- h₅: 2, 4, 8, 4 (p = 7, 11, 19, 31) — мосты `K5pFinal.main_theorem_K5p`. -/
theorem h5_val_seven : h5 7 = 2 := OctalClose.h2_seven
theorem h5_val_eleven : h5 11 = 4 := OctalClose.h2_eleven
theorem h5_val_nineteen : h5 19 = 8 := OctalClose.h2_nineteen
theorem h5_val_thirtyone : h5 31 = 4 := OctalClose.h2_thirtyone

/-- h₅(67) = h(−335) = 18 = −S5/(5·67) (S5 = −6030, ядро Lean). -/
theorem h5_val_sixtyseven : h5 67 = 18 := by
  show ((NumberField.classNumber (K5pGround.K5P 67) : ℕ) : ℚ) = 18
  have hC : (NumberField.classNumber (K5pGround.K5P 67) : ℂ) = 18 := by
    rw [K5pFinal.main_theorem_K5p (p := 67)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 67 (by norm_num)]
    have hS : (∑ i ∈ Finset.range (5 * 67),
        K5pGround.chi5p 67 (i : ℤ) * (i : ℤ) : ℤ) = -6030 := by decide
    rw [hS]
    norm_num
  exact_mod_cast hC

-- ------ значения χ(2), χ(5), χ(10) (ℚ-формы, ядро Lean) --------------------

/-- p = 7 (Th.2, 7 mod 8): χ(2) = 1, χ(5) = −1, χ(10) = −1. -/
theorem chiq_seven :
    (chi 7 2 : ℚ) = 1 ∧ (chi 7 5 : ℚ) = -1 ∧ (chi 7 10 : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show chi 7 2 = 1 by decide)
  · exact_mod_cast (show chi 7 5 = -1 by decide)
  · exact_mod_cast (show chi 7 10 = -1 by decide)

/-- p = 11 (ord₁₁(10) = 2): χ(2) = −1, χ(5) = 1, χ(10) = −1. -/
theorem chiq_eleven :
    (chi 11 2 : ℚ) = -1 ∧ (chi 11 5 : ℚ) = 1 ∧ (chi 11 10 : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show chi 11 2 = -1 by decide)
  · exact_mod_cast (show chi 11 5 = 1 by decide)
  · exact_mod_cast (show chi 11 10 = -1 by decide)

/-- p = 19 (Th.2, 3 mod 8): χ(2) = −1, χ(5) = 1, χ(10) = −1. -/
theorem chiq_nineteen :
    (chi 19 2 : ℚ) = -1 ∧ (chi 19 5 : ℚ) = 1 ∧ (chi 19 10 : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show chi 19 2 = -1 by decide)
  · exact_mod_cast (show chi 19 5 = 1 by decide)
  · exact_mod_cast (show chi 19 10 = -1 by decide)

/-- p = 31 (Th.1, 7 mod 8): χ(2) = 1, χ(5) = 1, χ(10) = 1. -/
theorem chiq_thirtyone :
    (chi 31 2 : ℚ) = 1 ∧ (chi 31 5 : ℚ) = 1 ∧ (chi 31 10 : ℚ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show chi 31 2 = 1 by decide)
  · exact_mod_cast (show chi 31 5 = 1 by decide)
  · exact_mod_cast (show chi 31 10 = 1 by decide)

/-- p = 67 (Th.1, 3 mod 8): χ(2) = −1, χ(5) = −1, χ(10) = 1. -/
theorem chiq_sixtyseven :
    (chi 67 2 : ℚ) = -1 ∧ (chi 67 5 : ℚ) = -1 ∧ (chi 67 10 : ℚ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show chi 67 2 = -1 by decide)
  · exact_mod_cast (show chi 67 5 = -1 by decide)
  · exact_mod_cast (show chi 67 10 = 1 by decide)

-- ------ вход Берндта: инстанцируется и ДОКАЗЫВАЕТСЯ для пяти p -------------
-- (γ-значения — ядро Lean на ℤ через decide, затем каст; сверено питоном)

/-- ВИТРИНА p = 7 (Th.2, 7 mod 8): `BerndtTh81_b10 7` ДОКАЗАН
(γ₁₀ = (0,1,2,2,1), h₁ = 1, h₅ = 2). -/
theorem berndt_b10_seven : BerndtTh81_b10 7 := by
  obtain ⟨hc2, hc5, hc10⟩ := chiq_seven
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hc2, hc5, hc10, h1_val_seven, h5_val_seven]
    norm_num
    exact_mod_cast (show gamma 7 10 1 = 0 by decide)
  · simp only [hc5, h1_val_seven, h5_val_seven]
    norm_num
    exact_mod_cast (show gamma 7 10 2 = 1 by decide)
  · simp only [hc2, hc5, hc10, h1_val_seven, h5_val_seven]
    norm_num
    exact_mod_cast (show gamma 7 10 3 = 2 by decide)
  · simp only [hc5, h1_val_seven, h5_val_seven]
    norm_num
    exact_mod_cast (show gamma 7 10 4 = 2 by decide)
  · simp only [hc2, h1_val_seven]
    norm_num
    exact_mod_cast (show gamma 7 10 5 = 1 by decide)

/-- ВИТРИНА p = 11 (ord₁₁(10) = 2 — «мостовая» ветвь): `BerndtTh81_b10 11`
ДОКАЗАН (γ₁₀ = (1,0,1,2,3)). -/
theorem berndt_b10_eleven : BerndtTh81_b10 11 := by
  obtain ⟨hc2, hc5, hc10⟩ := chiq_eleven
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hc2, hc5, hc10, h1_val_eleven, h5_val_eleven]
    norm_num
    exact_mod_cast (show gamma 11 10 1 = 1 by decide)
  · simp only [hc5, h1_val_eleven, h5_val_eleven]
    norm_num
    exact_mod_cast (show gamma 11 10 2 = 0 by decide)
  · simp only [hc2, hc5, hc10, h1_val_eleven, h5_val_eleven]
    norm_num
    exact_mod_cast (show gamma 11 10 3 = 1 by decide)
  · simp only [hc5, h1_val_eleven, h5_val_eleven]
    norm_num
    exact_mod_cast (show gamma 11 10 4 = 2 by decide)
  · simp only [hc2, h1_val_eleven]
    norm_num
    exact_mod_cast (show gamma 11 10 5 = 3 by decide)

/-- ВИТРИНА p = 19 (Th.2, 3 mod 8): `BerndtTh81_b10 19` ДОКАЗАН
(γ₁₀ = (1,−1,1,3,3), h₅ = 8). -/
theorem berndt_b10_nineteen : BerndtTh81_b10 19 := by
  obtain ⟨hc2, hc5, hc10⟩ := chiq_nineteen
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hc2, hc5, hc10, h1_val_nineteen, h5_val_nineteen]
    norm_num
    exact_mod_cast (show gamma 19 10 1 = 1 by decide)
  · simp only [hc5, h1_val_nineteen, h5_val_nineteen]
    norm_num
    exact_mod_cast (show gamma 19 10 2 = -1 by decide)
  · simp only [hc2, hc5, hc10, h1_val_nineteen, h5_val_nineteen]
    norm_num
    exact_mod_cast (show gamma 19 10 3 = 1 by decide)
  · simp only [hc5, h1_val_nineteen, h5_val_nineteen]
    norm_num
    exact_mod_cast (show gamma 19 10 4 = 3 by decide)
  · simp only [hc2, h1_val_nineteen]
    norm_num
    exact_mod_cast (show gamma 19 10 5 = 3 by decide)

/-- ВИТРИНА p = 31 (Th.1, 7 mod 8): `BerndtTh81_b10 31` ДОКАЗАН
(γ₁₀ = (1,2,5,4,3), h₁ = 3, h₅ = 4). -/
theorem berndt_b10_thirtyone : BerndtTh81_b10 31 := by
  obtain ⟨hc2, hc5, hc10⟩ := chiq_thirtyone
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hc2, hc5, hc10, h1_val_thirtyone, h5_val_thirtyone]
    norm_num
    exact_mod_cast (show gamma 31 10 1 = 1 by decide)
  · simp only [hc5, h1_val_thirtyone, h5_val_thirtyone]
    norm_num
    exact_mod_cast (show gamma 31 10 2 = 2 by decide)
  · simp only [hc2, hc5, hc10, h1_val_thirtyone, h5_val_thirtyone]
    norm_num
    exact_mod_cast (show gamma 31 10 3 = 5 by decide)
  · simp only [hc5, h1_val_thirtyone, h5_val_thirtyone]
    norm_num
    exact_mod_cast (show gamma 31 10 4 = 4 by decide)
  · simp only [hc2, h1_val_thirtyone]
    norm_num
    exact_mod_cast (show gamma 31 10 5 = 3 by decide)

/-- ВИТРИНА p = 67 (Th.1, 3 mod 8): `BerndtTh81_b10 67` ДОКАЗАН
(γ₁₀ = (0,−3,0,6,3), h₁ = 1, h₅ = 18). -/
theorem berndt_b10_sixtyseven : BerndtTh81_b10 67 := by
  obtain ⟨hc2, hc5, hc10⟩ := chiq_sixtyseven
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hc2, hc5, hc10, h1_val_sixtyseven, h5_val_sixtyseven]
    norm_num
    exact_mod_cast (show gamma 67 10 1 = 0 by decide)
  · simp only [hc5, h1_val_sixtyseven, h5_val_sixtyseven]
    norm_num
    exact_mod_cast (show gamma 67 10 2 = -3 by decide)
  · simp only [hc2, hc5, hc10, h1_val_sixtyseven, h5_val_sixtyseven]
    norm_num
    exact_mod_cast (show gamma 67 10 3 = 0 by decide)
  · simp only [hc5, h1_val_sixtyseven, h5_val_sixtyseven]
    norm_num
    exact_mod_cast (show gamma 67 10 4 = 6 by decide)
  · simp only [hc2, h1_val_sixtyseven]
    norm_num
    exact_mod_cast (show gamma 67 10 5 = 3 by decide)

-- ------ δ-векторы витрин: из входа + δ-формулы Lemma 2 ---------------------

/-- ВИТРИНА p = 7: δ₁₀ = (0, 1, 1, 0, −1) — из входа (Th.2, 7 mod 8). -/
theorem delta_ten_seven :
    (delta 7 10 0 : ℚ) = 0 ∧ (delta 7 10 1 : ℚ) = 1 ∧
      (delta 7 10 2 : ℚ) = 1 ∧ (delta 7 10 3 : ℚ) = 0 ∧
      (delta 7 10 4 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 7 berndt_b10_seven
  obtain ⟨hc2, hc5, hc10⟩ := chiq_seven
  simp only [hc2, hc5, hc10, h1_val_seven, h5_val_seven] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

/-- ВИТРИНА p = 11: δ₁₀ = (1, −1, 1, 1, 1) — из входа (ветвь ord = 2). -/
theorem delta_ten_eleven :
    (delta 11 10 0 : ℚ) = 1 ∧ (delta 11 10 1 : ℚ) = -1 ∧
      (delta 11 10 2 : ℚ) = 1 ∧ (delta 11 10 3 : ℚ) = 1 ∧
      (delta 11 10 4 : ℚ) = 1 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 11 berndt_b10_eleven
  obtain ⟨hc2, hc5, hc10⟩ := chiq_eleven
  simp only [hc2, hc5, hc10, h1_val_eleven, h5_val_eleven] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

/-- ВИТРИНА p = 19: δ₁₀ = (1, −2, 2, 2, 0) — из входа (Th.2, 3 mod 8). -/
theorem delta_ten_nineteen :
    (delta 19 10 0 : ℚ) = 1 ∧ (delta 19 10 1 : ℚ) = -2 ∧
      (delta 19 10 2 : ℚ) = 2 ∧ (delta 19 10 3 : ℚ) = 2 ∧
      (delta 19 10 4 : ℚ) = 0 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 19 berndt_b10_nineteen
  obtain ⟨hc2, hc5, hc10⟩ := chiq_nineteen
  simp only [hc2, hc5, hc10, h1_val_nineteen, h5_val_nineteen] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

/-- ВИТРИНА p = 31: δ₁₀ = (1, 1, 3, −1, −1) — из входа (Th.1, 7 mod 8). -/
theorem delta_ten_thirtyone :
    (delta 31 10 0 : ℚ) = 1 ∧ (delta 31 10 1 : ℚ) = 1 ∧
      (delta 31 10 2 : ℚ) = 3 ∧ (delta 31 10 3 : ℚ) = -1 ∧
      (delta 31 10 4 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 31 berndt_b10_thirtyone
  obtain ⟨hc2, hc5, hc10⟩ := chiq_thirtyone
  simp only [hc2, hc5, hc10, h1_val_thirtyone, h5_val_thirtyone] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

/-- ВИТРИНА p = 67: δ₁₀ = (0, −3, 3, 6, −3) — из входа (Th.1, 3 mod 8). -/
theorem delta_ten_sixtyseven :
    (delta 67 10 0 : ℚ) = 0 ∧ (delta 67 10 1 : ℚ) = -3 ∧
      (delta 67 10 2 : ℚ) = 3 ∧ (delta 67 10 3 : ℚ) = 6 ∧
      (delta 67 10 4 : ℚ) = -3 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_ten_lemma2 67 berndt_b10_sixtyseven
  obtain ⟨hc2, hc5, hc10⟩ := chiq_sixtyseven
  simp only [hc2, hc5, hc10, h1_val_sixtyseven, h5_val_sixtyseven] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

-- ------ независимая сверка ядром (decide) ----------------------------------

/-- Ядро Lean, p = 7: δ₁₀ = (0, 1, 1, 0, −1). -/
theorem delta_ten_seven_core :
    (delta 7 10 0 : ℚ) = 0 ∧ (delta 7 10 1 : ℚ) = 1 ∧
      (delta 7 10 2 : ℚ) = 1 ∧ (delta 7 10 3 : ℚ) = 0 ∧
      (delta 7 10 4 : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 7 10 0 = 0 by decide)
  · exact_mod_cast (show delta 7 10 1 = 1 by decide)
  · exact_mod_cast (show delta 7 10 2 = 1 by decide)
  · exact_mod_cast (show delta 7 10 3 = 0 by decide)
  · exact_mod_cast (show delta 7 10 4 = -1 by decide)

/-- Ядро Lean, p = 11: δ₁₀ = (1, −1, 1, 1, 1). -/
theorem delta_ten_eleven_core :
    (delta 11 10 0 : ℚ) = 1 ∧ (delta 11 10 1 : ℚ) = -1 ∧
      (delta 11 10 2 : ℚ) = 1 ∧ (delta 11 10 3 : ℚ) = 1 ∧
      (delta 11 10 4 : ℚ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 11 10 0 = 1 by decide)
  · exact_mod_cast (show delta 11 10 1 = -1 by decide)
  · exact_mod_cast (show delta 11 10 2 = 1 by decide)
  · exact_mod_cast (show delta 11 10 3 = 1 by decide)
  · exact_mod_cast (show delta 11 10 4 = 1 by decide)

/-- Ядро Lean, p = 19: δ₁₀ = (1, −2, 2, 2, 0). -/
theorem delta_ten_nineteen_core :
    (delta 19 10 0 : ℚ) = 1 ∧ (delta 19 10 1 : ℚ) = -2 ∧
      (delta 19 10 2 : ℚ) = 2 ∧ (delta 19 10 3 : ℚ) = 2 ∧
      (delta 19 10 4 : ℚ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 19 10 0 = 1 by decide)
  · exact_mod_cast (show delta 19 10 1 = -2 by decide)
  · exact_mod_cast (show delta 19 10 2 = 2 by decide)
  · exact_mod_cast (show delta 19 10 3 = 2 by decide)
  · exact_mod_cast (show delta 19 10 4 = 0 by decide)

/-- Ядро Lean, p = 31: δ₁₀ = (1, 1, 3, −1, −1). -/
theorem delta_ten_thirtyone_core :
    (delta 31 10 0 : ℚ) = 1 ∧ (delta 31 10 1 : ℚ) = 1 ∧
      (delta 31 10 2 : ℚ) = 3 ∧ (delta 31 10 3 : ℚ) = -1 ∧
      (delta 31 10 4 : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 31 10 0 = 1 by decide)
  · exact_mod_cast (show delta 31 10 1 = 1 by decide)
  · exact_mod_cast (show delta 31 10 2 = 3 by decide)
  · exact_mod_cast (show delta 31 10 3 = -1 by decide)
  · exact_mod_cast (show delta 31 10 4 = -1 by decide)

/-- Ядро Lean, p = 67: δ₁₀ = (0, −3, 3, 6, −3). -/
theorem delta_ten_sixtyseven_core :
    (delta 67 10 0 : ℚ) = 0 ∧ (delta 67 10 1 : ℚ) = -3 ∧
      (delta 67 10 2 : ℚ) = 3 ∧ (delta 67 10 3 : ℚ) = 6 ∧
      (delta 67 10 4 : ℚ) = -3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 67 10 0 = 0 by decide)
  · exact_mod_cast (show delta 67 10 1 = -3 by decide)
  · exact_mod_cast (show delta 67 10 2 = 3 by decide)
  · exact_mod_cast (show delta 67 10 3 = 6 by decide)
  · exact_mod_cast (show delta 67 10 4 = -3 by decide)

-- ------ специализации Th.1 в витринах: p = 31 (7 mod 8), p = 67 (3 mod 8) ---

/-- ord₃₁(10) = 15 = (31−1)/2 (Th.1-ветвь). -/
theorem hord_ten_thirtyone : orderOf (10 : ZMod 31) = (31 - 1) / 2 := by
  simpa using GiriLinked.giri_orderOf_10_31

/-- ВИТРИНА p = 67 (Th.1, 3 mod 8): γ_{10,1} = 0. -/
theorem gamma_ten_one_sixtyseven : (gamma 67 10 1 : ℚ) = 0 :=
  gamma_ten_one_eq_zero_th1_three 67 berndt_b10_sixtyseven (by norm_num)
    OctalUltimate.orderOf_10_sixtyseven

/-- ВИТРИНА p = 67: δ₁ = 3h₁/2 − h₅/4 (Th.1, 3 mod 8). -/
theorem delta_ten_one_sixtyseven :
    (delta 67 10 1 : ℚ) = 3 * h1 67 / 2 - h5 67 / 4 :=
  delta_ten_one_th1_three 67 berndt_b10_sixtyseven (by norm_num)
    OctalUltimate.orderOf_10_sixtyseven

/-- ВИТРИНА p = 67, числа: δ₁ = −3 (ядро). -/
theorem delta_ten_one_sixtyseven_val : (delta 67 10 1 : ℚ) = -3 := by
  rw [delta_ten_one_sixtyseven, h1_val_sixtyseven, h5_val_sixtyseven]
  norm_num

/-- ВИТРИНА p = 31 (Th.1, 7 mod 8): полный δ-вектор из входа через
специализацию `delta_ten_th1_seven` (совпадает с `decide`-профилем). -/
theorem delta_ten_th1_seven_thirtyone :
    (delta 31 10 0 : ℚ) = 1 ∧ (delta 31 10 1 : ℚ) = 1 ∧
      (delta 31 10 2 : ℚ) = 3 ∧ (delta 31 10 3 : ℚ) = -1 ∧
      (delta 31 10 4 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ :=
    delta_ten_th1_seven 31 berndt_b10_thirtyone (by norm_num) hord_ten_thirtyone
  simp only [h1_val_thirtyone, h5_val_thirtyone] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

/-- ВИТРИНА p = 67 (Th.1, 3 mod 8): полный δ-вектор из входа через
специализацию `delta_ten_th1_three` (совпадает с `decide`-профилем). -/
theorem delta_ten_th1_three_sixtyseven :
    (delta 67 10 0 : ℚ) = 0 ∧ (delta 67 10 1 : ℚ) = -3 ∧
      (delta 67 10 2 : ℚ) = 3 ∧ (delta 67 10 3 : ℚ) = 6 ∧
      (delta 67 10 4 : ℚ) = -3 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ :=
    delta_ten_th1_three 67 berndt_b10_sixtyseven (by norm_num)
      OctalUltimate.orderOf_10_sixtyseven
  simp only [h1_val_sixtyseven, h5_val_sixtyseven] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

/-- ВИТРИНА p = 7 (Th.2, 7 mod 8): δ-вектор через `delta_ten_th2_seven`. -/
theorem delta_ten_th2_seven_seven :
    (delta 7 10 0 : ℚ) = 0 ∧ (delta 7 10 1 : ℚ) = 1 ∧
      (delta 7 10 2 : ℚ) = 1 ∧ (delta 7 10 3 : ℚ) = 0 ∧
      (delta 7 10 4 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ :=
    delta_ten_th2_seven 7 berndt_b10_seven (by norm_num) OctalClose.orderOf_10_seven
  simp only [h1_val_seven, h5_val_seven] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

/-- ВИТРИНА p = 19 (Th.2, 3 mod 8): δ-вектор через `delta_ten_th2_three`. -/
theorem delta_ten_th2_three_nineteen :
    (delta 19 10 0 : ℚ) = 1 ∧ (delta 19 10 1 : ℚ) = -2 ∧
      (delta 19 10 2 : ℚ) = 2 ∧ (delta 19 10 3 : ℚ) = 2 ∧
      (delta 19 10 4 : ℚ) = 0 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ :=
    delta_ten_th2_three 19 berndt_b10_nineteen (by norm_num) OctalClose.orderOf_10_nineteen
  simp only [h1_val_nineteen, h5_val_nineteen] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast d0
  · exact_mod_cast d1
  · exact_mod_cast d2
  · exact_mod_cast d3
  · exact_mod_cast d4

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms BerndtPilot3.delta_ten_lemma2
#print axioms BerndtPilot3.delta_ten_th1_three
#print axioms BerndtPilot3.gamma_ten_one_eq_zero_th1_three
#print axioms BerndtPilot3.delta_ten_one_th1_three
#print axioms BerndtPilot3.delta_ten_th2_seven
#print axioms BerndtPilot3.berndt_b10_sixtyseven

end BerndtPilot3
