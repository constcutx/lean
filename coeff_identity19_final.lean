import analytic_factor
import witness_p19
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-!
# coeff_identity19_final.lean — ФИНАЛЬНАЯ СБОРКА coefficient identity для K19
(namespace `CoeffIdentity19Final`; машина M3; mathlib @5aedf732)

ПОЛНЫЙ АНАЛОГ coeff_identity7_final.lean (K7) и coeff_identity_final.lean
(K11) для K19 = WitnessP19.K19 = ℚ(√−19), 𝓞 K19 = ℤ[ω19], ω19 = (1+√−19)/2
(ω19² = ω19 − 5, (2ω19−1)² = −19), f19 = X²−X+5, χ₁₉ = (·/19)
(`AnalyticL.chi_p 19`). Всё БЕЗУСЛОВНО (0 sorry/axiom/admit/unsafe).

Специфика K19: разветвлённое простое — q = 19 (χ₁₉(19) = 0:
f19 mod 19 = (X−10)²: 10²−10+5 = 95 ≡ 0 (mod 19)), а q = 2 — ИНЕРТНО
(χ₁₉(2) = −1: 19 ≡ 3 mod 8 ⟹ (2/19) = −1; f19 mod 2 = X²+X+1 неприводим
над F₂) — как q = 2 в K11 (localPowerCoeff: (1+(−1)^k)/2).
KD-база (minpoly ℤ ω19 = pZ19 = X²−X+5, exponent ω19 = 1: (1, ω19) —
ℤ-базис 𝓞 K19 из witness_p19 `integral_basis19`/`adjoinZ_top_theta`)
берётся из witness_p19 (`minpolyZ_omega19`, `exponent_omega19_one`).

ЦЕЛЬ (закрывается в конце файла):
  `theorem coeffIdentityK19_proved : CoeffIdentity19Final.coeffIdentityK19`
т.е. для ВСЕХ n ≠ 0: a_n(K19) = Σ_{d | n} χ₁₉(d)  (a_n — число целых идеалов
нормы n в 𝓞 K19).

Структура:
  §0. КВАДРАТИЧНО-ВЗАИМНОСТНЫЙ МОСТ для произвольного простого p:
      корень f19 = X²−X+5 mod p ⟺ (p/19) = 1 (p ≠ 2,19):
      (2x−1)² = 4(x²−x)+1 = −20+1 = −19; обратно x = (1+c)/2;
      QR: (−19/p) = (−1/p)·(19/p) = χ₄(p)·(−1)^{9·(p/2)}·(p/19) = (p/19),
      т.к. χ₄(p) = (−1)^{(p/2)} и χ₄(p)·χ₄(p)⁹ = χ₄(p)¹⁰ = 1 (10 — чётно;
      тот же паттерн, что K7: там 4 = 2·(7−1)/2, здесь 10 = 2·(19−1)/2).
  §0b. KD-БАЗА для K19: pZ19 = X²−X+5 = minpoly ℤ (omega19_int), exponent ω19 = 1
      ((1, ω19) — ℤ-базис 𝓞 K19: witness_p19 `integral_basis19` ⟹ ℤ[ω19] = 𝓞 K19).
  §0c. namespace PowerCoeff19: ОБЩАЯ UFD-МЕХАНИКА счёта идеалов нормы q^k
      (инерция: (1+(−1)^k)/2; разветвление: 1; расщепление: k+1) и
      мультипликативность a_{m·n} = a_m·a_n при gcd(m,n) = 1 — порт
      PowerCoeff7/§0c (coeff_identity7_final.lean) на (𝓞 K19).
  §1. KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (Kummer–Dedekind,
      primesOverSpanEquivMonicFactorsMod для K19/θ = omega19_int; exponent θ = 1):
      * инерция (корней нет): ОДИН простой идеал P нормы p² ⟹
        a_{p^k} = (1+(−1)^k)/2 (0 при нечётных k), a_p = 0;
      * расщепление (есть корень x, p ≠ 19): РОВНО два простых идеала
        (X−x)-идеал P⁺ и (X−(1−x))-идеал P⁻, оба нормы p ⟹ a_{p^k} = k+1;
      * разветвление q = 19: РОВНО один простой P19KD = (19, ω19−10) над (19),
        норма 19 ⟹ a_{19^k} = 1 (χ₁₉(19) = 0).
  §2. ПРОСТЫЕ СТЕПЕНИ: для ЛЮБОГО простого q и любого k:
      zetaCoeff K19 (q^k) = Σ_{i=0}^k χ₁₉(q)^i:
      разбор: q = 19 (разветвлено: χ = 0), χ(q) = 1 (расщепление: q ≠ 2 —
      (2/19) = −1 — мост QR ⟹ корень ⟹ k+1), χ(q) = −1 (инерция: q = 2 —
      прямое вычисление (f19 mod 2 неприводим), q ≠ 2 — мост QR ⟹ корней нет
      ⟹ (1+(−1)^k)/2 = Σ(−1)^i). Значения χ не вычисляются: дихотомия
      `legendreSym.eq_one_or_neg_one`.
  §3. СБОРКА: (i) мультипликативность суммы по делителям для χ₁₉
      (Σ_{d|m·n} χ = (Σ_{d|m} χ)(Σ_{d|n} χ) при gcd(m,n)=1, через
      `Nat.Coprime.divisors_mul`; χ₁₉ мультипликативен, т.к. χ = (·/19) —
      гомоморфизм: `chiNat19_mul`); (ii) индукция по n: n = q^e·m
      (левая часть — итерация `aK_mul`, правая — §2 + мультипликативность).
  §4. ИТОГ-ТЕОРЕМЫ:
      (1) coeffIdentityK19_proved : coeffIdentityK19;
      (2) zetaK19_unconditional: ζ_K19(s) = ζ(s)·L(s,χ₁₉) при Re s > 1
          (сборка `dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`);
      (3) specialValue_K19_unconditional: L(1,χ₁₉) = π/√19 БЕЗУСЛОВНО
          (подстановка в `AnalyticEDPsmall.ed19_specialValue_one_of_factorization`,
          h(K19) = 1 из `WitnessP19.witness19_classNumber_one`);
      (4) residue-алиас ζ_K19 = π/√19 (AnalyticEDPsmall.ed19_residue_value).

0 sorry/axiom/admit/unsafe; компиляция: LEAN_PATH=... lake env lean -R .
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticFactor

namespace CoeffIdentity19Final

/-- K19 = ℚ(ω19), ω19 = (1+√−19)/2 (объект WitnessP19) -/
abbrev K19 : Type := WitnessP19.K19

/-- ω19 = (1+√−19)/2: корень X²−X+5 в K19 (witness_p19: ω19² = ω19−5) -/
abbrev omega19 : K19 := WitnessP19.omega19

/-- ω19 как элемент кольца целых (witness_p19: `omega19_int`) -/
abbrev omega19_int : 𝓞 K19 := WitnessP19.omega19_int

-- =====================================================================
-- §0. КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: корень f19 mod p ⟺ (p/19) = 1
--      (порт coeff_identity7_final.lean §0: −19 вместо −7, f19 = X²−X+5
--      вместо f7 = X²−X+2; тот же паттерн QR-цепочки: (−19/p) = (p/19),
--      т.к. χ₄(p)¹⁰ = 1 (10 = 2·(19−1)/2 — чётно))
-- =====================================================================

/-- (2 : ZMod p) ≠ 0 для простого p ≠ 2 -/
lemma two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  rcases hpd with ⟨k, hk⟩
  have hk2 : k ≤ 1 := by
    have hle : 2 * k ≤ p * k := Nat.mul_le_mul_right k (Nat.Prime.two_le (Fact.out : Nat.Prime p))
    omega
  interval_cases k <;> omega

/-- (4 : ZMod p) ≠ 0 для простого p ≠ 2 -/
lemma four_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have h' : (2 : ZMod p) * (2 : ZMod p) ≠ 0 := mul_ne_zero (two_ne_zero hp2) (two_ne_zero hp2)
  have hc4 : (2 : ZMod p) * (2 : ZMod p) = (4 : ZMod p) := by norm_num
  exact hc4 ▸ h'

/-- (−19 : ZMod p) ≠ 0 для простого p ≠ 19 -/
lemma neg_nineteen_ne_zero {p : ℕ} [Fact p.Prime] (hp19 : p ≠ 19) :
    ((-19 : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ (-19 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-19) p).mp hz
  have hd' : (p : ℤ) ∣ (19 : ℤ) := (Int.dvd_neg.mp hd)
  have hdn : p ∣ 19 := Int.natCast_dvd_natCast.mp hd'
  have hpeq : 19 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 19) (a := p) (by norm_num : Nat.Prime 19) hp1).mp hdn
  exact hp19 hpeq.symm

/-- x² − x + 5 = 0 ⟹ x² = x − 5 (в любом кольце) -/
lemma sq_eq_sub_five {R : Type*} [Ring R] {x : R} (hx : x ^ 2 - x + (5 : R) = 0) :
    x ^ 2 = x - (5 : R) := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + (5 : R) = (x ^ 2 - x + (5 : R)) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- корень f19 → −19 квадрат: c := 2x−1, (2x−1)² = 4(x²−x)+1 = −20+1 = −19. -/
lemma root_f19_imp_neg_nineteen_sq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    ∃ c : ZMod p, c ^ 2 = (-19 : ZMod p) := by
  refine ⟨2 * x - 1, ?_⟩
  calc
    (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
    _ = 4 * (x - 5) - 4 * x + 1 := by rw [sq_eq_sub_five hx]
    _ = (-19 : ZMod p) := by ring

/-- −19 квадрат → корень f19: x := (1+c)/2 (нужно p ≠ 2 для 2⁻¹). -/
lemma neg_nineteen_sq_imp_root_f19 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ^ 2 = (-19 : ZMod p)) :
    ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0 := by
  let x : ZMod p := (1 + c) * (2 : ZMod p)⁻¹
  refine ⟨x, ?_⟩
  have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero hp2)
  have h2x : 2 * x - 1 = c := by
    dsimp [x]
    calc
      2 * ((1 + c) * (2 : ZMod p)⁻¹) - 1 = (1 + c) * (2 * (2 : ZMod p)⁻¹) - 1 := by ring
      _ = (1 + c) * 1 - 1 := by rw [h2i]
      _ = c := by ring
  have hmain : (4 : ZMod p) * (x ^ 2 - x + (5 : ZMod p)) = 0 := by
    calc
      (4 : ZMod p) * (x ^ 2 - x + (5 : ZMod p)) = (2 * x - 1) ^ 2 + (19 : ZMod p) := by ring
      _ = c ^ 2 + (19 : ZMod p) := by rw [h2x]
      _ = 0 := by
        rw [hc]
        ring
  exact (mul_eq_zero.mp hmain).resolve_left (four_ne_zero hp2)

/-- (1) корень f19 mod p ⟺ −19 — квадрат в ZMod p (p ≠ 2). -/
theorem f19_root_iff_neg_nineteen_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-19 : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    exact root_f19_imp_neg_nineteen_sq hx
  · rintro ⟨c, hc⟩
    exact neg_nineteen_sq_imp_root_f19 hp2 hc

/-- второй корень f19: если x — корень, то и 1−x (сумма корней = 1). -/
lemma f19_second_root {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    (1 - x) ^ 2 - (1 - x) + (5 : ZMod p) = 0 := by
  calc
    (1 - x) ^ 2 - (1 - x) + (5 : ZMod p) = x ^ 2 - x + (5 : ZMod p) := by ring
    _ = 0 := hx

/-- корень x не совпадает с 1−x при p ≠ 19 (иначе 2x = 1, и c = 2x−1 = 0,
но корень даёт c² = −19, т.е. 0 = −19 и p | 19). -/
lemma root_ne_conj {p : ℕ} [Fact p.Prime] (hp19 : p ≠ 19) {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) : x ≠ 1 - x := by
  intro h
  have h2x : 2 * x = 1 := by
    calc
      2 * x = x + x := by ring
      _ = x + (1 - x) := by rw [← h]
      _ = 1 := by ring
  have hsq : (2 * x - 1) ^ 2 = (-19 : ZMod p) := by
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - 5) - 4 * x + 1 := by rw [sq_eq_sub_five hx]
      _ = (-19 : ZMod p) := by ring
  have h2x1 : 2 * x - 1 = 0 := by rw [h2x]; ring
  have h0 : (0 : ZMod p) = (-19 : ZMod p) := by
    calc
      (0 : ZMod p) = (2 * x - 1) ^ 2 := by rw [h2x1]; ring
      _ = (-19 : ZMod p) := hsq
  have h19 : (19 : ZMod p) = 0 := by
    calc
      (19 : ZMod p) = (0 : ZMod p) + (19 : ZMod p) := by simp
      _ = (-19 : ZMod p) + (19 : ZMod p) := by rw [h0]
      _ = 0 := by ring
  have hdn : p ∣ 19 := (ZMod.natCast_eq_zero_iff 19 p).mp h19
  have hpeq : 19 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 19) (a := p) (by norm_num : Nat.Prime 19) hp1).mp hdn
  exact hp19 hpeq.symm

/-- IsSquare (a : ZMod p) в форме ∃ c, c² = a -/
lemma isSquare_iff_sq_eq {p : ℕ} [Fact p.Prime] (a : ℤ) :
    IsSquare ((a : ℤ) : ZMod p) ↔ ∃ c : ZMod p, c ^ 2 = (a : ZMod p) := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    exact hr.symm
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa [pow_two] using hc.symm

/-- (2) −19 — квадрат в ZMod p ⟺ (−19/p) = 1 (p ≠ 19). -/
theorem neg_nineteen_sq_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp19 : p ≠ 19) :
    (∃ c : ZMod p, c ^ 2 = (-19 : ZMod p)) ↔ legendreSym p (-19) = 1 := by
  have hcast : (-19 : ZMod p) = ((-19 : ℤ) : ZMod p) := by norm_num
  have h1 : (∃ c : ZMod p, c ^ 2 = ((-19 : ℤ) : ZMod p)) ↔ legendreSym p (-19) = 1 := by
    exact (isSquare_iff_sq_eq (p := p) (-19)).symm.trans
      (legendreSym.eq_one_iff p (neg_nineteen_ne_zero hp19)).symm
  rw [hcast]
  exact h1

/-- χ₄(p)·(−1)^{9·(p/2)} = 1 для простого p ≠ 2: χ₄(p) = (−1)^{(p/2)} и
χ₄(p)·χ₄(p)⁹ = χ₄(p)¹⁰ = ((−1)¹⁰)^{(p/2)} = 1 (10 — чётно;
для K7 было 4 = 2·(7−1)/2·…, здесь 10 = 2·(19−1)/2 — тот же паттерн). -/
private lemma chi4_mul_neg_one_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ZMod.χ₄ p * (-1 : ℤ) ^ (9 * (p / 2)) = 1 := by
  have hmod2 : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).mpr hp2
  have hχ : ZMod.χ₄ p = (-1 : ℤ) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hmod2
  rw [hχ]
  rw [← pow_add (a := (-1 : ℤ)) (m := p / 2) (n := 9 * (p / 2))]
  rw [show (p / 2) + 9 * (p / 2) = 10 * (p / 2) by omega]
  rw [pow_mul (a := (-1 : ℤ)) (m := 10) (n := p / 2)]
  have h10 : (-1 : ℤ) ^ 10 = 1 := by norm_num
  rw [h10]
  simp

/-- (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: (−19/p) = (p/19) для простого p ≠ 2.
Цепочка: (−19/p) = (−1/p)·(19/p) (мультипликативность), (−1/p) = χ₄(p),
(19/p) = (−1)^{(19/2)·(p/2)}·(p/19) = (−1)^{9·(p/2)}·(p/19) (QR в mathlib),
и χ₄(p)·(−1)^{9·(p/2)} = 1 (chi4_mul_neg_one_pow: 10 чётно). -/
theorem legendreSym_neg_nineteen_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-19) = legendreSym 19 (p : ℤ) := by
  have hneg19 : (-19 : ℤ) = (-1) * ((19 : ℕ) : ℤ) := by norm_num
  have hmul := legendreSym.mul p (-1) ((19 : ℕ) : ℤ)
  calc
    legendreSym p (-19) = legendreSym p ((-1) * ((19 : ℕ) : ℤ)) := by rw [hneg19]
    _ = legendreSym p (-1) * legendreSym p ((19 : ℕ) : ℤ) := hmul
    _ = ZMod.χ₄ p * legendreSym p ((19 : ℕ) : ℤ) := by
      rw [legendreSym.at_neg_one hp2]
    _ = ZMod.χ₄ p * ((-1 : ℤ) ^ (19 / 2 * (p / 2)) * legendreSym 19 (p : ℤ)) := by
      rw [legendreSym.quadratic_reciprocity' (p := 19) (q := p) (by norm_num : 19 ≠ 2) hp2]
    _ = legendreSym 19 (p : ℤ) := by
      have hpre : ZMod.χ₄ p * (-1 : ℤ) ^ (9 * (p / 2)) = 1 := chi4_mul_neg_one_pow p hp2
      rw [← mul_assoc]
      rw [show (19 : ℕ) / 2 = 9 by norm_num]
      rw [hpre]
      simp

/-- (4) ГЛАВНЫЙ МОСТ: f19 имеет корень в ZMod p ⟺ (p/19) = 1 (p ≠ 2, 19). -/
theorem f19_root_iff_legendreSym_19 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp19 : p ≠ 19) :
    (∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) ↔ legendreSym 19 (p : ℤ) = 1 := by
  calc
    (∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-19 : ZMod p) :=
      f19_root_iff_neg_nineteen_sq hp2
    _ ↔ legendreSym p (-19) = 1 := neg_nineteen_sq_iff_legendreSym hp19
    _ ↔ legendreSym 19 (p : ℤ) = 1 := by
      rw [legendreSym_neg_nineteen_eq hp2]

/-- следствие: (p/19) = −1 ⟹ у f19 mod p нет корней (p инертно в K19). -/
theorem not_root_of_legendreSym_19_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp19 : p ≠ 19) (h : legendreSym 19 (p : ℤ) = -1) :
    ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0 := by
  intro hr
  have h1 := (f19_root_iff_legendreSym_19 hp2 hp19).mp hr
  rw [h1] at h
  norm_num at h

/-- корень x даёт разложение f19 mod p = (X − x)(X − (1−x)). -/
lemma f19_mod_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    (X : (ZMod p)[X]) ^ 2 - X + C (5 : ZMod p) = (X - C x) * (X - C (1 - x)) := by
  have hsum : x + (1 - x) = (1 : ZMod p) := by ring
  have hprod : x * (1 - x) = (5 : ZMod p) := by
    calc
      x * (1 - x) = x - x ^ 2 := by ring
      _ = x - (x - 5) := by rw [sq_eq_sub_five hx]
      _ = (5 : ZMod p) := by ring
  have hmain : (X - C x) * (X - C (1 - x))
      = (X : (ZMod p)[X]) ^ 2 - X + C (5 : ZMod p) := by
    calc
      (X - C x) * (X - C (1 - x))
          = X * X - X * C (1 - x) - C x * X + C x * C (1 - x) := by ring
      _ = (X : (ZMod p)[X]) ^ 2 - C (1 - x) * X - C x * X + C (x * (1 - x)) := by
            rw [← pow_two, mul_comm (X : (ZMod p)[X]) (C (1 - x)), ← Polynomial.C_mul]
      _ = (X : (ZMod p)[X]) ^ 2 - (C (1 - x) + C x) * X + C (x * (1 - x)) := by ring
      _ = (X : (ZMod p)[X]) ^ 2 - C ((1 - x) + x) * X + C (x * (1 - x)) := by
            rw [← Polynomial.C_add]
      _ = (X : (ZMod p)[X]) ^ 2 - C (x + (1 - x)) * X + C (x * (1 - x)) := by
            rw [add_comm (1 - x) x]
      _ = (X : (ZMod p)[X]) ^ 2 - X + C (5 : ZMod p) := by
            rw [hsum, hprod, Polynomial.C_1]
            simp
  exact hmain.symm

-- =====================================================================
-- §0b. KD-БАЗА для K19: minpoly ℤ omega19_int = pZ19 = X²−X+5, exponent ω19 = 1
--      ((1, ω19) — ℤ-базис 𝓞 K19: witness_p19 `integral_basis19` ⟹
--      ℤ[ω19] = 𝓞 K19: witness_p19 `adjoinZ_top_theta` ⟹ `exponent_omega19_one`)
-- =====================================================================

/-- pZ19 = X²−X+5 : минимальный многочлен omega19_int над ℤ (witness_p19) -/
abbrev pZ19 : ℤ[X] := WitnessP19.pZ19

/-- minpoly ℤ omega19_int = pZ19 (witness_p19 `minpolyZ_omega19`) -/
lemma minpolyZ_omega19 : minpoly ℤ (omega19_int : 𝓞 K19) = pZ19 := by
  simpa [pZ19] using WitnessP19.minpolyZ_omega19

/-- exponent ω19 = 1 (𝓞 K19 = ℤ[ω19]; witness_p19 `exponent_omega19_one`) -/
lemma exponent_omega19_one : RingOfIntegers.exponent (omega19_int : 𝓞 K19) = 1 :=
  WitnessP19.exponent_omega19_one

/-- pZ19 mod p = X² − X + 5 для произвольного p (карта коэффициентов) -/
lemma pZ19_map (p : ℕ) :
    map (Int.castRingHom (ZMod p)) pZ19 =
      (X : (ZMod p)[X]) ^ 2 - X + (5 : (ZMod p)[X]) := by
  simp [pZ19]

-- =====================================================================
-- §0c. namespace PowerCoeff19: ОБЩАЯ UFD-МЕХАНИКА СЧЁТА для 𝓞 K19
--      (порт `AnalyticCoeff.PowerCoeff` (analytic_coeff.lean) + §9/§10
--      на 𝓞 K19: идеалы нормы q^k: инерция (1+(−1)^k)/2, разветвление 1,
--      расщепление k+1; мультипликативность a_{m·n} = a_m·a_n)
-- =====================================================================

namespace PowerCoeff19

/-- сокращение: normalizedFactors (UFD-разложение) целого идеала 𝓞 K19 -/
abbrev nf (I : Ideal (𝓞 K19)) : Multiset (Ideal (𝓞 K19)) :=
  UniqueFactorizationMonoid.normalizedFactors I

/-- произведение мультимножества одинаковых элементов — степень -/
lemma multiset_prod_eq_pow_card {α : Type*} [CommMonoid α] {M : Multiset α} {a : α}
    (ha : ∀ x ∈ M, x = a) : M.prod = a ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
      simp only [Multiset.prod_cons, Multiset.card_cons]
      rw [ih (fun y hy => ha y (by simp [hy]))]
      rw [ha x (by simp)]
      rw [pow_succ, mul_comm]

/-- мультипликативность absNorm на мультимножестве идеалов -/
lemma absNorm_multiset_prod (M : Multiset (Ideal (𝓞 K19))) :
    Ideal.absNorm M.prod = (M.map Ideal.absNorm).prod := by
  exact map_multiset_prod Ideal.absNorm M

/-- идеал ненулевой нормы отличен от ⊥ -/
lemma ne_bot_of_absNorm {I : Ideal (𝓞 K19)} {m : ℕ} (hm : m ≠ 0)
    (hI : Ideal.absNorm I = m) : I ≠ ⊥ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- 1 < q для простого q -/
lemma prime_one_lt {q : ℕ} (hq : q.Prime) : 1 < q :=
  lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)

/-- простой делитель идеала нормы q^k лежит над (q):
absNorm (P ∩ ℤ) — простое число, делящее absNorm P ∣ absNorm I = q^k,
значит равно q, и (по свойству "under") P.LiesOver (q). -/
lemma liesOver_of_mem_nf_of_absNorm {I : Ideal (𝓞 K19)} {q k : ℕ}
    (hq : q.Prime) (hI : Ideal.absNorm I = q ^ k) {P : Ideal (𝓞 K19)}
    (hPm : P ∈ nf I) :
    P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
  have hP := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hP.2) bot_le)
  haveI : P.IsPrime := hP.1
  haveI : NeZero P := ⟨hP0⟩
  have hNP : Ideal.absNorm P ∣ q ^ k := by
    simpa [hI] using (Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hP.2)
  have hNu : Ideal.absNorm (P.under ℤ) ∣ q ^ k :=
    dvd_trans (Int.absNorm_under_dvd_absNorm (S := 𝓞 K19) P) hNP
  have huprime : (Ideal.absNorm (P.under ℤ)).Prime := Nat.absNorm_under_prime (P := P)
  have huq : Ideal.absNorm (P.under ℤ) ∣ q := huprime.dvd_of_dvd_pow hNu
  have hu : Ideal.absNorm (P.under ℤ) = q :=
    (Nat.prime_dvd_prime_iff_eq huprime hq).mp huq
  exact ⟨by
    calc
      (Ideal.span ({(q : ℤ)} : Set ℤ)) =
          (Ideal.span ({(Ideal.absNorm (P.under ℤ) : ℤ)} : Set ℤ)) := by
        exact congrArg (fun t : ℤ => (Ideal.span ({(t)} : Set ℤ)))
          (congrArg (fun n : ℕ => (n : ℤ)) hu.symm)
      _ = P.under ℤ := (Int.liesOver_span_absNorm P).over⟩

/-- базовое разложение: все простые делители I (нормы q^k) равны P, N(P) = q^d:
I = P^c с d·c = k (счёт норм на мультимножестве делителей). -/
lemma eq_pow_of_single_factor {I : Ideal (𝓞 K19)} {q d k : ℕ} (hq : 1 < q)
    (P : Ideal (𝓞 K19)) (hPnorm : Ideal.absNorm P = q ^ d)
    (hI : Ideal.absNorm I = q ^ k)
    (hPm : ∀ Q ∈ nf I, Q = P) : ∃ c : ℕ, d * c = k ∧ I = P ^ c := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k (by omega)) hI
  let M := nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q ^ d := by
    intro Q hQm
    rw [hPm Q hQm]
    exact hPnorm
  have hNprod : (M.map Ideal.absNorm).prod = (q ^ d) ^ M.card := by
    rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q ^ d)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ (d * M.card) = q ^ k := by
    calc
      q ^ (d * M.card) = (q ^ d) ^ M.card := by rw [pow_mul]
      _ = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ k := hI
  have hdc : d * M.card = k := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  refine ⟨M.card, hdc, ?_⟩
  calc
    I = M.prod := hprod.symm
    _ = P ^ M.card := multiset_prod_eq_pow_card (M := M) (a := P) (fun Q hQm => hPm Q hQm)

/-- разветвлённый случай: единственный простой P (N(P) = q) над (q):
всякий идеал нормы q^k равен P^k. -/
lemma ideal_eq_pow_ramified {q k : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K19))
    (hPnorm : Ideal.absNorm P = q) {I : Ideal (𝓞 K19)}
    (hI : Ideal.absNorm I = q ^ k) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ k := by
  have hPnorm1 : Ideal.absNorm P = q ^ 1 := by simpa using hPnorm
  rcases eq_pow_of_single_factor (q := q) (d := 1) (k := k) hq P hPnorm1 hI hPm with ⟨c, hc, hIeq⟩
  have hck : c = k := by omega
  rw [hck] at hIeq
  exact hIeq

/-- инертный случай (N(P) = q²), чётная степень: идеал нормы q^{2j} равен P^j. -/
lemma ideal_eq_pow_inert_even {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K19))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K19)}
    (hI : Ideal.absNorm I = q ^ (2 * j)) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ j := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j) hq P hPnorm hI hPm with ⟨c, hc, hIeq⟩
  have hcj : c = j := by omega
  rw [hcj] at hIeq
  exact hIeq

/-- инертный случай, нечётная степень: идеалов нормы q^{2j+1} нет. -/
lemma no_ideal_inert_odd {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K19))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K19)}
    (hI : Ideal.absNorm I = q ^ (2 * j + 1)) (hPm : ∀ Q ∈ nf I, Q = P) : False := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j + 1) hq P hPnorm hI hPm with ⟨c, hc, _⟩
  omega

/-- Nat.card α = 1, если α имеет единственный элемент. -/
lemma card_one_of_unique {α : Type*} {x : α} (hcover : ∀ y : α, y = x) :
    Nat.card α = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨x, hcover⟩

/-- Nat.card пустого типа = 0. -/
lemma natCard_eq_zero_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 := by
  letI : Fintype α := ⟨∅, by intro a; exact False.elim (h.false a)⟩
  rw [Nat.card_eq_fintype_card]
  rfl

/-- инертное простое q (единственный простой P над (q), N(P) = q²):
ровно один идеал нормы q^{2j}: P^j. -/
theorem aK_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K19))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K19)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K19 (q ^ (2 * j)) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K19) // Ideal.absNorm I = q ^ (2 * j)}
  let Ij : S := ⟨P ^ j, by
    rw [map_pow, hPnorm]
    rw [pow_mul]⟩
  have hcov : ∀ I : S, I = Ij := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero (2 * j) hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact ideal_eq_pow_inert_even (q := q) (j := j) (prime_one_lt hq) P hPnorm hI hPm
  exact card_one_of_unique (x := Ij) hcov

/-- инертное простое q: идеалов нормы q^{2j+1} нет. -/
theorem aK_inert_pow_odd {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K19))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K19)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K19 (q ^ (2 * j + 1)) = 0 := by
  unfold aK
  have hEmpty : IsEmpty {I : Ideal (𝓞 K19) // Ideal.absNorm I = q ^ (2 * j + 1)} := by
    refine ⟨fun I => ?_⟩
    rcases I with ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero (2 * j + 1) hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact no_ideal_inert_odd (q := q) (j := j) (prime_one_lt hq) P hPnorm hI hPm
  exact natCard_eq_zero_of_isEmpty hEmpty

/-- разветвлённое простое q (единственный простой P над (q), N(P) = q):
ровно один идеал нормы q^k: P^k (для всех k). -/
theorem aK_ramified_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K19))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 K19)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK K19 (q ^ k) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K19) // Ideal.absNorm I = q ^ k}
  let Ik : S := ⟨P ^ k, by
    rw [map_pow, hPnorm]⟩
  have hcov : ∀ I : S, I = Ik := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact ideal_eq_pow_ramified (q := q) (k := k) (prime_one_lt hq) P hPnorm hI hPm
  exact card_one_of_unique (x := Ik) hcov

/-- общая ζ-форма для инертного q: zetaCoeff K19 (q^k) = (1+(−1)^k)/2
(1 при чётном k — единственный идеал, 0 при нечётном). -/
theorem zetaCoeff_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K19))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K19)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff K19 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  unfold zetaCoeff
  rcases Nat.even_or_odd k with h | h
  · rcases h with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    rw [aK_inert_pow hq P hPnorm hPcover j]
    norm_num
  · rcases h with ⟨j, hj⟩
    rw [hj]
    rw [aK_inert_pow_odd hq P hPnorm hPcover j]
    norm_num
    have h1 : (-1 : ℂ) ^ (2 * j) = 1 := by
      rw [pow_mul]
      norm_num
    have hneg : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, h1]
      norm_num
    rw [hneg]
    norm_num

/-- X^m ⊆ X для m ≥ 1 -/
lemma pow_ideal_le_self {X : Ideal (𝓞 K19)} {m : ℕ} (hm : 1 ≤ m) : X ^ m ≤ X := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        simpa
      · have hm1 : 1 ≤ m := by omega
        calc
          X ^ (m + 1) ≤ X ^ m := by
            rw [pow_succ]
            exact Ideal.mul_le_left (I := X ^ m) (J := X)
          _ ≤ X := ih hm1

/-- P простой, m ≥ 1, X^m ⊆ P ⟹ X ⊆ P -/
lemma prime_le_of_pow_le {P X : Ideal (𝓞 K19)} (hP : P.IsPrime) {m : ℕ} (hm : 1 ≤ m)
    (h : X ^ m ≤ P) : X ≤ P := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        simpa using h
      · have hm1 : 1 ≤ m := by omega
        have h' : X ^ m * X ≤ P := by
          simpa [pow_succ] using h
        rcases (hP.mul_le).mp h' with hXm | hX
        · exact ih hm1 hXm
        · exact hX

/-- A^m = B^m (m ≥ 1) для простых A, B ⟹ A = B (через A^m ⊆ B и B^m ⊆ A). -/
lemma pow_eq_imp_eq {A B : Ideal (𝓞 K19)} (hApr : A.IsPrime) (hBpr : B.IsPrime)
    {m : ℕ} (hm : 1 ≤ m) (h : A ^ m = B ^ m) : A = B := by
  have hAB : A ≤ B := by
    refine prime_le_of_pow_le (P := B) (X := A) hBpr hm ?_
    calc
      A ^ m = B ^ m := h
      _ ≤ B := pow_ideal_le_self hm
  have hBA : B ≤ A := by
    refine prime_le_of_pow_le (P := A) (X := B) hApr hm ?_
    calc
      B ^ m = A ^ m := h.symm
      _ ≤ A := pow_ideal_le_self hm
  exact le_antisymm hAB hBA

/-- кандидаты A^i·B^{k-i} (i < j ≤ k) попарно различны при A ≠ B -/
lemma cand_pow_ne {A B : Ideal (𝓞 K19)} {i j k : ℕ} (hij : i < j) (hjk : j ≤ k)
    (hA0 : A ≠ ⊥) (hB0 : B ≠ ⊥) (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime) :
    A ^ i * B ^ (k - i) ≠ A ^ j * B ^ (k - j) := by
  intro h
  have h1 : B ^ (k - i) = B ^ (k - j) * B ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : A ^ j = A ^ i * A ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have hEq' : (A ^ i * B ^ (j - i)) * B ^ (k - j) = (A ^ i * A ^ (j - i)) * B ^ (k - j) := by
    calc
      (A ^ i * B ^ (j - i)) * B ^ (k - j) = A ^ i * (B ^ (j - i) * B ^ (k - j)) := by
        rw [mul_assoc]
      _ = A ^ i * (B ^ (k - j) * B ^ (j - i)) := by
        rw [mul_comm (B ^ (j - i)) (B ^ (k - j))]
      _ = A ^ i * B ^ (k - i) := by
        rw [← h1]
      _ = A ^ j * B ^ (k - j) := h
      _ = (A ^ i * A ^ (j - i)) * B ^ (k - j) := by
        rw [← h2]
  have h3 : A ^ i * B ^ (j - i) = A ^ i * A ^ (j - i) :=
    mul_right_cancel₀ (pow_ne_zero (k - j) hB0) hEq'
  have h4 : B ^ (j - i) = A ^ (j - i) := mul_left_cancel₀ (pow_ne_zero i hA0) h3
  exact hAB (pow_eq_imp_eq hApr hBpr (by omega) h4.symm)

/-- норма A^i·B^j при нормах A = B = q равна q^{i+j} -/
lemma absNorm_pow_mul {A B : Ideal (𝓞 K19)} {q i j : ℕ} (hAn : Ideal.absNorm A = q)
    (hBn : Ideal.absNorm B = q) : Ideal.absNorm (A ^ i * B ^ j) = q ^ (i + j) := by
  rw [map_mul, map_pow, map_pow, hAn, hBn]
  rw [← pow_add]

/-- мультимножество идеалов, все элементы которого равны A или B:
произведение = A^i·B^{(card−i)} для некоторого i ≤ card. -/
lemma multiset_prod_two_color {M : Multiset (Ideal (𝓞 K19))} {A B : Ideal (𝓞 K19)}
    (hM : ∀ Q ∈ M, Q = A ∨ Q = B) :
    ∃ i ≤ M.card, M.prod = A ^ i * B ^ (M.card - i) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons Q s ih =>
      have hQs : Q = A ∨ Q = B := hM Q (by simp)
      have hcard : (Q ::ₘ s).card = s.card + 1 := by simp
      rcases hQs with hQA | hQB
      · rcases ih (fun y hy => hM y (by simp [hy])) with ⟨i, hi, hs⟩
        refine ⟨i + 1, ?_, ?_⟩
        · simp
          omega
        · have hE : s.card - i = (s.card + 1) - (i + 1) := by omega
          have ha : A * A ^ i = A ^ (i + 1) := (pow_succ' A i).symm
          calc
            (Q ::ₘ s).prod = Q * s.prod := by rw [Multiset.prod_cons]
            _ = A * (A ^ i * B ^ (s.card - i)) := by rw [hQA, hs]
            _ = A * A ^ i * B ^ (s.card - i) := by rw [mul_assoc]
            _ = A ^ (i + 1) * B ^ (s.card - i) := by rw [ha]
            _ = A ^ (i + 1) * B ^ ((s.card + 1) - (i + 1)) := by rw [hE]
            _ = A ^ (i + 1) * B ^ ((Q ::ₘ s).card - (i + 1)) := by rw [← hcard]
      · rcases ih (fun y hy => hM y (by simp [hy])) with ⟨i, hi, hs⟩
        refine ⟨i, ?_, ?_⟩
        · simp
          omega
        · have hE : (s.card - i) + 1 = (s.card + 1) - i := by omega
          have hb : B * B ^ (s.card - i) = B ^ ((s.card - i) + 1) :=
            (pow_succ' B (s.card - i)).symm
          calc
            (Q ::ₘ s).prod = Q * s.prod := by rw [Multiset.prod_cons]
            _ = B * (A ^ i * B ^ (s.card - i)) := by rw [hQB, hs]
            _ = A ^ i * (B * B ^ (s.card - i)) := by ac_rfl
            _ = A ^ i * B ^ ((s.card - i) + 1) := by rw [hb]
            _ = A ^ i * B ^ ((s.card + 1) - i) := by rw [hE]
            _ = A ^ i * B ^ ((Q ::ₘ s).card - i) := by rw [← hcard]

/-- расщеплённое q: идеал I нормы q^k с простыми делителями ⊆ {A, B}
равен A^i·B^{k−i} для некоторого i ≤ k (покрытие кандидатами). -/
lemma eq_pow_mul_candidates {I : Ideal (𝓞 K19)} {q k : ℕ} (hq : 1 < q)
    (A B : Ideal (𝓞 K19)) (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hI : Ideal.absNorm I = q ^ k)
    (hM : ∀ Q ∈ nf I, Q = A ∨ Q = B) :
    ∃ i ≤ k, I = A ^ i * B ^ (k - i) := by
  by_cases hk0 : k = 0
  · subst k
    have hI1 : I = ⊤ := Ideal.absNorm_eq_one_iff.mp hI
    refine ⟨0, by simp, ?_⟩
    simp [hI1]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k (by omega)) hI
    let M := nf I
    have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
    rcases multiset_prod_two_color (M := M) (A := A) (B := B) hM with ⟨i, hi, hMprod⟩
    have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
      intro Q hQm
      rcases hM Q hQm with hQA | hQB
      · rw [hQA]
        exact hAnorm
      · rw [hQB]
        exact hBnorm
    have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
      rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
      · rw [Multiset.card_map]
      · intro y hy
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hN x hx
    have hpow : q ^ M.card = q ^ k := by
      calc
        q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
        _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
        _ = Ideal.absNorm I := by rw [hprod]
        _ = q ^ k := hI
    have hcard : M.card = k := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
    refine ⟨i, by omega, ?_⟩
    calc
      I = M.prod := hprod.symm
      _ = A ^ i * B ^ (M.card - i) := hMprod
      _ = A ^ i * B ^ (k - i) := by rw [hcard]

/-- расщеплённое простое q (два простых идеала A, B нормы q, A ≠ B):
ровно k+1 идеалов нормы q^k — A^i·B^{k−i}, i = 0..k. -/
theorem aK_split_pow {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K19))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K19)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) (k : ℕ) :
    aK K19 (q ^ k) = k + 1 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K19) // Ideal.absNorm I = q ^ k}
  have hA0 : A ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hAnorm
  have hB0 : B ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hBnorm
  let cand : Fin (k + 1) → S := fun i =>
    ⟨A ^ i.val * B ^ (k - i.val), by
      have hik : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      calc
        Ideal.absNorm (A ^ i.val * B ^ (k - i.val)) = q ^ (i.val + (k - i.val)) :=
          absNorm_pow_mul hAnorm hBnorm (i := i.val) (j := (k - i.val))
        _ = q ^ k := by
          congr 1
          omega⟩
  have hcov : ∀ w : S, ∃ i : Fin (k + 1), w = cand i := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = A ∨ Q = B := by
      intro Q hQm
      exact hcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    rcases eq_pow_mul_candidates (q := q) (k := k) (prime_one_lt hq) A B hAnorm
      hBnorm hI hPm with ⟨i, hik, hIeq⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    apply Subtype.ext
    exact hIeq
  have hcand_inj : Function.Injective cand := by
    intro i j hij
    by_contra hne
    have hvne : i.val ≠ j.val := by
      intro hv
      exact hne (Fin.ext hv)
    have hval : A ^ i.val * B ^ (k - i.val) = A ^ j.val * B ^ (k - j.val) := by
      exact congrArg Subtype.val hij
    have hik : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    by_cases hlt : i.val < j.val
    · exact False.elim (cand_pow_ne (i := i.val) (j := j.val) (k := k) hlt hjk hA0
        hB0 hAB hApr hBpr hval)
    · have hgt : j.val < i.val := by omega
      exact False.elim (cand_pow_ne (i := j.val) (j := i.val) (k := k) hgt hik hA0
        hB0 hAB hApr hBpr hval.symm)
  let e : S ≃ Fin (k + 1) :=
    { toFun := fun w => Classical.choose (hcov w)
      invFun := cand
      left_inv := by
        intro w
        exact (Classical.choose_spec (hcov w)).symm
      right_inv := by
        intro i
        exact hcand_inj ((Classical.choose_spec (hcov (cand i))).symm) }
  calc
    aK K19 (q ^ k) = Nat.card S := by rfl
    _ = Nat.card (Fin (k + 1)) := Nat.card_congr e
    _ = k + 1 := by
      rw [Nat.card_eq_fintype_card]
      simp

/-- IsPrime-свидетель для простого идеала над q из KD-классификации -/
lemma isPrime_of_primesOver {q : ℕ} (Q : (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K19)) :
    (Q : Ideal (𝓞 K19)).IsPrime := Q.2.1

-- ---------------------------------------------------------------------
-- МУЛЬТИПЛИКАТИВНОСТЬ a_n: gcd(m,n) = 1 ⟹ a_{m·n} = a_m · a_n
-- (биекция {идеалы нормы mn} ↔ {идеалы нормы m} × {идеалы нормы n} через
-- UFD-разложение и «m-часть» идеала; порт §10 analytic_coeff.lean)
-- ---------------------------------------------------------------------

/-- (P ∩ ℤ)-норма: натуральное простое число под простым идеалом P -/
abbrev underNum (P : Ideal (𝓞 K19)) : ℕ := Ideal.absNorm (P.under ℤ)

/-- u(P) простое для простого ненулевого P -/
lemma underNum_prime (P : Ideal (𝓞 K19)) [P.IsPrime] [NeZero P] : (underNum P).Prime := by
  simpa [underNum] using (Nat.absNorm_under_prime (P := P))

/-- u(P) | N(P) -/
lemma underNum_dvd_absNorm (P : Ideal (𝓞 K19)) : underNum P ∣ Ideal.absNorm P := by
  simpa [underNum] using (Int.absNorm_under_dvd_absNorm (S := 𝓞 K19) P)

/-- N(P) = u(P)^{inertiaDeg}: норма простого идеала — степень под-простота -/
lemma absNorm_eq_underNum_pow (P : Ideal (𝓞 K19)) [P.IsPrime] :
    Ideal.absNorm P = underNum P ^ P.inertiaDeg ℤ := by
  exact (Ideal.pow_inertiaDeg (p := underNum P) (P := P)).symm

/-- простое p делит произведение мультимножества натуральных чисел
⟹ делит один из сомножителей -/
lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) {M : Multiset ℕ} (h : p ∣ M.prod) :
    ∃ a ∈ M, p ∣ a := by
  induction M using Multiset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using h))
  | cons a s ih =>
      rw [Multiset.prod_cons] at h
      rcases hp.dvd_mul.mp h with hpa | hps
      · exact ⟨a, by simp, hpa⟩
      · rcases ih hps with ⟨b, hb, hpb⟩
        exact ⟨b, by simp [hb], hpb⟩

/-- фильтр по предикату, истинному на всех элементах, — всё мультимножество -/
lemma mset_filter_all {α : Type*} (p : α → Prop) [DecidablePred p] (s : Multiset α)
    (h : ∀ x ∈ s, p x) : s.filter p = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hpa : p a := h a (by simp)
      simp [hpa, ih (fun x hx => h x (by simp [hx]))]

/-- фильтр по предикату, ложному на всех элементах, — пусто -/
lemma mset_filter_none {α : Type*} (p : α → Prop) [DecidablePred p] (s : Multiset α)
    (h : ∀ x ∈ s, ¬ p x) : s.filter p = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hpa : ¬ p a := h a (by simp)
      simp [hpa, ih (fun x hx => h x (by simp [hx]))]

/-- простой делитель P идеала I (I ≠ ⊥): u(P) | N(I) -/
lemma underNum_dvd_absNorm_of_mem_nf {I : Ideal (𝓞 K19)} (hI0 : I ≠ ⊥)
    {P : Ideal (𝓞 K19)} (hPm : P ∈ nf I) :
    underNum P ∣ Ideal.absNorm I := by
  have hP := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  exact dvd_trans (underNum_dvd_absNorm P)
    (Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hP.2)

/-- Q ∈ nf X (N(X) = n), gcd(m,n) = 1: u(Q) ∤ m (иначе u | m и u | n) -/
lemma underNum_not_dvd_of_mem_nf {m n : ℕ} (hn : n ≠ 0)
    {X : Ideal (𝓞 K19)} (hX : Ideal.absNorm X = n)
    {Q : Ideal (𝓞 K19)} (hQ : Q ∈ nf X) (hcop : Nat.Coprime m n) :
    ¬ underNum Q ∣ m := by
  intro hQm
  have hX0 : X ≠ ⊥ := ne_bot_of_absNorm hn hX
  have hQn0 : underNum Q ∣ Ideal.absNorm X := underNum_dvd_absNorm_of_mem_nf hX0 hQ
  have hQn : underNum Q ∣ n := by rwa [hX] at hQn0
  have hfull := (Ideal.mem_normalizedFactors_iff (I := X) hX0).mp hQ
  have hQ0 : Q ≠ ⊥ := by
    intro hQbot
    exact hX0 (le_antisymm (by simpa [hQbot] using hfull.2) bot_le)
  haveI : Q.IsPrime := hfull.1
  haveI : NeZero Q := ⟨hQ0⟩
  have hu : underNum Q ∣ Nat.gcd m n := Nat.dvd_gcd hQm hQn
  have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
  rw [hgcd] at hu
  exact (underNum_prime Q).not_dvd_one hu

/-- простой делитель P идеала I (N(I) = m·n): u(P) | m или u(P) | n -/
lemma underNum_dvd_of_mem_nf {m n : ℕ} (hmn : m * n ≠ 0)
    {I : Ideal (𝓞 K19)} (hI : Ideal.absNorm I = m * n) {P : Ideal (𝓞 K19)}
    (hPm : P ∈ nf I) : underNum P ∣ m ∨ underNum P ∣ n := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm hmn hI
  have hfull := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hfull.2) bot_le)
  haveI : P.IsPrime := hfull.1
  haveI : NeZero P := ⟨hP0⟩
  have hNu0 : underNum P ∣ Ideal.absNorm I := underNum_dvd_absNorm_of_mem_nf hI0 hPm
  have hNu : underNum P ∣ m * n := by rwa [hI] at hNu0
  exact (underNum_prime P).dvd_mul.mp hNu

/-- Ms ⊆ nf I, все u(Q) | a: p | N(Ms.prod) ⟹ p | a (p простое):
каждый N(Q) = u(Q)^f — степень под-простота. -/
lemma prime_dvd_absNorm_of_mem_nf {I : Ideal (𝓞 K19)} (hI0 : I ≠ ⊥)
    (a : ℕ) (Ms : Multiset (Ideal (𝓞 K19)))
    (hMs : ∀ Q ∈ Ms, Q ∈ nf I) (hQu : ∀ Q ∈ Ms, underNum Q ∣ a)
    {p : ℕ} (hp : p.Prime) (h : p ∣ Ideal.absNorm Ms.prod) : p ∣ a := by
  have hmap : p ∣ (Ms.map Ideal.absNorm).prod := by
    rwa [absNorm_multiset_prod Ms] at h
  rcases prime_dvd_multiset_prod hp hmap with ⟨x, hx, hpx⟩
  rcases Multiset.mem_map.mp hx with ⟨Q, hQ, rfl⟩
  have hQfull := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp (hMs Q hQ)
  have hQ0 : Q ≠ ⊥ := by
    intro hQbot
    exact hI0 (le_antisymm (by simpa [hQbot] using hQfull.2) bot_le)
  haveI : Q.IsPrime := hQfull.1
  haveI : NeZero Q := ⟨hQ0⟩
  have hNQ : Ideal.absNorm Q = underNum Q ^ Q.inertiaDeg ℤ := absNorm_eq_underNum_pow Q
  have hpu : p ∣ underNum Q := by
    rw [hNQ] at hpx
    exact hp.dvd_of_dvd_pow hpx
  exact dvd_trans hpu (hQu Q hQ)

/-- m-часть идеала I: произведение простых делителей с под-простым | m -/
def mPart (m : ℕ) (I : Ideal (𝓞 K19)) : Ideal (𝓞 K19) :=
  ((nf I).filter (fun P => underNum P ∣ m)).prod

/-- дополнение: простые делители с под-простым ∤ m (лежат над p | n) -/
def mPartComp (m : ℕ) (I : Ideal (𝓞 K19)) : Ideal (𝓞 K19) :=
  ((nf I).filter (fun P => ¬ underNum P ∣ m)).prod

/-- расщепление идеала нормы m·n (m, n взаимно просты): J·K = I с
N(J) = m, N(K) = n (J = m-часть, K = дополнение). -/
lemma mul_decomp {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n)
    (I : Ideal (𝓞 K19)) (hI : Ideal.absNorm I = m * n) :
    ∃ p : {J : Ideal (𝓞 K19) // Ideal.absNorm J = m} ×
          {K : Ideal (𝓞 K19) // Ideal.absNorm K = n}, p.1.1 * p.2.1 = I := by
  classical
  let J := mPart m I
  let K := mPartComp m I
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm hmn hI
  have hJK : J * K = I := by
    unfold J K mPart mPartComp
    calc
      ((nf I).filter (fun P : Ideal (𝓞 K19) => underNum P ∣ m)).prod *
          ((nf I).filter (fun P : Ideal (𝓞 K19) => ¬ underNum P ∣ m)).prod
          = ((nf I).filter (fun P : Ideal (𝓞 K19) => underNum P ∣ m) +
              (nf I).filter (fun P : Ideal (𝓞 K19) => ¬ underNum P ∣ m)).prod := by
              rw [← Multiset.prod_add]
      _ = (nf I).prod := by rw [Multiset.filter_add_not]
      _ = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hNJK : Ideal.absNorm J * Ideal.absNorm K = m * n := by
    calc
      Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm (J * K) := by rw [← map_mul]
      _ = Ideal.absNorm I := by rw [hJK]
      _ = m * n := hI
  -- простые множители N(J) делят m, N(K) — n:
  have hJfac : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm J → p ∣ m := by
    intro p hp hpd
    refine prime_dvd_absNorm_of_mem_nf hI0 m
      ((nf I).filter (fun P : Ideal (𝓞 K19) => underNum P ∣ m)) ?_ ?_ hp ?_
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).1
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).2
    · simpa [J, mPart] using hpd
  have hKfac : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm K → p ∣ n := by
    intro p hp hpd
    refine prime_dvd_absNorm_of_mem_nf hI0 n
      ((nf I).filter (fun P : Ideal (𝓞 K19) => ¬ underNum P ∣ m)) ?_ ?_ hp ?_
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).1
    · intro Q hQ
      exact (underNum_dvd_of_mem_nf hmn hI (Multiset.mem_filter.mp hQ).1).resolve_left
        (Multiset.mem_filter.mp hQ).2
    · simpa [K, mPartComp] using hpd
  -- gcd(N(J), n) = 1 и gcd(N(K), m) = 1:
  have hJcop : Nat.Coprime (Ideal.absNorm J) n := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpn
    have hpm := hJfac p hp hpd
    have hg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  have hKcop : Nat.Coprime (Ideal.absNorm K) m := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpm
    have hpn := hKfac p hp hpd
    have hg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  -- N(J) | m, N(K) | n (нормы частей + взаимная простота):
  have hNJm : Ideal.absNorm J ∣ m := by
    exact (hJcop.dvd_mul_right).mp ⟨Ideal.absNorm K, hNJK.symm⟩
  have hNKn : Ideal.absNorm K ∣ n := by
    exact (hKcop.dvd_mul_left).mp ⟨Ideal.absNorm J, by simpa [mul_comm] using hNJK.symm⟩
  rcases hNJm with ⟨c1, hc1⟩
  rcases hNKn with ⟨c2, hc2⟩
  have hEq : Ideal.absNorm J * Ideal.absNorm K * (c1 * c2) =
      Ideal.absNorm J * Ideal.absNorm K := by
    calc
      Ideal.absNorm J * Ideal.absNorm K * (c1 * c2) = m * n := by
        rw [hc1, hc2]
        ring
      _ = Ideal.absNorm J * Ideal.absNorm K := hNJK.symm
  have hN0 : Ideal.absNorm J * Ideal.absNorm K ≠ 0 := by
    rw [hNJK]
    exact hmn
  have hcc : c1 * c2 = 1 := by
    exact mul_left_cancel₀ hN0 (by simpa using hEq)
  have hc1_1 : c1 = 1 := Nat.eq_one_of_dvd_one ⟨c2, hcc.symm⟩
  have hc2_1 : c2 = 1 := Nat.eq_one_of_dvd_one ⟨c1, by rw [mul_comm, hcc]⟩
  have hJm : Ideal.absNorm J = m := by
    rw [hc1_1] at hc1
    simpa using hc1.symm
  have hKn : Ideal.absNorm K = n := by
    rw [hc2_1] at hc2
    simpa using hc2.symm
  exact ⟨(⟨J, hJm⟩, ⟨K, hKn⟩), hJK⟩

/-- сокращение: J·K = J'·K' с нормами (m, n) и (m, n), m, n взаимно
просты ⟹ J = J' и K = K' (разложение normalizedFactors + фильтрация
по u(P) | m). -/
lemma ideal_eq_of_mul_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) {J K J' K' : Ideal (𝓞 K19)}
    (hJ : Ideal.absNorm J = m) (hK : Ideal.absNorm K = n)
    (hJ' : Ideal.absNorm J' = m) (hK' : Ideal.absNorm K' = n)
    (hmul : J * K = J' * K') : J = J' ∧ K = K' := by
  classical
  let p : Ideal (𝓞 K19) → Prop := fun P => underNum P ∣ m
  let q : Ideal (𝓞 K19) → Prop := fun P => ¬ underNum P ∣ m
  have hJ0 : J ≠ ⊥ := ne_bot_of_absNorm hm hJ
  have hK0 : K ≠ ⊥ := ne_bot_of_absNorm hn hK
  have hJ0' : J' ≠ ⊥ := ne_bot_of_absNorm hm hJ'
  have hK0' : K' ≠ ⊥ := ne_bot_of_absNorm hn hK'
  have hnfJK : nf (J * K) = nf J + nf K :=
    UniqueFactorizationMonoid.normalizedFactors_mul hJ0 hK0
  have hnfJ'K' : nf (J' * K') = nf J' + nf K' :=
    UniqueFactorizationMonoid.normalizedFactors_mul hJ0' hK0'
  have hsum : nf J + nf K = nf J' + nf K' := by
    rw [← hnfJK, ← hnfJ'K', hmul]
  -- фильтры p = (u | m):
  have hfilterJ : (nf J).filter p = nf J := by
    apply mset_filter_all
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J := underNum_dvd_absNorm_of_mem_nf hJ0 hQ
    simpa [p] using (by rwa [hJ] at hQd)
  have hfilterJ' : (nf J').filter p = nf J' := by
    apply mset_filter_all
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J' := underNum_dvd_absNorm_of_mem_nf hJ0' hQ
    simpa [p] using (by rwa [hJ'] at hQd)
  have hfilterK : (nf K).filter p = 0 := by
    apply mset_filter_none
    intro Q hQ
    simpa [p] using (underNum_not_dvd_of_mem_nf hn hK hQ hcop)
  have hfilterK' : (nf K').filter p = 0 := by
    apply mset_filter_none
    intro Q hQ
    simpa [p] using (underNum_not_dvd_of_mem_nf hn hK' hQ hcop)
  have hfm : (nf J + nf K).filter p = (nf J' + nf K').filter p := by
    rw [hsum]
  rw [Multiset.filter_add, Multiset.filter_add] at hfm
  rw [hfilterJ, hfilterK, hfilterJ', hfilterK'] at hfm
  have hnfJ : nf J = nf J' := by simpa using hfm
  have hJeq : J = J' := by
    calc
      J = (nf J).prod := (Ideal.prod_normalizedFactors_eq_self hJ0).symm
      _ = (nf J').prod := by rw [hnfJ]
      _ = J' := Ideal.prod_normalizedFactors_eq_self hJ0'
  -- фильтры q = ¬ (u | m):
  have hfilterJq : (nf J).filter q = 0 := by
    apply mset_filter_none
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J := underNum_dvd_absNorm_of_mem_nf hJ0 hQ
    have hQm : underNum Q ∣ m := by rwa [hJ] at hQd
    simpa [q] using (not_not.mpr hQm)
  have hfilterJ'q : (nf J').filter q = 0 := by
    apply mset_filter_none
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J' := underNum_dvd_absNorm_of_mem_nf hJ0' hQ
    have hQm : underNum Q ∣ m := by rwa [hJ'] at hQd
    simpa [q] using (not_not.mpr hQm)
  have hfilterKq : (nf K).filter q = nf K := by
    apply mset_filter_all
    intro Q hQ
    simpa [q] using (underNum_not_dvd_of_mem_nf hn hK hQ hcop)
  have hfilterK'q : (nf K').filter q = nf K' := by
    apply mset_filter_all
    intro Q hQ
    simpa [q] using (underNum_not_dvd_of_mem_nf hn hK' hQ hcop)
  have hfq : (nf J + nf K).filter q = (nf J' + nf K').filter q := by
    rw [hsum]
  rw [Multiset.filter_add, Multiset.filter_add] at hfq
  rw [hfilterJq, hfilterKq, hfilterJ'q, hfilterK'q] at hfq
  have hnfK : nf K = nf K' := by simpa using hfq
  have hKeeeq : K = K' := by
    calc
      K = (nf K).prod := (Ideal.prod_normalizedFactors_eq_self hK0).symm
      _ = (nf K').prod := by rw [hnfK]
      _ = K' := Ideal.prod_normalizedFactors_eq_self hK0'
  exact ⟨hJeq, hKeeeq⟩

/-- МУЛЬТИПЛИКАТИВНОСТЬ: gcd(m,n) = 1 ⟹ a_{m·n}(K19) = a_m·a_n -
число идеалов нормы m·n равно произведению чисел идеалов норм m и n. -/
theorem aK_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) : aK K19 (m * n) = aK K19 m * aK K19 n := by
  unfold aK
  classical
  let S₁ := {I : Ideal (𝓞 K19) // Ideal.absNorm I = m * n}
  let S₂ := {I : Ideal (𝓞 K19) // Ideal.absNorm I = m}
  let S₃ := {I : Ideal (𝓞 K19) // Ideal.absNorm I = n}
  let inv : (S₂ × S₃) → S₁ := fun p =>
    ⟨p.1.1 * p.2.1, by
      calc
        Ideal.absNorm (p.1.1 * p.2.1) = Ideal.absNorm p.1.1 * Ideal.absNorm p.2.1 := by
          rw [map_mul]
        _ = m * n := by rw [p.1.2, p.2.2]⟩
  let e : S₁ ≃ S₂ × S₃ :=
    { toFun := fun I => Classical.choose (mul_decomp hm hn hcop I.1 I.2)
      invFun := inv
      left_inv := by
        intro I
        apply Subtype.ext
        exact (Classical.choose_spec (mul_decomp hm hn hcop I.1 I.2))
      right_inv := by
        intro p
        have hNp : Ideal.absNorm (p.1.1 * p.2.1) = m * n := by
          calc
            Ideal.absNorm (p.1.1 * p.2.1) = Ideal.absNorm p.1.1 * Ideal.absNorm p.2.1 := by
              rw [map_mul]
            _ = m * n := by rw [p.1.2, p.2.2]
        let q := Classical.choose (mul_decomp hm hn hcop (p.1.1 * p.2.1) hNp)
        have hqmul : q.1.1 * q.2.1 = p.1.1 * p.2.1 := by
          simpa [q] using (Classical.choose_spec (mul_decomp hm hn hcop (p.1.1 * p.2.1) hNp))
        apply Prod.ext
        · apply Subtype.ext
          exact (ideal_eq_of_mul_eq hm hn hcop q.1.2 q.2.2 p.1.2 p.2.2 hqmul).1
        · apply Subtype.ext
          exact (ideal_eq_of_mul_eq hm hn hcop q.1.2 q.2.2 p.1.2 p.2.2 hqmul).2 }
  change Nat.card S₁ = Nat.card S₂ * Nat.card S₃
  calc
    Nat.card S₁ = Nat.card (S₂ × S₃) := Nat.card_congr e
    _ = Nat.card S₂ * Nat.card S₃ := by rw [Nat.card_prod]

end PowerCoeff19

/-- МУЛЬТИПЛИКАТИВНОСТЬ a_n (top-level алиас): a_{m·n} = a_m·a_n при
gcd(m,n) = 1 и m,n ≠ 0. -/
theorem aK_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    aK K19 (m * n) = aK K19 m * aK K19 n :=
  PowerCoeff19.aK_mul_of_coprime hm hn hcop

-- =====================================================================
-- §1. KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (K19, θ = omega19_int)
-- =====================================================================

/-- произведение линейных факторов: (X−Ca)(X−Cb) = X² − C(a+b)X + C(ab). -/
private lemma mul_X_sub_C_X_sub_C {F : Type*} [Field F] (a b : F) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- (каст) (2 : (ZMod p)[X]) = C (5 : ZMod p) -/
lemma five_num (p : ℕ) : (5 : (ZMod p)[X]) = C (5 : ZMod p) := by
  rw [show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by norm_num]
  rw [show (5 : (ZMod p)[X]) = ((5 : ℕ) : (ZMod p)[X]) by norm_num]
  exact (Polynomial.C_eq_natCast (R := ZMod p) (n := 5)).symm

/-- линейная часть: (−X + 2) степени 1 (для подсчёта natDegree/коэффициентов) -/
lemma lin_natDegree (p : ℕ) [Fact p.Prime] :
    (-X + C (5 : ZMod p) : (ZMod p)[X]).natDegree = 1 := by
  have hlin : (-X + C (5 : ZMod p) : (ZMod p)[X]) = -(X - C (5 : ZMod p)) := by ring
  rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

/-- p ∤ exponent ω7 = 1 для любого ПРОСТОГО p (условие применимости KD-биекции) -/
lemma exponent_theta_not_dvd (p : ℕ) [Fact p.Prime] :
    ¬ p ∣ RingOfIntegers.exponent (omega19_int : 𝓞 K19) := by
  rw [exponent_omega19_one]
  intro h
  have hp1 : p = 1 := Nat.dvd_one.mp h
  have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

/-- f7 mod p = X² − X + 2 как многочлен над ZMod p -/
def f19mod (p : ℕ) [Fact p.Prime] : (ZMod p)[X] := X ^ 2 - X + C (5 : ZMod p)

lemma f19mod_natDegree (p : ℕ) [Fact p.Prime] : (f19mod p).natDegree = 2 := by
  unfold f19mod
  have hdegX2 : (X ^ 2 : (ZMod p)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod p)))
  have hlin : (-X + C (5 : ZMod p) : (ZMod p)[X]) = -(X - C (5 : ZMod p)) := by ring
  rw [show X ^ 2 - X + C (5 : ZMod p) = (X ^ 2 : (ZMod p)[X]) + (-X + C (5 : ZMod p)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (5 : ZMod p) : (ZMod p)[X]))]
  · exact hdegX2
  · rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    rw [hdegX2]
    norm_num

lemma f19mod_monic (p : ℕ) [Fact p.Prime] : (f19mod p).Monic := by
  unfold Monic leadingCoeff
  rw [f19mod_natDegree p]
  have hrewrite : f19mod p = (X ^ 2 : (ZMod p)[X]) + (-X + C (5 : ZMod p)) := by
    unfold f19mod
    ring
  rw [hrewrite, Polynomial.coeff_add]
  have hX2 : ((X ^ 2 : (ZMod p)[X])).coeff 2 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hX2]
  have hlin0 : (-X + C (5 : ZMod p) : (ZMod p)[X]).coeff 2 = 0 := by
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lin_natDegree p]; norm_num)
  rw [hlin0]
  simp

lemma f19mod_ne_zero (p : ℕ) [Fact p.Prime] : f19mod p ≠ 0 := by
  intro h
  have hd : (f19mod p).natDegree = 0 := by simp [h]
  rw [f19mod_natDegree p] at hd
  norm_num at hd

/-- нет корней (в форме x²−x+2) ⟹ f7 mod p неприводим (deg 2 над полем) -/
lemma f19mod_irreducible_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) :
    Irreducible (f19mod p) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f19mod_natDegree p]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f19mod] using hx

/-- map minpoly ℤ ω19 = f19 mod p (числовая форма → C-форма) -/
lemma minpoly_map_eq_f19mod (p : ℕ) [Fact p.Prime] :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega19_int : 𝓞 K19)) = f19mod p := by
  unfold f19mod
  rw [minpolyZ_omega19, pZ19_map, five_num p]

/-- f19mod p ∈ monicFactorsMod ω7 p при отсутствии корней -/
lemma f19mod_mem_monicFactors (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) :
    f19mod p ∈ RingOfIntegers.monicFactorsMod (omega19_int : 𝓞 K19) p := by
  change f19mod p ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset
  rw [minpoly_map_eq_f19mod p]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (f19mod_ne_zero p)]
  exact ⟨f19mod_irreducible_of_no_root p hnroot, f19mod_monic p, dvd_rfl⟩

/-- простой идеал над (p) при отсутствии корней (единственный; KD) -/
def PinertKD (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19) (θ := omega19_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨f19mod p, f19mod_mem_monicFactors p hnroot⟩

/-- монический неприводимый Q ∈ normalizedFactors A, A неприводим монический ⟹ Q = A -/
private lemma monic_irred_eq_of_mem_normalizedFactors {F : Type} [Field F] [DecidableEq F]
    {A Q : F[X]} (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset)
    (hA : Irreducible A) (hAm : A.Monic) : Q = A := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors A :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F) hA.ne_zero).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  exact Polynomial.eq_of_monic_of_associated hQmon hAm
    (associated_of_dvd_dvd hQdvd (hQirr.dvd_symm hA hQdvd))

/-- классификация: любой монический фактор minpoly mod p (нет корней) равен f19mod p -/
lemma inert_classify {p : ℕ} [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset) :
    Q = f19mod p := by
  rw [minpoly_map_eq_f19mod p] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := f19mod p) hQ
    (f19mod_irreducible_of_no_root p hnroot) (f19mod_monic p)

/-- классификация: любой простой над (p) равен PinertKD (нет корней) -/
lemma primesOver_inert_eq (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) (P : Ideal (𝓞 K19))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19)) :
    P = (PinertKD p hnroot : Ideal (𝓞 K19)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19)
    (θ := omega19_int) (p := p) (exponent_theta_not_dvd p)
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = f19mod p := inert_classify hnroot hQm
  have hsub : P' = PinertKD p hnroot := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨f19mod p, f19mod_mem_monicFactors p hnroot⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = PinertKD p hnroot := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K19))) hsub

/-- инерция PinertKD = 2 (степень f19mod) -/
lemma PinertKD_inertia (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) :
    ((PinertKD p hnroot : Ideal (𝓞 K19)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K19) (θ := omega19_int) (p := p) (exponent_theta_not_dvd p)
    (Q := f19mod p) (f19mod_mem_monicFactors p hnroot)
  rw [f19mod_natDegree p] at h'
  simpa [PinertKD] using h'

/-- absNorm PinertKD = p² (инертный случай) -/
lemma PinertKD_norm (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) :
    Ideal.absNorm (PinertKD p hnroot : Ideal (𝓞 K19)) = p ^ 2 := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PinertKD p hnroot : Ideal (𝓞 K19)))]
  rw [PinertKD_inertia p hnroot]

/-- ζ-коэффициенты инертного p: zetaCoeff K19 (p^k) = (1+(−1)^k)/2 -/
theorem zetaCoeff_inert_pow_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (5 : ZMod p) = 0) (k : ℕ) :
    zetaCoeff K19 (p ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  PowerCoeff19.zetaCoeff_inert_pow (q := p)
    (P := (PinertKD p hnroot : Ideal (𝓞 K19))) (Fact.out : p.Prime)
    (PinertKD_norm p hnroot)
    (fun Q hQp hQl => primesOver_inert_eq p hnroot Q ⟨hQp, hQl⟩) k

-- ---------------------------------------------------------------------
-- §1b. РАСЩЕПЛЕНИЕ: корень x даёт РОВНО два простых идеала P⁺ = (p, ω−x),
-- P⁻ = (p, ω−(1−x)) над (p); оба нормы p (инерция 1).
-- ---------------------------------------------------------------------

/-- map minpoly ℤ ω7 = (X−Cx)(X−C(1−x)) при наличии корня x -/
lemma minpoly_map_eq_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega19_int : 𝓞 K19)) =
      (X - C x) * (X - C (1 - x)) := by
  rw [minpolyZ_omega19, pZ19_map, five_num p]
  exact f19_mod_splits hx

/-- (X−Cx) ∈ monicFactorsMod ω7 p при наличии корня x -/
lemma split_factorA_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omega19_int : 𝓞 K19) p := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (1 - x), rfl⟩⟩

/-- (X−C(1−x)) ∈ monicFactorsMod ω7 p при наличии корня x -/
lemma split_factorB_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    (X - C (1 - x)) ∈ RingOfIntegers.monicFactorsMod (omega19_int : 𝓞 K19) p := by
  change (X - C (1 - x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (1 - x), Polynomial.monic_X_sub_C (1 - x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- первый простой идеал над (p): отвечает фактору X−x -/
def PsplitA (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19) (θ := omega19_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй простой идеал над (p): отвечает фактору X−(1−x) -/
def PsplitB (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19) (θ := omega19_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨X - C (1 - x), split_factorB_mem hx⟩

/-- монический неприводимый Q | A·B ⟹ Q = A ∨ Q = B -/
private lemma monic_irred_mem_dvd {F : Type} [Field F] [DecidableEq F] {A B Q : F[X]}
    (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors (A * B)).toFinset)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hA : Irreducible A) (hB : Irreducible B)
    (hAm : A.Monic) (hBm : B.Monic) : Q = A ∨ Q = B := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors (A * B) :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F)
    (mul_ne_zero hA0 hB0)).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  have hQpri : Prime Q := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hQirr
  rcases hQpri.dvd_or_dvd hQdvd with hQA | hQB
  · left
    exact Polynomial.eq_of_monic_of_associated hQmon hAm
      (associated_of_dvd_dvd hQA (hQirr.dvd_symm hA hQA))
  · right
    exact Polynomial.eq_of_monic_of_associated hQmon hBm
      (associated_of_dvd_dvd hQB (hQirr.dvd_symm hB hQB))

/-- классификация: монический фактор minpoly mod p (корень x) равен X−x или X−(1−x) -/
lemma split_classify {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset) :
    Q = X - C x ∨ Q = X - C (1 - x) := by
  rw [minpoly_map_eq_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod p) (A := X - C x) (B := X - C (1 - x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (1 - x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (1 - x))

/-- классификация: любой простой над (p) равен PsplitA или PsplitB -/
lemma primesOver_split_eq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) (P : Ideal (𝓞 K19))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19)) :
    P = (PsplitA p hx : Ideal (𝓞 K19)) ∨ P = (PsplitB p hx : Ideal (𝓞 K19)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19)
    (θ := omega19_int) (p := p) (exponent_theta_not_dvd p)
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQclass : Q = X - C x ∨ Q = X - C (1 - x) := split_classify hx hQm
  rcases hQclass with hQa | hQb
  · left
    have hsub : P' = PsplitA p hx := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨X - C x, split_factorA_mem hx⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQa)
        _ = PsplitA p hx := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K19))) hsub
  · right
    have hsub : P' = PsplitB p hx := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨X - C (1 - x), split_factorB_mem hx⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = PsplitB p hx := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K19))) hsub

/-- инерция PsplitA = 1 -/
lemma PsplitA_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    ((PsplitA p hx : Ideal (𝓞 K19)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K19) (θ := omega19_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1 -/
lemma PsplitB_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    ((PsplitB p hx : Ideal (𝓞 K19)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K19) (θ := omega19_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C (1 - x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- absNorm PsplitA = p -/
lemma PsplitA_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    Ideal.absNorm (PsplitA p hx : Ideal (𝓞 K19)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitA p hx : Ideal (𝓞 K19)))]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = p -/
lemma PsplitB_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    Ideal.absNorm (PsplitB p hx : Ideal (𝓞 K19)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitB p hx : Ideal (𝓞 K19)))]
  rw [PsplitB_inertia hx]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ 1−x при p ≠ 19; разные факторы X−x, X−(1−x)) -/
lemma PsplitA_ne_PsplitB {p : ℕ} [Fact p.Prime] (hp19 : p ≠ 19) {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) :
    (PsplitA p hx : Ideal (𝓞 K19)) ≠ (PsplitB p hx : Ideal (𝓞 K19)) := by
  intro h
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K19)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19)
    (θ := omega19_int) (p := p) (exponent_theta_not_dvd p)
  have hEq : (e (PsplitA p hx : S)).1 = (e (PsplitB p hx : S)).1 := by
    have hS : (PsplitA p hx : S) = PsplitB p hx := by
      apply Subtype.ext
      exact h
    exact congrArg (fun x : S => (e x).1) hS
  have hfac : (X - C x : (ZMod p)[X]) = X - C (1 - x) := by
    simpa [PsplitA, PsplitB] using hEq
  have hcoeff := congrArg (fun q : (ZMod p)[X] => q.coeff 0) hfac
  have hxeq : x = 1 - x := by
    apply neg_injective
    simpa using hcoeff
  exact (root_ne_conj hp19 hx) hxeq

/-- расщепившееся p (корень x есть): a_{p^k} = k+1 -/
theorem aK_split_pow_of_root (p : ℕ) [Fact p.Prime] (hp19 : p ≠ 19) {x : ZMod p}
    (hx : x ^ 2 - x + (5 : ZMod p) = 0) (k : ℕ) : aK K19 (p ^ k) = k + 1 :=
  PowerCoeff19.aK_split_pow (q := p) (Fact.out : p.Prime)
    (A := (PsplitA p hx : Ideal (𝓞 K19)))
    (B := (PsplitB p hx : Ideal (𝓞 K19)))
    (PsplitA_norm hx) (PsplitB_norm hx) (PsplitA_ne_PsplitB hp19 hx)
    (PowerCoeff19.isPrime_of_primesOver (PsplitA p hx))
    (PowerCoeff19.isPrime_of_primesOver (PsplitB p hx))
    (fun Q hQp hQl => primesOver_split_eq hx Q ⟨hQp, hQl⟩) k

-- =====================================================================
-- §1c. РАЗВЕТВЛЕНИЕ q = 19: f19 mod 19 = (X−10)² (10²−10+5 = 95 ≡ 0 mod 19)
-- ⟹ РОВНО один простой P19KD над (19), норма 19 ⟹ a_{19^k} = 1 (χ₁₉(19) = 0).
-- =====================================================================

/-- q19a = X−10 ∈ (ZMod 19)[X] (двойной корень f19 mod 19) -/
abbrev q19a : (ZMod 19)[X] := X - C (10 : ZMod 19)

lemma q19a_natDegree : q19a.natDegree = 1 := by
  rw [q19a]
  exact Polynomial.natDegree_X_sub_C (10 : ZMod 19)

lemma q19a_monic : q19a.Monic := by
  rw [q19a]
  exact Polynomial.monic_X_sub_C (10 : ZMod 19)

lemma q19a_ne_zero : q19a ≠ 0 := q19a_monic.ne_zero

lemma q19a_irreducible : Irreducible (q19a : (ZMod 19)[X]) := by
  rw [q19a]
  exact Polynomial.irreducible_X_sub_C (10 : ZMod 19)

/-- pZ19 mod 19 = (X−10)² -/
lemma pZ19_mod19 : map (Int.castRingHom (ZMod 19)) pZ19 = q19a * q19a := by
  have hsum : (10 + 10 : ZMod 19) = 1 := by decide
  have hprod : (10 * 10 : ZMod 19) = 5 := by decide
  calc
    map (Int.castRingHom (ZMod 19)) pZ19 = (X ^ 2 - X + (5 : (ZMod 19)[X])) := by
            simpa [pZ19] using (pZ19_map 19)
    _ = X ^ 2 - X + C (5 : ZMod 19) := by
            exact congrArg (fun t : (ZMod 19)[X] => X ^ 2 - X + t) (five_num 19)
    _ = X ^ 2 - C (1 : ZMod 19) * X + C (5 : ZMod 19) := by
            simp
    _ = X ^ 2 - C (10 + 10 : ZMod 19) * X + C ((10 * 10 : ZMod 19)) := by
            rw [← hsum, ← hprod]
    _ = q19a * q19a := by
            rw [q19a]
            exact (mul_X_sub_C_X_sub_C (10 : ZMod 19) (10 : ZMod 19)).symm

/-- q19a ∈ monicFactorsMod ω19 19 -/
lemma q19a_mem_monicFactors : q19a ∈ RingOfIntegers.monicFactorsMod (omega19_int : 𝓞 K19) 19 := by
  change q19a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 19)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset
  rw [minpolyZ_omega19]
  rw [pZ19_mod19]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q19a_ne_zero q19a_ne_zero)]
  exact ⟨q19a_irreducible, q19a_monic, ⟨q19a, rfl⟩⟩

/-- простой идеал над (19) (Kummer–Dedekind; единственный, разветвлённый) -/
def P19KD : (Ideal.span ({(19 : ℤ)} : Set ℤ)).primesOver (𝓞 K19) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19) (θ := omega19_int) (p := 19)
    (exponent_theta_not_dvd 19)).symm ⟨q19a, q19a_mem_monicFactors⟩

/-- классификация: монический фактор minpoly mod 19 равен q19a -/
private lemma q19_classify {Q : (ZMod 19)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 19)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset) :
    Q = q19a := by
  rw [minpolyZ_omega19, pZ19_mod19] at hQ
  rcases monic_irred_mem_dvd (F := ZMod 19) (A := q19a) (B := q19a) hQ
    q19a_ne_zero q19a_ne_zero q19a_irreducible q19a_irreducible q19a_monic q19a_monic with
    h | h
  · exact h
  · exact h

/-- классификация: любой простой над (19) равен P19KD -/
lemma primesOver_nineteen_eq (P : Ideal (𝓞 K19))
    (hP : P ∈ (Ideal.span ({(19 : ℤ)} : Set ℤ)).primesOver (𝓞 K19)) :
    P = (P19KD : Ideal (𝓞 K19)) := by
  let S : Type := (Ideal.span ({(19 : ℤ)} : Set ℤ)).primesOver (𝓞 K19)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19)
    (θ := omega19_int) (p := 19) (exponent_theta_not_dvd 19)
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q19a := q19_classify hQm
  have hsub : P' = P19KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q19a, q19a_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P19KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K19))) hsub

/-- инерция P19KD равна 1 (степень q19a) -/
lemma P19KD_inertia : ((P19KD : Ideal (𝓞 K19)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K19) (θ := omega19_int) (p := 19) (exponent_theta_not_dvd 19)
    (Q := q19a) q19a_mem_monicFactors
  rw [q19a_natDegree] at h'
  simpa [P19KD] using h'

/-- absNorm P19KD = 19 -/
lemma P19KD_norm : Ideal.absNorm (P19KD : Ideal (𝓞 K19)) = 19 := by
  rw [← Ideal.pow_inertiaDeg (p := 19) (P := (P19KD : Ideal (𝓞 K19)))]
  rw [P19KD_inertia]
  norm_num

/-- a_{19^k}(K19) = 1 для всех k: 19 разветвлено, N(P19KD) = 19. -/
theorem aK_K19_nineteen_pow (k : ℕ) : aK K19 (19 ^ k) = 1 :=
  PowerCoeff19.aK_ramified_pow (q := 19) (P := (P19KD : Ideal (𝓞 K19))) (by norm_num)
    (by norm_num [P19KD_norm]) (fun Q hQp hQl => primesOver_nineteen_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 19: zetaCoeff K19 (19^k) = 1. -/
theorem zetaCoeff_K19_nineteen_pow (k : ℕ) : zetaCoeff K19 (19 ^ k) = (1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K19_nineteen_pow k]
  norm_num

-- =====================================================================
-- §2. ПРОСТЫЕ СТЕПЕНИ для ЛЮБОГО простого q:
-- zetaCoeff K19 (q^k) = Σ_{i=0}^k χ₁₉(q)^i  (W-D2, полное покрытие q)
-- =====================================================================

/-- (q : ZMod 19) ≠ 0 для простого q ≠ 19 -/
lemma zmod_ne_zero_of_prime_ne {q : ℕ} (hq : q.Prime) (hq19 : q ≠ 19) : (q : ZMod 19) ≠ 0 := by
  intro hz
  have hd : 19 ∣ q := (ZMod.natCast_eq_zero_iff q 19).mp hz
  have heq : q = 19 :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := 19) hq (by norm_num : 19 ≠ 1)).mp hd
  exact hq19 heq

/-- (2/19) = −1: 19 ≡ 3 (mod 8) ⟹ (2/19) = −1; критерий Эйлера:
2⁹ ≡ −1 (mod 19) (2⁹ = 512 = 19·27 − 1), 2 ≠ 0 в F₁₉. -/
lemma legendreSym_19_two : legendreSym 19 (2 : ℤ) = -1 := by
  have hc : ((legendreSym 19 (2 : ℤ) : ℤ) : ZMod 19) = (2 : ZMod 19) ^ (19 / 2) :=
    legendreSym.eq_pow (p := 19) (a := (2 : ℤ))
  have hpow : (2 : ZMod 19) ^ 9 = (-1 : ZMod 19) := by decide
  rw [show 19 / 2 = 9 by norm_num, hpow] at hc
  have hne : (2 : ZMod 19) ≠ 0 := by decide
  rcases legendreSym.eq_one_or_neg_one (p := 19) (a := (2 : ℤ)) hne with h1 | hm1
  · rw [h1] at hc
    norm_num at hc
    exact False.elim ((by decide : (1 : ZMod 19) ≠ (-1 : ZMod 19)) hc)
  · exact hm1

/-- q = 2 не может иметь χ(q) = 1: (2/19) = −1. -/
lemma two_not_χ_one (h : legendreSym 19 (2 : ℤ) = 1) : False := by
  have h2 := legendreSym_19_two
  rw [h2] at h
  norm_num at h

/-- у f19 = X²−X+5 нет корней mod 2 (f19 mod 2 = X²+X+1 неприводим над F₂:
x = 0: 5 ≡ 1 ≠ 0, x = 1: 1−1+5 = 5 ≡ 1 ≠ 0). -/
lemma no_root_mod_two : ¬ ∃ x : ZMod 2, x ^ 2 - x + (5 : ZMod 2) = 0 := by
  decide

/-- χ₁₉(19) = 0 (19 ≡ 0 mod 19; χ обнуляется на нуле). -/
lemma chiNat19_nineteen : chiNat 19 19 = (0 : ℂ) := by
  unfold chiNat
  rw [AnalyticL.chi_p_apply]
  have h0 : ((19 : ℕ) : ZMod 19) = 0 := by decide
  rw [h0]
  simp

/-- W-D2 для q = 19 (разветвлено, χ₁₉(19) = 0): a_{19^k} = 1+0+…+0 = 1. -/
theorem localPowerCoeffGoal_K19_nineteen (_hq : Nat.Prime 19) (k : ℕ) :
    zetaCoeff K19 (19 ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 19 19) ^ i := by
  rw [zetaCoeff_K19_nineteen_pow]
  rw [chiNat19_nineteen]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp

/-- ГЛАВНАЯ ЛЕММА ПРОСТЫХ СТЕПЕНЕЙ: для любого простого q и любого k,
zetaCoeff K19 (q^k) = Σ_{i ≤ k} χ₁₉(q)^i (разбор: q=19 разветвлено;
χ(q)=1: расщепление (q≠2: (2/19) = −1 — мост QR: корень есть);
χ(q)=−1: инерция (q=2 — прямое вычисление; q≠2 — мост QR: корней нет);
дихотомия `legendreSym.eq_one_or_neg_one`). -/
theorem localPowerCoeff_general (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K19 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 19 q) ^ i := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq19 : q = 19
  · subst q
    exact localPowerCoeffGoal_K19_nineteen hq k
  · have hzn : (q : ZMod 19) ≠ 0 := zmod_ne_zero_of_prime_ne hq hq19
    rcases legendreSym.eq_one_or_neg_one (p := 19) (a := (q : ℤ)) hzn with hχ1 | hχm1
    · -- χ(q) = 1: q расщепляется (q ≠ 2: (2/19) = −1; мост QR:
        -- корень существует ⟹ a_{q^k} = k+1)
      have hq2 : q ≠ 2 := by
        intro h2
        subst q
        exact two_not_χ_one hχ1
      have hroot : ∃ x : ZMod q, x ^ 2 - x + (5 : ZMod q) = 0 :=
        (f19_root_iff_legendreSym_19 (p := q) hq2 hq19).mpr hχ1
      have hχ : chiNat 19 q = (1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 19) (a := q), hχ1]
        norm_num
      have hL : zetaCoeff K19 (q ^ k) = (k + 1 : ℂ) := by
        rcases hroot with ⟨x, hx⟩
        unfold zetaCoeff
        rw [aK_split_pow_of_root q hq19 hx k]
        norm_num
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 19 q) ^ i) = (k + 1 : ℂ) := by
        rw [hχ]
        simp
      exact hL.trans hR.symm
    · -- χ(q) = −1: q инертно (корней нет: q = 2 — прямо (f19 mod 2
        -- неприводим), q ≠ 2 — мост QR)
      have hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (5 : ZMod q) = 0 := by
        by_cases hq2 : q = 2
        · subst q
          exact no_root_mod_two
        · exact not_root_of_legendreSym_19_neg_one (p := q) hq2 hq19 hχm1
      have hχ : chiNat 19 q = (-1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 19) (a := q), hχm1]
        norm_num
      have hL : zetaCoeff K19 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
        zetaCoeff_inert_pow_of_no_root q hnroot k
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 19 q) ^ i) = (1 + (-1 : ℂ) ^ k) / 2 := by
        rw [hχ]
        exact AnalyticFactor.sum_negOne_pow_range k
      exact hL.trans hR.symm

/-- простые степени: zetaCoeff K19 (q^k) = Σ_{d | q^k} χ₁₉(d) -/
theorem primePow_identity (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K19 (q ^ k) = ∑ d ∈ (q ^ k).divisors, chiNat 19 d := by
  rw [localPowerCoeff_general q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (AnalyticFactor.chiNat_pow 19 q i).symm

-- =====================================================================
-- §3. СБОРКА: ∀ n ≠ 0: a_n(K19) = Σ_{d | n} χ₁₉(d)  (coeffIdentityK19)
-- =====================================================================
--
-- (i) сумма по делителям мультипликативна по взаимно простым m, n:
--     (1⍟χ)(m·n) = (1⍟χ)(m)·(1⍟χ)(n), через биекцию делителей
--     `Nat.Coprime.divisors_mul` (произведения попарно однозначны);
--     χ₁₉ мультипликативен: χ₁₉ = (·/19) — гомоморфизм (ZMod 19 → ℂ).
-- (ii) индукция по n: n = q^e·m, где q | n — простое, e = n.factorization q,
--     m = n / q^e (тогда q^e | n по `Prime.pow_dvd_iff_le_factorization`,
--     gcd(q^e, m) = 1 по `factorization_mul`+`coprime_iff_not_dvd`,
--     m < n по `Nat.div_lt_self`); левая часть: `aK_mul` +
--     `primePow_identity`; правая: (i) + `primePow_identity`.

/-- χ_p мультипликативен (χ_p — гомоморфизм моноидов ZMod p → ℂ; любой p). -/
private lemma chiNat_mul_general (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    chiNat p (m * n) = chiNat p m * chiNat p n := by
  unfold chiNat
  rw [Nat.cast_mul]
  exact map_mul (AnalyticL.chi_p p) (m : ZMod p) (n : ZMod p)

/-- χ₁₉(m·n) = χ₁₉(m)·χ₁₉(n) (χ₁₉ = (·/19)). -/
lemma chiNat19_mul (m n : ℕ) : chiNat 19 (m * n) = chiNat 19 m * chiNat 19 n :=
  chiNat_mul_general 19 m n

/-- Σ_{d | 1} χ₁₉(d) = 1 (правые части при n = 1). -/
lemma divisorSumChiNat19_one : ∑ d ∈ (1 : ℕ).divisors, chiNat 19 d = (1 : ℂ) := by
  simp [chiNat]

/-- мультипликативность суммы по делителям χ₁₉: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) (через
`Nat.Coprime.divisors_mul`: делители m·n = попарные произведения делителей m и n). -/
lemma divisorSumChi_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chiNat 19 d) =
      (∑ d ∈ m.divisors, chiNat 19 d) * (∑ d ∈ n.divisors, chiNat 19 d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 19 (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chiNat 19 d) * (∑ d ∈ n.divisors, chiNat 19 d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 19 (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chiNat 19 (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun p : ℕ × ℕ => chiNat 19 (p.1 * p.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chiNat 19 (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chiNat 19 a) * (∑ b ∈ n.divisors, chiNat 19 b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chiNat19_mul a b

/-- КОЭФФИЦИЕНТНАЯ ЛЕММА (цель W-D2/E-A): a_n(ζ_K19) = Σ_{d | n} χ₁₉(d) для n ≠ 0. -/
def coeffIdentityK19 : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K19 n = ∑ d ∈ n.divisors, chiNat 19 d

/-- вариант в форме свёртки Дирихле (равносилен `coeffIdentityK19`). -/
def coeffIdentityK19_conv : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K19 n = dirichletConv 19 n

/-- равносильность двух формулировок коэффициентной леммы
(`dirichletConv_eq_divisorSum`: свёртка 1⍟χ — в точности сумма по делителям). -/
lemma coeffIdentityK19_iff_conv : coeffIdentityK19 ↔ coeffIdentityK19_conv := by
  unfold coeffIdentityK19 coeffIdentityK19_conv
  constructor
  · intro h n hn
    rw [dirichletConv_eq_divisorSum (p := 19) n]
    exact h hn
  · intro h n hn
    rw [← dirichletConv_eq_divisorSum (p := 19) n]
    exact h hn

/-- индукционный шаг сборки (сильная индукция по n) -/
private theorem coeffIdentity_ind : ∀ n : ℕ, n ≠ 0 →
    zetaCoeff K19 n = ∑ d ∈ n.divisors, chiNat 19 d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [AnalyticFactor.zetaCoeff_one (K := K19)]
        exact divisorSumChiNat19_one.symm
      · -- n > 1: q | n простое, e = n.factorization q, m = n/q^e, n = m·q^e
        rcases Nat.exists_prime_and_dvd hn1 with ⟨q, hq, hqdvd⟩
        haveI : Fact q.Prime := ⟨hq⟩
        let e := n.factorization q
        let m := n / q ^ e
        have hqe_dvd : q ^ e ∣ n := by
          dsimp [e]
          exact (hq.pow_dvd_iff_le_factorization hn).2 le_rfl
        have hnm : m * q ^ e = n := by
          dsimp [m]
          exact Nat.div_mul_cancel hqe_dvd
        have hepos : 0 < e := by
          have h1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn).mp hqdvd
          dsimp [e]
          omega
        have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
        have hm0 : m ≠ 0 := by
          intro hmz
          apply hn
          rw [← hnm]
          simp [hmz]
        have hqnm : ¬ q ∣ m := by
          intro hqm
          have hmfac1 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization hm0).mp hqm
          have hfacn : n.factorization q = m.factorization q + e := by
            rw [← hnm]
            rw [Nat.factorization_mul hm0 hqe0]
            rw [Finsupp.add_apply, Nat.factorization_pow_self hq]
          have hcon : e = m.factorization q + e := by
            simpa [e] using hfacn
          omega
        have hqcm : Nat.Coprime q m := (hq.coprime_iff_not_dvd).mpr hqnm
        have hcop : Nat.Coprime (q ^ e) m :=
          (Nat.coprime_pow_left_iff (n := e) hepos q m).mpr hqcm
        have hqe1 : 1 < q ^ e := by
          have hq1 : 1 ≤ q := Nat.Prime.one_le hq
          have hpow1 : q ^ 1 ≤ q ^ e := pow_le_pow_right' hq1 hepos
          have hqgt1 : 1 < q := lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)
          have hqege : q ≤ q ^ e := by simpa using hpow1
          exact lt_of_lt_of_le hqgt1 hqege
        have hmlt : m < n := by
          dsimp [m]
          exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) hqe1
        calc
          zetaCoeff K19 n = ((aK K19 (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK K19 m * aK K19 (q ^ e) : ℕ) : ℂ) := by
            rw [aK_mul hm0 hqe0 hcop.symm]
          _ = ((aK K19 m : ℂ) * (aK K19 (q ^ e) : ℂ)) := by
            norm_num
          _ = zetaCoeff K19 m * zetaCoeff K19 (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chiNat 19 d) * (∑ d ∈ (q ^ e).divisors, chiNat 19 d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chiNat 19 d := by
            exact (divisorSumChi_mul (m := m) (n := q ^ e) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chiNat 19 d := by
            rw [hnm]

/-- ФИНАЛЬНАЯ ЦЕЛЬ W-D2: полное коэффициентное тождество для K19:
для ВСЕХ n ≠ 0 число a_n(K19) целых идеалов нормы n равно Σ_{d | n} χ₁₉(d). -/
theorem coeffIdentityK19_proved : coeffIdentityK19 := by
  unfold coeffIdentityK19
  intro n hn
  exact coeffIdentity_ind n hn

-- =====================================================================
-- §4. ИТОГ-ТЕОРЕМЫ: ζ_K19 = ζ·L(χ₁₉) (Re s > 1) и L(1,χ₁₉) = π/√19
-- =====================================================================

set_option maxHeartbeats 800000 in
/-- ζ_K19 = ζ·L(χ₁₉) на Re s > 1 из коэффициентной леммы (форма Σ_{d|n}). -/
theorem zetaK19_factor_of_coeffIdentity (h : coeffIdentityK19) {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s := by
  exact dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff (p := 19) (K := K19)
    (coeffIdentityK19_iff_conv.mp h) hs

/-- ζ_K19 = ζ·L(χ₁₉) на Re s > 1 БЕЗУСЛОВНО (сборка коэффициентного
тождества: `dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`). -/
theorem zetaK19_unconditional {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K19 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 19) s :=
  zetaK19_factor_of_coeffIdentity coeffIdentityK19_proved hs

-- (Специальное значение L(1,χ₁₉) = π/√19 БЕЗУСЛОВНО — см. analytic_ed7_11_19.lean §19a)

end CoeffIdentity19Final
