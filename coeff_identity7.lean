import coeff_identity_final
import witness_p7
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# coeff_identity7.lean — ФИНАЛЬНАЯ СБОРКА coefficient identity для K7
(namespace `CoeffIdentity7`; машина res-K7c; mathlib @5aedf732; метод M3G:
повтор coeff_identity_final.lean (K11) / coeff_identity23_final.lean (K23))

ЦЕЛЬ (закрывается в конце файла):
  `theorem coeffIdentityK7_proved : coeffIdentityK7`
т.е. для ВСЕХ n ≠ 0: a_n(K7) = Σ_{d | n} χ₇(d)  (a_n — число целых идеалов
нормы n в 𝓞 K7; χ₇ = квадратичный характер mod 7: χ₇(q) = (q/7) для q ≠ 7,
χ₇(7) = 0). Поле K7 = WitnessP7.K7 = ℚ[X]/(X²−X+2) ≅ ℚ(√−7), ω7 = (1+√−7)/2,
f7 = X²−X+2, discr K7 = −7 (WitnessP7.discr_neg_seven); classNumber K7 = 1
(WitnessP7.witness7_classNumber_one).

Отличия от K23 (что меняется):
  * константа полинома 6 → 2 (f7 = X²−X+2);
  * простое 23 → 7; дискриминант −23 → −7;
  * разветвлённый корень 12 → 4 (mod 7: X²−X+2 = (X−4)²);
  * (7/2) = 3 (вместо (23/2) = 11) в квадратичной взаимности
    (−7/p) = χ₄(p)·(−1)^{3·(p/2)}·(p/7), и χ₄(p)·(−1)^{3(p/2)} = 1 (4 чётно);
  * q = 2 расщепляется в K7 (χ₇(2) = (2/7) = +1: 2 = 3² mod 7), как в K23,
    в отличие от K11 (где 2 инертен);
  * q = 7 разветвлён (единственный простой P7KD = (7, ω−4), N = 7): a_{7^k} = 1.

Структура (зеркало coeff_identity23_final.lean, адаптировано под K7):
  §0.  КВАДРАТИЧНО-ВЗАИМНОСТНЫЙ МОСТ для произвольного простого p:
       корень f7 = X²−X+2 mod p ⟺ (p/7) = 1 (p ≠ 2,7): (2x−1)² = 4(x²−x)+1 = −7;
  §0b. K7-инфраструктура: minpoly ℤ ω7 = X²−X+2, exponent = 1 (𝓞 K7 = ℤ[ω7]);
  §0c. общие хелперы (isPrime/mem_primesOver/card-счёт) для 𝓞 K7;
  §0d. PowerCoeff7: UFD-мультимножественные инструменты для 𝓞 K7 (порт
       AnalyticCoeff23.PowerCoeff23: инерция/разветвление/расщепление/мультипликативность);
  §1.  KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (Kummer–Dedekind для
       K7/θ = omega_int): инерция (один P нормы p²: a_{p^k} = (1+(−1)^k)/2,
       a_p = 0), расщепление (корень x, p ≠ 7: ровно два P⁺/P⁻ нормы p:
       a_{p^k} = k+1; корень x = 1−x лишь при p = 7 — разветвление);
  §1r. РАЗВЕТВЛЁННЫЙ q = 7: P7KD = (X−4)-идеал, N(P7KD) = 7, a_{7^k} = 1;
  §2.  ПРОСТЫЕ СТЕПЕНИ для ЛЮБОГО простого q: zetaCoeff K7 (q^k) = Σ_{i=0}^k χ₇(q)^i
       (q = 7: разветвлено, χ = 0; χ(q) = 1: расщепление (q = 2 — прямо: χ₇(2) = 1;
       q ≠ 2 — QR-мост); χ(q) = −1: инерция (q ≠ 2 автоматически, т.к. (2/7) = 1));
  §3.  СБОРКА: индукция по n (мультипликативность a_n: PowerCoeff7.aK_mul_of_coprime;
       сумма по делителям χ₇ мультипликативна: χ₇ — гомоморфизм);
  §4.  ИТОГ: coeffIdentityK7_proved : coeffIdentityK7 и (безусловно)
       ζ_K7(s) = ζ(s)·L(s,χ₇) при Re s > 1 (общая сборка
       `AnalyticFactor.dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`,
       p = 7, K = K7).

0 sorry/axiom/admit/unsafe; компиляция: LEAN_PATH=... lake env lean -R .
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticFactor WitnessP7

namespace CoeffIdentity7

-- =====================================================================
-- §0. КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: корень f7 mod p ⟺ (p/7) = 1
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

/-- (−7 : ZMod p) ≠ 0 для простого p ≠ 7 -/
lemma neg_seven_ne_zero {p : ℕ} [Fact p.Prime] (hp7 : p ≠ 7) :
    ((-7 : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ (-7 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-7) p).mp hz
  have hd' : (p : ℤ) ∣ (7 : ℤ) := (Int.dvd_neg.mp hd)
  have hdn : p ∣ 7 := Int.natCast_dvd_natCast.mp hd'
  have hpeq : 7 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 7) (a := p) (by norm_num : Nat.Prime 7) hp1).mp hdn
  exact hp7 hpeq.symm

/-- x² − x + 2 = 0 ⟹ x² = x − 2 (в любом кольце) -/
lemma sq_eq_sub_two {R : Type*} [Ring R] {x : R} (hx : x ^ 2 - x + (2 : R) = 0) :
    x ^ 2 = x - (2 : R) := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + (2 : R) = (x ^ 2 - x + (2 : R)) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- корень f7 → −7 квадрат: c := 2x−1, (2x−1)² = 4(x²−x)+1 = −8+1 = −7. -/
lemma root_f7_imp_neg_seven_sq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    ∃ c : ZMod p, c ^ 2 = (-7 : ZMod p) := by
  refine ⟨2 * x - 1, ?_⟩
  calc
    (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
    _ = 4 * (x - 2) - 4 * x + 1 := by rw [sq_eq_sub_two hx]
    _ = (-7 : ZMod p) := by ring

/-- −7 квадрат → корень f7: x := (1+c)/2 (нужно p ≠ 2 для 2⁻¹). -/
lemma neg_seven_sq_imp_root_f7 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ^ 2 = (-7 : ZMod p)) :
    ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0 := by
  let x : ZMod p := (1 + c) * (2 : ZMod p)⁻¹
  refine ⟨x, ?_⟩
  have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero hp2)
  have h2x : 2 * x - 1 = c := by
    dsimp [x]
    calc
      2 * ((1 + c) * (2 : ZMod p)⁻¹) - 1 = (1 + c) * (2 * (2 : ZMod p)⁻¹) - 1 := by ring
      _ = (1 + c) * 1 - 1 := by rw [h2i]
      _ = c := by ring
  have hmain : (4 : ZMod p) * (x ^ 2 - x + (2 : ZMod p)) = 0 := by
    calc
      (4 : ZMod p) * (x ^ 2 - x + (2 : ZMod p)) = (2 * x - 1) ^ 2 + (7 : ZMod p) := by ring
      _ = c ^ 2 + (7 : ZMod p) := by rw [h2x]
      _ = 0 := by
        rw [hc]
        ring
  exact (mul_eq_zero.mp hmain).resolve_left (four_ne_zero hp2)

/-- (1) корень f7 mod p ⟺ −7 — квадрат в ZMod p (p ≠ 2). -/
theorem f7_root_iff_neg_seven_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-7 : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    exact root_f7_imp_neg_seven_sq hx
  · rintro ⟨c, hc⟩
    exact neg_seven_sq_imp_root_f7 hp2 hc

/-- второй корень f7: если x — корень, то и 1−x (сумма корней = 1). -/
lemma f7_second_root {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    (1 - x) ^ 2 - (1 - x) + (2 : ZMod p) = 0 := by
  calc
    (1 - x) ^ 2 - (1 - x) + (2 : ZMod p) = x ^ 2 - x + (2 : ZMod p) := by ring
    _ = 0 := hx

/-- корень x не совпадает с 1−x при p ≠ 7 (иначе 2x = 1, и c = 2x−1 = 0,
но корень даёт c² = −7, т.е. 0 = −7 и p | 7). -/
lemma root_ne_conj {p : ℕ} [Fact p.Prime] (hp7 : p ≠ 7) {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) : x ≠ 1 - x := by
  intro h
  have h2x : 2 * x = 1 := by
    calc
      2 * x = x + x := by ring
      _ = x + (1 - x) := by rw [← h]
      _ = 1 := by ring
  have hsq : (2 * x - 1) ^ 2 = (-7 : ZMod p) := by
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - 2) - 4 * x + 1 := by rw [sq_eq_sub_two hx]
      _ = (-7 : ZMod p) := by ring
  have h2x1 : 2 * x - 1 = 0 := by rw [h2x]; ring
  have h0 : (0 : ZMod p) = (-7 : ZMod p) := by
    calc
      (0 : ZMod p) = (2 * x - 1) ^ 2 := by rw [h2x1]; ring
      _ = (-7 : ZMod p) := hsq
  have h7 : (7 : ZMod p) = 0 := by
    calc
      (7 : ZMod p) = (0 : ZMod p) + (7 : ZMod p) := by simp
      _ = (-7 : ZMod p) + (7 : ZMod p) := by rw [h0]
      _ = 0 := by ring
  have hdn : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h7
  have hpeq : 7 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 7) (a := p) (by norm_num : Nat.Prime 7) hp1).mp hdn
  exact hp7 hpeq.symm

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

/-- (2) −7 — квадрат в ZMod p ⟺ (−7/p) = 1 (p ≠ 7). -/
theorem neg_seven_sq_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp7 : p ≠ 7) :
    (∃ c : ZMod p, c ^ 2 = (-7 : ZMod p)) ↔ legendreSym p (-7) = 1 := by
  have hcast : (-7 : ZMod p) = ((-7 : ℤ) : ZMod p) := by norm_num
  have h1 : (∃ c : ZMod p, c ^ 2 = ((-7 : ℤ) : ZMod p)) ↔ legendreSym p (-7) = 1 := by
    exact (isSquare_iff_sq_eq (p := p) (-7)).symm.trans
      (legendreSym.eq_one_iff p (neg_seven_ne_zero hp7)).symm
  rw [hcast]
  exact h1

/-- χ₄(p)·(−1)^{3·(p/2)} = 1 для простого p ≠ 2: χ₄(p) = (−1)^{(p/2)} и
χ₄(p)·χ₄(p)^{3} = χ₄(p)^{4} = ((−1)⁴)^{(p/2)} = 1 (4 — чётно;
для K23 было 11·(p/2) с 12 = 2·(23−1)/2·…, здесь 3 = (7−1)/2·… и 4 — чётно). -/
private lemma chi4_mul_neg_one_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ZMod.χ₄ p * (-1 : ℤ) ^ (3 * (p / 2)) = 1 := by
  have hmod2 : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).mpr hp2
  have hχ : ZMod.χ₄ p = (-1 : ℤ) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hmod2
  rw [hχ]
  rw [← pow_add (a := (-1 : ℤ)) (m := p / 2) (n := 3 * (p / 2))]
  rw [show (p / 2) + 3 * (p / 2) = 4 * (p / 2) by omega]
  rw [pow_mul (a := (-1 : ℤ)) (m := 4) (n := p / 2)]
  have h4 : (-1 : ℤ) ^ 4 = 1 := by norm_num
  rw [h4]
  simp

/-- (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: (−7/p) = (p/7) для простого p ≠ 2.
Цепочка: (−7/p) = (−1/p)·(7/p) (мультипликативность), (−1/p) = χ₄(p),
(7/p) = (−1)^{(7/2)·(p/2)}·(p/7) = (−1)^{3·(p/2)}·(p/7) (QR в mathlib),
и χ₄(p)·(−1)^{3·(p/2)} = 1 (chi4_mul_neg_one_pow: 4 чётно). -/
theorem legendreSym_neg_seven_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-7) = legendreSym 7 (p : ℤ) := by
  have hneg7 : (-7 : ℤ) = (-1) * ((7 : ℕ) : ℤ) := by norm_num
  have hmul := legendreSym.mul p (-1) ((7 : ℕ) : ℤ)
  calc
    legendreSym p (-7) = legendreSym p ((-1) * ((7 : ℕ) : ℤ)) := by rw [hneg7]
    _ = legendreSym p (-1) * legendreSym p ((7 : ℕ) : ℤ) := hmul
    _ = ZMod.χ₄ p * legendreSym p ((7 : ℕ) : ℤ) := by
      rw [legendreSym.at_neg_one hp2]
    _ = ZMod.χ₄ p * ((-1 : ℤ) ^ (7 / 2 * (p / 2)) * legendreSym 7 (p : ℤ)) := by
      rw [legendreSym.quadratic_reciprocity' (p := 7) (q := p) (by norm_num : 7 ≠ 2) hp2]
    _ = legendreSym 7 (p : ℤ) := by
      have hpre : ZMod.χ₄ p * (-1 : ℤ) ^ (3 * (p / 2)) = 1 := chi4_mul_neg_one_pow p hp2
      rw [← mul_assoc]
      rw [show (7 : ℕ) / 2 = 3 by norm_num]
      rw [hpre]
      simp

/-- (4) ГЛАВНЫЙ МОСТ: f7 имеет корень в ZMod p ⟺ (p/7) = 1 (p ≠ 2, 7). -/
theorem f7_root_iff_legendreSym_7 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    (∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) ↔ legendreSym 7 (p : ℤ) = 1 := by
  calc
    (∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-7 : ZMod p) :=
      f7_root_iff_neg_seven_sq hp2
    _ ↔ legendreSym p (-7) = 1 := neg_seven_sq_iff_legendreSym hp7
    _ ↔ legendreSym 7 (p : ℤ) = 1 := by
      rw [legendreSym_neg_seven_eq hp2]

/-- следствие: (p/7) = −1 ⟹ у f7 mod p нет корней (p инертно в K7). -/
theorem not_root_of_legendreSym_7_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp7 : p ≠ 7) (h : legendreSym 7 (p : ℤ) = -1) :
    ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0 := by
  intro hr
  have h1 := (f7_root_iff_legendreSym_7 hp2 hp7).mp hr
  rw [h1] at h
  norm_num at h

/-- корень x даёт разложение f7 mod p = (X − x)(X − (1−x)). -/
lemma f7_mod_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    (X : (ZMod p)[X]) ^ 2 - X + C (2 : ZMod p) = (X - C x) * (X - C (1 - x)) := by
  have hsum : x + (1 - x) = (1 : ZMod p) := by ring
  have hprod : x * (1 - x) = (2 : ZMod p) := by
    calc
      x * (1 - x) = x - x ^ 2 := by ring
      _ = x - (x - 2) := by rw [sq_eq_sub_two hx]
      _ = (2 : ZMod p) := by ring
  have hmain : (X - C x) * (X - C (1 - x))
      = (X : (ZMod p)[X]) ^ 2 - X + C (2 : ZMod p) := by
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
      _ = (X : (ZMod p)[X]) ^ 2 - X + C (2 : ZMod p) := by
            rw [hsum, hprod, Polynomial.C_1]
            simp
  exact hmain.symm

-- =====================================================================
-- =====================================================================
-- §0b. K7-ИНФРАСТРУКТУРА: pZ7 = X²−X+2 = minpoly ℤ omega_int, exponent = 1
--      (порт analytic_coeff §0 из K11-версии: K7 = WitnessP7.K7)
-- =====================================================================

/-- pZ7 = X²−X+2 : минимальный многочлен omega_int над ℤ -/
abbrev pZ7 : ℤ[X] := X ^ 2 - X + (2 : ℤ[X])

lemma pZ7_natDegree : pZ7.natDegree = 2 := by
  unfold pZ7
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (2 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (2 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (2 : ℤ[X]) = X ^ 2 + (-X + (2 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (2 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ7_monic : pZ7.Monic := by
  unfold Monic leadingCoeff
  rw [pZ7_natDegree]
  norm_num [pZ7, coeff_X_pow, coeff_X, coeff_C]

lemma pZ7_ne_zero : pZ7 ≠ 0 := pZ7_monic.ne_zero

/-- aeval θ pZ7 = 0 в кольце целых -/
lemma aeval_theta_pZ7 : Polynomial.aeval (omega_int : 𝓞 K7) pZ7 = 0 := by
  have hsub : (omega_int : 𝓞 K7) ^ 2 - omega_int + (2 : 𝓞 K7) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega_sq_sub
  simpa [pZ7, Polynomial.aeval_def] using hsub

/-- θ = omega_int цел над ℤ -/
lemma isIntegral_theta7 : IsIntegral ℤ (omega_int : 𝓞 K7) := by
  exact ⟨pZ7, pZ7_monic, aeval_theta_pZ7⟩

/-- minpoly ℤ omega_int = pZ7 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega7 : minpoly ℤ (omega_int : 𝓞 K7) = pZ7 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K7) ℚ K7
    (s := omega_int) isIntegral_theta7
  have hmap : (minpoly ℤ (omega_int : 𝓞 K7)).map (algebraMap ℤ ℚ) = f7 := by
    simpa [minpoly_omega] using hfl.symm
  have hpZmap : pZ7.map (algebraMap ℤ ℚ) = f7 := by
    simp [pZ7, f7]
  have hmapeq : (minpoly ℤ (omega_int : 𝓞 K7)).map (algebraMap ℤ ℚ) =
      pZ7.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega_int : 𝓞 K7)).map (algebraMap ℤ ℚ) = f7 := hmap
      _ = pZ7.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- каст ℤ → ℚ инъективен как кольцо -/
lemma alg_rat_int7 (z : ℤ) : algebraMap ℚ K7 (z : ℚ) = (z : K7) := by
  have hT : (algebraMap ℚ K7).comp (algebraMap ℤ ℚ) = algebraMap ℤ K7 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K7) : K7) = (k : K7) -/
lemma coe_intCast_ringOfIntegers7 (k : ℤ) : ((k : 𝓞 K7) : K7) = (k : K7) := by
  rfl

/-- int_elem k = (k : 𝓞 K7) -/
lemma int_elem_eq_intCast7 (k : ℤ) : int_elem k = (k : 𝓞 K7) := by
  apply Subtype.ext
  change algebraMap ℚ K7 (k : ℚ) = ((k : 𝓞 K7) : K7)
  rw [coe_intCast_ringOfIntegers7]
  exact alg_rat_int7 k

/-- представление целого в 𝓞-терминах: x0 = int_elem a + int_elem b · omega_int -/
lemma integral_basis7_internal (x0 : 𝓞 K7) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega_int := by
  rcases integral_basis x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K7) = (int_elem a : K7) + (int_elem b : K7) * omega
  rw [hx]
  simp

/-- ℤ[omega_int] = ⊤ -/
lemma adjoinZ_top_theta7 : Algebra.adjoin ℤ ({omega_int} : Set (𝓞 K7)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis7_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K7) := Algebra.adjoin ℤ ({omega_int} : Set (𝓞 K7))
  have hSt : omega_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega_int)
  have hScalar (k : ℤ) : (k : 𝓞 K7) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast7 a, int_elem_eq_intCast7 b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω7 = 1 (𝓞 K7 = ℤ[omega_int]: (1, ω) — ℤ-базис, WitnessP7) -/
lemma exponent_omega7_one : RingOfIntegers.exponent (omega_int : 𝓞 K7) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega_int)).mpr adjoinZ_top_theta7

/-- 7 ∤ exponent ω7 (условие применимости KD-биекции для p = 7) -/
lemma hp7_not_dvd : ¬ (7 : ℕ) ∣ RingOfIntegers.exponent (omega_int : 𝓞 K7) := by
  rw [exponent_omega7_one]
  norm_num

-- =====================================================================
-- §0c. Общие вспомогательные леммы для 𝓞 K7 (подсчёт, классификация)
-- =====================================================================

/-- идеал нормы q (q простое) прост -/
lemma isPrime_of_absNorm_prime (I : Ideal (𝓞 K7)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) : I.IsPrime := by
  refine Ideal.isPrime_of_irreducible_absNorm (I := I) ?_
  rw [hI]
  exact hq

/-- идеал нормы q (q простое) лежит над (q) -/
lemma mem_primesOver_of_absNorm_prime (I : Ideal (𝓞 K7)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) :
    I ∈ (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K7) := by
  refine ⟨isPrime_of_absNorm_prime I hq hI, ?_⟩
  have hqprime : (Ideal.absNorm I).Prime := by rwa [hI]
  have hspan : Ideal.span ({(Ideal.absNorm I : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K7)) :=
    Ideal.span_singleton_absNorm hqprime
  refine ⟨?_⟩
  change Ideal.span ({(q : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K7))
  simpa [hI] using hspan

/-- Nat.card α = 2, если α имеет ровно два различных элемента, покрывающих всё. -/
lemma card_two_of_pair {α : Type*} {x y : α} (hxy : x ≠ y) (hcover : ∀ z : α, z = x ∨ z = y) :
    Nat.card α = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨x, y, hxy, ?_⟩
  ext z
  simp [hcover z]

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

/-- произведение линейных факторов: (X−Ca)(X−Cb) = X² − C(a+b)X + C(ab). -/
lemma mul_X_sub_C_X_sub_C {F : Type*} [Field F] (a b : F) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- IsPrime-свидетель для простого идеала над q из KD-классификации -/
lemma isPrime_of_primesOver {q : ℕ} (Q : (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K7)) :
    (Q : Ideal (𝓞 K7)).IsPrime := Q.2.1

-- =====================================================================
-- §0d. PowerCoeff7: UFD-мультимножественные хелперы для 𝓞 K7 (порт
--      AnalyticCoeff23.PowerCoeff23 из analytic_coeff23.lean; 𝓞 K23 -> 𝓞 K7)
-- =====================================================================

namespace PowerCoeff7

/-- сокращение: normalizedFactors (UFD-разложение) целого идеала 𝓞 K7 -/
abbrev nf (I : Ideal (𝓞 K7)) : Multiset (Ideal (𝓞 K7)) :=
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
lemma absNorm_multiset_prod (M : Multiset (Ideal (𝓞 K7))) :
    Ideal.absNorm M.prod = (M.map Ideal.absNorm).prod := by
  exact map_multiset_prod Ideal.absNorm M

/-- идеал ненулевой нормы отличен от ⊥ -/
lemma ne_bot_of_absNorm {I : Ideal (𝓞 K7)} {m : ℕ} (hm : m ≠ 0)
    (hI : Ideal.absNorm I = m) : I ≠ ⊥ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- идеал нормы ≠ 1 отличен от ⊤ -/
lemma ne_top_of_absNorm {I : Ideal (𝓞 K7)} {m : ℕ} (hm : m ≠ 1)
    (hI : Ideal.absNorm I = m) : I ≠ ⊤ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- 1 < q для простого q -/
lemma prime_one_lt {q : ℕ} (hq : q.Prime) : 1 < q :=
  lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)

/-- q² ≠ 1 для простого q -/
lemma pow_two_ne_one {q : ℕ} (hq : q.Prime) : q ^ 2 ≠ 1 := by
  intro h
  have hq2 : 2 ≤ q := Nat.Prime.two_le hq
  have hq4 : 4 ≤ q ^ 2 := by simpa [pow_two] using (Nat.mul_le_mul hq2 hq2)
  omega

/-- простой делитель идеала нормы q^k лежит над (q):
absNorm (P ∩ ℤ) — простое число, делящее absNorm P ∣ absNorm I = q^k,
значит равно q, и (по свойству "under") P.LiesOver (q). -/
lemma liesOver_of_mem_nf_of_absNorm {I : Ideal (𝓞 K7)} {q k : ℕ}
    (hq : q.Prime) (hI : Ideal.absNorm I = q ^ k) {P : Ideal (𝓞 K7)}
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
    dvd_trans (Int.absNorm_under_dvd_absNorm (S := 𝓞 K7) P) hNP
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
lemma eq_pow_of_single_factor {I : Ideal (𝓞 K7)} {q d k : ℕ} (hq : 1 < q)
    (P : Ideal (𝓞 K7)) (hPnorm : Ideal.absNorm P = q ^ d)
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
lemma ideal_eq_pow_ramified {q k : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K7))
    (hPnorm : Ideal.absNorm P = q) {I : Ideal (𝓞 K7)}
    (hI : Ideal.absNorm I = q ^ k) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ k := by
  have hPnorm1 : Ideal.absNorm P = q ^ 1 := by simpa using hPnorm
  rcases eq_pow_of_single_factor (q := q) (d := 1) (k := k) hq P hPnorm1 hI hPm with ⟨c, hc, hIeq⟩
  have hck : c = k := by omega
  rw [hck] at hIeq
  exact hIeq

/-- инертный случай (N(P) = q²), чётная степень: идеал нормы q^{2j} равен P^j. -/
lemma ideal_eq_pow_inert_even {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K7))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K7)}
    (hI : Ideal.absNorm I = q ^ (2 * j)) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ j := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j) hq P hPnorm hI hPm with ⟨c, hc, hIeq⟩
  have hcj : c = j := by omega
  rw [hcj] at hIeq
  exact hIeq

/-- инертный случай, нечётная степень: идеалов нормы q^{2j+1} нет. -/
lemma no_ideal_inert_odd {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K7))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K7)}
    (hI : Ideal.absNorm I = q ^ (2 * j + 1)) (hPm : ∀ Q ∈ nf I, Q = P) : False := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j + 1) hq P hPnorm hI hPm with ⟨c, hc, _⟩
  omega

/-- инертное простое q (единственный простой P над (q), N(P) = q²):
ровно один идеал нормы q^{2j}: P^j. -/
theorem aK_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K7))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K7)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K7 (q ^ (2 * j)) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K7) // Ideal.absNorm I = q ^ (2 * j)}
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
theorem aK_inert_pow_odd {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K7))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K7)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K7 (q ^ (2 * j + 1)) = 0 := by
  unfold aK
  have hEmpty : IsEmpty {I : Ideal (𝓞 K7) // Ideal.absNorm I = q ^ (2 * j + 1)} := by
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
theorem aK_ramified_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K7))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 K7)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK K7 (q ^ k) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K7) // Ideal.absNorm I = q ^ k}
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

/-- общая ζ-форма для инертного q: zetaCoeff K7 (q^k) = (1+(−1)^k)/2
(1 при чётном k — единственный идеал, 0 при нечётном). -/
theorem zetaCoeff_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K7))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K7)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff K7 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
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

lemma pow_ideal_le_self {X : Ideal (𝓞 K7)} {m : ℕ} (hm : 1 ≤ m) : X ^ m ≤ X := by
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
lemma prime_le_of_pow_le {P X : Ideal (𝓞 K7)} (hP : P.IsPrime) {m : ℕ} (hm : 1 ≤ m)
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
lemma pow_eq_imp_eq {A B : Ideal (𝓞 K7)} (hApr : A.IsPrime) (hBpr : B.IsPrime)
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
lemma cand_pow_ne {A B : Ideal (𝓞 K7)} {i j k : ℕ} (hij : i < j) (hjk : j ≤ k)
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
lemma absNorm_pow_mul {A B : Ideal (𝓞 K7)} {q i j : ℕ} (hAn : Ideal.absNorm A = q)
    (hBn : Ideal.absNorm B = q) : Ideal.absNorm (A ^ i * B ^ j) = q ^ (i + j) := by
  rw [map_mul, map_pow, map_pow, hAn, hBn]
  rw [← pow_add]


/-- норма простого делителя P ∈ nf I делит норму I -/
lemma absNorm_mem_nf_dvd_absNorm {I P : Ideal (𝓞 K7)} (hI0 : I ≠ ⊥)
    (hP : P ∈ nf I) : Ideal.absNorm P ∣ Ideal.absNorm I := by
  have hfac := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hP
  exact Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hfac.2

/-- p^f | m·n, p ∤ n, p простое ⟹ p^f | m (индукция по f без v_p-механики). -/
lemma pow_prime_dvd_of_dvd_mul {p f m n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (h : p ^ f ∣ m * n) : p ^ f ∣ m := by
  by_cases hf : f = 0
  · subst f
    simp
  · have hcop : (p ^ f).Coprime n := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < f) p n]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop h

/-- p^f | a·b, gcd(a,b) = 1 ⟹ p^f | a или p^f | b. -/
lemma prime_pow_dvd_or {p f a b : ℕ} (hp : p.Prime) (hab : p ^ f ∣ a * b)
    (hcop : a.Coprime b) : p ^ f ∣ a ∨ p ^ f ∣ b := by
  by_cases hf : f = 0
  · subst f
    left
    simp
  · have hp1 : p ∣ p ^ f := by
      have hp1' : p ^ 1 ∣ p ^ f := pow_dvd_pow p (by omega : 1 ≤ f)
      simpa using hp1'
    have hpab : p ∣ a * b := dvd_trans hp1 hab
    by_cases hpa : p ∣ a
    · left
      have hpb : ¬ p ∣ b := by
        intro hpb
        exact hp.not_dvd_one (by simpa [hcop.gcd_eq_one] using (Nat.dvd_gcd hpa hpb))
      exact pow_prime_dvd_of_dvd_mul hp hpb hab
    · right
      rcases (Nat.Prime.dvd_mul hp).mp hpab with hpa2 | hpb
      · exact False.elim (hpa hpa2)
      · have hab' : p ^ f ∣ b * a := by simpa [mul_comm] using hab
        exact pow_prime_dvd_of_dvd_mul hp hpa hab'

/-- c·d = 1 в ℕ ⟹ c = 1 ∧ d = 1 -/
lemma nat_mul_eq_one {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  by_cases ha0 : a = 0
  · subst a
    norm_num at h
  · by_cases hb0 : b = 0
    · subst b
      norm_num at h
    · have ha1 : 1 ≤ a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha0)
      have hb1 : 1 ≤ b := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb0)
      constructor
      · by_contra hane
        have ha2 : 2 ≤ a := by omega
        have hge : 2 * 1 ≤ a * b := Nat.mul_le_mul ha2 hb1
        omega
      · by_contra hbne
        have hb2 : 2 ≤ b := by omega
        have hge : 1 * 2 ≤ a * b := Nat.mul_le_mul ha1 hb2
        omega

/-- p | произведение мультимножества ⟹ p делит один из элементов. -/
lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) (M : Multiset ℕ)
    (h : p ∣ M.prod) : ∃ x, x ∈ M ∧ p ∣ x := by
  induction M using Multiset.induction_on with
  | empty =>
      simp at h
      have hge : 2 ≤ p := Nat.Prime.two_le hp
      omega
  | cons x xs ih =>
      simp at h
      rcases (Nat.Prime.dvd_mul hp).mp h with hx | hxs
      · exact ⟨x, by simp, hx⟩
      · rcases ih hxs with ⟨y, hy, hpy⟩
        exact ⟨y, by simp [hy], hpy⟩

/-- если все простые делители a не делят b, то gcd(a,b) = 1 -/
lemma coprime_of_forall_prime_dvd_left {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ b) : a.Coprime b := by
  by_contra hcop
  have hgne : a.gcd b ≠ 1 := by
    intro hg1
    apply hcop
    simpa [Nat.Coprime] using hg1
  rcases Nat.exists_prime_and_dvd hgne with ⟨p, hp, hpg⟩
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_right a b)
  exact (h p hp hpa) hpb

/-- простой делитель P идеала нормы m·n (m,n взаимно просты, I ≠ ⊥):
N(P) — p-степень (pow_inertiaDeg по under-простому), делящая m·n ⟹ N(P) | m
или N(P) | n. -/
lemma absNorm_mem_nf_dvd_of_coprime {I : Ideal (𝓞 K7)} {m n : ℕ}
    (hI0 : I ≠ ⊥) (hI : Ideal.absNorm I = m * n) (hcop : Nat.Coprime m n)
    {P : Ideal (𝓞 K7)} (hPm : P ∈ nf I) :
    Ideal.absNorm P ∣ m ∨ Ideal.absNorm P ∣ n := by
  have hfac := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hfac.2) bot_le)
  haveI : P.IsPrime := hfac.1
  haveI : NeZero P := ⟨hP0⟩
  have hNP : Ideal.absNorm P ∣ m * n := by
    simpa [hI] using (absNorm_mem_nf_dvd_absNorm hI0 hPm)
  let u : ℕ := Ideal.absNorm (P.under ℤ)
  have hup : u.Prime := Nat.absNorm_under_prime (P := P)
  haveI hlie : P.LiesOver (Ideal.span ({(u : ℤ)} : Set ℤ)) := by
    change P.LiesOver (Ideal.span ({(Ideal.absNorm (P.under ℤ) : ℤ)} : Set ℤ))
    exact Int.liesOver_span_absNorm P
  have hNpf : u ^ P.inertiaDeg ℤ = Ideal.absNorm P := Ideal.pow_inertiaDeg u P
  have hupm : u ^ P.inertiaDeg ℤ ∣ m ∨ u ^ P.inertiaDeg ℤ ∣ n := by
    exact prime_pow_dvd_or hup (by simpa [hNpf] using hNP) hcop
  rcases hupm with h | h
  · left
    simpa [hNpf] using h
  · right
    simpa [hNpf] using h

/-- «m-часть» идеала: произведение простых делителей с нормами, делящими m -/
noncomputable def partNorm (I : Ideal (𝓞 K7)) (m : ℕ) : Ideal (𝓞 K7) := by
  classical
  exact ((nf I).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m)).prod

/-- дополнение «m-части»: произведение простых делителей с нормами, НЕ делящими m -/
noncomputable def partNormComp (I : Ideal (𝓞 K7)) (m : ℕ) : Ideal (𝓞 K7) := by
  classical
  exact ((nf I).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)).prod

/-- I = (m-часть)·(дополнение) (разбиение UFD-мультимножества фильтром) -/
lemma part_mul_comp {I : Ideal (𝓞 K7)} {m : ℕ} (hI0 : I ≠ ⊥) :
    partNorm I m * partNormComp I m = I := by
  unfold partNorm partNormComp
  have hprod : (nf I).prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  calc
    ((nf I).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m)).prod *
        ((nf I).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)).prod
        = ((nf I).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m) +
            (nf I).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)).prod := by
          exact (Multiset.prod_add ((nf I).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m))
            ((nf I).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m))).symm
    _ = (nf I).prod := by rw [Multiset.filter_add_not]
    _ = I := hprod

/-- норма «m-части» и дополнения: N(J) = m, N(K) = n (для N(I) = m·n) -/
lemma absNorm_part_of_coprime {I : Ideal (𝓞 K7)} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hI0 : I ≠ ⊥) (hI : Ideal.absNorm I = m * n) (hcop : Nat.Coprime m n) :
    Ideal.absNorm (partNorm I m) = m ∧ Ideal.absNorm (partNormComp I m) = n := by
  let J := partNorm I m
  let K := partNormComp I m
  have hJK : J * K = I := by
    unfold J K
    exact part_mul_comp (m := m) hI0
  have hNm : Ideal.absNorm J ∣ m * n := by
    have hIJ : I ≤ J := by
      rw [← hJK]
      exact Ideal.mul_le_left (I := J) (J := K)
    simpa [hI] using (Ideal.absNorm_dvd_absNorm_of_le (I := J) (J := I) hIJ)
  have hNK : Ideal.absNorm K ∣ m * n := by
    have hIK : I ≤ K := by
      rw [← hJK]
      exact Ideal.mul_le_right (I := J) (J := K)
    simpa [hI] using (Ideal.absNorm_dvd_absNorm_of_le (I := K) (J := I) hIK)
  have hmnpos : 0 < m * n := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
  have hJpos : 0 < Ideal.absNorm J := by
    by_contra hz
    have hz0 : Ideal.absNorm J = 0 := by omega
    rcases (by simpa [hz0] using hNm : (0 : ℕ) ∣ m * n) with ⟨c, hc⟩
    exact (ne_of_gt hmnpos) (by simpa using hc)
  have hKpos : 0 < Ideal.absNorm K := by
    by_contra hz
    have hz0 : Ideal.absNorm K = 0 := by omega
    rcases (by simpa [hz0] using hNK : (0 : ℕ) ∣ m * n) with ⟨c, hc⟩
    exact (ne_of_gt hmnpos) (by simpa using hc)
  have hJsup : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm J → p ∣ m := by
    intro p hp hpd
    have hJeq : Ideal.absNorm J =
        (((nf I).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m)).map Ideal.absNorm).prod := by
      unfold J partNorm
      exact absNorm_multiset_prod ((nf I).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m))
    rcases prime_dvd_multiset_prod hp (((nf I).filter (fun P : Ideal (𝓞 K7) =>
      Ideal.absNorm P ∣ m)).map Ideal.absNorm) (by simpa [hJeq] using hpd) with ⟨y, hy, hpy⟩
    rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hxN : Ideal.absNorm x ∣ m := (Multiset.mem_filter.mp hx).2
    exact dvd_trans hpy hxN
  have hJcop : (Ideal.absNorm J).Coprime n := by
    refine coprime_of_forall_prime_dvd_left hJpos (Nat.pos_of_ne_zero hn) ?_
    intro p hp hpa hpb
    exact hp.not_dvd_one (by simpa [hcop.gcd_eq_one] using (Nat.dvd_gcd (hJsup p hp hpa) hpb))
  have hJm : Ideal.absNorm J ∣ m := Nat.Coprime.dvd_of_dvd_mul_right hJcop hNm
  have hKsup : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm K → p ∣ n := by
    intro p hp hpd
    have hKeq : Ideal.absNorm K =
        (((nf I).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)).map Ideal.absNorm).prod := by
      unfold K partNormComp
      exact absNorm_multiset_prod ((nf I).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m))
    rcases prime_dvd_multiset_prod hp (((nf I).filter (fun P : Ideal (𝓞 K7) =>
      ¬ Ideal.absNorm P ∣ m)).map Ideal.absNorm) (by simpa [hKeq] using hpd) with ⟨y, hy, hpy⟩
    rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx1 : x ∈ nf I := (Multiset.mem_filter.mp hx).1
    have hx2 : ¬ Ideal.absNorm x ∣ m := (Multiset.mem_filter.mp hx).2
    rcases absNorm_mem_nf_dvd_of_coprime hI0 hI hcop hx1 with hxm | hxn
    · exact False.elim (hx2 hxm)
    · exact dvd_trans hpy hxn
  have hKcop : (Ideal.absNorm K).Coprime m := by
    refine coprime_of_forall_prime_dvd_left hKpos (Nat.pos_of_ne_zero hm) ?_
    intro p hp hpa hpb
    exact hp.not_dvd_one (by simpa [hcop.gcd_eq_one] using (Nat.dvd_gcd hpb (hKsup p hp hpa)))
  have hKn : Ideal.absNorm K ∣ n := by
    have hNK' : Ideal.absNorm K ∣ n * m := by simpa [mul_comm] using hNK
    exact Nat.Coprime.dvd_of_dvd_mul_right hKcop hNK'
  have hJK' : Ideal.absNorm J * Ideal.absNorm K = m * n := by
    calc
      Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm (J * K) := (map_mul Ideal.absNorm J K).symm
      _ = Ideal.absNorm I := by rw [hJK]
      _ = m * n := hI
  constructor
  · change Ideal.absNorm J = m
    rcases hJm with ⟨c, hc⟩
    rcases hKn with ⟨d, hd⟩
    have hcd : c * d = 1 := by
      have hcalc : (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = Ideal.absNorm J * Ideal.absNorm K := by
        calc
          (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = (Ideal.absNorm J * c) * (Ideal.absNorm K * d) := by ring
          _ = m * n := by rw [hc, hd]
          _ = Ideal.absNorm J * Ideal.absNorm K := hJK'.symm
      exact Nat.mul_left_cancel (Nat.mul_pos hJpos hKpos) (by simpa using hcalc)
    have hc1 : c = 1 := (nat_mul_eq_one hcd).1
    rw [hc, hc1, mul_one]
  · change Ideal.absNorm K = n
    rcases hJm with ⟨c, hc⟩
    rcases hKn with ⟨d, hd⟩
    have hcd : c * d = 1 := by
      have hcalc : (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = Ideal.absNorm J * Ideal.absNorm K := by
        calc
          (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = (Ideal.absNorm J * c) * (Ideal.absNorm K * d) := by ring
          _ = m * n := by rw [hc, hd]
          _ = Ideal.absNorm J * Ideal.absNorm K := hJK'.symm
      exact Nat.mul_left_cancel (Nat.mul_pos hJpos hKpos) (by simpa using hcalc)
    have hd1 : d = 1 := (nat_mul_eq_one hcd).2
    rw [hd, hd1, mul_one]

/-- МУЛЬТИПЛИКАТИВНОСТЬ a_n (W-D2-инфраструктура): число целых идеалов нормы
m·n равно произведению чисел идеалов норм m и n при gcd(m,n) = 1.
(Доказательство: биекция {идеалы нормы mn} ↔ {идеалы нормы m}×{идеалы нормы n}
через UFD-разложение; ниже `aK_mul` — top-level алиас.) -/
theorem aK_mul_of_coprime (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    aK K7 (m * n) = aK K7 m * aK K7 n := by
  classical
  unfold aK
  let S0 := {I : Ideal (𝓞 K7) // Ideal.absNorm I = m * n}
  let S1 := {I : Ideal (𝓞 K7) // Ideal.absNorm I = m}
  let S2 := {I : Ideal (𝓞 K7) // Ideal.absNorm I = n}
  haveI hF0 : Fintype S0 :=
    Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K7) (m * n))
  haveI hF1 : Fintype S1 :=
    Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K7) m)
  haveI hF2 : Fintype S2 :=
    Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K7) n)
  let hleft : S0 → S1 × S2 := fun I =>
    ⟨⟨partNorm I.1 m, (absNorm_part_of_coprime hm hn (ne_bot_of_absNorm (mul_ne_zero hm hn) I.2) I.2 hcop).1⟩,
     ⟨partNormComp I.1 m, (absNorm_part_of_coprime hm hn (ne_bot_of_absNorm (mul_ne_zero hm hn) I.2) I.2 hcop).2⟩⟩
  let hright : S1 × S2 → S0 := fun JK =>
    ⟨JK.1.1 * JK.2.1, by rw [map_mul, JK.1.2, JK.2.2]⟩
  have hleft_inv (I : S0) : hright (hleft I) = I := by
    apply Subtype.ext
    dsimp [hleft, hright]
    exact part_mul_comp (m := m) (ne_bot_of_absNorm (mul_ne_zero hm hn) I.2)
  have hright_inv (JK : S1 × S2) : hleft (hright JK) = JK := by
    rcases JK with ⟨⟨J, hJ⟩, ⟨K, hK⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      dsimp [hleft, hright]
      -- цель: partNorm (J*K) m = J: nf (J*K) = nf J + nf K, фильтр оставляет nf J
      have hJ0 : J ≠ ⊥ := ne_bot_of_absNorm hm hJ
      have hK0 : K ≠ ⊥ := ne_bot_of_absNorm hn hK
      have hM : nf (J * K) = nf J + nf K := UniqueFactorizationMonoid.normalizedFactors_mul hJ0 hK0
      unfold partNorm
      calc
        ((nf (J * K)).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m)).prod
            = ((nf J + nf K).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m)).prod := by
                rw [hM]
        _ = (((nf J).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m)) +
            ((nf K).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m))).prod := by
                rw [Multiset.filter_add]
        _ = ((nf J).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m)).prod := by
                have hKnil : (nf K).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m) = 0 :=
                  Multiset.filter_eq_nil.mpr (by
                    intro x hx
                    have hxN : Ideal.absNorm x ∣ n :=
                      dvd_trans (absNorm_mem_nf_dvd_absNorm hK0 hx) (by simpa [hK] : Ideal.absNorm K ∣ n)
                    intro hxm
                    have hx' : Ideal.absNorm x ∣ m.gcd n := Nat.dvd_gcd hxm hxN
                    have hx1 : x ≠ ⊤ := ((Ideal.mem_normalizedFactors_iff (I := K) hK0).mp hx).1.ne_top
                    have hx2 : Ideal.absNorm x = 1 := by
                      rw [hcop.gcd_eq_one] at hx'
                      exact (Nat.eq_one_of_dvd_one hx')
                    exact hx1 (Ideal.absNorm_eq_one_iff.mp hx2))
                rw [hKnil, add_zero]
        _ = J := by
                have hJf : (nf J).filter (fun P : Ideal (𝓞 K7) => Ideal.absNorm P ∣ m) = nf J := by
                  exact Multiset.filter_eq_self.mpr (by
                    intro x hx
                    exact dvd_trans (absNorm_mem_nf_dvd_absNorm hJ0 hx) (by simpa [hJ] : Ideal.absNorm J ∣ m))
                rw [hJf]
                exact (Ideal.prod_normalizedFactors_eq_self hJ0)
    · apply Subtype.ext
      dsimp [hleft, hright]
      have hJ0 : J ≠ ⊥ := ne_bot_of_absNorm hm hJ
      have hK0 : K ≠ ⊥ := ne_bot_of_absNorm hn hK
      have hM : nf (J * K) = nf J + nf K := UniqueFactorizationMonoid.normalizedFactors_mul hJ0 hK0
      unfold partNormComp
      calc
        ((nf (J * K)).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)).prod
            = ((nf J + nf K).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)).prod := by
                rw [hM]
        _ = (((nf J).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)) +
            ((nf K).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m))).prod := by
                rw [Multiset.filter_add]
        _ = ((nf K).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m)).prod := by
                have hJnil : (nf J).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m) = 0 :=
                  Multiset.filter_eq_nil.mpr (by
                    intro x hx
                    have hxN : Ideal.absNorm x ∣ m :=
                      dvd_trans (absNorm_mem_nf_dvd_absNorm hJ0 hx) (by simpa [hJ] : Ideal.absNorm J ∣ m)
                    intro hxm
                    exact hxm hxN)
                rw [hJnil, zero_add]
        _ = K := by
                have hKf : (nf K).filter (fun P : Ideal (𝓞 K7) => ¬ Ideal.absNorm P ∣ m) = nf K := by
                  exact Multiset.filter_eq_self.mpr (by
                    intro x hx
                    have hxN : Ideal.absNorm x ∣ n :=
                      dvd_trans (absNorm_mem_nf_dvd_absNorm hK0 hx) (by simpa [hK] : Ideal.absNorm K ∣ n)
                    intro hxm
                    have hx' : Ideal.absNorm x ∣ m.gcd n := Nat.dvd_gcd hxm hxN
                    have hx1 : x ≠ ⊤ := ((Ideal.mem_normalizedFactors_iff (I := K) hK0).mp hx).1.ne_top
                    have hx2 : Ideal.absNorm x = 1 := by
                      rw [hcop.gcd_eq_one] at hx'
                      exact (Nat.eq_one_of_dvd_one hx')
                    exact hx1 (Ideal.absNorm_eq_one_iff.mp hx2))
                rw [hKf]
                exact (Ideal.prod_normalizedFactors_eq_self hK0)
  -- счёт: Nat.card S0 = Fintype.card S0 = card (S1 × S2) = card S1 * card S2
  calc
    Nat.card S0 = Fintype.card S0 := Nat.card_eq_fintype_card
    _ = Fintype.card (S1 × S2) := by
      refine Fintype.card_congr ?_
      refine { toFun := hleft, invFun := hright, left_inv := hleft_inv, right_inv := hright_inv }
    _ = Fintype.card S1 * Fintype.card S2 := Fintype.card_prod S1 S2
    _ = Nat.card S1 * Nat.card S2 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end PowerCoeff7

/-- МУЛЬТИПЛИКАТИВНОСТЬ a_n (top-level алиас для AnalyticCoeff23): a_{m·n} =
a_m·a_n при gcd(m,n) = 1 и m,n ≠ 0. -/
theorem aK_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    aK K7 (m * n) = aK K7 m * aK K7 n :=
  PowerCoeff7.aK_mul_of_coprime m n hm hn hcop
-- §1. KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (K7, θ = omega_int)
-- =====================================================================

/-- (каст) (2 : (ZMod p)[X]) = C (2 : ZMod p) -/
lemma two_num (p : ℕ) : (2 : (ZMod p)[X]) = C (2 : ZMod p) := by
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num]
  rw [show (2 : (ZMod p)[X]) = ((2 : ℕ) : (ZMod p)[X]) by norm_num]
  exact (Polynomial.C_eq_natCast (R := ZMod p) (n := 2)).symm

/-- линейная часть: (−X + 2) степени 1 (для подсчёта natDegree/коэффициентов) -/
lemma lin_natDegree (p : ℕ) [Fact p.Prime] :
    (-X + C (2 : ZMod p) : (ZMod p)[X]).natDegree = 1 := by
  have hlin : (-X + C (2 : ZMod p) : (ZMod p)[X]) = -(X - C (2 : ZMod p)) := by ring
  rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

/-- p ∤ exponent ω7 = 1 для любого ПРОСТОГО p (условие применимости KD-биекции) -/
lemma exponent_theta_not_dvd (p : ℕ) [Fact p.Prime] :
    ¬ p ∣ RingOfIntegers.exponent (omega_int : 𝓞 K7) := by
  rw [exponent_omega7_one]
  intro h
  have hp1 : p = 1 := Nat.dvd_one.mp h
  have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

/-- f7 mod p = X² − X + 2 как многочлен над ZMod p -/
def f7mod (p : ℕ) [Fact p.Prime] : (ZMod p)[X] := X ^ 2 - X + C (2 : ZMod p)

lemma f7mod_natDegree (p : ℕ) [Fact p.Prime] : (f7mod p).natDegree = 2 := by
  unfold f7mod
  have hdegX2 : (X ^ 2 : (ZMod p)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod p)))
  have hlin : (-X + C (2 : ZMod p) : (ZMod p)[X]) = -(X - C (2 : ZMod p)) := by ring
  rw [show X ^ 2 - X + C (2 : ZMod p) = (X ^ 2 : (ZMod p)[X]) + (-X + C (2 : ZMod p)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (2 : ZMod p) : (ZMod p)[X]))]
  · exact hdegX2
  · rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    rw [hdegX2]
    norm_num

lemma f7mod_monic (p : ℕ) [Fact p.Prime] : (f7mod p).Monic := by
  unfold Monic leadingCoeff
  rw [f7mod_natDegree p]
  have hrewrite : f7mod p = (X ^ 2 : (ZMod p)[X]) + (-X + C (2 : ZMod p)) := by
    unfold f7mod
    ring
  rw [hrewrite, Polynomial.coeff_add]
  have hX2 : ((X ^ 2 : (ZMod p)[X])).coeff 2 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hX2]
  have hlin0 : (-X + C (2 : ZMod p) : (ZMod p)[X]).coeff 2 = 0 := by
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lin_natDegree p]; norm_num)
  rw [hlin0]
  simp

lemma f7mod_ne_zero (p : ℕ) [Fact p.Prime] : f7mod p ≠ 0 := by
  intro h
  have hd : (f7mod p).natDegree = 0 := by simp [h]
  rw [f7mod_natDegree p] at hd
  norm_num at hd

/-- нет корней (в форме x²−x+2) ⟹ f7 mod p неприводим (deg 2 над полем) -/
lemma f7mod_irreducible_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) :
    Irreducible (f7mod p) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f7mod_natDegree p]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f7mod] using hx

/-- pZ7 mod p = X² − X + 2 для произвольного p (карта коэффициентов) -/
lemma pZ7_map (p : ℕ) :
    map (Int.castRingHom (ZMod p)) pZ7 = (X : (ZMod p)[X]) ^ 2 - X + (2 : (ZMod p)[X]) := by
  simp [pZ7]

/-- map minpoly ℤ ω7 = f7 mod p (числовая форма → C-форма) -/
lemma minpoly_map_eq_f7mod (p : ℕ) [Fact p.Prime] :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega_int : 𝓞 K7)) = f7mod p := by
  unfold f7mod
  rw [minpolyZ_omega7, pZ7_map, two_num p]

/-- f7mod p ∈ monicFactorsMod ω7 p при отсутствии корней -/
lemma f7mod_mem_monicFactors (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) :
    f7mod p ∈ RingOfIntegers.monicFactorsMod (omega_int : 𝓞 K7) p := by
  change f7mod p ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset
  rw [minpoly_map_eq_f7mod p]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (f7mod_ne_zero p)]
  exact ⟨f7mod_irreducible_of_no_root p hnroot, f7mod_monic p, dvd_rfl⟩

/-- простой идеал над (p) при отсутствии корней (единственный; KD) -/
def PinertKD (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7) (θ := omega_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨f7mod p, f7mod_mem_monicFactors p hnroot⟩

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

/-- классификация: любой монический фактор minpoly mod p (нет корней) равен f7mod p -/
lemma inert_classify {p : ℕ} [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset) :
    Q = f7mod p := by
  rw [minpoly_map_eq_f7mod p] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := f7mod p) hQ
    (f7mod_irreducible_of_no_root p hnroot) (f7mod_monic p)

/-- классификация: любой простой над (p) равен PinertKD (нет корней) -/
lemma primesOver_inert_eq (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) (P : Ideal (𝓞 K7))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7)) :
    P = (PinertKD p hnroot : Ideal (𝓞 K7)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7)
    (θ := omega_int) (p := p) (exponent_theta_not_dvd p)
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = f7mod p := inert_classify hnroot hQm
  have hsub : P' = PinertKD p hnroot := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨f7mod p, f7mod_mem_monicFactors p hnroot⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = PinertKD p hnroot := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K7))) hsub

/-- инерция PinertKD = 2 (степень f7mod) -/
lemma PinertKD_inertia (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) :
    ((PinertKD p hnroot : Ideal (𝓞 K7)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K7) (θ := omega_int) (p := p) (exponent_theta_not_dvd p)
    (Q := f7mod p) (f7mod_mem_monicFactors p hnroot)
  rw [f7mod_natDegree p] at h'
  simpa [PinertKD] using h'

/-- absNorm PinertKD = p² (инертный случай) -/
lemma PinertKD_norm (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) :
    Ideal.absNorm (PinertKD p hnroot : Ideal (𝓞 K7)) = p ^ 2 := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PinertKD p hnroot : Ideal (𝓞 K7)))]
  rw [PinertKD_inertia p hnroot]

/-- нет идеалов нормы p (инертный случай) -/
lemma no_ideal_norm_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) :
    IsEmpty {I : Ideal (𝓞 K7) // Ideal.absNorm I = p} := by
  refine ⟨fun I => ?_⟩
  rcases I with ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7) :=
    mem_primesOver_of_absNorm_prime I (Fact.out : Nat.Prime p) hI
  have hIp : I = (PinertKD p hnroot : Ideal (𝓞 K7)) := primesOver_inert_eq p hnroot I hov
  rw [hIp] at hI
  rw [PinertKD_norm p hnroot] at hI
  have hI2 : p * p = p := by simpa [pow_two] using hI
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hle : p * 2 ≤ p := by
    calc
      p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      _ = p := hI2
  omega

/-- a_p(K7) = 0 (инертный случай) -/
theorem aK_inert_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) : aK K7 p = 0 := by
  unfold aK
  exact natCard_eq_zero_of_isEmpty (no_ideal_norm_of_no_root p hnroot)

/-- ζ-коэффициенты инертного p: zetaCoeff K7 (p^k) = (1+(−1)^k)/2 -/
theorem zetaCoeff_inert_pow_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) (k : ℕ) :
    zetaCoeff K7 (p ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  PowerCoeff7.zetaCoeff_inert_pow (q := p)
    (P := (PinertKD p hnroot : Ideal (𝓞 K7))) (Fact.out : p.Prime)
    (PinertKD_norm p hnroot)
    (fun Q hQp hQl => primesOver_inert_eq p hnroot Q ⟨hQp, hQl⟩) k

-- ---------------------------------------------------------------------
-- §1b. РАСЩЕПЛЕНИЕ: корень x даёт РОВНО два простых идеала P⁺ = (p, ω−x),
-- P⁻ = (p, ω−(1−x)) над (p); оба нормы p (инерция 1).
-- ---------------------------------------------------------------------

/-- map minpoly ℤ ω7 = (X−Cx)(X−C(1−x)) при наличии корня x -/
lemma minpoly_map_eq_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega_int : 𝓞 K7)) =
      (X - C x) * (X - C (1 - x)) := by
  rw [minpolyZ_omega7, pZ7_map, two_num p]
  exact f7_mod_splits hx

/-- (X−Cx) ∈ monicFactorsMod ω7 p при наличии корня x -/
lemma split_factorA_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omega_int : 𝓞 K7) p := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (1 - x), rfl⟩⟩

/-- (X−C(1−x)) ∈ monicFactorsMod ω7 p при наличии корня x -/
lemma split_factorB_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    (X - C (1 - x)) ∈ RingOfIntegers.monicFactorsMod (omega_int : 𝓞 K7) p := by
  change (X - C (1 - x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (1 - x), Polynomial.monic_X_sub_C (1 - x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- первый простой идеал над (p): отвечает фактору X−x -/
def PsplitA (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7) (θ := omega_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй простой идеал над (p): отвечает фактору X−(1−x) -/
def PsplitB (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7) (θ := omega_int) (p := p)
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
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset) :
    Q = X - C x ∨ Q = X - C (1 - x) := by
  rw [minpoly_map_eq_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod p) (A := X - C x) (B := X - C (1 - x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (1 - x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (1 - x))

/-- классификация: любой простой над (p) равен PsplitA или PsplitB -/
lemma primesOver_split_eq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) (P : Ideal (𝓞 K7))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7)) :
    P = (PsplitA p hx : Ideal (𝓞 K7)) ∨ P = (PsplitB p hx : Ideal (𝓞 K7)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7)
    (θ := omega_int) (p := p) (exponent_theta_not_dvd p)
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
    exact congrArg (fun x : S => (x : Ideal (𝓞 K7))) hsub
  · right
    have hsub : P' = PsplitB p hx := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨X - C (1 - x), split_factorB_mem hx⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = PsplitB p hx := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K7))) hsub

/-- инерция PsplitA = 1 -/
lemma PsplitA_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    ((PsplitA p hx : Ideal (𝓞 K7)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K7) (θ := omega_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1 -/
lemma PsplitB_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    ((PsplitB p hx : Ideal (𝓞 K7)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K7) (θ := omega_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C (1 - x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- absNorm PsplitA = p -/
lemma PsplitA_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    Ideal.absNorm (PsplitA p hx : Ideal (𝓞 K7)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitA p hx : Ideal (𝓞 K7)))]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = p -/
lemma PsplitB_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    Ideal.absNorm (PsplitB p hx : Ideal (𝓞 K7)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitB p hx : Ideal (𝓞 K7)))]
  rw [PsplitB_inertia hx]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ 1−x при p ≠ 7; разные факторы X−x, X−(1−x)) -/
lemma PsplitA_ne_PsplitB {p : ℕ} [Fact p.Prime] (hp7 : p ≠ 7) {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) :
    (PsplitA p hx : Ideal (𝓞 K7)) ≠ (PsplitB p hx : Ideal (𝓞 K7)) := by
  intro h
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K7)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7)
    (θ := omega_int) (p := p) (exponent_theta_not_dvd p)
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
  exact (root_ne_conj hp7 hx) hxeq

-- ---------------------------------------------------------------------
-- §1c. ОБЩИЙ СЧЁТ для расщепившегося q: идеалов нормы q^k ровно k+1
--      (A^i·B^(k−i), i = 0..k; в analytic_coeff7 есть только k = 2, 3)
-- ---------------------------------------------------------------------

/-- произведение мультимножества, элементы которого — A или B, равно A^i·B^(card−i) -/
private lemma prod_AB_candidates (A B : Ideal (𝓞 K7)) {M : Multiset (Ideal (𝓞 K7))}
    (hM : ∀ Q ∈ M, Q = A ∨ Q = B) :
    ∃ i ≤ M.card, M.prod = A ^ i * B ^ (M.card - i) := by
  classical
  induction M using Multiset.induction_on with
  | empty =>
      refine ⟨0, by simp, ?_⟩
      simp
  | cons x xs ih =>
      rcases ih (fun Q hQ => hM Q (Multiset.mem_cons_of_mem hQ)) with ⟨i, hi, hxs⟩
      have hcard : (x ::ₘ xs).card = xs.card + 1 := Multiset.card_cons x xs
      rcases hM x (Multiset.mem_cons_self x xs) with hxA | hxB
      · refine ⟨i + 1, by omega, ?_⟩
        calc
          (x ::ₘ xs).prod = A * xs.prod := by rw [Multiset.prod_cons, hxA]
          _ = A * (A ^ i * B ^ (xs.card - i)) := by rw [hxs]
          _ = (A * A ^ i) * B ^ (xs.card - i) := by rw [← mul_assoc]
          _ = A ^ (i + 1) * B ^ (xs.card - i) := by rw [(pow_succ' A i).symm]
          _ = A ^ (i + 1) * B ^ ((x ::ₘ xs).card - (i + 1)) := by
            exact congrArg (fun e : ℕ => A ^ (i + 1) * B ^ e) (by omega)
      · refine ⟨i, by omega, ?_⟩
        calc
          (x ::ₘ xs).prod = B * xs.prod := by rw [Multiset.prod_cons, hxB]
          _ = B * (A ^ i * B ^ (xs.card - i)) := by rw [hxs]
          _ = (B * A ^ i) * B ^ (xs.card - i) := by rw [← mul_assoc]
          _ = (A ^ i * B) * B ^ (xs.card - i) := by rw [mul_comm B (A ^ i)]
          _ = A ^ i * (B * B ^ (xs.card - i)) := by rw [mul_assoc]
          _ = A ^ i * B ^ ((xs.card - i) + 1) := by rw [pow_succ' B (xs.card - i)]
          _ = A ^ i * B ^ ((x ::ₘ xs).card - i) := by
            exact congrArg (fun e : ℕ => A ^ i * B ^ e) (by omega)

/-- идеал нормы q^k при расщепившемся q равен A^i·B^(k−i) для некоторого i ≤ k -/
lemma split_ideal_candidates {q k : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K7))
    (hAn : Ideal.absNorm A = q) (hBn : Ideal.absNorm B = q)
    (hcover : ∀ (Q : Ideal (𝓞 K7)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B)
    {I : Ideal (𝓞 K7)} (hI : Ideal.absNorm I = q ^ k) :
    ∃ i ≤ k, I = A ^ i * B ^ (k - i) := by
  have hI0 : I ≠ ⊥ :=
    PowerCoeff7.ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
  let M := PowerCoeff7.nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hM : ∀ Q ∈ M, Q = A ∨ Q = B := by
    intro Q hQm
    exact hcover Q ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
      (PowerCoeff7.liesOver_of_mem_nf_of_absNorm hq hI hQm)
  rcases prod_AB_candidates A B hM with ⟨i, hi, hprodAB⟩
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
    intro Q hQm
    rcases hM Q hQm with hQA | hQB
    · rw [hQA]
      exact hAn
    · rw [hQB]
      exact hBn
  have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
    rw [PowerCoeff7.multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ M.card = q ^ k := by
    calc
      q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by
        rw [← PowerCoeff7.absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ k := hI
  have hqgt : 1 < q := lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)
  have hcard : M.card = k := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  refine ⟨i, ?_, ?_⟩
  · omega
  · calc
      I = M.prod := hprod.symm
      _ = A ^ i * B ^ (M.card - i) := hprodAB
      _ = A ^ i * B ^ (k - i) := by
        exact congrArg (fun e : ℕ => A ^ i * B ^ e) (by omega)

/-- РАСЩЕПЛЕНИЕ (общий счёт): при расщепившемся q идеалов нормы q^k ровно k+1:
A^i·B^(k−i), i = 0..k — все различны (`cand_pow_ne`) и покрывают все
(cover через UFD-разложение), откуда a_{q^k} = k+1. -/
theorem aK_split_pow_general {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K7))
    (hAn : Ideal.absNorm A = q) (hBn : Ideal.absNorm B = q) (hAB : A ≠ B)
    (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K7)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B)
    (k : ℕ) :
    aK K7 (q ^ k) = k + 1 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K7) // Ideal.absNorm I = q ^ k}
  letI : Fintype S := Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K7) (q ^ k))
  let f : Fin (k + 1) → S := fun i => ⟨A ^ i.val * B ^ (k - i.val), by
    rw [PowerCoeff7.absNorm_pow_mul hAn hBn]
    have hsum : i.val + (k - i.val) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
    rw [hsum]⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_contra hval
    have hlt : i.val < j.val ∨ j.val < i.val := by omega
    rcases hlt with hlt | hlt
    · have hneq : A ^ i.val * B ^ (k - i.val) ≠ A ^ j.val * B ^ (k - j.val) :=
        PowerCoeff7.cand_pow_ne (i := i.val) (j := j.val) (k := k) hlt (by omega)
          (PowerCoeff7.ne_bot_of_absNorm hq.ne_zero hAn)
          (PowerCoeff7.ne_bot_of_absNorm hq.ne_zero hBn) hAB hApr hBpr
      exact hneq (congrArg Subtype.val hij)
    · have hneq : A ^ j.val * B ^ (k - j.val) ≠ A ^ i.val * B ^ (k - i.val) :=
        PowerCoeff7.cand_pow_ne (i := j.val) (j := i.val) (k := k) hlt (by omega)
          (PowerCoeff7.ne_bot_of_absNorm hq.ne_zero hAn)
          (PowerCoeff7.ne_bot_of_absNorm hq.ne_zero hBn) hAB hApr hBpr
      exact hneq (congrArg Subtype.val hij).symm
  have hsurj : Function.Surjective f := by
    intro I
    rcases split_ideal_candidates hq A B hAn hBn hcover I.2 with ⟨i, hi, hIeq⟩
    refine ⟨⟨i, ?_⟩, ?_⟩
    · omega
    · apply Subtype.ext
      change A ^ i * B ^ (k - i) = I.1
      exact hIeq.symm
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  have hc : Fintype.card S = Fintype.card (Fin (k + 1)) :=
    (Fintype.card_congr (Equiv.ofBijective f hbij)).symm
  have hcardS : Nat.card S = k + 1 := by
    rw [Nat.card_eq_fintype_card, hc]
    simp
  exact hcardS

/-- расщепившееся p (корень x есть): a_{p^k} = k+1 -/
theorem aK_split_pow_of_root (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7) {x : ZMod p}
    (hx : x ^ 2 - x + (2 : ZMod p) = 0) (k : ℕ) : aK K7 (p ^ k) = k + 1 :=
  aK_split_pow_general (q := p) (Fact.out : p.Prime)
    (A := (PsplitA p hx : Ideal (𝓞 K7)))
    (B := (PsplitB p hx : Ideal (𝓞 K7)))
    (PsplitA_norm hx) (PsplitB_norm hx) (PsplitA_ne_PsplitB hp7 hx)
    (isPrime_of_primesOver (PsplitA p hx))
    (isPrime_of_primesOver (PsplitB p hx))
    (fun Q hQp hQl => primesOver_split_eq hx Q ⟨hQp, hQl⟩) k

/-- расщепившееся p: a_p = 2 -/
theorem aK_split_of_root (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7)
    (hroot : ∃ x : ZMod p, x ^ 2 - x + (2 : ZMod p) = 0) : aK K7 p = 2 := by
  rcases hroot with ⟨x, hx⟩
  have h1 := aK_split_pow_of_root p hp7 hx 1
  norm_num at h1
  exact h1

-- =====================================================================
-- =====================================================================
-- §1r. РАЗВЕТВЛЁННЫЙ q = 7: X²−X+2 mod 7 = (X−4)² → один простой над (7),
--      инерция 1: ровно один идеал нормы 7^k (P7KD^k): a_{7^k} = 1.
--      (7 | discr K7 = −7: 7 разветвлён в K7; аналог q = 23 в analytic_coeff23 §5)
-- =====================================================================

/-- q7a = X−4 ∈ (ZMod 7)[X] -/
abbrev q7a : (ZMod 7)[X] := X - C (4 : ZMod 7)

lemma q7a_natDegree : q7a.natDegree = 1 := by
  rw [q7a]
  exact Polynomial.natDegree_X_sub_C (4 : ZMod 7)

lemma q7a_monic : q7a.Monic := by
  rw [q7a]
  exact Polynomial.monic_X_sub_C (4 : ZMod 7)

lemma q7a_ne_zero : q7a ≠ 0 := q7a_monic.ne_zero

lemma q7a_irreducible : Irreducible (q7a : (ZMod 7)[X]) := by
  rw [q7a]
  exact Polynomial.irreducible_X_sub_C (4 : ZMod 7)

/-- (2 : (ZMod 7)[X]) = C 2 (как нат-каст) -/
lemma c7eq_cast : (C (2 : ZMod 7) : (ZMod 7)[X]) = (2 : (ZMod 7)[X]) := by
  rw [show (2 : ZMod 7) = ((2 : ℕ) : ZMod 7) by norm_num]
  rw [show (2 : (ZMod 7)[X]) = ((2 : ℕ) : (ZMod 7)[X]) by norm_num]
  exact Polynomial.C_eq_natCast (R := ZMod 7) (n := 2)

/-- pZ7 mod 7 = (X−4)² (4 — двойной корень: 2·4−1 = 7 ≡ 0, f7(4) = 14 ≡ 0) -/
lemma pZ7_mod7 : map (Int.castRingHom (ZMod 7)) pZ7 = q7a * q7a := by
  have hsum : (4 + 4 : ZMod 7) = 1 := by decide
  have hprod : (4 * 4 : ZMod 7) = 2 := by decide
  calc
    map (Int.castRingHom (ZMod 7)) pZ7
        = (X ^ 2 - X + (2 : (ZMod 7)[X])) := by
            simp [pZ7]
    _ = X ^ 2 - X + C (2 : ZMod 7) := by
            exact congrArg (fun t : (ZMod 7)[X] => X ^ 2 - X + t) c7eq_cast.symm
    _ = X ^ 2 - C (1 : ZMod 7) * X + C (2 : ZMod 7) := by
            simp
    _ = X ^ 2 - C (4 + 4 : ZMod 7) * X + C ((4 * 4 : ZMod 7)) := by
            rw [← hsum, ← hprod]
    _ = q7a * q7a := by
            rw [q7a]
            exact (mul_X_sub_C_X_sub_C (4 : ZMod 7) (4 : ZMod 7)).symm

/-- q7a ∈ monicFactorsMod ω7 7 -/
lemma q7a_mem_monicFactors : q7a ∈ RingOfIntegers.monicFactorsMod (omega_int : 𝓞 K7) 7 := by
  change q7a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset
  rw [minpolyZ_omega7]
  rw [pZ7_mod7]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q7a_ne_zero q7a_ne_zero)]
  exact ⟨q7a_irreducible, q7a_monic, ⟨q7a, rfl⟩⟩

/-- простой идеал над (7) (Kummer–Dedekind; единственный, разветвлённый) -/
def P7KD : (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K7) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7) (θ := omega_int) (p := 7) hp7_not_dvd).symm
    ⟨q7a, q7a_mem_monicFactors⟩

private lemma q7_classify {Q : (ZMod 7)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset) :
    Q = q7a := by
  rw [minpolyZ_omega7, pZ7_mod7] at hQ
  rcases monic_irred_mem_dvd (F := ZMod 7) (A := q7a) (B := q7a) hQ
    q7a_ne_zero q7a_ne_zero q7a_irreducible q7a_irreducible q7a_monic q7a_monic with
    h | h
  · exact h
  · exact h

/-- классификация: любой простой над (7) равен P7KD -/
lemma primesOver_seven_eq (P : Ideal (𝓞 K7))
    (hP : P ∈ (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K7)) :
    P = (P7KD : Ideal (𝓞 K7)) := by
  let S : Type := (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K7)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7)
    (θ := omega_int) (p := 7) hp7_not_dvd
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q7a := q7_classify hQm
  have hsub : P' = P7KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q7a, q7a_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P7KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K7))) hsub

/-- инерция P7KD равна 1 (степень q7a) -/
lemma P7KD_inertia : ((P7KD : Ideal (𝓞 K7)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K7) (θ := omega_int) (p := 7) hp7_not_dvd (Q := q7a) q7a_mem_monicFactors
  rw [q7a_natDegree] at h'
  simpa [P7KD] using h'

/-- absNorm P7KD = 7 -/
lemma P7KD_norm : Ideal.absNorm (P7KD : Ideal (𝓞 K7)) = 7 := by
  rw [← Ideal.pow_inertiaDeg (p := 7) (P := (P7KD : Ideal (𝓞 K7)))]
  rw [P7KD_inertia]
  norm_num

/-- a_{7^k}(K7) = 1 для всех k: 7 разветвлено, N(P7KD) = 7. -/
theorem aK_K7_seven_pow (k : ℕ) : aK K7 (7 ^ k) = 1 :=
  PowerCoeff7.aK_ramified_pow (q := 7) (P := (P7KD : Ideal (𝓞 K7))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 7: zetaCoeff K7 (7^k) = 1. -/
theorem zetaCoeff_K7_seven_pow (k : ℕ) : zetaCoeff K7 (7 ^ k) = (1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K7_seven_pow k]
  norm_num

/-- χ₇(7) = 0 (7 ≡ 0 mod 7; χ обнуляется на нуле). -/
lemma chiNat7_seven : chiNat 7 7 = (0 : ℂ) := by
  unfold chiNat
  rw [AnalyticL.chi_p_apply]
  have h0 : ((7 : ℕ) : ZMod 7) = 0 := by decide
  rw [h0]
  simp

/-- критерий Эйлера: (a/7) = +1, если a^3 ≡ 1 (mod 7), a ≠ 0. -/
lemma legendreSym_7_one_of_pow {a : ℕ} (ha : (a : ZMod 7) ≠ 0)
    (hpow : (a : ZMod 7) ^ 3 = (1 : ZMod 7)) : legendreSym 7 (a : ℤ) = 1 := by
  have hc : ((legendreSym 7 (a : ℤ) : ℤ) : ZMod 7) = (a : ZMod 7) ^ (7 / 2) :=
    legendreSym.eq_pow (p := 7) (a := (a : ℤ))
  rw [show 7 / 2 = 3 by norm_num, hpow] at hc
  rcases legendreSym.eq_one_or_neg_one (p := 7) (a := (a : ℤ)) ha with h1 | hm1
  · exact h1
  · rw [hm1] at hc
    norm_num at hc
    exact False.elim ((by decide : (1 : ZMod 7) ≠ (-1 : ZMod 7)) hc.symm)

/-- (2/7) = +1: 2^3 = 8 ≡ 1 (mod 7) — 2 вычет (3² = 9 ≡ 2; 2 расщепляется в K7). -/
lemma legendreSym_7_two : legendreSym 7 (2 : ℤ) = 1 :=
  legendreSym_7_one_of_pow (a := 2) (by decide) (by decide)

/-- χ₇(2) = +1 (2 расщепляется в K7: χ₇(2) = (2/7) = 1). -/
lemma chiNat7_two : chiNat 7 2 = (1 : ℂ) := by
  calc
    chiNat 7 2 = (legendreSym 7 ((2 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 7) (a := 2)
    _ = (1 : ℂ) := by
      norm_num [legendreSym_7_two]


/-- W-D2 для q = 7 (разветвлено, χ₇(7) = 0): a_{7^k} = Σ_{i=0}^k 0^i = 1. -/
theorem localPowerCoeffGoal_K7_seven : Nat.Prime 7 → ∀ k : ℕ,
    zetaCoeff K7 (7 ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 7 7) ^ i := by
  intro hq k
  rw [zetaCoeff_K7_seven_pow]
  rw [chiNat7_seven]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp

-- §2. ПРОСТЫЕ СТЕПЕНИ для ЛЮБОГО простого q:
-- zetaCoeff K7 (q^k) = Σ_{i=0}^k χ₇(q)^i  (W-D2, полное покрытие q)
-- =====================================================================

/-- (q : ZMod 7) ≠ 0 для простого q ≠ 7 -/
lemma zmod_ne_zero_of_prime_ne {q : ℕ} (hq : q.Prime) (hq7 : q ≠ 7) : (q : ZMod 7) ≠ 0 := by
  intro hz
  have hd : 7 ∣ q := (ZMod.natCast_eq_zero_iff q 7).mp hz
  have heq : q = 7 :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := 7) hq (by norm_num : 7 ≠ 1)).mp hd
  exact hq7 heq

/-- у f7 mod 2 есть корень x = 0 (0²−0+2 = 2 = 0 в F₂): χ₇(2) = 1,
2 расщепляется в K7 — в отличие от K11, q = 2 НЕ инертен. -/
lemma root_mod_two : ∃ x : ZMod 2, x ^ 2 - x + (2 : ZMod 2) = 0 := by
  exact ⟨0, by decide⟩

/-- ГЛАВНАЯ ЛЕММА ПРОСТЫХ СТЕПЕНЕЙ: для любого простого q и любого k,
zetaCoeff K7 (q^k) = Σ_{i ≤ k} χ₇(q)^i (разбор: q=7 разветвлено;
χ(q)=1: расщепление (q=2 — прямо: χ₇(2) = 1, корень mod 2 есть; q≠2 —
QR-мост); χ(q)=−1: инерция (q≠2 автоматически, т.к. (2/7) = 1;
мост: корней нет); дихотомия `legendreSym.eq_one_or_neg_one`). -/
theorem localPowerCoeff_general (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K7 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 7 q) ^ i := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq7 : q = 7
  · subst q
    exact localPowerCoeffGoal_K7_seven hq k
  · have hzn : (q : ZMod 7) ≠ 0 := zmod_ne_zero_of_prime_ne hq hq7
    rcases legendreSym.eq_one_or_neg_one (p := 7) (a := (q : ℤ)) hzn with hχ1 | hχm1
    · -- χ(q) = 1: q расщепляется (q=2 — прямо, q≠2 — мост QR:
        -- корень существует ⟹ a_{q^k} = k+1)
      have hroot : ∃ x : ZMod q, x ^ 2 - x + (2 : ZMod q) = 0 := by
        by_cases hq2 : q = 2
        · subst q
          exact root_mod_two
        · exact (f7_root_iff_legendreSym_7 (p := q) hq2 hq7).mpr hχ1
      have hχ : chiNat 7 q = (1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 7) (a := q), hχ1]
        norm_num
      have hL : zetaCoeff K7 (q ^ k) = (k + 1 : ℂ) := by
        rcases hroot with ⟨x, hx⟩
        unfold zetaCoeff
        rw [aK_split_pow_of_root q hq7 hx k]
        norm_num
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 7 q) ^ i) = (k + 1 : ℂ) := by
        rw [hχ]
        simp
      exact hL.trans hR.symm
    · -- χ(q) = −1: q инертно (q ≠ 2, т.к. χ₇(2) = 1; корней нет — мост QR)
      have hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (2 : ZMod q) = 0 := by
        by_cases hq2 : q = 2
        · -- q = 2 несовместимо с χ₇(q) = −1: χ₇(2) = 1 (legendreSym_7_two)
          subst q
          have hχc : (1 : ℂ) = (-1 : ℂ) := by
            calc
              (1 : ℂ) = chiNat 7 2 := by rw [chiNat7_two]
              _ = (legendreSym 7 ((2 : ℕ) : ℤ) : ℂ) := by
                rw [AnalyticFactor.chiNat_eq_legendreSym (p := 7) (a := 2)]
              _ = (-1 : ℂ) := by
                rw [hχm1]
                norm_num
          norm_num at hχc
        · exact not_root_of_legendreSym_7_neg_one (p := q) hq2 hq7 hχm1
      have hχ : chiNat 7 q = (-1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 7) (a := q), hχm1]
        norm_num
      have hL : zetaCoeff K7 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
        zetaCoeff_inert_pow_of_no_root q hnroot k
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 7 q) ^ i) = (1 + (-1 : ℂ) ^ k) / 2 := by
        rw [hχ]
        exact AnalyticFactor.sum_negOne_pow_range k
      exact hL.trans hR.symm

/-- простые степени: zetaCoeff K7 (q^k) = Σ_{d | q^k} χ₇(d) -/
theorem primePow_identity (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K7 (q ^ k) = ∑ d ∈ (q ^ k).divisors, chiNat 7 d := by
  rw [localPowerCoeff_general q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (AnalyticFactor.chiNat_pow 7 q i).symm

-- =====================================================================
-- §3. СБОРКА: ∀ n ≠ 0: a_n(K7) = Σ_{d | n} χ₇(d)  (coeffIdentityK7)
-- =====================================================================
--
-- (i) сумма по делителям мультипликативна по взаимно простым m, n:
--     (1⍟χ)(m·n) = (1⍟χ)(m)·(1⍟χ)(n), через биекцию делителей
--     `Nat.Coprime.divisors_mul` (произведения попарно однозначны);
--     χ₇ мультипликативен: χ₇ = (·/7) — гомоморфизм (ZMod 7 → ℂ).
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

/-- χ₇(m·n) = χ₇(m)·χ₇(n) (χ₇ = (·/7)). -/
lemma chiNat7_mul (m n : ℕ) : chiNat 7 (m * n) = chiNat 7 m * chiNat 7 n :=
  chiNat_mul_general 7 m n

/-- мультипликативность суммы по делителям χ₇: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) (через
`Nat.Coprime.divisors_mul`: делители m·n = попарные произведения делителей m и n). -/
lemma divisorSumChi_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chiNat 7 d) =
      (∑ d ∈ m.divisors, chiNat 7 d) * (∑ d ∈ n.divisors, chiNat 7 d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 7 (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chiNat 7 d) * (∑ d ∈ n.divisors, chiNat 7 d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 7 (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chiNat 7 (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun p : ℕ × ℕ => chiNat 7 (p.1 * p.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chiNat 7 (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chiNat 7 a) * (∑ b ∈ n.divisors, chiNat 7 b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chiNat7_mul a b

/-- Σ_{d | 1} χ₇(d) = 1 (правые части при n = 1). -/
lemma divisorSumChiNat7_one : ∑ d ∈ (1 : ℕ).divisors, chiNat 7 d = (1 : ℂ) := by
  simp [chiNat]

/-- индукционный шаг сборки (сильная индукция по n) -/
private theorem coeffIdentity_ind : ∀ n : ℕ, n ≠ 0 →
    zetaCoeff K7 n = ∑ d ∈ n.divisors, chiNat 7 d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [AnalyticFactor.zetaCoeff_one (K := K7)]
        exact (divisorSumChiNat7_one).symm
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
          zetaCoeff K7 n = ((aK K7 (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK K7 m * aK K7 (q ^ e) : ℕ) : ℂ) := by
            rw [aK_mul hm0 hqe0 hcop.symm]
          _ = ((aK K7 m : ℂ) * (aK K7 (q ^ e) : ℂ)) := by
            norm_num
          _ = zetaCoeff K7 m * zetaCoeff K7 (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chiNat 7 d) * (∑ d ∈ (q ^ e).divisors, chiNat 7 d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chiNat 7 d := by
            exact (divisorSumChi_mul (m := m) (n := q ^ e) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chiNat 7 d := by
            rw [hnm]

-- =====================================================================
-- §3b. ФОРМУЛИРОВКИ ЦЕЛИ: coeffIdentityK7 (def-ы) и ФИНАЛЬНАЯ ТЕОРЕМА coeffIdentityK7_proved
-- =====================================================================

/-- КОЭФФИЦИЕНТНАЯ ЛЕММА (цель W-D2/E-A для K7): a_n(ζ_K7) = Σ_{d | n} χ₇(d)
для n ≠ 0 (χ₇ = chiNat 7: χ₇(q) = (q/7) для q ≠ 7, χ₇(7) = 0). -/
def coeffIdentityK7 : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K7 n = ∑ d ∈ n.divisors, chiNat 7 d

/-- вариант в форме свёртки Дирихле (равносилен `coeffIdentityK7`). -/
def coeffIdentityK7_conv : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K7 n = dirichletConv 7 n

/-- равносильность двух формулировок коэффициентной леммы
(`dirichletConv_eq_divisorSum`: свёртка 1⍟χ — в точности сумма по делителям). -/
lemma coeffIdentityK7_iff_conv : coeffIdentityK7 ↔ coeffIdentityK7_conv := by
  unfold coeffIdentityK7 coeffIdentityK7_conv
  constructor
  · intro h n hn
    rw [dirichletConv_eq_divisorSum (p := 7) n]
    exact h hn
  · intro h n hn
    rw [← dirichletConv_eq_divisorSum (p := 7) n]
    exact h hn

theorem coeffIdentityK7_proved : coeffIdentityK7 := by
  unfold coeffIdentityK7
  intro n hn
  exact coeffIdentity_ind n hn

-- =====================================================================
-- §4. ИТОГ-ТЕОРЕМЫ: ζ_K7 = ζ·L(χ₇) (Re s > 1) БЕЗУСЛОВНО из coeffIdentityK7_proved
-- =====================================================================

/-- ζ_K7 = ζ·L(χ₇) на Re s > 1 БЕЗУСЛОВНО (сборка коэффициентного тождества:
общая теорема `dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`,
инстанцированная p = 7, K = K7 — аналог zetaK23_unconditional в coeff_identity23_final). -/
theorem zetaK7_unconditional {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K7 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s := by
  exact dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff (p := 7) (K := K7)
    (fun {n} hn => (coeffIdentityK7_iff_conv.mp coeffIdentityK7_proved) hn) hs

-- L(1,χ₇) = π/√7 и residue ζ_K7 = π/√7: residue K7 = π/√7 БЕЗУСЛОВНО доказан
-- в analytic_special7 (LEAN_STATUS.md); сборка L(1,χ₇) из zetaK7_unconditional
-- через specialValue-of-factorization-мост для 7 — за M3G.

end CoeffIdentity7
