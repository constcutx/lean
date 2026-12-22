import analytic_coeff
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# coeff_identity_final.lean — ФИНАЛЬНАЯ СБОРКА coefficient identity для K11
(namespace `CoeffIdentityFinal`; машина M3; mathlib @5aedf732)

ЦЕЛЬ (закрывается в конце файла):
  `theorem coeffIdentityK11_proved : AnalyticFactor.coeffIdentityK11`
т.е. для ВСЕХ n ≠ 0: a_n(K11) = Σ_{d | n} χ₁₁(d)  (a_n — число целых идеалов
нормы n в 𝓞 K11; χ₁₁ = квадратичный характер mod 11).

Структура:
  §0. КВАДРАТИЧНО-ВЗАИМНОСТНЫЙ МОСТ для произвольного простого p (копия
      самодостаточного qr_bridge.lean, который не собран в .olean):
      корень f11 = X²−X+3 mod p ⟺ (p/11) = 1 (p ≠ 2,11);
      второй корень 1−x, x ≠ 1−x при p ≠ 11; разложение
      f11 mod p = (X−x)(X−(1−x)).
  §1. KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (Kummer–Dedekind,
      primesOverSpanEquivMonicFactorsMod для K11/θ = omega11_int; exponent θ = 1):
      * расщепление (есть корень x, p ≠ 11): РОВНО два простых идеала
        (X−x)-идеал P⁺ и (X−(1−x))-идеал P⁻, оба нормы p ⟹ a_{p^k} = k+1;
      * инерция (корней нет): f11 mod p неприводим (квадратичный без корня),
        ОДИН простой идеал P нормы p² ⟹ a_{p^k} = (1+(−1)^k)/2 (0 при нечётных k)
        и a_p = 0.
  §2. ПРОСТЫЕ СТЕПЕНИ: для ЛЮБОГО простого q и любого k:
      zetaCoeff K11 (q^k) = Σ_{i=0}^k χ₁₁(q)^i:
      разбор: q = 11 (разветвлено: χ = 0), χ(q) = 1 (расщепление, QR-мост:
      корень ⟹ k+1), χ(q) = −1 (инерция; q = 2 — прямое вычисление, q ≠ 2 —
      мост) ⟹ (1+(−1)^k)/2 = Σ(−1)^i. Значения χ не вычисляются: дихотомия
      `legendreSym.eq_one_or_neg_one`.
  §3. СБОРКА: (i) мультипликативность суммы по делителям для χ₁₁
      (Σ_{d|m·n} χ = (Σ_{d|m} χ)(Σ_{d|n} χ) при gcd(m,n)=1, через
      `Nat.Coprime.divisors_mul`); (ii) индукция по n: n = q^e·m (q | n,
      e = n.factorization q, gcd(q^e, m) = 1, m < n): левая часть —
      итерация `aK_mul_of_coprime`, правая — §2 + мультипликативность суммы.

0 sorry/axiom/admit/unsafe; компиляция: LEAN_PATH=... lake env lean -R .
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticGround AnalyticFactor AnalyticCoeff

namespace CoeffIdentityFinal

-- =====================================================================
-- §0. КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: корень f11 mod p ⟺ (p/11) = 1 (копия qr_bridge)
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

/-- (−11 : ZMod p) ≠ 0 для простого p ≠ 11 -/
lemma neg_eleven_ne_zero {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    ((-11 : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ (-11 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-11) p).mp hz
  have hd' : (p : ℤ) ∣ (11 : ℤ) := (Int.dvd_neg.mp hd)
  have hdn : p ∣ 11 := Int.natCast_dvd_natCast.mp hd'
  have hpeq : 11 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 11) (a := p) (by norm_num : Nat.Prime 11) hp1).mp hdn
  exact hp11 hpeq.symm

/-- x² − x + 3 = 0 ⟹ x² = x − 3 (в любом кольце) -/
lemma sq_eq_sub_three {R : Type*} [Ring R] {x : R} (hx : x ^ 2 - x + (3 : R) = 0) :
    x ^ 2 = x - (3 : R) := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + (3 : R) = (x ^ 2 - x + (3 : R)) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- корень f11 → −11 квадрат: c := 2x−1, (2x−1)² = 4(x²−x)+1 = −12+1 = −11. -/
lemma root_f11_imp_neg_eleven_sq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    ∃ c : ZMod p, c ^ 2 = (-11 : ZMod p) := by
  refine ⟨2 * x - 1, ?_⟩
  calc
    (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
    _ = 4 * (x - 3) - 4 * x + 1 := by rw [sq_eq_sub_three hx]
    _ = (-11 : ZMod p) := by ring

/-- −11 квадрат → корень f11: x := (1+c)/2 (нужно p ≠ 2 для 2⁻¹). -/
lemma neg_eleven_sq_imp_root_f11 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ^ 2 = (-11 : ZMod p)) :
    ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0 := by
  let x : ZMod p := (1 + c) * (2 : ZMod p)⁻¹
  refine ⟨x, ?_⟩
  have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero hp2)
  have h2x : 2 * x - 1 = c := by
    dsimp [x]
    calc
      2 * ((1 + c) * (2 : ZMod p)⁻¹) - 1 = (1 + c) * (2 * (2 : ZMod p)⁻¹) - 1 := by ring
      _ = (1 + c) * 1 - 1 := by rw [h2i]
      _ = c := by ring
  have hmain : (4 : ZMod p) * (x ^ 2 - x + (3 : ZMod p)) = 0 := by
    calc
      (4 : ZMod p) * (x ^ 2 - x + (3 : ZMod p)) = (2 * x - 1) ^ 2 + (11 : ZMod p) := by ring
      _ = c ^ 2 + (11 : ZMod p) := by rw [h2x]
      _ = 0 := by
        rw [hc]
        ring
  exact (mul_eq_zero.mp hmain).resolve_left (four_ne_zero hp2)

/-- (1) корень f11 mod p ⟺ −11 — квадрат в ZMod p (p ≠ 2). -/
theorem f11_root_iff_neg_eleven_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-11 : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    exact root_f11_imp_neg_eleven_sq hx
  · rintro ⟨c, hc⟩
    exact neg_eleven_sq_imp_root_f11 hp2 hc

/-- второй корень f11: если x — корень, то и 1−x (сумма корней = 1). -/
lemma f11_second_root {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    (1 - x) ^ 2 - (1 - x) + (3 : ZMod p) = 0 := by
  calc
    (1 - x) ^ 2 - (1 - x) + (3 : ZMod p) = x ^ 2 - x + (3 : ZMod p) := by ring
    _ = 0 := hx

/-- корень x не совпадает с 1−x при p ≠ 11 (иначе 2x = 1, и c = 2x−1 = 0,
но корень даёт c² = −11, т.е. 0 = −11 и p | 11). -/
lemma root_ne_conj {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) : x ≠ 1 - x := by
  intro h
  have h2x : 2 * x = 1 := by
    calc
      2 * x = x + x := by ring
      _ = x + (1 - x) := by rw [← h]
      _ = 1 := by ring
  have hsq : (2 * x - 1) ^ 2 = (-11 : ZMod p) := by
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - 3) - 4 * x + 1 := by rw [sq_eq_sub_three hx]
      _ = (-11 : ZMod p) := by ring
  have h2x1 : 2 * x - 1 = 0 := by rw [h2x]; ring
  have h0 : (0 : ZMod p) = (-11 : ZMod p) := by
    calc
      (0 : ZMod p) = (2 * x - 1) ^ 2 := by rw [h2x1]; ring
      _ = (-11 : ZMod p) := hsq
  have h11 : (11 : ZMod p) = 0 := by
    calc
      (11 : ZMod p) = (0 : ZMod p) + (11 : ZMod p) := by simp
      _ = (-11 : ZMod p) + (11 : ZMod p) := by rw [h0]
      _ = 0 := by ring
  have hdn : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp h11
  have hpeq : 11 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 11) (a := p) (by norm_num : Nat.Prime 11) hp1).mp hdn
  exact hp11 hpeq.symm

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

/-- (2) −11 — квадрат в ZMod p ⟺ (−11/p) = 1 (p ≠ 11). -/
theorem neg_eleven_sq_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    (∃ c : ZMod p, c ^ 2 = (-11 : ZMod p)) ↔ legendreSym p (-11) = 1 := by
  have hcast : (-11 : ZMod p) = ((-11 : ℤ) : ZMod p) := by norm_num
  have h1 : (∃ c : ZMod p, c ^ 2 = ((-11 : ℤ) : ZMod p)) ↔ legendreSym p (-11) = 1 := by
    exact (isSquare_iff_sq_eq (p := p) (-11)).symm.trans
      (legendreSym.eq_one_iff p (neg_eleven_ne_zero hp11)).symm
  rw [hcast]
  exact h1

/-- χ₄(p)·(−1)^{5·(p/2)} = 1 для простого p ≠ 2. -/
private lemma chi4_mul_neg_one_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ZMod.χ₄ p * (-1 : ℤ) ^ (5 * (p / 2)) = 1 := by
  have hmod2 : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).mpr hp2
  have hχ : ZMod.χ₄ p = (-1 : ℤ) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hmod2
  rw [hχ]
  rw [← pow_add (a := (-1 : ℤ)) (m := p / 2) (n := 5 * (p / 2))]
  rw [show (p / 2) + 5 * (p / 2) = 6 * (p / 2) by omega]
  rw [pow_mul (a := (-1 : ℤ)) (m := 6) (n := p / 2)]
  have h6 : (-1 : ℤ) ^ 6 = 1 := by norm_num
  rw [h6]
  simp

/-- (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: (−11/p) = (p/11) для простого p ≠ 2. -/
theorem legendreSym_neg_eleven_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-11) = legendreSym 11 (p : ℤ) := by
  have hneg11 : (-11 : ℤ) = (-1) * ((11 : ℕ) : ℤ) := by norm_num
  have hmul := legendreSym.mul p (-1) ((11 : ℕ) : ℤ)
  calc
    legendreSym p (-11) = legendreSym p ((-1) * ((11 : ℕ) : ℤ)) := by rw [hneg11]
    _ = legendreSym p (-1) * legendreSym p ((11 : ℕ) : ℤ) := hmul
    _ = ZMod.χ₄ p * legendreSym p ((11 : ℕ) : ℤ) := by
      rw [legendreSym.at_neg_one hp2]
    _ = ZMod.χ₄ p * ((-1 : ℤ) ^ (11 / 2 * (p / 2)) * legendreSym 11 (p : ℤ)) := by
      rw [legendreSym.quadratic_reciprocity' (p := 11) (q := p) (by norm_num : 11 ≠ 2) hp2]
    _ = legendreSym 11 (p : ℤ) := by
      have hpre : ZMod.χ₄ p * (-1 : ℤ) ^ (5 * (p / 2)) = 1 := chi4_mul_neg_one_pow p hp2
      rw [← mul_assoc]
      rw [show (11 : ℕ) / 2 = 5 by norm_num]
      rw [hpre]
      simp

/-- (4) ГЛАВНЫЙ МОСТ: f11 имеет корень в ZMod p ⟺ (p/11) = 1 (p ≠ 2, 11). -/
theorem f11_root_iff_legendreSym_11 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    (∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) ↔ legendreSym 11 (p : ℤ) = 1 := by
  calc
    (∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-11 : ZMod p) :=
      f11_root_iff_neg_eleven_sq hp2
    _ ↔ legendreSym p (-11) = 1 := neg_eleven_sq_iff_legendreSym hp11
    _ ↔ legendreSym 11 (p : ℤ) = 1 := by
      rw [legendreSym_neg_eleven_eq hp2]

/-- следствие: (p/11) = −1 ⟹ у f11 mod p нет корней (p инертно в K11). -/
theorem not_root_of_legendreSym_11_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp11 : p ≠ 11) (h : legendreSym 11 (p : ℤ) = -1) :
    ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0 := by
  intro hr
  have h1 := (f11_root_iff_legendreSym_11 hp2 hp11).mp hr
  rw [h1] at h
  norm_num at h

/-- корень x даёт разложение f11 mod p = (X − x)(X − (1−x)). -/
lemma f11_mod_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    (X : (ZMod p)[X]) ^ 2 - X + C (3 : ZMod p) = (X - C x) * (X - C (1 - x)) := by
  have hsum : x + (1 - x) = (1 : ZMod p) := by ring
  have hprod : x * (1 - x) = (3 : ZMod p) := by
    calc
      x * (1 - x) = x - x ^ 2 := by ring
      _ = x - (x - 3) := by rw [sq_eq_sub_three hx]
      _ = (3 : ZMod p) := by ring
  have hmain : (X - C x) * (X - C (1 - x))
      = (X : (ZMod p)[X]) ^ 2 - X + C (3 : ZMod p) := by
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
      _ = (X : (ZMod p)[X]) ^ 2 - X + C (3 : ZMod p) := by
            rw [hsum, hprod, Polynomial.C_1]
            simp
  exact hmain.symm

-- =====================================================================
-- §1. KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (K11, θ = omega11_int)
-- =====================================================================

/-- (каст) (3 : (ZMod p)[X]) = C (3 : ZMod p) -/
lemma three_num (p : ℕ) [Fact p.Prime] : (3 : (ZMod p)[X]) = C (3 : ZMod p) := by
  rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num]
  rw [show (3 : (ZMod p)[X]) = ((3 : ℕ) : (ZMod p)[X]) by norm_num]
  exact (Polynomial.C_eq_natCast (R := ZMod p) (n := 3)).symm

/-- линейная часть: (−X + 3) степени 1 (для подсчёта natDegree/коэффициентов) -/
lemma lin_natDegree (p : ℕ) [Fact p.Prime] :
    (-X + C (3 : ZMod p) : (ZMod p)[X]).natDegree = 1 := by
  have hlin : (-X + C (3 : ZMod p) : (ZMod p)[X]) = -(X - C (3 : ZMod p)) := by ring
  rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

/-- p ∤ exponent ω11 = 1 для любого ПРОСТОГО p (условие применимости KD-биекции) -/
lemma exponent_theta_not_dvd (p : ℕ) [Fact p.Prime] :
    ¬ p ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
  rw [AnalyticCoeff.exponent_omega11_one]
  intro h
  have hp1 : p = 1 := Nat.dvd_one.mp h
  have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

/-- f11 mod p = X² − X + 3 как многочлен над ZMod p -/
def f11mod (p : ℕ) [Fact p.Prime] : (ZMod p)[X] := X ^ 2 - X + C (3 : ZMod p)

lemma f11mod_natDegree (p : ℕ) [Fact p.Prime] : (f11mod p).natDegree = 2 := by
  unfold f11mod
  have hdegX2 : (X ^ 2 : (ZMod p)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod p)))
  have hlin : (-X + C (3 : ZMod p) : (ZMod p)[X]) = -(X - C (3 : ZMod p)) := by ring
  rw [show X ^ 2 - X + C (3 : ZMod p) = (X ^ 2 : (ZMod p)[X]) + (-X + C (3 : ZMod p)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (3 : ZMod p) : (ZMod p)[X]))]
  · exact hdegX2
  · rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    rw [hdegX2]
    norm_num

lemma f11mod_monic (p : ℕ) [Fact p.Prime] : (f11mod p).Monic := by
  unfold Monic leadingCoeff
  rw [f11mod_natDegree p]
  have hrewrite : f11mod p = (X ^ 2 : (ZMod p)[X]) + (-X + C (3 : ZMod p)) := by
    unfold f11mod
    ring
  rw [hrewrite, Polynomial.coeff_add]
  have hX2 : ((X ^ 2 : (ZMod p)[X])).coeff 2 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hX2]
  have hlin0 : (-X + C (3 : ZMod p) : (ZMod p)[X]).coeff 2 = 0 := by
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lin_natDegree p]; norm_num)
  rw [hlin0]
  simp

lemma f11mod_ne_zero (p : ℕ) [Fact p.Prime] : f11mod p ≠ 0 := by
  intro h
  have hd : (f11mod p).natDegree = 0 := by simp [h]
  rw [f11mod_natDegree p] at hd
  norm_num at hd

/-- нет корней (в форме x²−x+3) ⟹ f11 mod p неприводим (deg 2 над полем) -/
lemma f11mod_irreducible_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) :
    Irreducible (f11mod p) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f11mod_natDegree p]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f11mod] using hx

/-- map minpoly ℤ ω11 = f11 mod p (числовая форма → C-форма) -/
lemma minpoly_map_eq_f11mod (p : ℕ) [Fact p.Prime] :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega11_int : 𝓞 K11)) = f11mod p := by
  unfold f11mod
  rw [AnalyticCoeff.minpolyZ_omega11]
  rw [AnalyticCoeff.pZ11_map]
  exact congrArg (fun t : (ZMod p)[X] => X ^ 2 - X + t) (three_num p)

/-- f11mod p ∈ monicFactorsMod ω11 p при отсутствии корней -/
lemma f11mod_mem_monicFactors (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) :
    f11mod p ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) p := by
  change f11mod p ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpoly_map_eq_f11mod p]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (f11mod_ne_zero p)]
  exact ⟨f11mod_irreducible_of_no_root p hnroot, f11mod_monic p, dvd_rfl⟩

/-- простой идеал над (p) при отсутствии корней (единственный; KD) -/
def PinertKD (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨f11mod p, f11mod_mem_monicFactors p hnroot⟩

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

/-- классификация: любой монический фактор minpoly mod p (нет корней) равен f11mod p -/
lemma inert_classify {p : ℕ} [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset) :
    Q = f11mod p := by
  rw [minpoly_map_eq_f11mod p] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := f11mod p) hQ
    (f11mod_irreducible_of_no_root p hnroot) (f11mod_monic p)

/-- классификация: любой простой над (p) равен PinertKD (нет корней) -/
lemma primesOver_inert_eq (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) (P : Ideal (𝓞 K11))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    P = (PinertKD p hnroot : Ideal (𝓞 K11)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := p) (exponent_theta_not_dvd p)
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = f11mod p := inert_classify hnroot hQm
  have hsub : P' = PinertKD p hnroot := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨f11mod p, f11mod_mem_monicFactors p hnroot⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = PinertKD p hnroot := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub

/-- инерция PinertKD = 2 (степень f11mod) -/
lemma PinertKD_inertia (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) :
    ((PinertKD p hnroot : Ideal (𝓞 K11)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := p) (exponent_theta_not_dvd p)
    (Q := f11mod p) (f11mod_mem_monicFactors p hnroot)
  rw [f11mod_natDegree p] at h'
  simpa [PinertKD] using h'

/-- absNorm PinertKD = p² (инертный случай) -/
lemma PinertKD_norm (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) :
    Ideal.absNorm (PinertKD p hnroot : Ideal (𝓞 K11)) = p ^ 2 := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PinertKD p hnroot : Ideal (𝓞 K11)))]
  rw [PinertKD_inertia p hnroot]

/-- нет идеалов нормы p (инертный случай) -/
lemma no_ideal_norm_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) :
    IsEmpty {I : Ideal (𝓞 K11) // Ideal.absNorm I = p} := by
  refine ⟨fun I => ?_⟩
  rcases I with ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
    AnalyticCoeff.mem_primesOver_of_absNorm_prime I (Fact.out : Nat.Prime p) hI
  have hIp : I = (PinertKD p hnroot : Ideal (𝓞 K11)) := primesOver_inert_eq p hnroot I hov
  rw [hIp] at hI
  rw [PinertKD_norm p hnroot] at hI
  have hI2 : p * p = p := by simpa [pow_two] using hI
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hle : p * 2 ≤ p := by
    calc
      p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      _ = p := hI2
  omega

/-- a_p(K11) = 0 (инертный случай) -/
theorem aK_inert_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) : aK K11 p = 0 := by
  unfold aK
  exact AnalyticCoeff.natCard_eq_zero_of_isEmpty (no_ideal_norm_of_no_root p hnroot)

/-- ζ-коэффициенты инертного p: zetaCoeff K11 (p^k) = (1+(−1)^k)/2 -/
theorem zetaCoeff_inert_pow_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) (k : ℕ) :
    zetaCoeff K11 (p ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  AnalyticCoeff.PowerCoeff.zetaCoeff_inert_pow (q := p)
    (P := (PinertKD p hnroot : Ideal (𝓞 K11))) (Fact.out : p.Prime)
    (PinertKD_norm p hnroot)
    (fun Q hQp hQl => primesOver_inert_eq p hnroot Q ⟨hQp, hQl⟩) k

-- ---------------------------------------------------------------------
-- §1b. РАСЩЕПЛЕНИЕ: корень x даёт РОВНО два простых идеала P⁺ = (p, ω−x),
-- P⁻ = (p, ω−(1−x)) над (p); оба нормы p (инерция 1).
-- ---------------------------------------------------------------------

/-- map minpoly ℤ ω11 = (X−Cx)(X−C(1−x)) при наличии корня x -/
lemma minpoly_map_eq_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega11_int : 𝓞 K11)) =
      (X - C x) * (X - C (1 - x)) := by
  rw [AnalyticCoeff.minpolyZ_omega11]
  rw [AnalyticCoeff.pZ11_map]
  rw [three_num p]
  exact f11_mod_splits hx

/-- (X−Cx) ∈ monicFactorsMod ω11 p при наличии корня x -/
lemma split_factorA_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) p := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (1 - x), rfl⟩⟩

/-- (X−C(1−x)) ∈ monicFactorsMod ω11 p при наличии корня x -/
lemma split_factorB_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    (X - C (1 - x)) ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) p := by
  change (X - C (1 - x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (1 - x), Polynomial.monic_X_sub_C (1 - x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- первый простой идеал над (p): отвечает фактору X−x -/
def PsplitA (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй простой идеал над (p): отвечает фактору X−(1−x) -/
def PsplitB (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := p)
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
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset) :
    Q = X - C x ∨ Q = X - C (1 - x) := by
  rw [minpoly_map_eq_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod p) (A := X - C x) (B := X - C (1 - x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (1 - x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (1 - x))

/-- классификация: любой простой над (p) равен PsplitA или PsplitB -/
lemma primesOver_split_eq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) (P : Ideal (𝓞 K11))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    P = (PsplitA p hx : Ideal (𝓞 K11)) ∨ P = (PsplitB p hx : Ideal (𝓞 K11)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := p) (exponent_theta_not_dvd p)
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
    exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub
  · right
    have hsub : P' = PsplitB p hx := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨X - C (1 - x), split_factorB_mem hx⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = PsplitB p hx := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub

/-- инерция PsplitA = 1 -/
lemma PsplitA_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    ((PsplitA p hx : Ideal (𝓞 K11)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1 -/
lemma PsplitB_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    ((PsplitB p hx : Ideal (𝓞 K11)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C (1 - x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- absNorm PsplitA = p -/
lemma PsplitA_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    Ideal.absNorm (PsplitA p hx : Ideal (𝓞 K11)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitA p hx : Ideal (𝓞 K11)))]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = p -/
lemma PsplitB_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    Ideal.absNorm (PsplitB p hx : Ideal (𝓞 K11)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitB p hx : Ideal (𝓞 K11)))]
  rw [PsplitB_inertia hx]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ 1−x при p ≠ 11; разные факторы X−x, X−(1−x)) -/
lemma PsplitA_ne_PsplitB {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) :
    (PsplitA p hx : Ideal (𝓞 K11)) ≠ (PsplitB p hx : Ideal (𝓞 K11)) := by
  intro h
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := p) (exponent_theta_not_dvd p)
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
  exact (root_ne_conj hp11 hx) hxeq

/-- расщепившееся p (корень x есть): a_{p^k} = k+1 -/
theorem aK_split_pow_of_root (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11) {x : ZMod p}
    (hx : x ^ 2 - x + (3 : ZMod p) = 0) (k : ℕ) : aK K11 (p ^ k) = k + 1 :=
  AnalyticCoeff.aK_split_pow (q := p) (A := (PsplitA p hx : Ideal (𝓞 K11)))
    (B := (PsplitB p hx : Ideal (𝓞 K11))) (Fact.out : p.Prime)
    (PsplitA_norm hx) (PsplitB_norm hx) (PsplitA_ne_PsplitB hp11 hx)
    (AnalyticCoeff.PowerCoeff.isPrime_of_primesOver (PsplitA p hx))
    (AnalyticCoeff.PowerCoeff.isPrime_of_primesOver (PsplitB p hx))
    (fun Q hQp hQl => primesOver_split_eq hx Q ⟨hQp, hQl⟩) k

/-- расщепившееся p: a_p = 2 -/
theorem aK_split_of_root (p : ℕ) [Fact p.Prime] (hp11 : p ≠ 11)
    (hroot : ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) : aK K11 p = 2 := by
  rcases hroot with ⟨x, hx⟩
  have h1 := aK_split_pow_of_root p hp11 hx 1
  norm_num at h1
  exact h1

-- =====================================================================
-- §2. ПРОСТЫЕ СТЕПЕНИ для ЛЮБОГО простого q:
-- zetaCoeff K11 (q^k) = Σ_{i=0}^k χ₁₁(q)^i  (W-D2, полное покрытие q)
-- =====================================================================

/-- (q : ZMod 11) ≠ 0 для простого q ≠ 11 -/
lemma zmod_ne_zero_of_prime_ne {q : ℕ} (hq : q.Prime) (hq11 : q ≠ 11) : (q : ZMod 11) ≠ 0 := by
  intro hz
  have hd : 11 ∣ q := (ZMod.natCast_eq_zero_iff q 11).mp hz
  have heq : q = 11 :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := 11) hq (by norm_num : 11 ≠ 1)).mp hd
  exact hq11 heq

/-- q = 2 не может иметь χ(q) = 1: (2/11) = −1 -/
lemma two_not_χ_one (h : legendreSym 11 (2 : ℤ) = 1) : False := by
  have h2 := AnalyticFactor.legendreSym_11_two
  rw [h2] at h
  norm_num at h

/-- у f11 нет корней mod 2 -/
lemma no_root_mod_two : ¬ ∃ x : ZMod 2, x ^ 2 - x + (3 : ZMod 2) = 0 := by
  decide

/-- ГЛАВНАЯ ЛЕММА ПРОСТЫХ СТЕПЕНЕЙ: для любого простого q и любого k,
zetaCoeff K11 (q^k) = Σ_{i ≤ k} χ₁₁(q)^i (разбор: q=11 разветвлено;
χ(q)=1: расщепление через QR-мост; χ(q)=−1: инерция; дихотомия
legendreSym.eq_one_or_neg_one). -/
theorem localPowerCoeff_general (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K11 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 11 q) ^ i := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq11 : q = 11
  · subst q
    exact AnalyticCoeff.PowerCoeff.localPowerCoeffGoal_K11_eleven hq k
  · have hzn : (q : ZMod 11) ≠ 0 := zmod_ne_zero_of_prime_ne hq hq11
    rcases legendreSym.eq_one_or_neg_one (p := 11) (a := (q : ℤ)) hzn with hχ1 | hχm1
    · -- χ(q) = 1: q расщепляется (мост QR: корень существует ⟹ a_{q^k} = k+1)
      have hq2 : q ≠ 2 := by
        intro h2
        subst q
        exact two_not_χ_one hχ1
      have hroot : ∃ x : ZMod q, x ^ 2 - x + (3 : ZMod q) = 0 :=
        (f11_root_iff_legendreSym_11 (p := q) hq2 hq11).mpr hχ1
      have hχ : chiNat 11 q = (1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 11) (a := q), hχ1]
        norm_num
      have hL : zetaCoeff K11 (q ^ k) = (k + 1 : ℂ) := by
        rcases hroot with ⟨x, hx⟩
        unfold zetaCoeff
        rw [aK_split_pow_of_root q hq11 hx k]
        norm_num
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 11 q) ^ i) = (k + 1 : ℂ) := by
        rw [hχ]
        simp
      exact hL.trans hR.symm
    · -- χ(q) = −1: q инертно (корней нет: q=2 — прямо, q≠2 — мост QR)
      have hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (3 : ZMod q) = 0 := by
        by_cases hq2 : q = 2
        · subst q
          exact no_root_mod_two
        · exact not_root_of_legendreSym_11_neg_one (p := q) hq2 hq11 hχm1
      have hχ : chiNat 11 q = (-1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 11) (a := q), hχm1]
        norm_num
      have hL : zetaCoeff K11 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
        zetaCoeff_inert_pow_of_no_root q hnroot k
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 11 q) ^ i) = (1 + (-1 : ℂ) ^ k) / 2 := by
        rw [hχ]
        exact AnalyticFactor.sum_negOne_pow_range k
      exact hL.trans hR.symm

/-- простые степени: zetaCoeff K11 (q^k) = Σ_{d | q^k} χ₁₁(d) -/
theorem primePow_identity (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K11 (q ^ k) = ∑ d ∈ (q ^ k).divisors, chiNat 11 d := by
  rw [localPowerCoeff_general q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (AnalyticFactor.chiNat_pow 11 q i).symm

-- =====================================================================
-- §3. СБОРКА: ∀ n ≠ 0: a_n(K11) = Σ_{d | n} χ₁₁(d)  (coeffIdentityK11)
-- =====================================================================
--
-- (i) сумма по делителям мультипликативна по взаимно простым m, n:
--     (1⍟χ)(m·n) = (1⍟χ)(m)·(1⍟χ)(n), через биекцию делителей
--     `Nat.Coprime.divisors_mul` (произведения попарно однозначны).
-- (ii) индукция по n: n = q^e·m, где q | n — простое, e = n.factorization q,
--     m = n / q^e (тогда q^e | n по `Prime.pow_dvd_iff_le_factorization`,
--     gcd(q^e, m) = 1 по `factorization_mul`+`coprime_iff_not_dvd`,
--     m < n по `Nat.div_lt_self`); левая часть: `aK_mul_of_coprime` +
--     `primePow_identity`; правая: (i) + `primePow_identity`.

/-- мультипликативность суммы по делителям χ₁₁: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) (через
`Nat.Coprime.divisors_mul`: делители m·n = попарные произведения делителей m и n). -/
lemma divisorSumChi_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chiNat 11 d) =
      (∑ d ∈ m.divisors, chiNat 11 d) * (∑ d ∈ n.divisors, chiNat 11 d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 11 (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chiNat 11 d) * (∑ d ∈ n.divisors, chiNat 11 d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 11 (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chiNat 11 (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun p : ℕ × ℕ => chiNat 11 (p.1 * p.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chiNat 11 (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chiNat 11 a) * (∑ b ∈ n.divisors, chiNat 11 b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact AnalyticCoeff.chiNat11_mul a b

/-- индукционный шаг сборки (сильная индукция по n) -/
private theorem coeffIdentity_ind : ∀ n : ℕ, n ≠ 0 →
    zetaCoeff K11 n = ∑ d ∈ n.divisors, chiNat 11 d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [AnalyticFactor.zetaCoeff_one (K := K11)]
        exact (AnalyticFactor.divisorSumChiNat11_one).symm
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
          zetaCoeff K11 n = ((aK K11 (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK K11 m * aK K11 (q ^ e) : ℕ) : ℂ) := by
            rw [AnalyticCoeff.aK_mul_of_coprime hm0 hqe0 hcop.symm]
          _ = ((aK K11 m : ℂ) * (aK K11 (q ^ e) : ℂ)) := by
            norm_num
          _ = zetaCoeff K11 m * zetaCoeff K11 (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chiNat 11 d) * (∑ d ∈ (q ^ e).divisors, chiNat 11 d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chiNat 11 d := by
            exact (divisorSumChi_mul (m := m) (n := q ^ e) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chiNat 11 d := by
            rw [hnm]

/-- ФИНАЛЬНАЯ ЦЕЛЬ W-D2: полное коэффициентное тождество для K11:
для ВСЕХ n ≠ 0 число a_n(K11) целых идеалов нормы n равно Σ_{d | n} χ₁₁(d). -/
theorem coeffIdentityK11_proved : AnalyticFactor.coeffIdentityK11 := by
  unfold AnalyticFactor.coeffIdentityK11
  intro n hn
  exact coeffIdentity_ind n hn

end CoeffIdentityFinal
