import analytic_coeff23
import analytic_special
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# coeff_identity23_final.lean — ФИНАЛЬНАЯ СБОРКА coefficient identity для K23
(namespace `CoeffIdentity23Final`; машина M3; mathlib @5aedf732)

ПОЛНЫЙ АНАЛОГ `coeff_identity_final.lean` (K11) для K23 = WitnessP23.K23
(ℚ(√−23), 𝓞 = ℤ[ω23], ω23² = ω23 − 6, f23 = X²−X+6), с заменами 11→23,
3→6, χ₁₁ → χ₂₃. Всё БЕЗУСЛОВНО (0 sorry/axiom/admit/unsafe).

ЦЕЛЬ (закрывается в конце файла):
  `theorem coeffIdentityK23_proved : AnalyticCoeff23.coeffIdentityK23`
т.е. для ВСЕХ n ≠ 0: a_n(K23) = Σ_{d | n} χ₂₃(d)  (a_n — число целых идеалов
нормы n в 𝓞 K23; χ₂₃ = квадратичный характер mod 23).

Структура (зеркало coeff_identity_final.lean для K11):
  §0. КВАДРАТИЧНО-ВЗАИМНОСТНЫЙ МОСТ для произвольного простого p:
      корень f23 = X²−X+6 mod p ⟺ (p/23) = 1 (p ≠ 2,23):
      (2x−1)² = 4(x²−x)+1 = −24+1 = −23; обратно x = (1+c)/2;
      QR: (−23/p) = (−1/p)(23/p) = χ₄(p)·(−1)^{11·(p/2)}·(p/23) = (p/23),
      т.к. χ₄(p) = (−1)^{(p/2)} и χ₄(p)·χ₄(p)^{11} = χ₄(p)^{12} = 1
      (12 — чётно; для K11 было 6 — тот же паттерн с 11 = (23−1)/2);
      второй корень 1−x, x ≠ 1−x при p ≠ 23; разложение
      f23 mod p = (X−x)(X−(1−x)).
  §1. KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (Kummer–Dedekind,
      primesOverSpanEquivMonicFactorsMod для K23/θ = omega23_int; exponent θ = 1):
      * инерция (корней нет): ОДИН простой идеал P нормы p² ⟹
        a_{p^k} = (1+(−1)^k)/2 (0 при нечётных k), a_p = 0;
      * расщепление (есть корень x, p ≠ 23): РОВНО два простых идеала
        (X−x)-идеал P⁺ и (X−(1−x))-идеал P⁻, оба нормы p ⟹ a_{p^k} = k+1
        (общий счёт: идеалы нормы q^k суть A^i·B^{k−i}, i = 0..k — новая
        лемма `aK_split_pow_general`, т.к. в analytic_coeff23 есть только
        aK_split_sq/aK_split_cube для k = 2, 3).
  §2. ПРОСТЫЕ СТЕПЕНИ: для ЛЮБОГО простого q и любого k:
      zetaCoeff K23 (q^k) = Σ_{i=0}^k χ₂₃(q)^i:
      разбор: q = 23 (разветвлено: χ = 0, localPowerCoeffGoal_K23_twentythree),
      χ(q) = 1 (расщепление: q = 2 — прямо (χ₂₃(2) = 1: 2 расщеплён, корень
      mod 2 есть!), q ≠ 2 — QR-мост ⟹ корень ⟹ k+1), χ(q) = −1 (инерция:
      q ≠ 2 автоматически из (2/23) = 1; мост ⟹ корней нет ⟹ (1+(−1)^k)/2).
      Значения χ не вычисляются: дихотомия `legendreSym.eq_one_or_neg_one`.
  §3. СБОРКА: (i) мультипликативность суммы по делителям для χ₂₃
      (Σ_{d|m·n} χ = (Σ_{d|m} χ)(Σ_{d|n} χ) при gcd(m,n)=1, через
      `Nat.Coprime.divisors_mul`; χ₂₃ мультипликативен, т.к. χ = (·/23) —
      гомоморфизм: `chiNat23_mul`); (ii) индукция по n: n = q^e·m
      (левая часть — итерация `aK_mul`, правая — §2 + мультипликативность).
  §4. ИТОГ-ТЕОРЕМЫ:
      (1) coeffIdentityK23_proved : AnalyticCoeff23.coeffIdentityK23;
      (2) zetaK23_unconditional: ζ_K23(s) = ζ(s)·L(s,χ₂₃) при Re s > 1
          (сборка `AnalyticCoeff23.zetaK23_factor_of_coeffIdentity`);
      (3) specialValue_K23_unconditional: L(1,χ₂₃) = 3π/√23 БЕЗУСЛОВНО
          (подстановка в `AnalyticSpecial.specialValue_K23_three_of_factorization`);
      (4) residue-витрина ζ_K23 = 3π/√23 уже доказана в analytic_special
          (`dedekindZeta_residue_K23_three` / `residue_value_K23`) — остаётся.

0 sorry/axiom/admit/unsafe; компиляция: LEAN_PATH=... lake env lean -R .
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticFactor AnalyticCoeff23 WitnessP23

namespace CoeffIdentity23Final

-- =====================================================================
-- §0. КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: корень f23 mod p ⟺ (p/23) = 1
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

/-- (−23 : ZMod p) ≠ 0 для простого p ≠ 23 -/
lemma neg_twentythree_ne_zero {p : ℕ} [Fact p.Prime] (hp23 : p ≠ 23) :
    ((-23 : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ (-23 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-23) p).mp hz
  have hd' : (p : ℤ) ∣ (23 : ℤ) := (Int.dvd_neg.mp hd)
  have hdn : p ∣ 23 := Int.natCast_dvd_natCast.mp hd'
  have hpeq : 23 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 23) (a := p) (by norm_num : Nat.Prime 23) hp1).mp hdn
  exact hp23 hpeq.symm

/-- x² − x + 6 = 0 ⟹ x² = x − 6 (в любом кольце) -/
lemma sq_eq_sub_six {R : Type*} [Ring R] {x : R} (hx : x ^ 2 - x + (6 : R) = 0) :
    x ^ 2 = x - (6 : R) := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + (6 : R) = (x ^ 2 - x + (6 : R)) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- корень f23 → −23 квадрат: c := 2x−1, (2x−1)² = 4(x²−x)+1 = −24+1 = −23. -/
lemma root_f23_imp_neg_twentythree_sq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    ∃ c : ZMod p, c ^ 2 = (-23 : ZMod p) := by
  refine ⟨2 * x - 1, ?_⟩
  calc
    (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
    _ = 4 * (x - 6) - 4 * x + 1 := by rw [sq_eq_sub_six hx]
    _ = (-23 : ZMod p) := by ring

/-- −23 квадрат → корень f23: x := (1+c)/2 (нужно p ≠ 2 для 2⁻¹). -/
lemma neg_twentythree_sq_imp_root_f23 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ^ 2 = (-23 : ZMod p)) :
    ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0 := by
  let x : ZMod p := (1 + c) * (2 : ZMod p)⁻¹
  refine ⟨x, ?_⟩
  have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero hp2)
  have h2x : 2 * x - 1 = c := by
    dsimp [x]
    calc
      2 * ((1 + c) * (2 : ZMod p)⁻¹) - 1 = (1 + c) * (2 * (2 : ZMod p)⁻¹) - 1 := by ring
      _ = (1 + c) * 1 - 1 := by rw [h2i]
      _ = c := by ring
  have hmain : (4 : ZMod p) * (x ^ 2 - x + (6 : ZMod p)) = 0 := by
    calc
      (4 : ZMod p) * (x ^ 2 - x + (6 : ZMod p)) = (2 * x - 1) ^ 2 + (23 : ZMod p) := by ring
      _ = c ^ 2 + (23 : ZMod p) := by rw [h2x]
      _ = 0 := by
        rw [hc]
        ring
  exact (mul_eq_zero.mp hmain).resolve_left (four_ne_zero hp2)

/-- (1) корень f23 mod p ⟺ −23 — квадрат в ZMod p (p ≠ 2). -/
theorem f23_root_iff_neg_twentythree_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-23 : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    exact root_f23_imp_neg_twentythree_sq hx
  · rintro ⟨c, hc⟩
    exact neg_twentythree_sq_imp_root_f23 hp2 hc

/-- второй корень f23: если x — корень, то и 1−x (сумма корней = 1). -/
lemma f23_second_root {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    (1 - x) ^ 2 - (1 - x) + (6 : ZMod p) = 0 := by
  calc
    (1 - x) ^ 2 - (1 - x) + (6 : ZMod p) = x ^ 2 - x + (6 : ZMod p) := by ring
    _ = 0 := hx

/-- корень x не совпадает с 1−x при p ≠ 23 (иначе 2x = 1, и c = 2x−1 = 0,
но корень даёт c² = −23, т.е. 0 = −23 и p | 23). -/
lemma root_ne_conj {p : ℕ} [Fact p.Prime] (hp23 : p ≠ 23) {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) : x ≠ 1 - x := by
  intro h
  have h2x : 2 * x = 1 := by
    calc
      2 * x = x + x := by ring
      _ = x + (1 - x) := by rw [← h]
      _ = 1 := by ring
  have hsq : (2 * x - 1) ^ 2 = (-23 : ZMod p) := by
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - 6) - 4 * x + 1 := by rw [sq_eq_sub_six hx]
      _ = (-23 : ZMod p) := by ring
  have h2x1 : 2 * x - 1 = 0 := by rw [h2x]; ring
  have h0 : (0 : ZMod p) = (-23 : ZMod p) := by
    calc
      (0 : ZMod p) = (2 * x - 1) ^ 2 := by rw [h2x1]; ring
      _ = (-23 : ZMod p) := hsq
  have h23 : (23 : ZMod p) = 0 := by
    calc
      (23 : ZMod p) = (0 : ZMod p) + (23 : ZMod p) := by simp
      _ = (-23 : ZMod p) + (23 : ZMod p) := by rw [h0]
      _ = 0 := by ring
  have hdn : p ∣ 23 := (ZMod.natCast_eq_zero_iff 23 p).mp h23
  have hpeq : 23 = p := by
    have hp1 : p ≠ 1 := by
      have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    exact (Nat.Prime.dvd_iff_eq (p := 23) (a := p) (by norm_num : Nat.Prime 23) hp1).mp hdn
  exact hp23 hpeq.symm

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

/-- (2) −23 — квадрат в ZMod p ⟺ (−23/p) = 1 (p ≠ 23). -/
theorem neg_twentythree_sq_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp23 : p ≠ 23) :
    (∃ c : ZMod p, c ^ 2 = (-23 : ZMod p)) ↔ legendreSym p (-23) = 1 := by
  have hcast : (-23 : ZMod p) = ((-23 : ℤ) : ZMod p) := by norm_num
  have h1 : (∃ c : ZMod p, c ^ 2 = ((-23 : ℤ) : ZMod p)) ↔ legendreSym p (-23) = 1 := by
    exact (isSquare_iff_sq_eq (p := p) (-23)).symm.trans
      (legendreSym.eq_one_iff p (neg_twentythree_ne_zero hp23)).symm
  rw [hcast]
  exact h1

/-- χ₄(p)·(−1)^{11·(p/2)} = 1 для простого p ≠ 2: χ₄(p) = (−1)^{(p/2)} и
χ₄(p)·χ₄(p)^{11} = χ₄(p)^{12} = ((−1)¹²)^{(p/2)} = 1 (12 — чётно;
для K11 было 6 = 2·(11−1)/2·…, здесь 12 = 2·(23−1)/2·… — тот же паттерн). -/
private lemma chi4_mul_neg_one_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ZMod.χ₄ p * (-1 : ℤ) ^ (11 * (p / 2)) = 1 := by
  have hmod2 : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).mpr hp2
  have hχ : ZMod.χ₄ p = (-1 : ℤ) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hmod2
  rw [hχ]
  rw [← pow_add (a := (-1 : ℤ)) (m := p / 2) (n := 11 * (p / 2))]
  rw [show (p / 2) + 11 * (p / 2) = 12 * (p / 2) by omega]
  rw [pow_mul (a := (-1 : ℤ)) (m := 12) (n := p / 2)]
  have h12 : (-1 : ℤ) ^ 12 = 1 := by norm_num
  rw [h12]
  simp

/-- (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: (−23/p) = (p/23) для простого p ≠ 2.
Цепочка: (−23/p) = (−1/p)·(23/p) (мультипликативность), (−1/p) = χ₄(p),
(23/p) = (−1)^{(23/2)·(p/2)}·(p/23) = (−1)^{11·(p/2)}·(p/23) (QR в mathlib),
и χ₄(p)·(−1)^{11·(p/2)} = 1 (chi4_mul_neg_one_pow: 12 чётно). -/
theorem legendreSym_neg_twentythree_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-23) = legendreSym 23 (p : ℤ) := by
  have hneg23 : (-23 : ℤ) = (-1) * ((23 : ℕ) : ℤ) := by norm_num
  have hmul := legendreSym.mul p (-1) ((23 : ℕ) : ℤ)
  calc
    legendreSym p (-23) = legendreSym p ((-1) * ((23 : ℕ) : ℤ)) := by rw [hneg23]
    _ = legendreSym p (-1) * legendreSym p ((23 : ℕ) : ℤ) := hmul
    _ = ZMod.χ₄ p * legendreSym p ((23 : ℕ) : ℤ) := by
      rw [legendreSym.at_neg_one hp2]
    _ = ZMod.χ₄ p * ((-1 : ℤ) ^ (23 / 2 * (p / 2)) * legendreSym 23 (p : ℤ)) := by
      rw [legendreSym.quadratic_reciprocity' (p := 23) (q := p) (by norm_num : 23 ≠ 2) hp2]
    _ = legendreSym 23 (p : ℤ) := by
      have hpre : ZMod.χ₄ p * (-1 : ℤ) ^ (11 * (p / 2)) = 1 := chi4_mul_neg_one_pow p hp2
      rw [← mul_assoc]
      rw [show (23 : ℕ) / 2 = 11 by norm_num]
      rw [hpre]
      simp

/-- (4) ГЛАВНЫЙ МОСТ: f23 имеет корень в ZMod p ⟺ (p/23) = 1 (p ≠ 2, 23). -/
theorem f23_root_iff_legendreSym_23 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp23 : p ≠ 23) :
    (∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) ↔ legendreSym 23 (p : ℤ) = 1 := by
  calc
    (∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-23 : ZMod p) :=
      f23_root_iff_neg_twentythree_sq hp2
    _ ↔ legendreSym p (-23) = 1 := neg_twentythree_sq_iff_legendreSym hp23
    _ ↔ legendreSym 23 (p : ℤ) = 1 := by
      rw [legendreSym_neg_twentythree_eq hp2]

/-- следствие: (p/23) = −1 ⟹ у f23 mod p нет корней (p инертно в K23). -/
theorem not_root_of_legendreSym_23_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp23 : p ≠ 23) (h : legendreSym 23 (p : ℤ) = -1) :
    ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0 := by
  intro hr
  have h1 := (f23_root_iff_legendreSym_23 hp2 hp23).mp hr
  rw [h1] at h
  norm_num at h

/-- корень x даёт разложение f23 mod p = (X − x)(X − (1−x)). -/
lemma f23_mod_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    (X : (ZMod p)[X]) ^ 2 - X + C (6 : ZMod p) = (X - C x) * (X - C (1 - x)) := by
  have hsum : x + (1 - x) = (1 : ZMod p) := by ring
  have hprod : x * (1 - x) = (6 : ZMod p) := by
    calc
      x * (1 - x) = x - x ^ 2 := by ring
      _ = x - (x - 6) := by rw [sq_eq_sub_six hx]
      _ = (6 : ZMod p) := by ring
  have hmain : (X - C x) * (X - C (1 - x))
      = (X : (ZMod p)[X]) ^ 2 - X + C (6 : ZMod p) := by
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
      _ = (X : (ZMod p)[X]) ^ 2 - X + C (6 : ZMod p) := by
            rw [hsum, hprod, Polynomial.C_1]
            simp
  exact hmain.symm

-- =====================================================================
-- §1. KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (K23, θ = omega23_int)
-- =====================================================================

/-- (каст) (6 : (ZMod p)[X]) = C (6 : ZMod p) -/
lemma six_num (p : ℕ) : (6 : (ZMod p)[X]) = C (6 : ZMod p) := by
  rw [show (6 : ZMod p) = ((6 : ℕ) : ZMod p) by norm_num]
  rw [show (6 : (ZMod p)[X]) = ((6 : ℕ) : (ZMod p)[X]) by norm_num]
  exact (Polynomial.C_eq_natCast (R := ZMod p) (n := 6)).symm

/-- линейная часть: (−X + 6) степени 1 (для подсчёта natDegree/коэффициентов) -/
lemma lin_natDegree (p : ℕ) [Fact p.Prime] :
    (-X + C (6 : ZMod p) : (ZMod p)[X]).natDegree = 1 := by
  have hlin : (-X + C (6 : ZMod p) : (ZMod p)[X]) = -(X - C (6 : ZMod p)) := by ring
  rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

/-- p ∤ exponent ω23 = 1 для любого ПРОСТОГО p (условие применимости KD-биекции) -/
lemma exponent_theta_not_dvd (p : ℕ) [Fact p.Prime] :
    ¬ p ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  intro h
  have hp1 : p = 1 := Nat.dvd_one.mp h
  have h2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

/-- f23 mod p = X² − X + 6 как многочлен над ZMod p -/
def f23mod (p : ℕ) [Fact p.Prime] : (ZMod p)[X] := X ^ 2 - X + C (6 : ZMod p)

lemma f23mod_natDegree (p : ℕ) [Fact p.Prime] : (f23mod p).natDegree = 2 := by
  unfold f23mod
  have hdegX2 : (X ^ 2 : (ZMod p)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod p)))
  have hlin : (-X + C (6 : ZMod p) : (ZMod p)[X]) = -(X - C (6 : ZMod p)) := by ring
  rw [show X ^ 2 - X + C (6 : ZMod p) = (X ^ 2 : (ZMod p)[X]) + (-X + C (6 : ZMod p)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (6 : ZMod p) : (ZMod p)[X]))]
  · exact hdegX2
  · rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    rw [hdegX2]
    norm_num

lemma f23mod_monic (p : ℕ) [Fact p.Prime] : (f23mod p).Monic := by
  unfold Monic leadingCoeff
  rw [f23mod_natDegree p]
  have hrewrite : f23mod p = (X ^ 2 : (ZMod p)[X]) + (-X + C (6 : ZMod p)) := by
    unfold f23mod
    ring
  rw [hrewrite, Polynomial.coeff_add]
  have hX2 : ((X ^ 2 : (ZMod p)[X])).coeff 2 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hX2]
  have hlin0 : (-X + C (6 : ZMod p) : (ZMod p)[X]).coeff 2 = 0 := by
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lin_natDegree p]; norm_num)
  rw [hlin0]
  simp

lemma f23mod_ne_zero (p : ℕ) [Fact p.Prime] : f23mod p ≠ 0 := by
  intro h
  have hd : (f23mod p).natDegree = 0 := by simp [h]
  rw [f23mod_natDegree p] at hd
  norm_num at hd

/-- нет корней (в форме x²−x+6) ⟹ f23 mod p неприводим (deg 2 над полем) -/
lemma f23mod_irreducible_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) :
    Irreducible (f23mod p) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f23mod_natDegree p]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f23mod] using hx

/-- pZ23 mod p = X² − X + 6 для произвольного p (карта коэффициентов) -/
lemma pZ23_map (p : ℕ) :
    map (Int.castRingHom (ZMod p)) pZ23 = (X : (ZMod p)[X]) ^ 2 - X + (6 : (ZMod p)[X]) := by
  simp [pZ23]

/-- map minpoly ℤ ω23 = f23 mod p (числовая форма → C-форма) -/
lemma minpoly_map_eq_f23mod (p : ℕ) [Fact p.Prime] :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega23_int : 𝓞 K23)) = f23mod p := by
  unfold f23mod
  rw [minpolyZ_omega23, pZ23_map, six_num p]

/-- f23mod p ∈ monicFactorsMod ω23 p при отсутствии корней -/
lemma f23mod_mem_monicFactors (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) :
    f23mod p ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) p := by
  change f23mod p ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpoly_map_eq_f23mod p]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (f23mod_ne_zero p)]
  exact ⟨f23mod_irreducible_of_no_root p hnroot, f23mod_monic p, dvd_rfl⟩

/-- простой идеал над (p) при отсутствии корней (единственный; KD) -/
def PinertKD (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨f23mod p, f23mod_mem_monicFactors p hnroot⟩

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

/-- классификация: любой монический фактор minpoly mod p (нет корней) равен f23mod p -/
lemma inert_classify {p : ℕ} [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset) :
    Q = f23mod p := by
  rw [minpoly_map_eq_f23mod p] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := f23mod p) hQ
    (f23mod_irreducible_of_no_root p hnroot) (f23mod_monic p)

/-- классификация: любой простой над (p) равен PinertKD (нет корней) -/
lemma primesOver_inert_eq (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) (P : Ideal (𝓞 K23))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    P = (PinertKD p hnroot : Ideal (𝓞 K23)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := p) (exponent_theta_not_dvd p)
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = f23mod p := inert_classify hnroot hQm
  have hsub : P' = PinertKD p hnroot := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨f23mod p, f23mod_mem_monicFactors p hnroot⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = PinertKD p hnroot := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub

/-- инерция PinertKD = 2 (степень f23mod) -/
lemma PinertKD_inertia (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) :
    ((PinertKD p hnroot : Ideal (𝓞 K23)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := p) (exponent_theta_not_dvd p)
    (Q := f23mod p) (f23mod_mem_monicFactors p hnroot)
  rw [f23mod_natDegree p] at h'
  simpa [PinertKD] using h'

/-- absNorm PinertKD = p² (инертный случай) -/
lemma PinertKD_norm (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) :
    Ideal.absNorm (PinertKD p hnroot : Ideal (𝓞 K23)) = p ^ 2 := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PinertKD p hnroot : Ideal (𝓞 K23)))]
  rw [PinertKD_inertia p hnroot]

/-- нет идеалов нормы p (инертный случай) -/
lemma no_ideal_norm_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) :
    IsEmpty {I : Ideal (𝓞 K23) // Ideal.absNorm I = p} := by
  refine ⟨fun I => ?_⟩
  rcases I with ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
    AnalyticCoeff23.mem_primesOver_of_absNorm_prime I (Fact.out : Nat.Prime p) hI
  have hIp : I = (PinertKD p hnroot : Ideal (𝓞 K23)) := primesOver_inert_eq p hnroot I hov
  rw [hIp] at hI
  rw [PinertKD_norm p hnroot] at hI
  have hI2 : p * p = p := by simpa [pow_two] using hI
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hle : p * 2 ≤ p := by
    calc
      p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      _ = p := hI2
  omega

/-- a_p(K23) = 0 (инертный случай) -/
theorem aK_inert_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) : aK K23 p = 0 := by
  unfold aK
  exact AnalyticCoeff23.natCard_eq_zero_of_isEmpty (no_ideal_norm_of_no_root p hnroot)

/-- ζ-коэффициенты инертного p: zetaCoeff K23 (p^k) = (1+(−1)^k)/2 -/
theorem zetaCoeff_inert_pow_of_no_root (p : ℕ) [Fact p.Prime]
    (hnroot : ¬ ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) (k : ℕ) :
    zetaCoeff K23 (p ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  AnalyticCoeff23.PowerCoeff23.zetaCoeff_inert_pow (q := p)
    (P := (PinertKD p hnroot : Ideal (𝓞 K23))) (Fact.out : p.Prime)
    (PinertKD_norm p hnroot)
    (fun Q hQp hQl => primesOver_inert_eq p hnroot Q ⟨hQp, hQl⟩) k

-- ---------------------------------------------------------------------
-- §1b. РАСЩЕПЛЕНИЕ: корень x даёт РОВНО два простых идеала P⁺ = (p, ω−x),
-- P⁻ = (p, ω−(1−x)) над (p); оба нормы p (инерция 1).
-- ---------------------------------------------------------------------

/-- map minpoly ℤ ω23 = (X−Cx)(X−C(1−x)) при наличии корня x -/
lemma minpoly_map_eq_splits {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega23_int : 𝓞 K23)) =
      (X - C x) * (X - C (1 - x)) := by
  rw [minpolyZ_omega23, pZ23_map, six_num p]
  exact f23_mod_splits hx

/-- (X−Cx) ∈ monicFactorsMod ω23 p при наличии корня x -/
lemma split_factorA_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) p := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (1 - x), rfl⟩⟩

/-- (X−C(1−x)) ∈ monicFactorsMod ω23 p при наличии корня x -/
lemma split_factorB_mem {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    (X - C (1 - x)) ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) p := by
  change (X - C (1 - x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpoly_map_eq_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (1 - x), Polynomial.monic_X_sub_C (1 - x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- первый простой идеал над (p): отвечает фактору X−x -/
def PsplitA (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := p)
    (exponent_theta_not_dvd p)).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй простой идеал над (p): отвечает фактору X−(1−x) -/
def PsplitB (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := p)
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
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset) :
    Q = X - C x ∨ Q = X - C (1 - x) := by
  rw [minpoly_map_eq_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod p) (A := X - C x) (B := X - C (1 - x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (1 - x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (1 - x))

/-- классификация: любой простой над (p) равен PsplitA или PsplitB -/
lemma primesOver_split_eq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) (P : Ideal (𝓞 K23))
    (hP : P ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    P = (PsplitA p hx : Ideal (𝓞 K23)) ∨ P = (PsplitB p hx : Ideal (𝓞 K23)) := by
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := p) (exponent_theta_not_dvd p)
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
    exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub
  · right
    have hsub : P' = PsplitB p hx := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨X - C (1 - x), split_factorB_mem hx⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = PsplitB p hx := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub

/-- инерция PsplitA = 1 -/
lemma PsplitA_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    ((PsplitA p hx : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1 -/
lemma PsplitB_inertia {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    ((PsplitB p hx : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := p) (exponent_theta_not_dvd p)
    (Q := X - C (1 - x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- absNorm PsplitA = p -/
lemma PsplitA_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    Ideal.absNorm (PsplitA p hx : Ideal (𝓞 K23)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitA p hx : Ideal (𝓞 K23)))]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = p -/
lemma PsplitB_norm {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    Ideal.absNorm (PsplitB p hx : Ideal (𝓞 K23)) = p := by
  rw [← Ideal.pow_inertiaDeg (p := p) (P := (PsplitB p hx : Ideal (𝓞 K23)))]
  rw [PsplitB_inertia hx]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ 1−x при p ≠ 23; разные факторы X−x, X−(1−x)) -/
lemma PsplitA_ne_PsplitB {p : ℕ} [Fact p.Prime] (hp23 : p ≠ 23) {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) :
    (PsplitA p hx : Ideal (𝓞 K23)) ≠ (PsplitB p hx : Ideal (𝓞 K23)) := by
  intro h
  let S : Type := (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := p) (exponent_theta_not_dvd p)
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
  exact (root_ne_conj hp23 hx) hxeq

-- ---------------------------------------------------------------------
-- §1c. ОБЩИЙ СЧЁТ для расщепившегося q: идеалов нормы q^k ровно k+1
--      (A^i·B^(k−i), i = 0..k; в analytic_coeff23 есть только k = 2, 3)
-- ---------------------------------------------------------------------

/-- произведение мультимножества, элементы которого — A или B, равно A^i·B^(card−i) -/
private lemma prod_AB_candidates (A B : Ideal (𝓞 K23)) {M : Multiset (Ideal (𝓞 K23))}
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
lemma split_ideal_candidates {q k : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K23))
    (hAn : Ideal.absNorm A = q) (hBn : Ideal.absNorm B = q)
    (hcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B)
    {I : Ideal (𝓞 K23)} (hI : Ideal.absNorm I = q ^ k) :
    ∃ i ≤ k, I = A ^ i * B ^ (k - i) := by
  have hI0 : I ≠ ⊥ :=
    AnalyticCoeff23.PowerCoeff23.ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
  let M := AnalyticCoeff23.PowerCoeff23.nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hM : ∀ Q ∈ M, Q = A ∨ Q = B := by
    intro Q hQm
    exact hcover Q ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
      (AnalyticCoeff23.PowerCoeff23.liesOver_of_mem_nf_of_absNorm hq hI hQm)
  rcases prod_AB_candidates A B hM with ⟨i, hi, hprodAB⟩
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
    intro Q hQm
    rcases hM Q hQm with hQA | hQB
    · rw [hQA]
      exact hAn
    · rw [hQB]
      exact hBn
  have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
    rw [AnalyticCoeff23.PowerCoeff23.multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ M.card = q ^ k := by
    calc
      q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by
        rw [← AnalyticCoeff23.PowerCoeff23.absNorm_multiset_prod M]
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
theorem aK_split_pow_general {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K23))
    (hAn : Ideal.absNorm A = q) (hBn : Ideal.absNorm B = q) (hAB : A ≠ B)
    (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B)
    (k : ℕ) :
    aK K23 (q ^ k) = k + 1 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K23) // Ideal.absNorm I = q ^ k}
  letI : Fintype S := Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K23) (q ^ k))
  let f : Fin (k + 1) → S := fun i => ⟨A ^ i.val * B ^ (k - i.val), by
    rw [AnalyticCoeff23.PowerCoeff23.absNorm_pow_mul hAn hBn]
    have hsum : i.val + (k - i.val) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
    rw [hsum]⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_contra hval
    have hlt : i.val < j.val ∨ j.val < i.val := by omega
    rcases hlt with hlt | hlt
    · have hneq : A ^ i.val * B ^ (k - i.val) ≠ A ^ j.val * B ^ (k - j.val) :=
        AnalyticCoeff23.PowerCoeff23.cand_pow_ne (i := i.val) (j := j.val) (k := k) hlt (by omega)
          (AnalyticCoeff23.PowerCoeff23.ne_bot_of_absNorm hq.ne_zero hAn)
          (AnalyticCoeff23.PowerCoeff23.ne_bot_of_absNorm hq.ne_zero hBn) hAB hApr hBpr
      exact hneq (congrArg Subtype.val hij)
    · have hneq : A ^ j.val * B ^ (k - j.val) ≠ A ^ i.val * B ^ (k - i.val) :=
        AnalyticCoeff23.PowerCoeff23.cand_pow_ne (i := j.val) (j := i.val) (k := k) hlt (by omega)
          (AnalyticCoeff23.PowerCoeff23.ne_bot_of_absNorm hq.ne_zero hAn)
          (AnalyticCoeff23.PowerCoeff23.ne_bot_of_absNorm hq.ne_zero hBn) hAB hApr hBpr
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
theorem aK_split_pow_of_root (p : ℕ) [Fact p.Prime] (hp23 : p ≠ 23) {x : ZMod p}
    (hx : x ^ 2 - x + (6 : ZMod p) = 0) (k : ℕ) : aK K23 (p ^ k) = k + 1 :=
  aK_split_pow_general (q := p) (Fact.out : p.Prime)
    (A := (PsplitA p hx : Ideal (𝓞 K23)))
    (B := (PsplitB p hx : Ideal (𝓞 K23)))
    (PsplitA_norm hx) (PsplitB_norm hx) (PsplitA_ne_PsplitB hp23 hx)
    (AnalyticCoeff23.isPrime_of_primesOver (PsplitA p hx))
    (AnalyticCoeff23.isPrime_of_primesOver (PsplitB p hx))
    (fun Q hQp hQl => primesOver_split_eq hx Q ⟨hQp, hQl⟩) k

/-- расщепившееся p: a_p = 2 -/
theorem aK_split_of_root (p : ℕ) [Fact p.Prime] (hp23 : p ≠ 23)
    (hroot : ∃ x : ZMod p, x ^ 2 - x + (6 : ZMod p) = 0) : aK K23 p = 2 := by
  rcases hroot with ⟨x, hx⟩
  have h1 := aK_split_pow_of_root p hp23 hx 1
  norm_num at h1
  exact h1

-- =====================================================================
-- §2. ПРОСТЫЕ СТЕПЕНИ для ЛЮБОГО простого q:
-- zetaCoeff K23 (q^k) = Σ_{i=0}^k χ₂₃(q)^i  (W-D2, полное покрытие q)
-- =====================================================================

/-- (q : ZMod 23) ≠ 0 для простого q ≠ 23 -/
lemma zmod_ne_zero_of_prime_ne {q : ℕ} (hq : q.Prime) (hq23 : q ≠ 23) : (q : ZMod 23) ≠ 0 := by
  intro hz
  have hd : 23 ∣ q := (ZMod.natCast_eq_zero_iff q 23).mp hz
  have heq : q = 23 :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := 23) hq (by norm_num : 23 ≠ 1)).mp hd
  exact hq23 heq

/-- у f23 mod 2 есть корень x = 0 (0²−0+6 = 6 = 0 в F₂): χ₂₃(2) = 1,
2 расщепляется в K23 — в отличие от K11, q = 2 НЕ инертен. -/
lemma root_mod_two : ∃ x : ZMod 2, x ^ 2 - x + (6 : ZMod 2) = 0 := by
  exact ⟨0, by decide⟩

/-- ГЛАВНАЯ ЛЕММА ПРОСТЫХ СТЕПЕНЕЙ: для любого простого q и любого k,
zetaCoeff K23 (q^k) = Σ_{i ≤ k} χ₂₃(q)^i (разбор: q=23 разветвлено;
χ(q)=1: расщепление (q=2 — прямо: χ₂₃(2) = 1, корень mod 2 есть; q≠2 —
QR-мост); χ(q)=−1: инерция (q≠2 автоматически, т.к. (2/23) = 1;
мост: корней нет); дихотомия `legendreSym.eq_one_or_neg_one`). -/
theorem localPowerCoeff_general (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K23 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 23 q) ^ i := by
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq23 : q = 23
  · subst q
    exact AnalyticCoeff23.PowerCoeff23.localPowerCoeffGoal_K23_twentythree hq k
  · have hzn : (q : ZMod 23) ≠ 0 := zmod_ne_zero_of_prime_ne hq hq23
    rcases legendreSym.eq_one_or_neg_one (p := 23) (a := (q : ℤ)) hzn with hχ1 | hχm1
    · -- χ(q) = 1: q расщепляется (q=2 — прямо, q≠2 — мост QR:
        -- корень существует ⟹ a_{q^k} = k+1)
      have hroot : ∃ x : ZMod q, x ^ 2 - x + (6 : ZMod q) = 0 := by
        by_cases hq2 : q = 2
        · subst q
          exact root_mod_two
        · exact (f23_root_iff_legendreSym_23 (p := q) hq2 hq23).mpr hχ1
      have hχ : chiNat 23 q = (1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 23) (a := q), hχ1]
        norm_num
      have hL : zetaCoeff K23 (q ^ k) = (k + 1 : ℂ) := by
        rcases hroot with ⟨x, hx⟩
        unfold zetaCoeff
        rw [aK_split_pow_of_root q hq23 hx k]
        norm_num
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 23 q) ^ i) = (k + 1 : ℂ) := by
        rw [hχ]
        simp
      exact hL.trans hR.symm
    · -- χ(q) = −1: q инертно (q ≠ 2, т.к. χ₂₃(2) = 1; корней нет — мост QR)
      have hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (6 : ZMod q) = 0 := by
        by_cases hq2 : q = 2
        · -- q = 2 несовместимо с χ₂₃(q) = −1: χ₂₃(2) = 1 (legendreSym_23_two)
          subst q
          have hχc : (1 : ℂ) = (-1 : ℂ) := by
            calc
              (1 : ℂ) = chiNat 23 2 := by rw [AnalyticCoeff23.chiNat23_two]
              _ = (legendreSym 23 ((2 : ℕ) : ℤ) : ℂ) := by
                rw [AnalyticFactor.chiNat_eq_legendreSym (p := 23) (a := 2)]
              _ = (-1 : ℂ) := by
                rw [hχm1]
                norm_num
          norm_num at hχc
        · exact not_root_of_legendreSym_23_neg_one (p := q) hq2 hq23 hχm1
      have hχ : chiNat 23 q = (-1 : ℂ) := by
        rw [AnalyticFactor.chiNat_eq_legendreSym (p := 23) (a := q), hχm1]
        norm_num
      have hL : zetaCoeff K23 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
        zetaCoeff_inert_pow_of_no_root q hnroot k
      have hR : (∑ i ∈ Finset.range (k + 1), (chiNat 23 q) ^ i) = (1 + (-1 : ℂ) ^ k) / 2 := by
        rw [hχ]
        exact AnalyticFactor.sum_negOne_pow_range k
      exact hL.trans hR.symm

/-- простые степени: zetaCoeff K23 (q^k) = Σ_{d | q^k} χ₂₃(d) -/
theorem primePow_identity (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff K23 (q ^ k) = ∑ d ∈ (q ^ k).divisors, chiNat 23 d := by
  rw [localPowerCoeff_general q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (AnalyticFactor.chiNat_pow 23 q i).symm

-- =====================================================================
-- §3. СБОРКА: ∀ n ≠ 0: a_n(K23) = Σ_{d | n} χ₂₃(d)  (coeffIdentityK23)
-- =====================================================================
--
-- (i) сумма по делителям мультипликативна по взаимно простым m, n:
--     (1⍟χ)(m·n) = (1⍟χ)(m)·(1⍟χ)(n), через биекцию делителей
--     `Nat.Coprime.divisors_mul` (произведения попарно однозначны);
--     χ₂₃ мультипликативен: χ₂₃ = (·/23) — гомоморфизм (ZMod 23 → ℂ).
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

/-- χ₂₃(m·n) = χ₂₃(m)·χ₂₃(n) (χ₂₃ = (·/23)). -/
lemma chiNat23_mul (m n : ℕ) : chiNat 23 (m * n) = chiNat 23 m * chiNat 23 n :=
  chiNat_mul_general 23 m n

/-- мультипликативность суммы по делителям χ₂₃: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) (через
`Nat.Coprime.divisors_mul`: делители m·n = попарные произведения делителей m и n). -/
lemma divisorSumChi_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chiNat 23 d) =
      (∑ d ∈ m.divisors, chiNat 23 d) * (∑ d ∈ n.divisors, chiNat 23 d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 23 (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chiNat 23 d) * (∑ d ∈ n.divisors, chiNat 23 d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat 23 (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chiNat 23 (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun p : ℕ × ℕ => chiNat 23 (p.1 * p.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chiNat 23 (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chiNat 23 a) * (∑ b ∈ n.divisors, chiNat 23 b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chiNat23_mul a b

/-- индукционный шаг сборки (сильная индукция по n) -/
private theorem coeffIdentity_ind : ∀ n : ℕ, n ≠ 0 →
    zetaCoeff K23 n = ∑ d ∈ n.divisors, chiNat 23 d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [AnalyticFactor.zetaCoeff_one (K := K23)]
        exact (AnalyticCoeff23.divisorSumChiNat23_one).symm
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
          zetaCoeff K23 n = ((aK K23 (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK K23 m * aK K23 (q ^ e) : ℕ) : ℂ) := by
            rw [AnalyticCoeff23.aK_mul hm0 hqe0 hcop.symm]
          _ = ((aK K23 m : ℂ) * (aK K23 (q ^ e) : ℂ)) := by
            norm_num
          _ = zetaCoeff K23 m * zetaCoeff K23 (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chiNat 23 d) * (∑ d ∈ (q ^ e).divisors, chiNat 23 d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chiNat 23 d := by
            exact (divisorSumChi_mul (m := m) (n := q ^ e) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chiNat 23 d := by
            rw [hnm]

/-- ФИНАЛЬНАЯ ЦЕЛЬ W-D2: полное коэффициентное тождество для K23:
для ВСЕХ n ≠ 0 число a_n(K23) целых идеалов нормы n равно Σ_{d | n} χ₂₃(d). -/
theorem coeffIdentityK23_proved : AnalyticCoeff23.coeffIdentityK23 := by
  unfold AnalyticCoeff23.coeffIdentityK23
  intro n hn
  exact coeffIdentity_ind n hn

-- =====================================================================
-- §4. ИТОГ-ТЕОРЕМЫ: ζ_K23 = ζ·L(χ₂₃) (Re s > 1) и L(1,χ₂₃) = 3π/√23
-- =====================================================================

/-- ζ_K23 = ζ·L(χ₂₃) на Re s > 1 БЕЗУСЛОВНО (сборка коэффициентного
тождества: `AnalyticCoeff23.zetaK23_factor_of_coeffIdentity`). -/
theorem zetaK23_unconditional {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K23 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s := by
  exact AnalyticCoeff23.zetaK23_factor_of_coeffIdentity coeffIdentityK23_proved hs

/-- **Специальное значение L(1,χ₂₃) = 3π/√23 БЕЗУСЛОВНО**: подстановка
безусловной факторизации ζ_K23 = ζ·L(χ₂₃) (§4, из coeffIdentityK23_proved)
в `AnalyticSpecial.specialValue_K23_three_of_factorization` (там же
h(K23) = 3 из A2: `classNumber_K23_eq_three`). -/
theorem specialValue_K23_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
      ((3 * Real.pi / Real.sqrt (23 : ℝ)) : ℂ) := by
  exact AnalyticSpecial.specialValue_K23_three_of_factorization
    (fun s hs => zetaK23_unconditional hs)

/-- residue-витрина ζ_K23 = 3π/√23 уже доказана в analytic_special.lean
(`AnalyticSpecial.dedekindZeta_residue_K23_three` = `residue_value_K23`) —
БЕЗУСЛОВНО; здесь только напоминание-алиас. -/
theorem residue_value_K23_alias :
    NumberField.dedekindZeta_residue K23 = 3 * Real.pi / Real.sqrt 23 :=
  AnalyticSpecial.dedekindZeta_residue_K23_three

end CoeffIdentity23Final
