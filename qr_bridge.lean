import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# qr_bridge.lean — КВАДРАТИЧНАЯ ВЗАИМНОСТЬ-мост для K11 = ℚ(ω11), f11 = X²−X+3
(namespace `QRBridge`; машина M3; mathlib @5aedf732)

Задача (см. analytic_factor.lean / analytic_coeff.lean, W-D1/W-D2): связать
РАСЩЕПЛЕНИЕ простого p в K11 (𝓞 = ℤ[ω11], минимальный многочлен f11 = X²−X+3)
со значением χ₁₁(p) = (p/11). Математическая цепочка (все звенья доказаны ниже,
0 sorry/axiom):

  (1)  f11 mod p имеет корень ⟺ −11 — квадрат в ZMod p           [f11_root_iff_neg_eleven_sq]
       (прямо: x²−x+3 = 0 ⟹ (2x−1)² = 4x²−4x+1 = −12+1 = −11;
        обратно: c² = −11 ⟹ x = (1+c)/2 корень; нужно p ≠ 2, чтобы 2 был обратим).
  (2)  −11 — квадрат в ZMod p ⟺ legendreSym p (−11) = 1           [neg_eleven_sq_iff_legendreSym]
       (через `legendreSym.eq_one_iff`: (a/p) = 1 ⟺ a — квадрат при p ∤ a;
        нужно p ≠ 11: тогда (−11 : ZMod p) ≠ 0).
  (3)  КВАДРАТИЧНАЯ ВЗАИМНОСТЬ (в mathlib: `legendreSym.quadratic_reciprocity'`):
       (−11/p) = (−1/p)·(11/p) = χ₄(p)·(−1)^{5·(p/2)}·(p/11) = (p/11),
       так как χ₄(p) = (−1)^{(p/2)} (`ZMod.χ₄_eq_neg_one_pow`) и
       (−1)^{5·(p/2)} = ((−1)^{(p/2)})⁵, а a·a⁵ = a⁶ = 1 при a = ±1
       (здесь a⁶ = ((−1)⁶)^{(p/2)} = 1)                                [legendreSym_neg_eleven_eq]
  (4)  ИТОГ: корень f11 mod p ⟺ (p/11) = 1 для простых p ≠ 2, 11  [f11_root_iff_legendreSym_11]
       и следствия: корень ⟹ (p/11) = 1 [legendreSym_11_eq_one_of_root],
       (p/11) = −1 ⟹ корней нет          [not_root_of_legendreSym_11_neg_one];
       дополнение: второй корень — 1−x   [f11_second_root], x ≠ 1−x при p ≠ 11
       [root_ne_conj], разложение на множители (X−x)(X−(1−x)) [f11_mod_splits].

Идеально-арифметическая часть («расщепление (p) = P₁P₂ ⟺ корень») — это
Kummer–Dedekind-машинерия, уже развёрнутая для конкретных q = 2,3,5,7,11 в
analytic_coeff.lean; данная лемма даёт недостающее общее звено: для ЛЮБОГО
простого p ≠ 2, 11 значение χ₁₁(p) = (p/11) = 1 в точности тогда, когда
f11 mod p распадается на линейные множители (см. также `f11_mod_splits`).

Замечание о QR в mathlib (проверено живыми #check ниже, §5):
  `legendreSym.quadratic_reciprocity (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
      legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))`
  `legendreSym.quadratic_reciprocity' (hp : p ≠ 2) (hq : q ≠ 2) :
      legendreSym q p = (-1) ^ (p / 2 * (q / 2)) * legendreSym p q`
  `legendreSym.quadratic_reciprocity_one_mod_four`,
  `legendreSym.quadratic_reciprocity_three_mod_four`,
  `legendreSym.at_neg_one (hp : p ≠ 2) : legendreSym p (-1) = χ₄ p`,
  `ZMod.χ₄_eq_neg_one_pow (hn : n % 2 = 1) : χ₄ n = (-1) ^ (n / 2)`.
-/

open Polynomial

noncomputable section

namespace QRBridge

instance qr_fact_11 : Fact (Nat.Prime 11) := ⟨by decide⟩

instance qr_fact_2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩

instance qr_fact_3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

instance qr_fact_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

instance qr_fact_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

-- =====================================================================
-- §0. Вспомогательное: обратимость 2 и 4 в ZMod p при p ≠ 2; p ∤ 11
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

-- =====================================================================
-- §1. (1) КОРЕНЬ f11 = X²−X+3 mod p ⟺ −11 — КВАДРАТ mod p (p ≠ 2)
-- =====================================================================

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

/-- (1) ГЛАВНАЯ ЛЕММА: корень f11 mod p ⟺ −11 — квадрат в ZMod p (p ≠ 2). -/
theorem f11_root_iff_neg_eleven_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-11 : ZMod p) := by
  constructor
  · rintro ⟨x, hx⟩
    exact root_f11_imp_neg_eleven_sq hx
  · rintro ⟨c, hc⟩
    exact neg_eleven_sq_imp_root_f11 hp2 hc

/-- второй корень f11: если x — корень, то и 1−x (сумма корней = 1); полезно
для «ровно два различных корня при p ≠ 2, 11» (x = 1−x ⟺ 2x = 1 ⟹ 11 = 0). -/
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

-- =====================================================================
-- §2. (2) −11 КВАДРАТ mod p ⟺ legendreSym p (−11) = 1 (p ≠ 11)
-- =====================================================================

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

/-- (2) −11 — квадрат в ZMod p ⟺ (−11/p) = 1 (p ≠ 11; (a/p) = 1 ⟺ a квадрат
при p ∤ a — `legendreSym.eq_one_iff`). -/
theorem neg_eleven_sq_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    (∃ c : ZMod p, c ^ 2 = (-11 : ZMod p)) ↔ legendreSym p (-11) = 1 := by
  have hcast : (-11 : ZMod p) = ((-11 : ℤ) : ZMod p) := by norm_num
  have h1 : (∃ c : ZMod p, c ^ 2 = ((-11 : ℤ) : ZMod p)) ↔ legendreSym p (-11) = 1 := by
    exact (isSquare_iff_sq_eq (p := p) (-11)).symm.trans
      (legendreSym.eq_one_iff p (neg_eleven_ne_zero hp11)).symm
  rw [hcast]
  exact h1

-- =====================================================================
-- §3. (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: (−11/p) = (p/11) (p ≠ 2)
-- =====================================================================

/-- χ₄(p)·(−1)^{5·(p/2)} = 1 для простого p ≠ 2: χ₄(p) = (−1)^{(p/2)} и
(−1)^{(p/2)}·(−1)^{5·(p/2)} = (−1)^{6·(p/2)} = ((−1)⁶)^{(p/2)} = 1. -/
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

/-- (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ ДЛЯ ПАРЫ (−11, p): (−11/p) = (p/11) для
простого p ≠ 2. Цепочка: (−11/p) = (−1/p)·(11/p) (мультипликативность),
(−1/p) = χ₄(p), (11/p) = (−1)^{5·(p/2)}·(p/11) (QR в mathlib), и
χ₄(p)·(−1)^{5·(p/2)} = 1 (chi4_mul_neg_one_pow). -/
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

-- =====================================================================
-- §4. (4) ИТОГ: корень f11 mod p ⟺ (p/11) = 1 (p простое, p ≠ 2, 11)
-- =====================================================================

/-- (4) ГЛАВНЫЙ МОСТ: f11 = X²−X+3 имеет корень в ZMod p ⟺ χ₁₁(p) = (p/11) = 1
(для простого p ≠ 2, 11). По Kummer–Dedekind это ровно «p расщепляется в K11»
(𝓞 K11 = ℤ[ω11]; второй корень — 1−x, см. f11_second_root/root_ne_conj). -/
theorem f11_root_iff_legendreSym_11 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    (∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) ↔ legendreSym 11 (p : ℤ) = 1 := by
  calc
    (∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) ↔ ∃ c : ZMod p, c ^ 2 = (-11 : ZMod p) :=
      f11_root_iff_neg_eleven_sq hp2
    _ ↔ legendreSym p (-11) = 1 := neg_eleven_sq_iff_legendreSym hp11
    _ ↔ legendreSym 11 (p : ℤ) = 1 := by
      rw [legendreSym_neg_eleven_eq hp2]

/-- следствие: корень f11 mod p влечёт (p/11) = 1 -/
theorem legendreSym_11_eq_one_of_root {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11)
    (h : ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0) : legendreSym 11 (p : ℤ) = 1 :=
  (f11_root_iff_legendreSym_11 hp2 hp11).mp h

/-- следствие: (p/11) = −1 ⟹ у f11 mod p нет корней (p инертно в K11). -/
theorem not_root_of_legendreSym_11_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp11 : p ≠ 11) (h : legendreSym 11 (p : ℤ) = -1) :
    ¬ ∃ x : ZMod p, x ^ 2 - x + (3 : ZMod p) = 0 := by
  intro hr
  have h1 := legendreSym_11_eq_one_of_root hp2 hp11 hr
  rw [h1] at h
  norm_num at h

-- =====================================================================
-- §4b. СОГЛАСОВАННОСТЬ С W-D1-ТАБЛИЦЕЙ (analytic_factor §2): 3, 5 — корни
-- есть ((3/11) = (5/11) = 1), 2, 7 — корней нет ((2/11) = (7/11) = −1)
-- =====================================================================

/-- f11 mod 3 имеет корень x = 0 (0²−0+3 = 0 в F₃) ⟹ по мосту (3/11) = 1. -/
example : legendreSym 11 (3 : ℤ) = 1 :=
  legendreSym_11_eq_one_of_root (p := 3) (by norm_num : 3 ≠ 2) (by norm_num : 3 ≠ 11)
    ⟨0, by decide⟩

/-- f11 mod 5 имеет корень x = 2 (2²−2+3 = 5 = 0 в F₅) ⟹ (5/11) = 1. -/
example : legendreSym 11 (5 : ℤ) = 1 :=
  legendreSym_11_eq_one_of_root (p := 5) (by norm_num : 5 ≠ 2) (by norm_num : 5 ≠ 11)
    ⟨2, by decide⟩

/-- у f11 mod 7 нет корней ((7/11) = −1: 7⁵ ≡ −1 mod 11 по критерию Эйлера,
затем применяем not_root_of_legendreSym_11_neg_one). -/
example : ¬ ∃ x : ZMod 7, x ^ 2 - x + (3 : ZMod 7) = 0 := by
  have hχ : legendreSym 11 (7 : ℤ) = -1 := by
    have hc : ((legendreSym 11 (7 : ℤ) : ℤ) : ZMod 11) = (7 : ZMod 11) ^ (11 / 2) :=
      legendreSym.eq_pow 11 (7 : ℤ)
    rw [show 11 / 2 = 5 by norm_num] at hc
    have h7 : (7 : ZMod 11) ^ 5 = (-1 : ZMod 11) := by decide
    rw [h7] at hc
    rcases legendreSym.eq_one_or_neg_one 11 (by decide : ((7 : ℤ) : ZMod 11) ≠ 0) with h1 | hm1
    · rw [h1] at hc
      exact False.elim ((by decide : (1 : ZMod 11) ≠ -1) (by simpa using hc))
    · exact hm1
  exact not_root_of_legendreSym_11_neg_one (p := 7) (by norm_num : 7 ≠ 2) (by norm_num : 7 ≠ 11) hχ

/-- у f11 mod 2 нет корней (в F₂: x²−x+3 = x²−x+1 = 1 для x = 0, 1;
(2/11) = −1 — в analytic_factor). -/
example : ¬ ∃ x : ZMod 2, x ^ 2 - x + (3 : ZMod 2) = 0 := by
  decide

/-- корень x даёт разложение f11 mod p на два линейных множителя
(X − x)(X − (1−x)): f11 mod p = X² − X + 3 над ZMod p. -/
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
-- §5. #CHECK-ОТЧЁТ: QR-инфраструктура mathlib (все имена реальны @5aedf732)
-- =====================================================================
#check legendreSym.quadratic_reciprocity
#check legendreSym.quadratic_reciprocity'
#check legendreSym.quadratic_reciprocity_one_mod_four
#check legendreSym.quadratic_reciprocity_three_mod_four
#check legendreSym.mul
#check legendreSym.at_neg_one
#check legendreSym.at_neg
#check legendreSym.eq_one_iff
#check legendreSym.eq_one_or_neg_one
#check legendreSym.eq_pow
#check ZMod.χ₄_eq_neg_one_pow
#check isSquare_iff_exists_sq
#check ZMod.natCast_eq_zero_iff
#check ZMod.intCast_zmod_eq_zero_iff_dvd
#check ZMod.euler_criterion

end QRBridge
