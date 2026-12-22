import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# param_qr.lean — ПАРАМЕТРИЧЕСКИЙ КВАДРАТИЧНО-ВЗАИМНОСТНЫЙ МОСТ для K_p
(namespace `ParamQR`; машина M3; mathlib @5aedf732)

Общий аналог `QRBridge` (K11) / §0 `coeff_identity7_final.lean` (K7) для
ПРОИЗВОЛЬНОГО простого p ≡ 3 (mod 4): K_p = ℚ(√−p), 𝓞 K_p = ℤ[ω_p],
ω_p = (1+√−p)/2 (ω_p² = ω_p − c_p), f_p = X² − X + c_p, c_p = (p+1)/4
((2ω_p−1)² = −p). Всё БЕЗУСЛОВНО (0 sorry/axiom/admit/unsafe).

Математическая цепочка (для простого q ≠ 2, p; модуль-аргумент legendreSym —
первый: `legendreSym q a` = (a/q)):

  (1) корень f_p mod q ⟺ −p — квадрат в ZMod q            [fp_root_iff_neg_p_sq]
      (прямо: x²−x+c_p = 0 ⟹ (2x−1)² = 4(x²−x)+1 = 1−4c_p = −p;
       обратно: c² = −p ⟹ x = (1+c)/2 корень; нужно q ≠ 2);
      в общем случае 1−4c_p = −p верно ТОЛЬКО при p ≡ 3 (mod 4): 4c_p = p+1.
  (2) −p — квадрат в ZMod q ⟺ legendreSym q (−p) = 1       [neg_p_sq_iff_legendreSym]
      (`legendreSym.eq_one_iff`; нужно p ≠ q: (−p : ZMod q) ≠ 0).
  (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ p ≡ 3 (mod 4): (−p/q) = (q/p)  [neg_p_eq_qr]
      (−p/q) = (−1/q)·(p/q) = χ₄(q)·(−1)^{(q/2)(p/2)}·(q/p); p/2 нечётно
      (p ≡ 3 mod 4) ⟹ (−1)^{(q/2)(p/2)} = (−1)^{q/2} = χ₄(q)
      (`legendreSym.quadratic_reciprocity'`, `legendreSym.at_neg`,
       `ZMod.χ₄_eq_neg_one_pow`).
  (4) ИТОГ (q ≠ 2, p): корень f_p mod q ⟺ χ_p(q) = (q/p) = 1  [root_iff_qr].
  (5) q = 2 (дополнительный закон): (2/p) = 1 ⟺ p ≡ 7 (mod 8),
      (2/p) = −1 ⟺ p ≡ 3 (mod 8)                              [legendre_two,
      (`ZMod.exists_sq_eq_two_iff`); корень f_p mod 2 ⟺ p ≡ 7 (mod 8)
      [fp_root_mod_two_iff]: над F₂: X²−X+c = c (x² = x), корень есть
      ⟺ c_p чётно ⟺ (p+1)/4 чётно ⟺ p ≡ 7 (mod 8).
  (6) СВОДКА для ЛЮБОГО простого q ≠ p (включая q = 2):
      q расщепляется в K_p (корень f_p mod q) ⟺ χ_p(q) = 1      [split_iff_qr]
      q инертен (корней нет) ⟺ χ_p(q) = −1                      [inert_iff_qr]
      (q = p разветвлён — вне области (p ≠ q); дихотомия
      `legendreSym.eq_one_or_neg_one`).

Замечание о QR в mathlib (живые #check в §7):
  `legendreSym.quadratic_reciprocity' (hp : p ≠ 2) (hq : q ≠ 2) :
      legendreSym q ↑p = (-1) ^ (p / 2 * (q / 2)) * legendreSym p ↑q`
  `legendreSym.at_neg (hp : p ≠ 2) (a : ℤ) : legendreSym p (-a) = χ₄ p * legendreSym p a`
  `legendreSym.at_two (hp : p ≠ 2) : legendreSym p 2 = χ₈ p`
  `ZMod.exists_sq_eq_two_iff (hp : p ≠ 2) : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7`
  `ZMod.χ₄_eq_neg_one_pow (hn : n % 2 = 1) : χ₄ n = (-1) ^ (n / 2)`
-/

noncomputable section

open scoped BigOperators

namespace ParamQR

-- =====================================================================
-- §0. c_p = (p+1)/4 и базовые вспомогательные факты
-- =====================================================================

/-- c_p = (p+1)/4: константный коэффициент f_p = X²−X+c_p (ω_p² = ω_p − c_p,
(2ω_p−1)² = −p). Для p ≡ 3 (mod 4) значение целое: 4·c_p = p+1. -/
def cParam (p : ℕ) : ℕ := (p + 1) / 4

/-- p ≡ 3 (mod 4) ⟹ 4·c_p = p+1 (в ℕ). -/
lemma cParam_four (p : ℕ) (hp3 : p % 4 = 3) : 4 * cParam p = p + 1 := by
  unfold cParam
  omega

/-- 4·c_p = p+1 (в ZMod q). -/
lemma cParam_four_zmod (p q : ℕ) (hp3 : p % 4 = 3) :
    (4 : ZMod q) * (cParam p : ZMod q) = (p : ZMod q) + 1 := by
  have hc : ((4 * cParam p : ℕ) : ZMod q) = ((p + 1 : ℕ) : ZMod q) :=
    congrArg (fun n : ℕ => (n : ZMod q)) (cParam_four p hp3)
  simpa [Nat.cast_mul, Nat.cast_add] using hc

/-- 1 − 4·c_p = −p (в ZMod q) — суть трюка (2x−1)² = −p. -/
lemma cParam_one_sub_neg (p q : ℕ) (hp3 : p % 4 = 3) :
    (1 : ZMod q) - 4 * (cParam p : ZMod q) = -(p : ZMod q) := by
  rw [cParam_four_zmod p q hp3]
  ring

/-- p ≡ 3 (mod 4) ⟹ p нечётно. -/
lemma prime_odd_of_mod_four (p : ℕ) (hp3 : p % 4 = 3) : p % 2 = 1 := by omega

/-- p ≡ 3 (mod 4) ⟹ p ≠ 2. -/
lemma prime_ne_two_of_mod_four (p : ℕ) (hp3 : p % 4 = 3) : p ≠ 2 := by omega

/-- p ≡ 3 (mod 4) ⟹ p/2 нечётно (ключ к QR: показатель (q/2)(p/2)
имеет ту же чётность, что q/2). -/
lemma odd_half_of_mod_four (p : ℕ) (hp3 : p % 4 = 3) : ∃ a, p / 2 = 2 * a + 1 := by
  refine ⟨p / 4, ?_⟩
  have hdm := Nat.div_add_mod p 4
  have hdm2 := Nat.div_add_mod p 2
  have hdiv4 : p = 4 * (p / 4) + 3 := by omega
  have hdiv2 : p = 2 * (p / 2) + 1 := by omega
  omega

/-- p ≡ 3 (mod 4) ⟹ p mod 8 ∈ {3, 7}. -/
lemma mod_eight_of_mod_four (p : ℕ) (hp3 : p % 4 = 3) : p % 8 = 3 ∨ p % 8 = 7 := by omega

/-- (каст) (−p : ℤ) в ZMod q = −(p : ZMod q). -/
lemma neg_p_zmod_eq (p q : ℕ) : ((-(p : ℤ)) : ZMod q) = -(p : ZMod q) := by
  simp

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

/-- (−p : ZMod q) ≠ 0 для простых p ≠ q: иначе q | p и q = p. -/
lemma neg_p_ne_zero {p q : ℕ} [Fact q.Prime] (hpprime : p.Prime) (hpq : p ≠ q) :
    ((-(p : ℤ)) : ZMod q) ≠ 0 := by
  intro hz
  have hzneg : -(p : ZMod q) = 0 := by simpa [neg_p_zmod_eq] using hz
  have hz0 : (p : ZMod q) = 0 := by simpa using hzneg
  have hdn : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hz0
  have hpeq : p = q := (Nat.Prime.dvd_iff_eq (p := p) (a := q) hpprime
    (Nat.Prime.ne_one (Fact.out : Nat.Prime q))).mp hdn
  exact hpq hpeq

-- =====================================================================
-- §1. (1) КОРЕНЬ f_p = X²−X+c_p mod q ⟺ −p — КВАДРАТ в ZMod q (q ≠ 2)
-- =====================================================================

/-- x² − x + c = 0 ⟹ x² = x − c (в любом кольце). -/
private lemma sq_eq_sub_c {R : Type*} [Ring R] {x c : R} (hx : x ^ 2 - x + c = 0) :
    x ^ 2 = x - c := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + c = (x ^ 2 - x + c) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- корень f_p → −p квадрат: c := 2x−1, (2x−1)² = 4(x²−x)+1 = 1−4c_p = −p
(p ≡ 3 mod 4: 4c_p = p+1). -/
lemma fp_root_imp_neg_p_sq {p q : ℕ} (hp3 : p % 4 = 3) {x : ZMod q}
    (hx : x ^ 2 - x + (cParam p : ZMod q) = 0) :
    ∃ c : ZMod q, c ^ 2 = -(p : ZMod q) := by
  refine ⟨2 * x - 1, ?_⟩
  calc
    (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
    _ = 4 * (x - (cParam p : ZMod q)) - 4 * x + 1 := by rw [sq_eq_sub_c hx]
    _ = (1 : ZMod q) - 4 * (cParam p : ZMod q) := by ring
    _ = -(p : ZMod q) := cParam_one_sub_neg p q hp3

/-- −p квадрат → корень f_p: x := (1+c)/2 (нужно q ≠ 2 для 2⁻¹). -/
lemma neg_p_sq_imp_fp_root {p q : ℕ} [Fact q.Prime] (hp3 : p % 4 = 3) (hq2 : q ≠ 2)
    {c : ZMod q} (hc : c ^ 2 = -(p : ZMod q)) :
    ∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0 := by
  let x : ZMod q := (1 + c) * (2 : ZMod q)⁻¹
  refine ⟨x, ?_⟩
  have h2i : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero (p := q) hq2)
  have h2x : 2 * x - 1 = c := by
    dsimp [x]
    calc
      2 * ((1 + c) * (2 : ZMod q)⁻¹) - 1 = (1 + c) * (2 * (2 : ZMod q)⁻¹) - 1 := by ring
      _ = (1 + c) * 1 - 1 := by rw [h2i]
      _ = c := by ring
  have hmain : (4 : ZMod q) * (x ^ 2 - x + (cParam p : ZMod q)) = 0 := by
    calc
      (4 : ZMod q) * (x ^ 2 - x + (cParam p : ZMod q))
          = (2 * x - 1) ^ 2 + (4 * (cParam p : ZMod q) - 1) := by ring
      _ = (2 * x - 1) ^ 2 + (p : ZMod q) := by
            rw [cParam_four_zmod p q hp3]
            ring
      _ = -(p : ZMod q) + (p : ZMod q) := by rw [h2x, hc]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmain).resolve_left (four_ne_zero (p := q) hq2)

/-- (1) ГЛАВНАЯ ЛЕММА: корень f_p mod q ⟺ −p — квадрат в ZMod q (q ≠ 2). -/
theorem fp_root_iff_neg_p_sq {p q : ℕ} [Fact q.Prime] (hp3 : p % 4 = 3) (hq2 : q ≠ 2) :
    (∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0) ↔
      ∃ c : ZMod q, c ^ 2 = -(p : ZMod q) := by
  constructor
  · rintro ⟨x, hx⟩
    exact fp_root_imp_neg_p_sq hp3 hx
  · rintro ⟨c, hc⟩
    exact neg_p_sq_imp_fp_root hp3 hq2 hc

-- =====================================================================
-- §2. (2) −p — КВАДРАТ в ZMod q ⟺ (−p/q) = 1 (p ≠ q)
-- =====================================================================

/-- (2) −p — квадрат в ZMod q (элемент −(p : ZMod q)) ⟺ legendreSym q (−p) = 1
(p ≠ q, оба простые; `legendreSym.eq_one_iff` + связь кастов). -/
theorem neg_p_sq_iff_legendreSym {p q : ℕ} [Fact q.Prime] (hpprime : p.Prime)
    (hpq : p ≠ q) :
    (∃ c : ZMod q, c ^ 2 = -(p : ZMod q)) ↔ legendreSym q (-(p : ℤ)) = 1 := by
  have hne : ((-(p : ℤ)) : ZMod q) ≠ 0 := neg_p_ne_zero hpprime hpq
  constructor
  · rintro ⟨c, hc⟩
    refine (legendreSym.eq_one_iff q ?_).mpr ?_
    · simpa [neg_p_zmod_eq] using hne
    · simpa using (isSquare_iff_exists_sq (-(p : ZMod q))).mpr ⟨c, hc.symm⟩
  · intro hl
    have his := (legendreSym.eq_one_iff q (by simpa [neg_p_zmod_eq] using hne)).mp hl
    rcases (isSquare_iff_exists_sq (-(p : ZMod q))).mp (by simpa using his) with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    exact hr.symm

-- =====================================================================
-- §3. (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ: (−p/q) = (q/p) для p ≡ 3 (mod 4)
-- =====================================================================

/-- χ₄(q)·(−1)^{(p/2)(q/2)} = 1 при p ≡ 3 (mod 4), q нечётном:
χ₄(q) = (−1)^{q/2}, а (−1)^{(p/2)(q/2)} = (−1)^{q/2}, т.к. p/2 нечётно
(p/2 = 2a+1 ⟹ (p/2)(q/2) = 2·a·(q/2) + q/2); χ₄(q)² = 1. -/
private lemma chi4_mul_neg_one_pow_param (p q : ℕ) (hp3 : p % 4 = 3) (hqodd : q % 2 = 1) :
    ZMod.χ₄ q * (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 := by
  have hχ : ZMod.χ₄ q = (-1 : ℤ) ^ (q / 2) := ZMod.χ₄_eq_neg_one_pow hqodd
  rw [hχ]
  have hodd : ∃ a, p / 2 = 2 * a + 1 := odd_half_of_mod_four p hp3
  rcases hodd with ⟨a, hpa⟩
  calc
    (-1 : ℤ) ^ (q / 2) * (-1 : ℤ) ^ (p / 2 * (q / 2))
        = (-1 : ℤ) ^ (q / 2 + p / 2 * (q / 2)) := by
            rw [← pow_add]
    _ = (-1 : ℤ) ^ (2 * (a * (q / 2) + q / 2)) := by
            congr 1
            rw [hpa]
            ring
    _ = ((-1 : ℤ) ^ 2) ^ (a * (q / 2) + q / 2) := by rw [pow_mul]
    _ = 1 := by norm_num

/-- (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ ДЛЯ ПАРЫ (−p, q): (−p/q) = (q/p) для
простого p ≡ 3 (mod 4) и нечётного простого q. Цепочка:
(−p/q) = χ₄(q)·(p/q) (`legendreSym.at_neg`), (p/q) = (−1)^{(p/2)(q/2)}·(q/p)
(QR в mathlib), и χ₄(q)·(−1)^{(p/2)(q/2)} = 1 (chi4_mul_neg_one_pow_param:
p/2 нечётно, χ₄(q) = (−1)^{q/2}). Условие p ≠ q НЕ нужно (при q = p обе
части равны 0). -/
theorem neg_p_eq_qr {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp3 : p % 4 = 3)
    (hq2 : q ≠ 2) : legendreSym q (-(p : ℤ)) = legendreSym p (q : ℤ) := by
  have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p hp3
  have hqodd : q % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime q)).mpr hq2
  calc
    legendreSym q (-(p : ℤ)) = ZMod.χ₄ q * legendreSym q (p : ℤ) := by
      rw [legendreSym.at_neg hq2 (p : ℤ)]
    _ = ZMod.χ₄ q * ((-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p (q : ℤ)) := by
      rw [legendreSym.quadratic_reciprocity' (p := p) (q := q) hp2 hq2]
    _ = legendreSym p (q : ℤ) := by
      have hpre : ZMod.χ₄ q * (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 :=
        chi4_mul_neg_one_pow_param p q hp3 hqodd
      rw [← mul_assoc]
      rw [hpre]
      simp

-- =====================================================================
-- §4. (4) ИТОГ-МОСТ (q ≠ 2, p): корень f_p mod q ⟺ χ_p(q) = (q/p) = 1
-- =====================================================================

/-- (4) ГЛАВНЫЙ МОСТ: f_p = X²−X+c_p имеет корень в ZMod q ⟺
χ_p(q) = (q/p) = legendreSym p (q) = 1 (p ≡ 3 mod 4 простое, q ≠ 2, p).
По Kummer–Dedekind это ровно «q расщепляется в K_p» (𝓞 K_p = ℤ[ω_p]). -/
theorem root_iff_qr {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp3 : p % 4 = 3)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0) ↔ legendreSym p (q : ℤ) = 1 := by
  calc
    (∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0)
        ↔ ∃ c : ZMod q, c ^ 2 = -(p : ZMod q) := fp_root_iff_neg_p_sq hp3 hq2
    _ ↔ legendreSym q (-(p : ℤ)) = 1 := neg_p_sq_iff_legendreSym (Fact.out : Nat.Prime p) hpq
    _ ↔ legendreSym p (q : ℤ) = 1 := by
      rw [neg_p_eq_qr hp3 hq2]

/-- следствие: корень f_p mod q влечёт (q/p) = 1 -/
theorem legendreSym_p_eq_one_of_root {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 4 = 3) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (h : ∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0) :
    legendreSym p (q : ℤ) = 1 :=
  (root_iff_qr hp3 hq2 hpq).mp h

/-- следствие: (q/p) = −1 ⟹ у f_p mod q нет корней (q инертно в K_p). -/
theorem no_root_of_legendreSym_p_neg_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 4 = 3) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (h : legendreSym p (q : ℤ) = -1) :
    ¬ ∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0 := by
  intro hr
  have h1 := legendreSym_p_eq_one_of_root hp3 hq2 hpq hr
  rw [h1] at h
  norm_num at h

-- =====================================================================
-- §5. q = 2: ДОПОЛНИТЕЛЬНЫЙ ЗАКОН (2/p) и корень f_p mod 2
-- (в ZMod 2: x² = x, так что X²−X+c = c; корень есть ⟺ c_p ≡ 0 mod 2
--  ⟺ p ≡ 7 mod 8, т.к. c_p = (p+1)/4)
-- =====================================================================

/-- x² = x в ZMod 2 (x.val ∈ {0, 1}). -/
private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  have hx : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  have hcases : x.val = 0 ∨ x.val = 1 := by
    have hv : x.val < 2 := ZMod.val_lt x
    omega
  rw [← hx]
  rcases hcases with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- корень X²−X+c над F₂ существует ⟺ c чётно (x²−x = 0 для всех x). -/
private lemma root_mod_two_iff_cEven (c : ℕ) :
    (∃ x : ZMod 2, x ^ 2 - x + (c : ZMod 2) = 0) ↔ c % 2 = 0 := by
  constructor
  · intro h
    rcases h with ⟨x, hx⟩
    have hx2 : x ^ 2 = x := zmod2_sq x
    have hc : (c : ZMod 2) = 0 := by
      simpa [hx2] using hx
    have hdvd : (2 : ℕ) ∣ c := (ZMod.natCast_eq_zero_iff c 2).mp hc
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd
  · intro h
    refine ⟨0, ?_⟩
    have hdvd : (2 : ℕ) ∣ c := Nat.dvd_iff_mod_eq_zero.mpr h
    have hc : (c : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff c 2).mpr hdvd
    simp [hc]

/-- корней X²−X+c над F₂ нет ⟺ c нечётно. -/
private lemma no_root_mod_two_iff_cOdd (c : ℕ) :
    (¬ ∃ x : ZMod 2, x ^ 2 - x + (c : ZMod 2) = 0) ↔ c % 2 = 1 := by
  rw [root_mod_two_iff_cEven c]
  constructor
  · intro h
    by_cases h1 : c % 2 = 1
    · exact h1
    · exfalso
      apply h
      omega
  · intro h1 h0
    omega

/-- c_p = (p+1)/4 чётно ⟺ p ≡ 7 (mod 8) (при p ≡ 3 mod 4). -/
lemma cParam_even_iff {p : ℕ} (hp3 : p % 4 = 3) : cParam p % 2 = 0 ↔ p % 8 = 7 := by
  unfold cParam
  constructor
  · intro h
    have h' : (p + 1) % 8 = 0 := by omega
    omega
  · intro h
    omega

/-- c_p = (p+1)/4 нечётно ⟺ p ≡ 3 (mod 8) (при p ≡ 3 mod 4). -/
lemma cParam_odd_iff {p : ℕ} (hp3 : p % 4 = 3) : cParam p % 2 = 1 ↔ p % 8 = 3 := by
  constructor
  · intro h1
    rcases mod_eight_of_mod_four p hp3 with h3 | h7
    · exact h3
    · exfalso
      have h0 : cParam p % 2 = 0 := (cParam_even_iff hp3).mpr h7
      omega
  · intro h3
    have h7n : ¬ p % 8 = 7 := by omega
    have h0n : ¬ cParam p % 2 = 0 := by
      intro h0
      exact h7n ((cParam_even_iff hp3).mp h0)
    by_cases h1 : cParam p % 2 = 1
    · exact h1
    · exfalso
      apply h0n
      omega

/-- корень f_p mod 2 существует ⟺ p ≡ 7 (mod 8) (при p ≡ 3 mod 4:
p = 8k+7 ⟹ c_p = (p+1)/4 = 2k+2 чётно, X²−X = X²+X = X(X+1) расщеплён;
p = 8k+3 ⟹ c_p = 2k+1 нечётно, X²+X+1 неприводим). -/
theorem fp_root_mod_two_iff {p : ℕ} (hp3 : p % 4 = 3) :
    (∃ x : ZMod 2, x ^ 2 - x + (cParam p : ZMod 2) = 0) ↔ p % 8 = 7 := by
  rw [root_mod_two_iff_cEven (cParam p)]
  exact cParam_even_iff hp3

/-- корней f_p mod 2 нет ⟺ p ≡ 3 (mod 8) (при p ≡ 3 mod 4). -/
theorem fp_no_root_mod_two_iff {p : ℕ} (hp3 : p % 4 = 3) :
    (¬ ∃ x : ZMod 2, x ^ 2 - x + (cParam p : ZMod 2) = 0) ↔ p % 8 = 3 := by
  rw [no_root_mod_two_iff_cOdd (cParam p)]
  exact cParam_odd_iff hp3

/-- (2/p) = 1 ⟺ p ≡ 7 (mod 8) (при p ≡ 3 mod 4: p%8 ∈ {3,7},
а (2/p) = 1 ⟺ p ≡ ±1 mod 8 по доп. закону). -/
theorem legendre_two {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    legendreSym p (2 : ℤ) = 1 ↔ p % 8 = 7 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_mod_four p hp3
  calc
    legendreSym p (2 : ℤ) = 1 ↔ IsSquare (2 : ZMod p) := by
      have ha0 : ((2 : ℕ) : ZMod p) ≠ 0 := two_ne_zero hp2
      exact legendreSym.eq_one_iff' (p := p) (a := 2) ha0
    _ ↔ p % 8 = 1 ∨ p % 8 = 7 := by
      exact ZMod.exists_sq_eq_two_iff (p := p) hp2
    _ ↔ p % 8 = 7 := by
      constructor
      · intro h
        rcases h with h1 | h7
        · omega
        · exact h7
      · intro h
        right
        exact h

/-- (2/p) = −1 ⟺ p ≡ 3 (mod 8) (при p ≡ 3 mod 4). -/
theorem legendre_two_neg {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    legendreSym p (2 : ℤ) = -1 ↔ p % 8 = 3 := by
  have hpos : legendreSym p (2 : ℤ) = 1 ↔ p % 8 = 7 := legendre_two hp3
  change legendreSym p ((2 : ℕ) : ℤ) = -1 ↔ p % 8 = 3
  rw [legendreSym.eq_neg_one_iff' (p := p) (a := 2)]
  have ha0 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    exact two_ne_zero (prime_ne_two_of_mod_four p hp3)
  have hsq : IsSquare ((2 : ℕ) : ZMod p) ↔ p % 8 = 7 := by
    exact (legendreSym.eq_one_iff' (p := p) (a := 2) ha0).symm.trans hpos
  constructor
  · intro hn
    by_cases h7 : p % 8 = 7
    · exfalso
      exact hn (hsq.mpr h7)
    · have h37 : p % 8 = 3 ∨ p % 8 = 7 := mod_eight_of_mod_four p hp3
      rcases h37 with h3 | h7'
      · exact h3
      · exact False.elim (h7 h7')
  · intro h3 hsqp
    have h7 : p % 8 = 7 := hsq.mp hsqp
    omega

/-- корень f_p mod 2 ⟺ (2/p) = 1 (q = 2-случай моста: расщепление 2). -/
theorem fp_root_mod_two_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (∃ x : ZMod 2, x ^ 2 - x + (cParam p : ZMod 2) = 0) ↔ legendreSym p (2 : ℤ) = 1 := by
  exact (fp_root_mod_two_iff hp3).trans (legendre_two hp3).symm

/-- корней f_p mod 2 нет ⟺ (2/p) = −1 (q = 2-случай: инерция 2). -/
theorem fp_no_root_mod_two_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (¬ ∃ x : ZMod 2, x ^ 2 - x + (cParam p : ZMod 2) = 0) ↔ legendreSym p (2 : ℤ) = -1 := by
  exact (fp_no_root_mod_two_iff hp3).trans (legendre_two_neg hp3).symm

-- =====================================================================
-- §6. СВОДКА: расщепление/инерция q ≠ p в K_p через χ_p(q) = (q/p)
-- =====================================================================

/-- СВОДКА: для ЛЮБОГО простого q ≠ p (включая q = 2):
q расщепляется в K_p — корень f_p mod q есть — ⟺ χ_p(q) = (q/p) = 1.
q = 2: корень mod 2 ⟺ p ≡ 7 (mod 8) ⟺ (2/p) = 1; q ≠ 2: root_iff_qr. -/
theorem split_iff_qr {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp3 : p % 4 = 3)
    (hpq : p ≠ q) :
    (∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0) ↔ legendreSym p (q : ℤ) = 1 := by
  by_cases hq2 : q = 2
  · subst q
    exact fp_root_mod_two_iff_legendreSym hp3
  · exact root_iff_qr hp3 hq2 hpq

/-- СВОДКА: для ЛЮБОГО простого q ≠ p (включая q = 2):
q инертен в K_p — корней f_p mod q нет — ⟺ χ_p(q) = (q/p) = −1.
(дихотомия `legendreSym.eq_one_or_neg_one`; q = p разветвлён — вне (p ≠ q)). -/
theorem inert_iff_qr {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp3 : p % 4 = 3)
    (hpq : p ≠ q) :
    legendreSym p (q : ℤ) = -1 ↔ ¬ ∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0 := by
  have hzn : (q : ZMod p) ≠ 0 := by
    intro hz
    have hdn : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hz
    have hpeq : q = p := (Nat.Prime.dvd_iff_eq (p := q) (a := p) (Fact.out : Nat.Prime q)
      (Nat.Prime.ne_one (Fact.out : Nat.Prime p))).mp hdn
    exact hpq hpeq.symm
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := (q : ℤ)) (by exact_mod_cast hzn)
    with hχ1 | hχm1
  · -- χ_p(q) = 1: корень есть (мост split_iff_qr) ⟹ χ = −1 ложно и ¬root ложно
    have hroot : ∃ x : ZMod q, x ^ 2 - x + (cParam p : ZMod q) = 0 :=
      (split_iff_qr hp3 hpq).mpr hχ1
    constructor
    · intro hχm1'
      rw [hχ1] at hχm1'
      norm_num at hχm1'
    · intro hnroot
      exact False.elim (hnroot hroot)
  · -- χ_p(q) = −1: корней нет (иначе χ = 1 — противоречие)
    constructor
    · intro _ hroot
      have hχ1' : legendreSym p (q : ℤ) = 1 := (split_iff_qr hp3 hpq).mp hroot
      rw [hχ1'] at hχm1
      norm_num at hχm1
    · intro _
      exact hχm1

-- =====================================================================
-- §7. #CHECK-ОТЧЁТ: QR-инфраструктура mathlib (имена реальны @5aedf732)
-- =====================================================================
#check legendreSym.quadratic_reciprocity'
#check legendreSym.at_neg
#check legendreSym.at_two
#check legendreSym.eq_one_iff
#check legendreSym.eq_one_iff'
#check legendreSym.eq_neg_one_iff'
#check legendreSym.eq_one_or_neg_one
#check ZMod.exists_sq_eq_two_iff
#check ZMod.χ₄_eq_neg_one_pow
#check ZMod.natCast_zmod_val
#check Nat.Prime.dvd_iff_eq

end ParamQR
