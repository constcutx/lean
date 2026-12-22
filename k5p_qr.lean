import k5p_ground
import param_qr

/-!
# k5p_qr.lean — QR-МОСТ K5p = ℚ(√−5p): корень f5 mod q ⟺ χ_{−5p}(q) = (q/5)·(q/p) = 1

Второй файл K5p-конвейера (`OCTAL_CONDUIT_PLAN.md` §2.2; namespace `K5pQR`),
по образцу `param_qr.lean` для K_p — но для КОМПОЗИТНОГО дискриминанта −5p
и с ДВУМЯ разветвлёнными простыми (5 и p).

f5 = X² − X + c5, c5 = (5p+1)/4, дискриминант δ² = 1−4c5 = −5p, p ≡ 3 (mod 4).

ЦЕПОЧКА (для простого q ∉ {5, p}):

  (1) корень f5 mod q ⟺ −5p — квадрат в ZMod q            [f5_root_iff_neg_5p_sq]
      (x²−x+c5 = 0 ⟹ δ = 2x−1: δ² = 4(x²−x+c5) + (1−4c5) = −5p;
       обратно x = (1+δ)/2 при q ≠ 2; 2, 4 обратимы mod q);
  (2) −5p — квадрат ⟺ (−5p/q) = 1                          [neg_5p_sq_iff_legendreSym]
      (`legendreSym.eq_one_iff`; нужно −5p ≠ 0 mod q, т.е. q ∉ {5,p});
  (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ (5 ≡ 1 mod 4, p ≡ 3 mod 4, q нечётно):
      (−5p/q) = (−1/q)·(5/q)·(p/q) = χ₄(q)·(q/5)·(q/p)·(−1)^{(p−1)/2·(q−1)/2};
      (−1)^{(p/2)(q/2)} = (−1)^{q/2} (p/2 нечётно) и χ₄(q) = (−1)^{q/2},
      значит χ₄(q)·(−1)^{(p/2)(q/2)} = 1 и (−5p/q) = (q/5)·(q/p)  [neg_5p_eq_chi5p];
  (4) ИТОГ (q ≠ 2, q ∉ {5,p}): корень f5 mod q ⟺ χ_{−5p}(q) = chi5p p q = 1
      [root_iff_qr]; q = 2: корень ⟺ c5 чётно ⟺ p ≡ 3 (mod 8) ⟺ χ_{−5p}(2) = 1
      (т.к. (2/5) = −1 и (2/p) = −1 ⟺ p ≡ 3 mod 8)              [f5_root_mod_two_iff,
      chi5p_two_eq_one_iff];
  (5) СВОДКА для ЛЮБОГО простого q ∉ {5, p} (включая q = 2):
      q расщепляется (корень есть) ⟺ chi5p p q = 1            [split_iff_qr]
      q инертен (корней нет)        ⟺ chi5p p q = −1          [inert_iff_qr]
  (6) РАЗВЕТВЛЕНИЕ: q = 5: единственный (двойной) корень x = 3 = 2⁻¹,
      т.к. −5p ≡ 0 (mod 5) и (2x−1)² ≡ 0  [ramified_five_root, discr_five_zero];
      q = p: единственный (двойной) корень x = 2⁻¹ = (p+1)/2 mod p  [ramified_p_root,
      discr_p_zero].

ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K5pGround.ground_goal_qr` ЗАКРЫТА: [ground_goal_qr_proved].

Численные сверки (см. §6 и girstmair-витрины): p=7 (D=−35): χ_{−35}(3) = 1,
корни X²−X+9 ≡ X(X−1) mod 3 — 0 и 1; χ_{−35}(2) = −1 (c5 = 9 нечётно, корней mod 2
нет); p=3 (D=−15): χ_{−15}(7) = −1 — корней mod 7 нет; p=19: χ_{−95}(3) = 1.

0 sorry/axiom/admit/unsafe. Всё параметрически по p; [Fact p.Prime], [Fact (p % 4 = 3)].
-/

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section

open scoped Polynomial

namespace K5pQR

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

-- =====================================================================
-- §0. АРИФМЕТИКА c5 = (5p+1)/4 И ВСПОМОГАТЕЛЬНЫЕ ФАКТЫ
-- =====================================================================

/-- (2 : ZMod q) ≠ 0 для простого q ≠ 2. -/
private lemma two_ne_zero {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro hz
  have hpd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
  rcases hpd with ⟨k, hk⟩
  have hk2 : k ≤ 1 := by
    have hle : 2 * k ≤ q * k := Nat.mul_le_mul_right k (Nat.Prime.two_le (Fact.out : Nat.Prime q))
    omega
  interval_cases k <;> omega

/-- (4 : ZMod q) ≠ 0 для простого q ≠ 2. -/
private lemma four_ne_zero {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (4 : ZMod q) ≠ 0 := by
  have h' : (2 : ZMod q) * (2 : ZMod q) ≠ 0 := mul_ne_zero (two_ne_zero hq2) (two_ne_zero hq2)
  have hc4 : (2 : ZMod q) * (2 : ZMod q) = (4 : ZMod q) := by norm_num
  exact hc4 ▸ h'

/-- x² − x + c = 0 ⟹ x² = x − c (в любом кольце). -/
private lemma sq_eq_sub_c {R : Type*} [Ring R] {x c : R} (hx : x ^ 2 - x + c = 0) :
    x ^ 2 = x - c := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + c = (x ^ 2 - x + c) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- (4 : ZMod q)·c5 = 5·p + 1 (из 4·c5 = 5p+1). -/
lemma c5_four_zmod (q : ℕ) :
    (4 : ZMod q) * (K5pGround.c5 p : ZMod q) = (5 : ZMod q) * (p : ZMod q) + 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod q))
    (K5pGround.c5_mul4_eq (Fact.out : p % 4 = 3))
  push_cast at h
  simpa using h

/-- 1 − 4·c5 = −5p (в ZMod q) — ключ к δ² ≡ −5p, δ = 2x−1. -/
lemma c5_one_sub_neg_5p (q : ℕ) :
    (1 : ZMod q) - 4 * (K5pGround.c5 p : ZMod q) = -((5 : ZMod q) * (p : ZMod q)) := by
  rw [c5_four_zmod]
  ring

/-- 5·p ≡ 0 (mod 5) — зануление дискриминанта в разветвлённом 5. -/
lemma five_mul_p_zmod_five : (5 : ZMod 5) * (p : ZMod 5) = 0 := by
  rw [show (5 : ZMod 5) = 0 from ZMod.natCast_self 5]
  ring

/-- 5·p ≡ 0 (mod p) — зануление дискриминанта в разветвлённом p. -/
lemma five_mul_p_zmod_p : (5 : ZMod p) * (p : ZMod p) = 0 := by
  rw [ZMod.natCast_self]
  ring

/-- Дискриминант в разветвлённом 5 зануляется: 1 − 4c5 ≡ 0 (mod 5). -/
lemma discr_five_zero : (1 : ZMod 5) - 4 * (K5pGround.c5 p : ZMod 5) = 0 := by
  rw [c5_four_zmod, five_mul_p_zmod_five]
  ring

/-- Дискриминант в разветвлённом p зануляется: 1 − 4c5 ≡ 0 (mod p). -/
lemma discr_p_zero : (1 : ZMod p) - 4 * (K5pGround.c5 p : ZMod p) = 0 := by
  rw [c5_four_zmod, five_mul_p_zmod_p]
  ring

/-- c5 = (5p+1)/4 ≡ 4 (mod 5) (4·c5 ≡ 1, 4·4 = 16 ≡ 1). -/
lemma c5_mod_five : K5pGround.c5 p % 5 = 4 := by
  have h := K5pGround.c5_mul4_eq (Fact.out : p % 4 = 3)
  omega

/-- c5 чётно ⟺ p ≡ 3 (mod 8) (p = 8k+3 ⟹ c5 = 10k+4; p = 8k+7 ⟹ c5 = 10k+9). -/
lemma c5_even_iff : K5pGround.c5 p % 2 = 0 ↔ p % 8 = 3 := by
  have h4 := K5pGround.c5_mul4_eq (Fact.out : p % 4 = 3)
  constructor
  · intro h
    have h8 : (5 * p + 1) % 8 = 0 := by omega
    omega
  · intro h
    have hrepr : p = 8 * (p / 8) + 3 := by omega
    have hc5eq : K5pGround.c5 p = 10 * (p / 8) + 4 := by omega
    rw [hc5eq]
    omega

/-- c5 нечётно ⟺ p ≡ 7 (mod 8). -/
lemma c5_odd_iff : K5pGround.c5 p % 2 = 1 ↔ p % 8 = 7 := by
  constructor
  · intro h1
    rcases ParamQR.mod_eight_of_mod_four p (Fact.out : p % 4 = 3) with h3 | h7
    · exfalso
      have h0 : K5pGround.c5 p % 2 = 0 := c5_even_iff.mpr h3
      omega
    · exact h7
  · intro h7
    by_cases h1 : K5pGround.c5 p % 2 = 1
    · exact h1
    · exfalso
      have h0 : K5pGround.c5 p % 2 = 0 := by omega
      have h3 : p % 8 = 3 := c5_even_iff.mp h0
      omega

/-- −5p ≠ 0 в ZMod q для простого q ∉ {5, p} (иначе q | 5p ⟹ q = 5 или q = p). -/
lemma neg_5p_ne_zero {q : ℕ} [Fact q.Prime] (h5q : q ≠ 5) (hpq : q ≠ p) :
    -(((5 * p : ℕ)) : ZMod q) ≠ 0 := by
  intro hz
  have hz' : (((5 * p : ℕ)) : ZMod q) = 0 := neg_eq_zero.mp hz
  have hdn : q ∣ 5 * p := (ZMod.natCast_eq_zero_iff (5 * p) q).mp hz'
  rcases (Nat.Prime.dvd_mul (Fact.out : q.Prime)).mp hdn with h | h
  · have h5eq : 5 = q :=
      (Nat.Prime.dvd_iff_eq (p := 5) (a := q) (by norm_num : Nat.Prime 5)
        (Fact.out : q.Prime).ne_one).mp h
    exact h5q h5eq.symm
  · have hpeq : p = q :=
      (Nat.Prime.dvd_iff_eq (p := p) (a := q) (Fact.out : p.Prime)
        (Fact.out : q.Prime).ne_one).mp h
    exact hpq hpeq.symm

/-- (q : ℤ) ≠ 0 в ZMod 5 для простого q ≠ 5. -/
lemma q_cast_ne_zero_five {q : ℕ} [Fact q.Prime] (hq5 : q ≠ 5) :
    ((q : ℤ) : ZMod 5) ≠ 0 := by
  intro hz
  have hd : (5 : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 5).mp hz
  have hdn : 5 ∣ q := Int.natCast_dvd_natCast.mp hd
  have h5q : q = 5 :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := 5) (Fact.out : q.Prime)
      (by norm_num : (5 : ℕ) ≠ 1)).mp hdn
  exact hq5 h5q

/-- (q : ℤ) ≠ 0 в ZMod p для простого q ≠ p. -/
lemma q_cast_ne_zero_p {q : ℕ} [Fact q.Prime] (hpq : q ≠ p) :
    ((q : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mp hz
  have hdn : p ∣ q := Int.natCast_dvd_natCast.mp hd
  have hpq' : q = p :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := p) (Fact.out : q.Prime)
      (Fact.out : p.Prime).ne_one).mp hdn
  exact hpq hpq'

-- =====================================================================
-- §1. (1) КОРЕНЬ f5 mod q ⟺ −5p — КВАДРАТ в ZMod q (q ≠ 2)
-- =====================================================================

/-- (1) ГЛАВНАЯ ЛЕММА: корень f5 = X²−X+c5 mod q ⟺ δ² = −5p разрешимо (q ≠ 2).
Прямо: x²−x+c5 = 0 ⟹ (2x−1)² = 4(x²−x+c5) + (1−4c5) = −5p.
Обратно: x = (1+δ)/2 (2 обратимо mod q). -/
theorem f5_root_iff_neg_5p_sq (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    (∃ x : ZMod q, x ^ 2 - x + (K5pGround.c5 p : ZMod q) = 0) ↔
      ∃ c : ZMod q, c ^ 2 = -((5 : ZMod q) * (p : ZMod q)) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * x - 1, ?_⟩
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - (K5pGround.c5 p : ZMod q)) - 4 * x + 1 := by rw [sq_eq_sub_c hx]
      _ = (1 : ZMod q) - 4 * (K5pGround.c5 p : ZMod q) := by ring
      _ = -((5 : ZMod q) * (p : ZMod q)) := c5_one_sub_neg_5p q
  · rintro ⟨c, hc⟩
    let x : ZMod q := (1 + c) * (2 : ZMod q)⁻¹
    refine ⟨x, ?_⟩
    have h2i : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero hq2)
    have h2x : 2 * x - 1 = c := by
      dsimp [x]
      calc
        2 * ((1 + c) * (2 : ZMod q)⁻¹) - 1 =
            (1 + c) * (2 * (2 : ZMod q)⁻¹) - 1 := by ring
        _ = (1 + c) * 1 - 1 := by rw [h2i]
        _ = c := by ring
    have hmain : (4 : ZMod q) * (x ^ 2 - x + (K5pGround.c5 p : ZMod q)) = 0 := by
      calc
        (4 : ZMod q) * (x ^ 2 - x + (K5pGround.c5 p : ZMod q))
            = (2 * x - 1) ^ 2 + ((4 : ZMod q) * (K5pGround.c5 p : ZMod q) - 1) := by ring
        _ = (2 * x - 1) ^ 2 + ((5 : ZMod q) * (p : ZMod q)) := by
              rw [c5_four_zmod]
              ring
        _ = -((5 : ZMod q) * (p : ZMod q)) + ((5 : ZMod q) * (p : ZMod q)) := by rw [h2x, hc]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmain).resolve_left (four_ne_zero hq2)

/-- (2) −5p — квадрат в ZMod q ⟺ (−5p/q) = 1 (q ∉ {5, p}: −5p ≠ 0). -/
theorem neg_5p_sq_iff_legendreSym (q : ℕ) [Fact q.Prime] (h5q : q ≠ 5) (hpq : q ≠ p) :
    (∃ c : ZMod q, c ^ 2 = -((5 : ZMod q) * (p : ZMod q))) ↔
      legendreSym q (-(((5 * p : ℕ)) : ℤ)) = 1 := by
  have hne : -(((5 * p : ℕ)) : ZMod q) ≠ 0 := neg_5p_ne_zero h5q hpq
  have hcast : -(((5 * p : ℕ)) : ZMod q) = -((5 : ZMod q) * (p : ZMod q)) := by
    congr 1
    simp
  have heq : ((↑(-(((5 * p : ℕ)) : ℤ)) : ZMod q)) = -(((5 * p : ℕ)) : ZMod q) := by
    rw [Int.cast_neg]
    simp
  constructor
  · rintro ⟨c, hc⟩
    refine (legendreSym.eq_one_iff q ?_).mpr ?_
    · simpa [heq] using hne
    · rw [heq, hcast]
      exact (isSquare_iff_exists_sq _).mpr ⟨c, hc.symm⟩
  · intro hl
    have his := (legendreSym.eq_one_iff q (a := -(((5 * p : ℕ)) : ℤ))
      (by simpa [heq] using hne)).mp hl
    rw [heq] at his
    rw [hcast] at his
    rcases (isSquare_iff_exists_sq (-((5 : ZMod q) * (p : ZMod q)))).mp his with ⟨r, hr⟩
    exact ⟨r, hr.symm⟩

-- =====================================================================
-- §2. (3) ВЗАИМНОСТЬ: (−5p/q) = (−1/q)(5/q)(p/q) = (q/5)(q/p) = chi5p p q
-- =====================================================================

/-- (5/q) = (q/5) для нечётного простого q (5 ≡ 1 mod 4; QR). -/
private lemma five_swap {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q (5 : ℤ) = legendreSym 5 (q : ℤ) := by
  have hh := legendreSym.quadratic_reciprocity' (p := 5) (q := q)
    (by norm_num : (5 : ℕ) ≠ 2) hq2
  have hpow : ((-1 : ℤ)) ^ (5 / 2 * (q / 2)) = 1 := by
    rw [show 5 / 2 = 2 by norm_num, pow_mul]
    norm_num
  rw [hpow, one_mul] at hh
  exact hh

/-- (3) ГЛАВНАЯ QR-ЛЕММА: (−5p/q) = χ₅(q)·χ_p(q) = chi5p p q для нечётного q.
Цепочка: (−5p/q) = χ₄(q)·(5/q)·(p/q) (at_neg) = χ₄(q)·(q/5)·(p/q) (five_swap)
= χ₄(q)·(q/5)·(−1)^{(p/2)(q/2)}·(q/p) (QR) = (q/5)(q/p), т.к. p/2 нечётно
(p ≡ 3 mod 4), χ₄(q) = (−1)^{q/2} и χ₄(q)·(−1)^{(p/2)(q/2)} = 1. -/
theorem neg_5p_eq_chi5p (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q (-(((5 * p : ℕ)) : ℤ)) = K5pGround.chi5p p (q : ℤ) := by
  have hp2 : p ≠ 2 := ParamQR.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hqodd : q % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr hq2
  have hpow : (-1 : ℤ) ^ (p / 2 * (q / 2)) = (-1 : ℤ) ^ (q / 2) := by
    obtain ⟨a, ha⟩ := ParamQR.odd_half_of_mod_four p (Fact.out : p % 4 = 3)
    calc
      (-1 : ℤ) ^ (p / 2 * (q / 2)) = (-1 : ℤ) ^ ((2 * a + 1) * (q / 2)) := by rw [ha]
      _ = (-1 : ℤ) ^ (2 * (a * (q / 2)) + q / 2) := by
            congr 1
            ring
      _ = (-1 : ℤ) ^ (2 * (a * (q / 2))) * (-1 : ℤ) ^ (q / 2) := by rw [pow_add]
      _ = (((-1 : ℤ)) ^ 2) ^ (a * (q / 2)) * (-1 : ℤ) ^ (q / 2) := by rw [pow_mul]
      _ = 1 * (-1 : ℤ) ^ (q / 2) := by norm_num
      _ = (-1 : ℤ) ^ (q / 2) := by rw [one_mul]
  have hχsq : ZMod.χ₄ q * ZMod.χ₄ q = 1 := by
    rw [ZMod.χ₄_eq_neg_one_pow hqodd]
    calc
      (-1 : ℤ) ^ (q / 2) * (-1 : ℤ) ^ (q / 2) = (-1 : ℤ) ^ (q / 2 + q / 2) :=
        (pow_add _ _ _).symm
      _ = (-1 : ℤ) ^ (2 * (q / 2)) := by
            congr 1
            ring
      _ = (((-1 : ℤ)) ^ 2) ^ (q / 2) := by rw [pow_mul]
      _ = 1 := by norm_num
  have hrec := legendreSym.quadratic_reciprocity' (p := p) (q := q) hp2 hq2
  have h5 := five_swap (q := q) hq2
  have harg : -(((5 * p : ℕ)) : ℤ) = (-1 : ℤ) * 5 * (p : ℤ) := by
    rw [Nat.cast_mul]
    ring
  calc
    legendreSym q (-(((5 * p : ℕ)) : ℤ))
        = legendreSym q ((-1 : ℤ) * 5 * (p : ℤ)) := by rw [harg]
    _ = legendreSym q (-1) * legendreSym q 5 * legendreSym q (p : ℤ) := by
          rw [legendreSym.mul, legendreSym.mul]
    _ = ZMod.χ₄ q * legendreSym 5 (q : ℤ) * legendreSym q (p : ℤ) := by
          rw [legendreSym.at_neg_one hq2, h5]
    _ = ZMod.χ₄ q * legendreSym 5 (q : ℤ) *
          ((-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p (q : ℤ)) := by
          rw [hrec]
    _ = legendreSym 5 (q : ℤ) * legendreSym p (q : ℤ) := by
          rw [hpow, ← ZMod.χ₄_eq_neg_one_pow hqodd]
          calc
            ZMod.χ₄ q * legendreSym 5 (q : ℤ) * (ZMod.χ₄ q * legendreSym p (q : ℤ))
                = (ZMod.χ₄ q * ZMod.χ₄ q) *
                  (legendreSym 5 (q : ℤ) * legendreSym p (q : ℤ)) := by ring
            _ = legendreSym 5 (q : ℤ) * legendreSym p (q : ℤ) := by rw [hχsq]; ring
    _ = K5pGround.chi5p p (q : ℤ) := rfl

-- =====================================================================
-- §3. (4) ИТОГ-МОСТ для q ≠ 2, q ∉ {5, p}
-- =====================================================================

/-- (4) ГЛАВНЫЙ МОСТ (q ≠ 2, q ∉ {5,p}): корень f5 mod q ⟺ χ_{−5p}(q) = chi5p p q = 1. -/
theorem root_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hpq : q ≠ p) :
    (∃ x : ZMod q, x ^ 2 - x + (K5pGround.c5 p : ZMod q) = 0) ↔
      K5pGround.chi5p p (q : ℤ) = 1 := by
  calc
    (∃ x : ZMod q, x ^ 2 - x + (K5pGround.c5 p : ZMod q) = 0)
        ↔ ∃ c : ZMod q, c ^ 2 = -((5 : ZMod q) * (p : ZMod q)) :=
          f5_root_iff_neg_5p_sq q hq2
    _ ↔ legendreSym q (-(((5 * p : ℕ)) : ℤ)) = 1 :=
          neg_5p_sq_iff_legendreSym q hq5 hpq
    _ ↔ K5pGround.chi5p p (q : ℤ) = 1 := by rw [neg_5p_eq_chi5p q hq2]

-- =====================================================================
-- §4. q = 2: ДОПОЛНИТЕЛЬНЫЙ ЗАКОН; СВОДКА split/inert ДЛЯ ВСЕХ q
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

/-- Корень f5 mod 2 есть ⟺ c5 чётно (в F₂: X²−X+c = c). -/
private lemma root_mod_two_iff_cEven (c : ℕ) :
    (∃ x : ZMod 2, x ^ 2 - x + (c : ZMod 2) = 0) ↔ c % 2 = 0 := by
  constructor
  · intro h
    rcases h with ⟨x, hx⟩
    have hx2 : x ^ 2 = x := zmod2_sq x
    have hc : (c : ZMod 2) = 0 := by simpa [hx2] using hx
    have hdvd : (2 : ℕ) ∣ c := (ZMod.natCast_eq_zero_iff c 2).mp hc
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd
  · intro h
    refine ⟨0, ?_⟩
    have hdvd : (2 : ℕ) ∣ c := Nat.dvd_iff_mod_eq_zero.mpr h
    have hc : (c : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff c 2).mpr hdvd
    simp [hc]

/-- (q = 2) корень f5 mod 2 ⟺ p ≡ 3 (mod 8) (c5 чётно; p = 8k+3: c5 = 10k+4). -/
theorem f5_root_mod_two_iff :
    (∃ x : ZMod 2, x ^ 2 - x + (K5pGround.c5 p : ZMod 2) = 0) ↔ p % 8 = 3 := by
  rw [root_mod_two_iff_cEven (K5pGround.c5 p)]
  exact c5_even_iff

/-- (q = 2) χ_{−5p}(2) = (2/5)·(2/p) = −(2/p) = 1 ⟺ p ≡ 3 (mod 8):
дополнительный закон в композитной форме; согласовано с f5_root_mod_two_iff. -/
lemma chi5p_two_eq_one_iff : K5pGround.chi5p p (2 : ℤ) = 1 ↔ K5pGround.c5 p % 2 = 0 := by
  have h52 : legendreSym 5 (2 : ℤ) = -1 := by norm_num
  constructor
  · intro h
    have h2 : legendreSym p (2 : ℤ) = -1 := by
      have h' := h
      rw [K5pGround.chi5p, h52, neg_one_mul] at h'
      omega
    exact c5_even_iff.mpr ((ParamQR.legendre_two_neg (p := p) (Fact.out : p % 4 = 3)).mp h2)
  · intro hc
    have hp8 : p % 8 = 3 := c5_even_iff.mp hc
    have h2 : legendreSym p (2 : ℤ) = -1 :=
      (ParamQR.legendre_two_neg (p := p) (Fact.out : p % 4 = 3)).mpr hp8
    rw [K5pGround.chi5p, h52, h2]
    norm_num

/-- f5Z.eval₂ ↔ полиномиальная форма x²−x+c5 в ZMod q. -/
lemma f5Z_eval₂_eq (q : ℕ) (r : ZMod q) :
    (K5pGround.f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0 ↔
      r ^ 2 - r + (K5pGround.c5 p : ZMod q) = 0 := by
  simp [K5pGround.f5Z]

/-- (5) СВОДКА (split): для ЛЮБОГО простого q ∉ {5, p} (включая q = 2)
q расщепляется — корень f5 mod q есть — ⟺ χ_{−5p}(q) = chi5p p q = 1.
ЗАКРЫВАЕТ ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K5pGround.ground_goal_qr` (см. ground_goal_qr_proved). -/
theorem split_iff_qr (q : ℕ) [Fact q.Prime] :
    q ≠ 5 → q ≠ p →
      ((∃ r : ZMod q, (K5pGround.f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
        K5pGround.chi5p p (q : ℤ) = 1) := by
  intro hq5 hpq
  have hstd : (∃ r : ZMod q, (K5pGround.f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      (∃ x : ZMod q, x ^ 2 - x + (K5pGround.c5 p : ZMod q) = 0) :=
    exists_congr (fun r => f5Z_eval₂_eq q r)
  rw [hstd]
  by_cases hq2 : q = 2
  · subst q
    rw [root_mod_two_iff_cEven (K5pGround.c5 p)]
    exact (chi5p_two_eq_one_iff (p := p)).symm
  · exact root_iff_qr q hq2 hq5 hpq

/-- (5) СВОДКА (inert): для ЛЮБОГО простого q ∉ {5, p} (включая q = 2)
q инертен — корней f5 mod q нет — ⟺ χ_{−5p}(q) = chi5p p q = −1
(дихотомия χ₅, χ_p ∈ {±1}; q = 5, p — разветвлены, вне области q ∉ {5,p}). -/
theorem inert_iff_qr (q : ℕ) [Fact q.Prime] :
    q ≠ 5 → q ≠ p →
      (K5pGround.chi5p p (q : ℤ) = -1 ↔
        ¬ ∃ r : ZMod q, (K5pGround.f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) := by
  intro hq5 hpq
  have hsplit := split_iff_qr q hq5 hpq
  have hdich : K5pGround.chi5p p (q : ℤ) = 1 ∨ K5pGround.chi5p p (q : ℤ) = -1 := by
    have hd5 : legendreSym 5 (q : ℤ) = 1 ∨ legendreSym 5 (q : ℤ) = -1 :=
      legendreSym.eq_one_or_neg_one (p := 5) (a := (q : ℤ)) (q_cast_ne_zero_five hq5)
    have hdp : legendreSym p (q : ℤ) = 1 ∨ legendreSym p (q : ℤ) = -1 :=
      legendreSym.eq_one_or_neg_one (p := p) (a := (q : ℤ)) (q_cast_ne_zero_p hpq)
    rcases hd5 with h51 | h5m <;> rcases hdp with hp1 | hpm
    · left
      rw [K5pGround.chi5p, h51, hp1]
      norm_num
    · right
      rw [K5pGround.chi5p, h51, hpm]
      norm_num
    · right
      rw [K5pGround.chi5p, h5m, hp1]
      norm_num
    · left
      rw [K5pGround.chi5p, h5m, hpm]
      norm_num
  constructor
  · intro hm hroot
    have h1 : K5pGround.chi5p p (q : ℤ) = 1 := hsplit.mp hroot
    rw [h1] at hm
    norm_num at hm
  · intro hnr
    rcases hdich with h1 | hm1
    · exact absurd (hsplit.mpr h1) hnr
    · exact hm1

-- =====================================================================
-- §5. (6) РАЗВЕТВЛЕНИЕ: q = 5 и q = p — единственный двойной корень
-- =====================================================================

/-- (6) РАЗВЕТВЛЕНИЕ В 5: единственный корень f5 mod 5 — x = 3 = 2⁻¹ (двойной):
−5p ≡ 0 (mod 5), значит (2x−1)² = 0 для любого корня, и x = 2⁻¹ = 3.
Для p = 7: X²−X+9 ≡ X²+4X+4 = (X−3)². -/
theorem ramified_five_root :
    ∀ x : ZMod 5, x ^ 2 - x + (K5pGround.c5 p : ZMod 5) = 0 ↔ x = 3 := by
  have hc5 : (K5pGround.c5 p : ZMod 5) = 4 := by
    have hm : K5pGround.c5 p % 5 = 4 % 5 := by rw [c5_mod_five]
    have h := (ZMod.natCast_eq_natCast_iff (K5pGround.c5 p) 4 5).mpr hm
    simpa using h
  intro x
  constructor
  · intro hx
    have hsq : (2 * x - 1) ^ 2 = 0 := by
      calc
        (2 * x - 1) ^ 2 = 4 * (x ^ 2 - x + (K5pGround.c5 p : ZMod 5)) +
            ((1 : ZMod 5) - 4 * (K5pGround.c5 p : ZMod 5)) := by ring
        _ = 0 := by rw [hx, discr_five_zero]; ring
    have hδ : 2 * x - 1 = 0 := by
      rw [pow_two] at hsq
      exact mul_self_eq_zero.mp hsq
    have h2x : (2 : ZMod 5) * x = 1 := by
      have := sub_eq_zero.mp hδ
      simpa using this
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    exact mul_left_cancel₀ (by decide : (2 : ZMod 5) ≠ 0) (h2x.trans h23.symm)
  · intro hx
    rw [hx, hc5]
    decide

/-- (6) РАЗВЕТВЛЕНИЕ В p: единственный корень f5 mod p — x = 2⁻¹ = (p+1)/2 (двойной):
−5p ≡ 0 (mod p) ⟹ (2x−1)² = 0, и 2·(p+1)/2 = p+1 ≡ 1. -/
theorem ramified_p_root :
    ∀ x : ZMod p, x ^ 2 - x + (K5pGround.c5 p : ZMod p) = 0 ↔
      x = (((p + 1) / 2 : ℕ) : ZMod p) := by
  have hp2 : p ≠ 2 := ParamQR.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have h2r : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    have hpodd : p % 2 = 1 := ParamQR.prime_odd_of_mod_four p (Fact.out : p % 4 = 3)
    have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hcast : ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by
      rw [hnat]
    rw [Nat.cast_mul] at hcast
    have hp1 : ((p + 1 : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self]
      norm_num
    rw [hp1] at hcast
    simpa using hcast
  have h4c : (4 : ZMod p) * (K5pGround.c5 p : ZMod p) = 1 := by
    rw [c5_four_zmod, five_mul_p_zmod_p]
    ring
  have hr2 : (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 = (K5pGround.c5 p : ZMod p) := by
    have h24 : (4 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 = 1 := by
      calc
        (4 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) ^ 2
            = ((2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) ^ 2 := by ring
        _ = 1 := by rw [h2r]; norm_num
    calc
      (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 =
          1 * (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 := (one_mul _).symm
      _ = ((4 : ZMod p) * (K5pGround.c5 p : ZMod p)) *
            (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 := by rw [h4c]
      _ = (K5pGround.c5 p : ZMod p) *
            ((4 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) ^ 2) := by ring
      _ = (K5pGround.c5 p : ZMod p) * 1 := by rw [h24]
      _ = (K5pGround.c5 p : ZMod p) := mul_one _
  intro x
  constructor
  · intro hx
    have hsq : (2 * x - 1) ^ 2 = 0 := by
      calc
        (2 * x - 1) ^ 2 = 4 * (x ^ 2 - x + (K5pGround.c5 p : ZMod p)) +
            ((1 : ZMod p) - 4 * (K5pGround.c5 p : ZMod p)) := by ring
        _ = 0 := by rw [hx, discr_p_zero]; ring
    have hδ : 2 * x - 1 = 0 := by
      rw [pow_two] at hsq
      exact mul_self_eq_zero.mp hsq
    have h2x : (2 : ZMod p) * x = 1 := by
      have := sub_eq_zero.mp hδ
      simpa using this
    exact mul_left_cancel₀ (two_ne_zero hp2) (h2x.trans h2r.symm)
  · intro hx
    rw [hx]
    calc
      (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 - (((p + 1) / 2 : ℕ) : ZMod p) +
          (K5pGround.c5 p : ZMod p)
          = (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 - (((p + 1) / 2 : ℕ) : ZMod p) +
              (((p + 1) / 2 : ℕ) : ZMod p) ^ 2 := by rw [← hr2]
      _ = (((p + 1) / 2 : ℕ) : ZMod p) *
            ((2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) -
            (((p + 1) / 2 : ℕ) : ZMod p) := by ring
      _ = 0 := by rw [h2r]; ring

-- =====================================================================
-- §6. DEF-ЦЕЛИ k5p_qr (split / inert / ramified-5 / ramified-p) И ЗАКРЫТИЕ
-- =====================================================================

/-- ЦЕЛЬ k5p_qr (split): критерий Кронекера для q ∉ {5, p} — корень f5 mod q
(форма из `K5pGround.ground_goal_qr`) ⟺ χ_{−5p}(q) = chi5p p q = 1. -/
def goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 5 → q ≠ p →
    ((∃ r : ZMod q, (K5pGround.f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      K5pGround.chi5p p (q : ℤ) = 1)

/-- ЦЕЛЬ k5p_qr (inert): q ∉ {5, p} инертен (корней нет) ⟺ χ_{−5p}(q) = −1. -/
def goal_inert (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 5 → q ≠ p →
    (K5pGround.chi5p p (q : ℤ) = -1 ↔
      ¬ ∃ r : ZMod q, (K5pGround.f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0)

/-- ЦЕЛЬ k5p_qr (ramified-5): 5 разветвлено — единственный (двойной) корень x = 3. -/
def goal_ramified_five : Prop :=
  ∀ x : ZMod 5, x ^ 2 - x + (K5pGround.c5 p : ZMod 5) = 0 ↔ x = 3

/-- ЦЕЛЬ k5p_qr (ramified-p): p разветвлено — единственный (двойной)
корень x = 2⁻¹ = (p+1)/2 mod p. -/
def goal_ramified_p : Prop :=
  ∀ x : ZMod p, x ^ 2 - x + (K5pGround.c5 p : ZMod p) = 0 ↔
    x = (((p + 1) / 2 : ℕ) : ZMod p)

/-- ЦЕЛЬ split — ДОКАЗАНА (split_iff_qr). -/
theorem goal_split_proved (q : ℕ) [Fact q.Prime] : goal_split (p := p) q :=
  split_iff_qr q

/-- ЦЕЛЬ inert — ДОКАЗАНА (inert_iff_qr). -/
theorem goal_inert_proved (q : ℕ) [Fact q.Prime] : goal_inert (p := p) q :=
  inert_iff_qr q

/-- ЦЕЛЬ ramified-5 — ДОКАЗАНА (ramified_five_root). -/
theorem goal_ramified_five_proved : goal_ramified_five (p := p) :=
  ramified_five_root

/-- ЦЕЛЬ ramified-p — ДОКАЗАНА (ramified_p_root). -/
theorem goal_ramified_p_proved : goal_ramified_p (p := p) :=
  ramified_p_root

/-- ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K5pGround.ground_goal_qr` ЗАКРЫТА: для каждого простого q
q ≠ 5 → q ≠ p → (корень f5 mod q ⟺ χ_{−5p}(q) = chi5p p q = 1). -/
theorem ground_goal_qr_proved (q : ℕ) [Fact q.Prime] :
    K5pGround.ground_goal_qr (p := p) q :=
  split_iff_qr q

-- =====================================================================
-- §7. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 3, 19) И СВЕРКИ
-- =====================================================================

/-- Витрина p = 7: c5 = 9, f5 = X²−X+9, дискриминант 1−36 = −35. -/
example : K5pGround.c5 7 = 9 := by norm_num [K5pGround.c5]

/-- Витрина p = 7: 1 − 4c5 = −35. -/
example : (1 : ℚ) - 4 * (K5pGround.c5 7 : ℚ) = -35 := by norm_num [K5pGround.c5]

/-- Витрина p = 7: (3 mod 8) — c5 чётно (корень mod 2 есть). -/
example : K5pGround.c5 7 % 2 = 1 := by norm_num [K5pGround.c5]

/-- Витрина p = 3: c5 = 4 чётно ⟹ у X²+X+... mod 2 есть корни (p ≡ 3 mod 8). -/
example : K5pGround.c5 3 % 2 = 0 := by norm_num [K5pGround.c5]

section Showcases

-- малые простые для витрин
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина p = 7, q = 3: χ_{−35}(3) = (3/5)(3/7) = (−1)(−1) = 1 — расщепление. -/
example : K5pGround.chi5p 7 (3 : ℤ) = 1 := by norm_num [K5pGround.chi5p]

/-- Витрина p = 7, q = 3: корни X²−X+9 ≡ X(X−1) mod 3 — это 0 и 1. -/
example : ∃ x : ZMod 3, x ^ 2 - x + (K5pGround.c5 7 : ZMod 3) = 0 :=
  ⟨0, by decide⟩

example : ∃ x : ZMod 3, x ^ 2 - x + (K5pGround.c5 7 : ZMod 3) = 0 :=
  ⟨1, by decide⟩

/-- Витрина p = 7, q = 3: корень извлекается ИЗ МОСТА root_iff_qr по χ = 1. -/
example : ∃ x : ZMod 3, x ^ 2 - x + (K5pGround.c5 7 : ZMod 3) = 0 :=
  (root_iff_qr (q := 3) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [K5pGround.chi5p])

/-- Витрина p = 7: цель заземления ground_goal_qr(3) закрыта. -/
example : K5pGround.ground_goal_qr (p := 7) 3 := ground_goal_qr_proved (p := 7) 3

/-- Витрина p = 7, q = 2: χ_{−35}(2) = (2/5)(2/7) = (−1)(1) = −1 — инерция. -/
example : K5pGround.chi5p 7 (2 : ℤ) = -1 := by norm_num [K5pGround.chi5p]

/-- Витрина p = 7, q = 2: корней X²+X+9 нет (9 нечётно; p ≡ 7 mod 8). -/
example : ¬ ∃ x : ZMod 2, x ^ 2 - x + (K5pGround.c5 7 : ZMod 2) = 0 := by
  rw [f5_root_mod_two_iff]
  decide

/-- Витрина p = 3, q = 7: χ_{−15}(7) = (7/5)(7/3) = (2/5)(1/3) = −1 — инерция. -/
example : K5pGround.chi5p 3 (7 : ℤ) = -1 := by norm_num [K5pGround.chi5p]

/-- Витрина p = 3, q = 7: корней X²−X+4 mod 7 нет (мост inert_iff_qr). -/
example : ¬ ∃ r : ZMod 7, (K5pGround.f5Z 3).eval₂ (Int.castRingHom (ZMod 7)) r = 0 :=
  (inert_iff_qr (q := 7) (by norm_num) (by norm_num)).mp (by norm_num [K5pGround.chi5p])

/-- Витрина p = 3, q = 2: χ_{−15}(2) = (2/5)(2/3) = (−1)(−1) = 1 — корень есть. -/
example : K5pGround.chi5p 3 (2 : ℤ) = 1 := by norm_num [K5pGround.chi5p]

/-- Витрина p = 3, q = 2: корни X²+X (mod 2) — 0 и 1. -/
example : ∃ x : ZMod 2, x ^ 2 - x + (K5pGround.c5 3 : ZMod 2) = 0 :=
  ⟨0, by decide⟩

/-- Витрина p = 19 (D = −95), q = 3: χ_{−95}(3) = (3/5)(3/19) = (−1)(−1) = 1. -/
example : K5pGround.chi5p 19 (3 : ℤ) = 1 := by norm_num [K5pGround.chi5p]

/-- Витрина p = 19, q = 3: корни X²−X+24 ≡ X(X−1) mod 3 — 0 и 1. -/
example : ∃ x : ZMod 3, x ^ 2 - x + (K5pGround.c5 19 : ZMod 3) = 0 :=
  ⟨0, by decide⟩

/-- Витрина разветвления: в 5 единственный корень x = 3 (двойной), f5 = (X−3)². -/
example : (3 : ZMod 5) ^ 2 - 3 + (K5pGround.c5 7 : ZMod 5) = 0 := by decide

example : (2 * (3 : ZMod 5) - 1 : ZMod 5) = 0 := by decide

/-- Витрина разветвления: в p единственный корень x = (p+1)/2 (двойной); p = 7: x = 4. -/
example : (((7 + 1) / 2 : ℕ) : ZMod 7) ^ 2 - ((7 + 1) / 2 : ℕ) +
    (K5pGround.c5 7 : ZMod 7) = 0 := by decide

example : (2 * (((7 + 1) / 2 : ℕ) : ZMod 7) - 1 : ZMod 7) = 0 := by decide

end Showcases

end K5pQR
