import k6p_ground
import param_qr

/-!
# k6p_qr.lean — QR-МОСТ K6p = ℚ(√−6p): корень f6 mod q ⟺ χ_{−24p}(q) = 1

Второй файл K6p-конвейера (`ath/research/k3p6_recon.md` §2, §5; namespace `K6pQR`),
по образцу `k2p_qr.lean` — но с ТРЕМЯ разветвлёнными простыми (2, 3, p; в k2p — два)
и с ТРЕМЯ множителями характера: χ_{−24p}(q) = χ₄(q)·χ₈(q)·(q/3)·(q/p) = `chi6p`.

f6 = X² + 6p, ω² = −6p, p ≡ 3 (mod 4) (для вывода χ₄-множителя в QR; сам мост
root ⟺ χ = 1 верен и для p = 3, но конвейер требует p ≠ 3 в спуске — k6p_ground).

ЦЕПОЧКА (для простого q, q ∉ {2, 3, p}):

  (1) корень f6 mod q ⟺ −6p — квадрат в ZMod q            [f6_root_iff_neg_6p_sq]
      — в T2 нет сдвига: f6 = X² + c ⟹ корень x сразу даёт x² = −6p;
  (2) −6p — квадрат ⟺ (−6p/q) = 1                          [neg_6p_sq_iff_legendreSym]
      (`legendreSym.eq_one_iff`; нужно q ∤ 6p, т.е. q ∉ {2,3,p});
  (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ (q нечётно):
      (−6p/q) = (−1/q)(2/q)(3/q)(p/q) = χ₄(q)·χ₈(q)·(3/q)·(p/q)
      = χ₄(q)·χ₈(q)·(χ₄(q)·(q/3))·(χ₄(q)·(q/p))
      = χ₄(q)·χ₈(q)·(q/3)·(q/p)  [χ₄(q)³ = χ₄(q), χ₄(q)² = 1]
      = chi6p p q                                     [neg_6p_eq_chi6p]
      (три множителя χ₄: из −1, из 3/q, из p/q — при p ≡ 3 mod 4; QR-лемма
      для 3: `legendreSym_q_three` = вспомогательная);
  (4) ИТОГ (q ∉ {2,3,p}): корень f6 mod q ⟺ chi6p p q = 1  [root_iff_qr];
  (5) РАЗВЕТВЛЕНИЯ q = 2, q = 3, q = p: f6 ≡ X² (mod q) (6p ≡ 0), единственный
      двойной корень x = 0, χ_{−24p}(q) = 0:
      q = 2 [f6_root_mod_two, chi6p_two]; q = 3 [f6_root_mod_three, chi6p_three]
      (НОВОЕ vs k2p — «слой тройки»!); q = p [f6_root_mod_p, chi6p_self];
  (6) СВОДКА для любого простого q ∉ {2,3,p}: расщепляется ⟺ χ = 1 [split_iff_qr];
      инертен ⟺ χ = −1 [inert_iff_qr] (дихотомия χ₄, χ₈, (·/3), (·/p) ∈ {±1}).

ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K6pGround.ground_goal_qr` ЗАКРЫТА: [ground_goal_qr_proved].

Численные сверки (§7): p=7, q=13: χ_{−168}(13) = (+1)(−1)(+1)(−1) = 1 —
корни X²+42 ≡ X²+3 mod 13 (x = 6); p=7, q=5: χ = (+1)(−1)(−1)(−1) = −1 —
корней X²+2 mod 5 нет; p=11, q=5: χ = (+1)(−1)(−1)(+1) = 1 — корень x = 2;
p=11, q=7: χ = (−1)(+1)(+1)(−1) = 1 — корень x = 2; p=7, q=11: χ = −1 —
корней X²+9 mod 11 нет; p=7, q=2,3,7: f6 ≡ X², двойной корень x = 0 (разветвления).

0 sorry/axiom/admit/unsafe. Всё параметрически по p; [Fact p.Prime],
[Fact (p % 4 = 3)]. p = 3 исключён на уровне спуска (k6p_ground), но самое
тождество (−6p/q) = chi6p верно и при p = 3 (там (q/3)² = 1).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section

open scoped Polynomial

namespace K6pQR

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

-- =====================================================================
-- §0. ВСПОМОГАТЕЛЬНЫЕ ФАКТЫ: χ₄/χ₈ НА НЕЧЁТНЫХ, НЕВЫРОЖДЕННОСТЬ −6p mod q
-- =====================================================================

/-- χ₈ на нечётных аргументах принимает значения ±1 (явная формула
`ZMod.χ₈_int_eq_if_mod_eight`: для n % 2 = 1 значение есть 1 или −1;
порт `k2p_qr.chi8_odd_eq`). -/
lemma chi8_odd_eq {n : ℤ} (hn : n % 2 = 1) : ZMod.χ₈ n = 1 ∨ ZMod.χ₈ n = -1 := by
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  rw [ite_eq_right (by omega : ¬ n % 2 = 0)]
  by_cases h : n % 8 = 1 ∨ n % 8 = 7 <;> simp [h]

/-- χ₄ на нечётных аргументах принимает значения ±1 (НОВОЕ vs k2p: нужен
χ₄-множитель характера χ_{−24p}). -/
lemma chi4_odd_eq {n : ℤ} (hn : n % 2 = 1) : ZMod.χ₄ n = 1 ∨ ZMod.χ₄ n = -1 := by
  have hne : ¬ n % 2 = 0 := by omega
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h | h
  · left
    rw [ZMod.χ₄_int_eq_if_mod_four, ite_eq_right hne, ite_eq_left h]
  · right
    rw [ZMod.χ₄_int_eq_if_mod_four, ite_eq_right hne,
      ite_eq_right (by omega : ¬ n % 4 = 1)]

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

/-- −6p ≠ 0 в ZMod q для простого q ∉ {2, 3, p} (иначе q | 6p ⟹ q ∈ {2,3,p}). -/
lemma neg_6p_ne_zero {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    -(((6 * p : ℕ)) : ZMod q) ≠ 0 := by
  intro hz
  have hz' : (((6 * p : ℕ)) : ZMod q) = 0 := neg_eq_zero.mp hz
  have hdn : q ∣ 6 * p := (ZMod.natCast_eq_zero_iff (6 * p) q).mp hz'
  rcases (Nat.Prime.dvd_mul (Fact.out : q.Prime)).mp hdn with h6 | hp
  · have h6' : q ∣ 2 * 3 := by
      rw [show (2 : ℕ) * 3 = 6 by norm_num]
      exact h6
    rcases (Nat.Prime.dvd_mul (Fact.out : q.Prime)).mp h6' with h2 | h3
    · have h2eq : 2 = q :=
        (Nat.Prime.dvd_iff_eq (p := 2) (a := q) (by norm_num : Nat.Prime 2)
          (Fact.out : q.Prime).ne_one).mp h2
      exact hq2 h2eq.symm
    · have h3eq : 3 = q :=
        (Nat.Prime.dvd_iff_eq (p := 3) (a := q) (by norm_num : Nat.Prime 3)
          (Fact.out : q.Prime).ne_one).mp h3
      exact hq3 h3eq.symm
  · have hpeq : p = q :=
      (Nat.Prime.dvd_iff_eq (p := p) (a := q) (Fact.out : p.Prime)
        (Fact.out : q.Prime).ne_one).mp hp
    exact hpq hpeq.symm

/-- (q : ℤ) ≠ 0 в ZMod 3 для простого q ≠ 3. -/
lemma q_cast_ne_zero_three {q : ℕ} [Fact q.Prime] (hq3 : q ≠ 3) :
    ((q : ℤ) : ZMod 3) ≠ 0 := by
  intro hz
  have hd : (3 : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 3).mp hz
  have hdn : 3 ∣ q := Int.natCast_dvd_natCast.mp hd
  have h3q : q = 3 :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := 3) (Fact.out : q.Prime)
      (by norm_num : (3 : ℕ) ≠ 1)).mp hdn
  exact hq3 h3q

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

/-- f6Z.eval₂ ↔ полиномиальная форма x² + 6p в ZMod q. -/
lemma f6Z_eval₂_eq (q : ℕ) (r : ZMod q) :
    (K6pGround.f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0 ↔
      r ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0 := by
  simp [K6pGround.f6Z]

-- =====================================================================
-- §1. (1)-(2) КОРЕНЬ f6 mod q ⟺ −6p — КВАДРАТ ⟺ (−6p/q) = 1
-- =====================================================================

/-- (1) ГЛАВНАЯ ЛЕММА (q ≠ 2 не нужно!): корень f6 = X² + 6p mod q ⟺ δ² = −6p
разрешимо. В T2-полях сдвига нет: корень x сразу даёт x² = −c, и наоборот. -/
theorem f6_root_iff_neg_6p_sq (q : ℕ) :
    (∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) ↔
      ∃ c : ZMod q, c ^ 2 = -(((6 * p : ℕ)) : ZMod q) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (eq_neg_iff_add_eq_zero).mpr hx⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩

/-- (2) −6p — квадрат в ZMod q ⟺ (−6p/q) = 1 (q ∉ {2,3,p}: −6p ≠ 0). -/
theorem neg_6p_sq_iff_legendreSym (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hpq : q ≠ p) :
    (∃ c : ZMod q, c ^ 2 = -(((6 * p : ℕ)) : ZMod q)) ↔
      legendreSym q (-(((6 * p : ℕ)) : ℤ)) = 1 := by
  have hne : -(((6 * p : ℕ)) : ZMod q) ≠ 0 := neg_6p_ne_zero hq2 hq3 hpq
  have heq : ((↑(-(((6 * p : ℕ)) : ℤ)) : ZMod q)) = -(((6 * p : ℕ)) : ZMod q) := by
    rw [Int.cast_neg]
    simp
  constructor
  · rintro ⟨c, hc⟩
    refine (legendreSym.eq_one_iff q ?_).mpr ?_
    · simpa [heq] using hne
    · rw [heq]
      exact (isSquare_iff_exists_sq _).mpr ⟨c, hc.symm⟩
  · intro hl
    have his := (legendreSym.eq_one_iff q (by simpa [heq] using hne)).mp hl
    rw [heq] at his
    rcases (isSquare_iff_exists_sq (-(((6 * p : ℕ)) : ZMod q))).mp his with ⟨r, hr⟩
    exact ⟨r, hr.symm⟩

-- =====================================================================
-- §2. (3) ВЗАИМНОСТЬ: (−6p/q) = χ₄(q)·χ₈(q)·(q/3)·(q/p) = chi6p p q
-- =====================================================================

/-- ВСПОМОГАТЕЛЬНАЯ QR-ЛЕММА (НОВОЕ, «слой тройки»): (3/q) = χ₄(q)·(q/3)
для нечётного простого q (3 ≡ 3 mod 4; QR-множитель (−1)^{(3/2)(q/2)} = χ₄(q)). -/
theorem legendreSym_q_three {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q ((3 : ℕ) : ℤ) = ZMod.χ₄ q * legendreSym 3 (q : ℤ) := by
  have hqodd : q % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime q)).mpr hq2
  have h3rec := legendreSym.quadratic_reciprocity' (p := 3) (q := q)
    (by norm_num : (3 : ℕ) ≠ 2) hq2
  rw [h3rec, show (3 / 2 * (q / 2) : ℕ) = q / 2 by
    rw [show 3 / 2 = 1 by norm_num, one_mul]]
  rw [← ZMod.χ₄_eq_neg_one_pow hqodd]

/-- (3) ГЛАВНАЯ QR-ЛЕММА: (−6p/q) = χ₄(q)·χ₈(q)·(q/3)·(q/p) = `chi6p` p q
для нечётного q (в т.ч. при q = 3 и q = p: обе части 0).
Цепочка: (−6p/q) = (−1/q)(2/q)(3/q)(p/q) = χ₄(q)χ₈(q)(3/q)(p/q)
= χ₄(q)χ₈(q)·(χ₄(q)(q/3))·(χ₄(q)(q/p)) = χ₄(q)χ₈(q)(q/3)(q/p)
(χ₄(q)³ = χ₄(q), т.к. χ₄(q)² = 1; p/2 нечётно — из p ≡ 3 mod 4). -/
theorem neg_6p_eq_chi6p (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q (-(((6 * p : ℕ)) : ℤ)) = K6pGround.chi6p p (q : ℤ) := by
  have hp2 : p ≠ 2 := K6pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hqodd : q % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime q)).mpr hq2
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
  have hχsq : ZMod.χ₄ ↑q * ZMod.χ₄ ↑q = 1 := by
    rw [ZMod.χ₄_eq_neg_one_pow hqodd]
    calc
      (-1 : ℤ) ^ (q / 2) * (-1 : ℤ) ^ (q / 2) = (-1 : ℤ) ^ (q / 2 + q / 2) :=
        (pow_add _ _ _).symm
      _ = (-1 : ℤ) ^ (2 * (q / 2)) := by
            congr 1
            ring
      _ = (((-1 : ℤ)) ^ 2) ^ (q / 2) := by rw [pow_mul]
      _ = 1 := by norm_num
  have h3 : legendreSym q ((3 : ℕ) : ℤ) = ZMod.χ₄ ↑q * legendreSym 3 (q : ℤ) :=
    legendreSym_q_three hq2
  have hpq : legendreSym q (p : ℤ) = ZMod.χ₄ ↑q * legendreSym p (q : ℤ) := by
    rw [legendreSym.quadratic_reciprocity' (p := p) (q := q) hp2 hq2, hpow,
      ← ZMod.χ₄_eq_neg_one_pow hqodd]
  calc
    legendreSym q (-(((6 * p : ℕ)) : ℤ))
        = legendreSym q ((-1 : ℤ) * 2 * ((3 : ℕ) : ℤ) * (p : ℤ)) := by
          have harg : -(((6 * p : ℕ)) : ℤ) = (-1 : ℤ) * 2 * ((3 : ℕ) : ℤ) * (p : ℤ) := by
            push_cast
            ring
          rw [harg]
    _ = legendreSym q (-1) * legendreSym q 2 * legendreSym q ((3 : ℕ) : ℤ) *
          legendreSym q (p : ℤ) := by
          rw [legendreSym.mul, legendreSym.mul, legendreSym.mul]
    _ = ZMod.χ₄ ↑q * ZMod.χ₈ ↑q * legendreSym q ((3 : ℕ) : ℤ) *
          legendreSym q (p : ℤ) := by
          rw [legendreSym.at_neg_one hq2, legendreSym.at_two (p := q) hq2]
    _ = ZMod.χ₄ ↑q * ZMod.χ₈ ↑q * (ZMod.χ₄ ↑q * legendreSym 3 (q : ℤ)) *
          (ZMod.χ₄ ↑q * legendreSym p (q : ℤ)) := by
          rw [h3, hpq]
    _ = ZMod.χ₄ ↑q * ZMod.χ₈ ↑q * legendreSym 3 (q : ℤ) * legendreSym p (q : ℤ) := by
          rw [show ZMod.χ₄ ↑q * ZMod.χ₈ ↑q * (ZMod.χ₄ ↑q * legendreSym 3 (q : ℤ)) *
                (ZMod.χ₄ ↑q * legendreSym p (q : ℤ)) =
              (ZMod.χ₄ ↑q * ZMod.χ₄ ↑q) *
                (ZMod.χ₄ ↑q * ZMod.χ₈ ↑q * legendreSym 3 (q : ℤ) *
                  legendreSym p (q : ℤ)) by ring]
          rw [hχsq, one_mul]
    _ = K6pGround.chi6p p (q : ℤ) := by
          simp only [K6pGround.chi6p, Int.cast_natCast]

-- =====================================================================
-- §3. (4) ИТОГ-МОСТ (q ∉ {2,3,p})
-- =====================================================================

/-- (4) ГЛАВНЫЙ МОСТ (q ∉ {2,3,p}): корень f6 mod q ⟺ χ_{−24p}(q) = chi6p p q = 1. -/
theorem root_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    (∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) ↔
      K6pGround.chi6p p (q : ℤ) = 1 := by
  calc
    (∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0)
        ↔ ∃ c : ZMod q, c ^ 2 = -(((6 * p : ℕ)) : ZMod q) :=
          f6_root_iff_neg_6p_sq q
    _ ↔ legendreSym q (-(((6 * p : ℕ)) : ℤ)) = 1 :=
          neg_6p_sq_iff_legendreSym q hq2 hq3 hpq
    _ ↔ K6pGround.chi6p p (q : ℤ) = 1 := by rw [neg_6p_eq_chi6p q hq2]

-- =====================================================================
-- §4. (5) РАЗВЕТВЛЕНИЯ: q = 2, q = 3, q = p (ТРИ ветви; «слой тройки» — новое)
-- =====================================================================

/-- (5) РАЗВЕТВЛЕНИЕ В 2: f6 ≡ X² (mod 2), единственный (двойной) корень x = 0:
6p ≡ 0, а x² + c = x² (x² = x в F₂). χ_{−24p}(2) = 0. -/
theorem f6_root_mod_two :
    ∀ x : ZMod 2, x ^ 2 + (((6 * p : ℕ)) : ZMod 2) = 0 ↔ x = 0 := by
  have hc : (((6 * p : ℕ)) : ZMod 2) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (6 * p) 2).mpr ⟨3 * p, ?_⟩
    ring
  intro x
  constructor
  · intro hx
    have h2 : x ^ 2 = 0 := by rw [hc] at hx; simpa using hx
    have hsq : x ^ 2 = x := zmod2_sq x
    rw [hsq] at h2
    exact h2
  · intro hx
    rw [hx, hc]
    ring

/-- (5') χ_{−24p}(2) = 0 (чётный аргумент; χ₄(2) = 0). -/
theorem chi6p_two : K6pGround.chi6p p (2 : ℤ) = 0 := by
  have h : ZMod.χ₄ (2 : ℤ) = 0 := by
    rw [ZMod.χ₄_int_eq_if_mod_four]
    norm_num
  rw [K6pGround.chi6p, h]
  ring

/-- (5) РАЗВЕТВЛЕНИЕ В 3 (НОВОЕ vs k2p!): f6 ≡ X² (mod 3), единственный (двойной)
корень x = 0: 6p ≡ 0, ZMod 3 — область целостности, x² = 0 ⟹ x = 0. -/
theorem f6_root_mod_three :
    ∀ x : ZMod 3, x ^ 2 + (((6 * p : ℕ)) : ZMod 3) = 0 ↔ x = 0 := by
  have hc : (((6 * p : ℕ)) : ZMod 3) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (6 * p) 3).mpr ⟨2 * p, ?_⟩
    ring
  intro x
  constructor
  · intro hx
    have h2 : x ^ 2 = 0 := by rw [hc] at hx; simpa using hx
    rw [pow_two] at h2
    exact mul_self_eq_zero.mp h2
  · intro hx
    rw [hx, hc]
    ring

/-- (5') χ_{−24p}(3) = 0 (Лежандр (3/3) = 0; «слой тройки»). -/
theorem chi6p_three : K6pGround.chi6p p (3 : ℤ) = 0 := by
  have h : ((3 : ℤ) : ZMod 3) = 0 := by decide
  have hl : legendreSym 3 (3 : ℤ) = 0 := (legendreSym.eq_zero_iff 3 (3 : ℤ)).mpr h
  rw [K6pGround.chi6p, hl]
  ring

/-- (5) РАЗВЕТВЛЕНИЕ В p: f6 ≡ X² (mod p), единственный (двойной) корень x = 0:
6p ≡ 0, ZMod p — область целостности, x² = 0 ⟹ x = 0. -/
theorem f6_root_mod_p :
    ∀ x : ZMod p, x ^ 2 + (((6 * p : ℕ)) : ZMod p) = 0 ↔ x = 0 := by
  have hc : (((6 * p : ℕ)) : ZMod p) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (6 * p) p).mpr ⟨6, ?_⟩
    ring
  intro x
  constructor
  · intro hx
    have h2 : x ^ 2 = 0 := by rw [hc] at hx; simpa using hx
    rw [pow_two] at h2
    exact mul_self_eq_zero.mp h2
  · intro hx
    rw [hx, hc]
    ring

/-- (5') χ_{−24p}(p) = 0 (лежандр (p/p) = 0). -/
theorem chi6p_self : K6pGround.chi6p p (p : ℤ) = 0 := by
  have h : ((p : ℤ) : ZMod p) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  have hl : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr h
  rw [K6pGround.chi6p, hl]
  ring

-- =====================================================================
-- §5. (6) СВОДКА: СТРОГИЙ КРИТЕРИЙ РАСЩЕПЛЕНИЯ/ИНЕРЦИИ ДЛЯ q ∉ {2,3,p}
-- =====================================================================

/-- ЦЕЛЬ k6p_qr (split): критерий Кронекера для q ∉ {2,3,p} — корень f6 mod q
(форма из `K6pGround.ground_goal_qr`) ⟺ χ_{−24p}(q) = chi6p p q = 1. -/
def goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p →
    ((∃ r : ZMod q, (K6pGround.f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      K6pGround.chi6p p (q : ℤ) = 1)

/-- ЦЕЛЬ k6p_qr (inert): q ∉ {2,3,p} инертен (корней нет) ⟺ χ_{−24p}(q) = −1. -/
def goal_inert (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p →
    (K6pGround.chi6p p (q : ℤ) = -1 ↔
      ¬ ∃ r : ZMod q, (K6pGround.f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0)

/-- ЦЕЛЬ k6p_qr (ramified-2): 2 разветвлено — единственный (двойной) корень x = 0. -/
def goal_ramified_two : Prop :=
  ∀ x : ZMod 2, x ^ 2 + (((6 * p : ℕ)) : ZMod 2) = 0 ↔ x = 0

/-- ЦЕЛЬ k6p_qr (ramified-3, НОВОЕ): 3 разветвлено — единственный (двойной)
корень x = 0. -/
def goal_ramified_three : Prop :=
  ∀ x : ZMod 3, x ^ 2 + (((6 * p : ℕ)) : ZMod 3) = 0 ↔ x = 0

/-- ЦЕЛЬ k6p_qr (ramified-p): p разветвлено — единственный (двойной) корень x = 0. -/
def goal_ramified_p : Prop :=
  ∀ x : ZMod p, x ^ 2 + (((6 * p : ℕ)) : ZMod p) = 0 ↔ x = 0

/-- (6) СВОДКА (split): для простого q ∉ {2,3,p} корень f6 mod q есть ⟺ χ = 1;
ЗАКРЫВАЕТ ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K6pGround.ground_goal_qr` (см. ground_goal_qr_proved). -/
theorem split_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    ((∃ r : ZMod q, (K6pGround.f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      K6pGround.chi6p p (q : ℤ) = 1) := by
  have hstd : (∃ r : ZMod q, (K6pGround.f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      (∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :=
    exists_congr (fun r => f6Z_eval₂_eq q r)
  rw [hstd]
  exact root_iff_qr q hq2 hq3 hpq

/-- (6) СВОДКА (inert): для простого q ∉ {2,3,p} корней f6 mod q нет ⟺ χ = −1
(дихотомия: χ₄(q), χ₈(q), (q/3), (q/p) ∈ {±1} — все четыре множителя). -/
theorem inert_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    (K6pGround.chi6p p (q : ℤ) = -1 ↔
      ¬ ∃ r : ZMod q, (K6pGround.f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) := by
  have hsplit := split_iff_qr q hq2 hq3 hpq
  have hdich : K6pGround.chi6p p (q : ℤ) = 1 ∨ K6pGround.chi6p p (q : ℤ) = -1 := by
    have hqodd : (q : ℤ) % 2 = 1 := by
      have h := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime q)).mpr hq2
      omega
    have hd4 : ZMod.χ₄ (q : ℤ) = 1 ∨ ZMod.χ₄ (q : ℤ) = -1 := chi4_odd_eq hqodd
    have hd8 : ZMod.χ₈ (q : ℤ) = 1 ∨ ZMod.χ₈ (q : ℤ) = -1 := chi8_odd_eq hqodd
    have hd3 : legendreSym 3 (q : ℤ) = 1 ∨ legendreSym 3 (q : ℤ) = -1 :=
      legendreSym.eq_one_or_neg_one (p := 3) (a := (q : ℤ)) (q_cast_ne_zero_three hq3)
    have hdp : legendreSym p (q : ℤ) = 1 ∨ legendreSym p (q : ℤ) = -1 :=
      legendreSym.eq_one_or_neg_one (p := p) (a := (q : ℤ)) (q_cast_ne_zero_p hpq)
    rcases hd4 with h4 | h4 <;> rcases hd8 with h8 | h8 <;>
      rcases hd3 with h3 | h3 <;> rcases hdp with hp1 | hp1
    all_goals
      rw [K6pGround.chi6p, h4, h8, h3, hp1]
      decide
  constructor
  · intro hm hroot
    have h1 : K6pGround.chi6p p (q : ℤ) = 1 := hsplit.mp hroot
    rw [h1] at hm
    norm_num at hm
  · intro hnr
    rcases hdich with h1 | hm1
    · exact absurd (hsplit.mpr h1) hnr
    · exact hm1

/-- ЦЕЛЬ split — ДОКАЗАНА (split_iff_qr). -/
theorem goal_split_proved (q : ℕ) [Fact q.Prime] : goal_split (p := p) q :=
  split_iff_qr q

/-- ЦЕЛЬ inert — ДОКАЗАНА (inert_iff_qr). -/
theorem goal_inert_proved (q : ℕ) [Fact q.Prime] : goal_inert (p := p) q :=
  inert_iff_qr q

/-- ЦЕЛЬ ramified-2 — ДОКАЗАНА (f6_root_mod_two). -/
theorem goal_ramified_two_proved : goal_ramified_two (p := p) :=
  f6_root_mod_two

/-- ЦЕЛЬ ramified-3 — ДОКАЗАНА (f6_root_mod_three). -/
theorem goal_ramified_three_proved : goal_ramified_three (p := p) :=
  f6_root_mod_three

/-- ЦЕЛЬ ramified-p — ДОКАЗАНА (f6_root_mod_p). -/
theorem goal_ramified_p_proved : goal_ramified_p (p := p) :=
  f6_root_mod_p

/-- ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K6pGround.ground_goal_qr` ЗАКРЫТА: для каждого простого q
q ≠ 2 → q ≠ 3 → q ≠ p → (корень f6 mod q ⟺ χ_{−24p}(q) = chi6p p q = 1). -/
theorem ground_goal_qr_proved (q : ℕ) [Fact q.Prime] :
    K6pGround.ground_goal_qr (p := p) q :=
  split_iff_qr q

end K6pQR

-- =====================================================================
-- §7. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 23) И СВЕРКИ
-- =====================================================================

namespace K6pQR

section Showcases

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина p = 7, q = 13: χ_{−168}(13) = χ₄·χ₈·(13/3)·(13/7) =
(+1)(−1)(+1)(−1) = 1 — расщепление. -/
example : K6pGround.chi6p 7 (13 : ℤ) = 1 := by norm_num [K6pGround.chi6p]

/-- Витрина p = 7, q = 13: корни X²+42 ≡ X²+3 mod 13 — это x = 6 (6² = 36 ≡ 10 ≡ −3). -/
example : ∃ x : ZMod 13, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 13) = 0 := ⟨6, by decide⟩

/-- Витрина p = 7, q = 13: корень извлекается ИЗ МОСТА root_iff_qr по χ = 1. -/
example : ∃ x : ZMod 13, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 13) = 0 :=
  (root_iff_qr (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [K6pGround.chi6p])

/-- Витрина p = 7: цель заземления ground_goal_qr(13) закрыта. -/
example : K6pGround.ground_goal_qr (p := 7) 13 := ground_goal_qr_proved (p := 7) 13

/-- Витрина p = 7, q = 5: χ_{−168}(5) = (+1)(−1)(−1)(−1) = −1 — инерция. -/
example : K6pGround.chi6p 7 (5 : ℤ) = -1 := by norm_num [K6pGround.chi6p]

/-- Витрина p = 7, q = 5: корней X²+42 ≡ X²+2 mod 5 нет (мост inert_iff_qr). -/
example : ¬ ∃ r : ZMod 5, (K6pGround.f6Z 7).eval₂ (Int.castRingHom (ZMod 5)) r = 0 :=
  (inert_iff_qr (p := 7) (q := 5) (by norm_num) (by norm_num) (by norm_num)).mp
    (by norm_num [K6pGround.chi6p])

/-- Витрина p = 11, q = 5: χ_{−264}(5) = (+1)(−1)(−1)(+1) = 1 — расщепление. -/
example : K6pGround.chi6p 11 (5 : ℤ) = 1 := by norm_num [K6pGround.chi6p]

/-- Витрина p = 11, q = 5: корни X²+66 ≡ X²+1 mod 5 — x = 2 (4 + 1 = 5 ≡ 0). -/
example : ∃ x : ZMod 5, x ^ 2 + (((6 * 11 : ℕ)) : ZMod 5) = 0 :=
  (root_iff_qr (p := 11) (q := 5) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [K6pGround.chi6p])

/-- Витрина p = 11, q = 7: χ_{−264}(7) = (−1)(+1)(+1)(−1) = 1 — расщепление
(7 ≡ 3 mod 4, 7 ≡ 7 mod 8, 7 ≡ 1 mod 3, 7 не квадрат mod 11). -/
example : K6pGround.chi6p 11 (7 : ℤ) = 1 := by norm_num [K6pGround.chi6p]

/-- Витрина p = 11, q = 7: корни X²+66 ≡ X²+3 mod 7 — x = 2 (4 + 3 = 7 ≡ 0);
корень извлекается ИЗ МОСТА root_iff_qr по χ = 1. -/
example : ∃ x : ZMod 7, x ^ 2 + (((6 * 11 : ℕ)) : ZMod 7) = 0 :=
  (root_iff_qr (p := 11) (q := 7) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [K6pGround.chi6p])

/-- Витрина p = 7, q = 11: χ_{−168}(11) = (−1)(−1)(−1)(+1) = −1 — инерция. -/
example : K6pGround.chi6p 7 (11 : ℤ) = -1 := by norm_num [K6pGround.chi6p]

/-- Витрина p = 7, q = 11: корней X²+42 ≡ X²+9 mod 11 нет (2 не квадрат mod 11);
отсутствие корней извлекается ИЗ МОСТА inert_iff_qr по χ = −1. -/
example : ¬ ∃ r : ZMod 11, (K6pGround.f6Z 7).eval₂ (Int.castRingHom (ZMod 11)) r = 0 :=
  (inert_iff_qr (p := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num)).mp
    (by norm_num [K6pGround.chi6p])

/-- Витрина «слой тройки»: p = 7, q = 3 — χ_{−168}(3) = 0 (Лежандр (3/3) = 0). -/
example : K6pGround.chi6p 7 (3 : ℤ) = 0 := chi6p_three (p := 7)

/-- Витрина «слой тройки»: p = 7 — f6 ≡ X² (mod 3), единственный корень x = 0. -/
example : ∀ x : ZMod 3, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 3) = 0 ↔ x = 0 :=
  f6_root_mod_three (p := 7)

/-- Витрина разветвления 2: p = 7 — χ_{−168}(2) = 0, f6 ≡ X² (mod 2). -/
example : K6pGround.chi6p 7 (2 : ℤ) = 0 := chi6p_two (p := 7)

example : ∀ x : ZMod 2, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 2) = 0 ↔ x = 0 :=
  f6_root_mod_two (p := 7)

/-- Витрина разветвления p: p = 7 — χ_{−168}(7) = 0, f6 ≡ X² (mod 7). -/
example : K6pGround.chi6p 7 (7 : ℤ) = 0 := chi6p_self (p := 7)

example : ∀ x : ZMod 7, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 7) = 0 ↔ x = 0 :=
  f6_root_mod_p (p := 7)

/-- Витрина p = 23, q = 5: χ_{−552}(5) = (+1)(−1)(−1)(−1) = −1 — инерция. -/
example : K6pGround.chi6p 23 (5 : ℤ) = -1 := by norm_num [K6pGround.chi6p]

/-- Витрина p = 23, q = 13: χ_{−552}(13) = χ₄·χ₈·(13/3)·(13/23) =
(+1)(−1)(+1)(13/23); 13 ≡ 4² = 16 mod 23? 4² = 16, 6² = 36 ≡ 13 ⟹ (13/23) = 1,
итого −1 — инерция. -/
example : K6pGround.chi6p 23 (13 : ℤ) = -1 := by norm_num [K6pGround.chi6p]

end Showcases

end K6pQR
