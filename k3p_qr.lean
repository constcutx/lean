import k3p_ground
import k6p_qr

/-!
# k3p_qr.lean — QR-МОСТ K3p = ℚ(√−3p): корень f3 mod q ⟺ χ_{−12p}(q) = 1

Второй файл K3p-конвейера (`ath/research/k3p_reassess.md` §5.1; namespace `K3pQR`),
по образцу `k6p_qr.lean` — но с ТРЕМЯ множителями характера
χ_{−12p}(q) = χ₄(q)·(q/3)·(q/p) = `chi3p` (в k6p было четыре: χ₄·χ₈·(·/3)·(·/p))
и с ветвью q = 2, у которой ДВОЙНОЙ КОРЕНЬ РАВЕН 1
(f3 ≡ X² + 1 ≡ (X − 1)² mod 2; в k6p корень был 0 — см. шапку `k3p_ground.lean`).

f3 = X² + 3p, ω² = −3p, p ≡ 3 (mod 4), p ≠ 3 (исключение конвейера: 3p = 9
не бесквадратно). Переиспользование (k6p_qr): QR-лемма `legendreSym_q_three`
((3/q) = χ₄(q)·(q/3), k6p_qr:189) и `chi4_odd_eq` (χ₄ ∈ {±1} на нечётных, k6p_qr:73) —
обе не зависят от поля.

ЦЕПОЧКА (для простого q, q ∉ {2, 3, p}):

  (1) корень f3 mod q ⟺ −3p — квадрат в ZMod q            [f3_root_iff_neg_3p_sq]
      — в T2 нет сдвига: f3 = X² + c ⟹ корень x сразу даёт x² = −3p;
  (2) −3p — квадрат ⟺ (−3p/q) = 1                          [neg_3p_sq_iff_legendreSym]
      (`legendreSym.eq_one_iff`; нужно q ∤ 3p, т.е. q ∉ {2,3,p});
  (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ (q нечётно):
      (−3p/q) = (−1/q)(3/q)(p/q) = χ₄(q)·(χ₄(q)(q/3))·(χ₄(q)(q/p))
      = χ₄(q)·(q/3)·(q/p) = chi3p p q                       [neg_3p_eq_chi3p]
      (χ₄(q)³ = χ₄(q), т.к. χ₄(q)² = 1; множители χ₄ — из (−1/q), (3/q) и (p/q)
      при p ≡ 3 mod 4; QR-лемма для 3 — общая с k6p);
  (4) ИТОГ (q ∉ {2,3,p}): корень f3 mod q ⟺ chi3p p q = 1  [root_iff_qr];
  (5) РАЗВЕТВЛЕНИЯ q = 2, 3, p:
      q = 2: f3 ≡ X² + 1 ≡ (X−1)² (mod 2), единственный (двойной) корень x = 1 —
             НОВОЕ vs k6p [f3_root_mod_two, chi3p_two];
      q = 3: f3 ≡ X² (mod 3), единственный (двойной) корень x = 0
             [f3_root_mod_three, chi3p_three] («слой тройки», как в k6p);
      q = p: f3 ≡ X² (mod p), единственный (двойной) корень x = 0
             [f3_root_mod_p, chi3p_self];
  (6) СВОДКА (q ∉ {2,3,p}): расщепляется ⟺ χ = 1 [split_iff_qr];
      инертен ⟺ χ = −1 [inert_iff_qr] (дихотомия χ₄, (·/3), (·/p) ∈ {±1}).

ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K3pGround.ground_goal_qr` ЗАКРЫТА: [ground_goal_qr_proved].

Численные сверки (§7): p=7, q=5: χ = (+1)(−1)(−1) = 1 — корни X²+1 mod 5 (x = 2);
p=7, q=13: χ = (+1)(+1)(−1) = −1 — корней X²+8 mod 13 нет; p=11, q=5: (−1)(−1)(+1) = −1
(инерция); p=11, q=7: (−1)(+1)(−1) = 1 — корни X²+5 mod 7 (x = 3); p=19, q=5:
(+1)(−1)(+1) = −1; p=19, q=11: (−1)(−1)(+1) = 1 — корни X²+2 mod 11 (x = 3, 8);
p=7: q=2 → двойной корень x = 1, q=3, q=7 → двойной корень x = 0 (разветвления).
Калибр связи с K6p (§7): χ_{−12p} = χ_{−24p}·χ₈ — численно p=7, q=13: −1 = (+1)·(−1).

0 sorry/axiom/admit/unsafe/native_decide. Всё параметрически по p; [Fact p.Prime],
[Fact (p % 4 = 3)]; p = 3 исключён (3p не бесквадратно).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section

open scoped Polynomial

namespace K3pQR

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

-- =====================================================================
-- §0. ВСПОМОГАТЕЛЬНЫЕ ФАКТЫ: χ₄ НА НЕЧЁТНЫХ, КАСТЫ 3p, НЕВЫРОЖДЕННОСТЬ mod q
-- =====================================================================

/-- χ₄ на нечётных аргументах принимает значения ±1 — переиспользование
`K6pQR.chi4_odd_eq` (k6p_qr:73; от поля не зависит). -/
lemma chi4_odd_eq {n : ℤ} (hn : n % 2 = 1) : ZMod.χ₄ n = 1 ∨ ZMod.χ₄ n = -1 :=
  K6pQR.chi4_odd_eq hn

/-- Вспомогательная QR-лемма (3/q) = χ₄(q)·(q/3) для нечётного простого q —
переиспользование `K6pQR.legendreSym_q_three` (k6p_qr:189, «слой тройки»;
от поля K6p не зависит). -/
theorem legendreSym_q_three {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q ((3 : ℕ) : ℤ) = ZMod.χ₄ q * legendreSym 3 (q : ℤ) :=
  K6pQR.legendreSym_q_three hq2

/-- 3p ≡ 0 в ZMod p исключает q = 2?: каст (3p : ℕ) в ZMod 2 равен 1 при p ≡ 3 (mod 4)
(3p нечётно) — mod-2 ветвь K3p (в k6p 6p ≡ 0 mod 2 и корень был 0). -/
lemma three_p_cast_two : (((3 * p : ℕ)) : ZMod 2) = 1 := by
  have hp2 : p % 2 = 1 := K3pGround.p_odd_of_mod_four (Fact.out : p % 4 = 3)
  have h3p : (3 * p) % 2 = 1 := by omega
  rw [← ZMod.natCast_mod (3 * p) 2, h3p]
  norm_num

/-- В ZMod 2: x² + 1 = 0 ⟺ x = 1 (замыкание конечного перебора; в k6p для корня 0
использовался `zmod2_sq`). -/
private lemma zmod2_sq_add_one_eq_zero (x : ZMod 2) : x ^ 2 + 1 = 0 ↔ x = 1 :=
  (by decide : ∀ y : ZMod 2, y ^ 2 + 1 = 0 ↔ y = 1) x

/-- −3p ≠ 0 в ZMod q для простого q ∉ {3, p} (иначе q | 3p ⟹ q ∈ {3,p}). -/
lemma neg_3p_ne_zero {q : ℕ} [Fact q.Prime] (hq3 : q ≠ 3) (hpq : q ≠ p) :
    -(((3 * p : ℕ)) : ZMod q) ≠ 0 := by
  intro hz
  have hz' : (((3 * p : ℕ)) : ZMod q) = 0 := neg_eq_zero.mp hz
  have hdn : q ∣ 3 * p := (ZMod.natCast_eq_zero_iff (3 * p) q).mp hz'
  rcases (Nat.Prime.dvd_mul (Fact.out : q.Prime)).mp hdn with h3 | hp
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

/-- f3Z.eval₂ ↔ полиномиальная форма x² + 3p в ZMod q. -/
lemma f3Z_eval₂_eq (q : ℕ) (r : ZMod q) :
    (K3pGround.f3Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0 ↔
      r ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0 := by
  simp [K3pGround.f3Z]

-- =====================================================================
-- §1. (1)-(2) КОРЕНЬ f3 mod q ⟺ −3p — КВАДРАТ ⟺ (−3p/q) = 1
-- =====================================================================

/-- (1) ГЛАВНАЯ ЛЕММА (q ≠ 2 не нужно!): корень f3 = X² + 3p mod q ⟺ δ² = −3p
разрешимо. В T2-полях сдвига нет: корень x сразу даёт x² = −c, и наоборот. -/
theorem f3_root_iff_neg_3p_sq (q : ℕ) :
    (∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) ↔
      ∃ c : ZMod q, c ^ 2 = -(((3 * p : ℕ)) : ZMod q) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (eq_neg_iff_add_eq_zero).mpr hx⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩

/-- (2) −3p — квадрат в ZMod q ⟺ (−3p/q) = 1 (q ∉ {2,3,p}: −3p ≠ 0). -/
theorem neg_3p_sq_iff_legendreSym (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hpq : q ≠ p) :
    (∃ c : ZMod q, c ^ 2 = -(((3 * p : ℕ)) : ZMod q)) ↔
      legendreSym q (-(((3 * p : ℕ)) : ℤ)) = 1 := by
  have hne : -(((3 * p : ℕ)) : ZMod q) ≠ 0 := neg_3p_ne_zero hq3 hpq
  have heq : ((↑(-(((3 * p : ℕ)) : ℤ)) : ZMod q)) = -(((3 * p : ℕ)) : ZMod q) := by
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
    rcases (isSquare_iff_exists_sq (-(((3 * p : ℕ)) : ZMod q))).mp his with ⟨r, hr⟩
    exact ⟨r, hr.symm⟩

-- =====================================================================
-- §2. (3) ВЗАИМНОСТЬ: (−3p/q) = χ₄(q)·(q/3)·(q/p) = chi3p p q
-- =====================================================================

/-- (3) ГЛАВНАЯ QR-ЛЕММА: (−3p/q) = χ₄(q)·(q/3)·(q/p) = `chi3p` p q
для нечётного q (в т.ч. при q = 3 и q = p: обе части 0).
Цепочка: (−3p/q) = (−1/q)(3/q)(p/q) = χ₄(q)·(χ₄(q)(q/3))·(χ₄(q)(q/p))
= χ₄(q)(q/3)(q/p) (χ₄(q)³ = χ₄(q), т.к. χ₄(q)² = 1; p/2 нечётно — из p ≡ 3 mod 4).
Пары (q/3) и (q/p) — квадратичная взаимность с χ₄-множителем (K6pQR.legendreSym_q_three
для 3 — дословное переиспользование). -/
theorem neg_3p_eq_chi3p (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q (-(((3 * p : ℕ)) : ℤ)) = K3pGround.chi3p p (q : ℤ) := by
  have hp2 : p ≠ 2 := K3pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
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
    legendreSym q (-(((3 * p : ℕ)) : ℤ))
        = legendreSym q ((-1 : ℤ) * ((3 : ℕ) : ℤ) * (p : ℤ)) := by
          have harg : -(((3 * p : ℕ)) : ℤ) = (-1 : ℤ) * ((3 : ℕ) : ℤ) * (p : ℤ) := by
            push_cast
            ring
          rw [harg]
    _ = legendreSym q (-1) * legendreSym q ((3 : ℕ) : ℤ) * legendreSym q (p : ℤ) := by
          rw [legendreSym.mul, legendreSym.mul]
    _ = ZMod.χ₄ ↑q * legendreSym q ((3 : ℕ) : ℤ) * legendreSym q (p : ℤ) := by
          rw [legendreSym.at_neg_one hq2]
    _ = ZMod.χ₄ ↑q * (ZMod.χ₄ ↑q * legendreSym 3 (q : ℤ)) *
          (ZMod.χ₄ ↑q * legendreSym p (q : ℤ)) := by
          rw [h3, hpq]
    _ = ZMod.χ₄ ↑q * legendreSym 3 (q : ℤ) * legendreSym p (q : ℤ) := by
          rw [show ZMod.χ₄ ↑q * (ZMod.χ₄ ↑q * legendreSym 3 (q : ℤ)) *
                (ZMod.χ₄ ↑q * legendreSym p (q : ℤ)) =
              (ZMod.χ₄ ↑q * ZMod.χ₄ ↑q) *
                (ZMod.χ₄ ↑q * legendreSym 3 (q : ℤ) *
                  legendreSym p (q : ℤ)) by ring]
          rw [hχsq, one_mul]
    _ = K3pGround.chi3p p (q : ℤ) := by
          simp only [K3pGround.chi3p, Int.cast_natCast]

-- =====================================================================
-- §3. (4) ИТОГ-МОСТ (q ∉ {2,3,p})
-- =====================================================================

/-- (4) ГЛАВНЫЙ МОСТ (q ∉ {2,3,p}): корень f3 mod q ⟺ χ_{−12p}(q) = chi3p p q = 1. -/
theorem root_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    (∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) ↔
      K3pGround.chi3p p (q : ℤ) = 1 := by
  calc
    (∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0)
        ↔ ∃ c : ZMod q, c ^ 2 = -(((3 * p : ℕ)) : ZMod q) :=
          f3_root_iff_neg_3p_sq q
    _ ↔ legendreSym q (-(((3 * p : ℕ)) : ℤ)) = 1 :=
          neg_3p_sq_iff_legendreSym q hq2 hq3 hpq
    _ ↔ K3pGround.chi3p p (q : ℤ) = 1 := by rw [neg_3p_eq_chi3p q hq2]

-- =====================================================================
-- §4. (5) РАЗВЕТВЛЕНИЯ: q = 2 (КОРЕНЬ 1 — новое!), q = 3, q = p (корень 0)
-- =====================================================================

/-- (5) РАЗВЕТВЛЕНИЕ В 2 (НОВОЕ vs k6p): f3 ≡ X² + 1 ≡ (X − 1)² (mod 2),
единственный (двойной) корень x = 1: 3p ≡ 1 (mod 2), поэтому x² + 1 = 0 ⟺ x = 1
(в ZMod 2: x² = x, x + 1 = 0 ⟺ x = 1). χ_{−12p}(2) = 0. -/
theorem f3_root_mod_two :
    ∀ x : ZMod 2, x ^ 2 + (((3 * p : ℕ)) : ZMod 2) = 0 ↔ x = 1 := by
  have hc : (((3 * p : ℕ)) : ZMod 2) = 1 := three_p_cast_two
  intro x
  rw [hc]
  exact zmod2_sq_add_one_eq_zero x

/-- (5') χ_{−12p}(2) = 0 (чётный аргумент; χ₄(2) = 0). -/
theorem chi3p_two : K3pGround.chi3p p (2 : ℤ) = 0 := by
  have h : ZMod.χ₄ (2 : ℤ) = 0 := by
    rw [ZMod.χ₄_int_eq_if_mod_four]
    norm_num
  rw [K3pGround.chi3p, h]
  ring

/-- (5) РАЗВЕТВЛЕНИЕ В 3 («слой тройки», как в k6p): f3 ≡ X² (mod 3), единственный
(двойной) корень x = 0: 3p ≡ 0, ZMod 3 — область целостности, x² = 0 ⟹ x = 0. -/
theorem f3_root_mod_three :
    ∀ x : ZMod 3, x ^ 2 + (((3 * p : ℕ)) : ZMod 3) = 0 ↔ x = 0 := by
  have hc : (((3 * p : ℕ)) : ZMod 3) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (3 * p) 3).mpr ⟨p, ?_⟩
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

/-- (5') χ_{−12p}(3) = 0 (Лежандр (3/3) = 0; «слой тройки»). -/
theorem chi3p_three : K3pGround.chi3p p (3 : ℤ) = 0 := by
  have h : ((3 : ℤ) : ZMod 3) = 0 := by decide
  have hl : legendreSym 3 (3 : ℤ) = 0 := (legendreSym.eq_zero_iff 3 (3 : ℤ)).mpr h
  rw [K3pGround.chi3p, hl]
  ring

/-- (5) РАЗВЕТВЛЕНИЕ В p: f3 ≡ X² (mod p), единственный (двойной) корень x = 0:
3p ≡ 0, ZMod p — область целостности, x² = 0 ⟹ x = 0. -/
theorem f3_root_mod_p :
    ∀ x : ZMod p, x ^ 2 + (((3 * p : ℕ)) : ZMod p) = 0 ↔ x = 0 := by
  have hc : (((3 * p : ℕ)) : ZMod p) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (3 * p) p).mpr ⟨3, ?_⟩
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

/-- (5') χ_{−12p}(p) = 0 (лежандр (p/p) = 0). -/
theorem chi3p_self : K3pGround.chi3p p (p : ℤ) = 0 := by
  have h : ((p : ℤ) : ZMod p) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  have hl : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr h
  rw [K3pGround.chi3p, hl]
  ring

-- =====================================================================
-- §5. (6) СВОДКА: СТРОГИЙ КРИТЕРИЙ РАСЩЕПЛЕНИЯ/ИНЕРЦИИ ДЛЯ q ∉ {2,3,p}
-- =====================================================================

/-- ЦЕЛЬ k3p_qr (split): критерий Кронекера для q ∉ {2,3,p} — корень f3 mod q
(форма из `K3pGround.ground_goal_qr`) ⟺ χ_{−12p}(q) = chi3p p q = 1. -/
def goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p →
    ((∃ r : ZMod q, (K3pGround.f3Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      K3pGround.chi3p p (q : ℤ) = 1)

/-- ЦЕЛЬ k3p_qr (inert): q ∉ {2,3,p} инертен (корней нет) ⟺ χ_{−12p}(q) = −1. -/
def goal_inert (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p →
    (K3pGround.chi3p p (q : ℤ) = -1 ↔
      ¬ ∃ r : ZMod q, (K3pGround.f3Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0)

/-- ЦЕЛЬ k3p_qr (ramified-2, НОВОЕ vs k6p): 2 разветвлено — единственный (двойной)
корень x = 1 (f3 ≡ (X−1)² mod 2). -/
def goal_ramified_two : Prop :=
  ∀ x : ZMod 2, x ^ 2 + (((3 * p : ℕ)) : ZMod 2) = 0 ↔ x = 1

/-- ЦЕЛЬ k3p_qr (ramified-3, «слой тройки»): 3 разветвлено — единственный (двойной)
корень x = 0. -/
def goal_ramified_three : Prop :=
  ∀ x : ZMod 3, x ^ 2 + (((3 * p : ℕ)) : ZMod 3) = 0 ↔ x = 0

/-- ЦЕЛЬ k3p_qr (ramified-p): p разветвлено — единственный (двойной) корень x = 0. -/
def goal_ramified_p : Prop :=
  ∀ x : ZMod p, x ^ 2 + (((3 * p : ℕ)) : ZMod p) = 0 ↔ x = 0

/-- (6) СВОДКА (split): для простого q ∉ {2,3,p} корень f3 mod q есть ⟺ χ = 1;
ЗАКРЫВАЕТ ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K3pGround.ground_goal_qr` (см. ground_goal_qr_proved). -/
theorem split_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    ((∃ r : ZMod q, (K3pGround.f3Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      K3pGround.chi3p p (q : ℤ) = 1) := by
  have hstd : (∃ r : ZMod q, (K3pGround.f3Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      (∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) :=
    exists_congr (fun r => f3Z_eval₂_eq q r)
  rw [hstd]
  exact root_iff_qr q hq2 hq3 hpq

/-- (6) СВОДКА (inert): для простого q ∉ {2,3,p} корней f3 mod q нет ⟺ χ = −1
(дихотомия: χ₄(q), (q/3), (q/p) ∈ {±1} — все три множителя). -/
theorem inert_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    (K3pGround.chi3p p (q : ℤ) = -1 ↔
      ¬ ∃ r : ZMod q, (K3pGround.f3Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) := by
  have hsplit := split_iff_qr q hq2 hq3 hpq
  have hdich : K3pGround.chi3p p (q : ℤ) = 1 ∨ K3pGround.chi3p p (q : ℤ) = -1 := by
    have hqodd : (q : ℤ) % 2 = 1 := by
      have h := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime q)).mpr hq2
      omega
    have hd4 : ZMod.χ₄ (q : ℤ) = 1 ∨ ZMod.χ₄ (q : ℤ) = -1 := chi4_odd_eq hqodd
    have hd3 : legendreSym 3 (q : ℤ) = 1 ∨ legendreSym 3 (q : ℤ) = -1 :=
      legendreSym.eq_one_or_neg_one (p := 3) (a := (q : ℤ)) (q_cast_ne_zero_three hq3)
    have hdp : legendreSym p (q : ℤ) = 1 ∨ legendreSym p (q : ℤ) = -1 :=
      legendreSym.eq_one_or_neg_one (p := p) (a := (q : ℤ)) (q_cast_ne_zero_p hpq)
    rcases hd4 with h4 | h4 <;> rcases hd3 with h3 | h3 <;> rcases hdp with hp1 | hp1
    all_goals
      rw [K3pGround.chi3p, h4, h3, hp1]
      decide
  constructor
  · intro hm hroot
    have h1 : K3pGround.chi3p p (q : ℤ) = 1 := hsplit.mp hroot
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

/-- ЦЕЛЬ ramified-2 — ДОКАЗАНА (f3_root_mod_two; корень 1!). -/
theorem goal_ramified_two_proved : goal_ramified_two (p := p) :=
  f3_root_mod_two

/-- ЦЕЛЬ ramified-3 — ДОКАЗАНА (f3_root_mod_three). -/
theorem goal_ramified_three_proved : goal_ramified_three (p := p) :=
  f3_root_mod_three

/-- ЦЕЛЬ ramified-p — ДОКАЗАНА (f3_root_mod_p). -/
theorem goal_ramified_p_proved : goal_ramified_p (p := p) :=
  f3_root_mod_p

/-- ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K3pGround.ground_goal_qr` ЗАКРЫТА: для каждого простого q
q ≠ 2 → q ≠ 3 → q ≠ p → (корень f3 mod q ⟺ χ_{−12p}(q) = chi3p p q = 1). -/
theorem ground_goal_qr_proved (q : ℕ) [Fact q.Prime] :
    K3pGround.ground_goal_qr (p := p) q :=
  split_iff_qr q

end K3pQR

-- =====================================================================
-- §7. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 19) И СВЕРКИ
-- =====================================================================

namespace K3pQR

section Showcases

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина p = 7, q = 5: χ_{−84}(5) = χ₄(5)·(5/3)·(5/7) = (+1)(−1)(−1) = 1 — расщепление. -/
example : K3pGround.chi3p 7 (5 : ℤ) = 1 := by norm_num [K3pGround.chi3p]

/-- Витрина p = 7, q = 5: корни X²+21 ≡ X²+1 mod 5 — это x = 2 (2²+1 = 5 ≡ 0). -/
example : ∃ x : ZMod 5, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 5) = 0 := ⟨2, by decide⟩

/-- Витрина p = 7, q = 5: корень извлекается ИЗ МОСТА root_iff_qr по χ = 1. -/
example : ∃ x : ZMod 5, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 5) = 0 :=
  (root_iff_qr (p := 7) (q := 5) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [K3pGround.chi3p])

/-- Витрина p = 7: цель заземления ground_goal_qr(13) закрыта. -/
example : K3pGround.ground_goal_qr (p := 7) 13 := ground_goal_qr_proved (p := 7) 13

/-- Витрина p = 7, q = 13: χ_{−84}(13) = (+1)(+1)(−1) = −1 — инерция. -/
example : K3pGround.chi3p 7 (13 : ℤ) = -1 := by norm_num [K3pGround.chi3p]

/-- Витрина p = 7, q = 13: корней X²+21 ≡ X²+8 mod 13 нет (8 не квадрат mod 13);
отсутствие корней извлекается ИЗ МОСТА inert_iff_qr по χ = −1. -/
example : ¬ ∃ r : ZMod 13, (K3pGround.f3Z 7).eval₂ (Int.castRingHom (ZMod 13)) r = 0 :=
  (inert_iff_qr (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num)).mp
    (by norm_num [K3pGround.chi3p])

/-- Витрина p = 11, q = 5: χ_{−132}(5) = (+1)(−1)(+1) = −1 — инерция. -/
example : K3pGround.chi3p 11 (5 : ℤ) = -1 := by norm_num [K3pGround.chi3p]

/-- Витрина p = 11, q = 5: корней X²+33 ≡ X²+3 mod 5 нет (3 не квадрат mod 5). -/
example : ¬ ∃ r : ZMod 5, (K3pGround.f3Z 11).eval₂ (Int.castRingHom (ZMod 5)) r = 0 :=
  (inert_iff_qr (p := 11) (q := 5) (by norm_num) (by norm_num) (by norm_num)).mp
    (by norm_num [K3pGround.chi3p])

/-- Витрина p = 11, q = 7: χ_{−132}(7) = (−1)(+1)(−1) = 1 — расщепление
(−1 из 7 ≡ 3 mod 4; 7 ≡ 1 mod 3; 7 не квадрат mod 11). -/
example : K3pGround.chi3p 11 (7 : ℤ) = 1 := by norm_num [K3pGround.chi3p]

/-- Витрина p = 11, q = 7: корни X²+33 ≡ X²+5 mod 7 — x = 3 (9+5 = 14 ≡ 0);
корень извлекается ИЗ МОСТА root_iff_qr по χ = 1. -/
example : ∃ x : ZMod 7, x ^ 2 + (((3 * 11 : ℕ)) : ZMod 7) = 0 :=
  (root_iff_qr (p := 11) (q := 7) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [K3pGround.chi3p])

/-- Витрина p = 19, q = 5: χ_{−228}(5) = (+1)(−1)(+1) = −1 — инерция
(5 — квадрат mod 19: 9² = 81 ≡ 5). -/
example : K3pGround.chi3p 19 (5 : ℤ) = -1 := by norm_num [K3pGround.chi3p]

/-- Витрина p = 19, q = 11: χ_{−228}(11) = (−1)(−1)(+1) = 1 — расщепление
(11 ≡ 3 mod 4; 11 ≡ 2 mod 3; 7² = 49 ≡ 11 mod 19). -/
example : K3pGround.chi3p 19 (11 : ℤ) = 1 := by norm_num [K3pGround.chi3p]

/-- Витрина p = 19, q = 11: корни X²+57 ≡ X²+2 mod 11 — x = 3 (9+2 = 11 ≡ 0);
корень извлекается ИЗ МОСТА root_iff_qr по χ = 1. -/
example : ∃ x : ZMod 11, x ^ 2 + (((3 * 19 : ℕ)) : ZMod 11) = 0 :=
  (root_iff_qr (p := 19) (q := 11) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [K3pGround.chi3p])

/-- Витрина p = 19, q = 11: корень x = 3 вручную ((3)²+57 = 66 = 6·11). -/
example : ∃ x : ZMod 11, x ^ 2 + (((3 * 19 : ℕ)) : ZMod 11) = 0 := ⟨3, by decide⟩

/-- СВЯЗЬ С χ₃ₚ (главная QR-лемма): (−3p/q) = χ₄(q)(q/3)(q/p) = chi3p p q —
численно p = 7, q = 5: (−21/5) = (+1)(−1)(−1) = 1. -/
example : legendreSym 5 (-(((3 * 7 : ℕ)) : ℤ)) = 1 := by
  rw [neg_3p_eq_chi3p (p := 7) (q := 5) (by norm_num)]
  norm_num [K3pGround.chi3p]

/-- Тождество (−3p/q) = chi3p в форме равенства (связь с определением из ground). -/
example : legendreSym 13 (-(((3 * 7 : ℕ)) : ℤ)) = K3pGround.chi3p 7 (13 : ℤ) :=
  neg_3p_eq_chi3p (p := 7) (q := 13) (by norm_num)

/-- КАЛИБР СВЯЗИ С K6p (`k3p_identity`, k3p_reassess §3 блок 6):
χ_{−12p} = χ_{−24p}·χ₈ — численно p = 7, q = 13: −1 = (+1)·(−1). -/
example : K3pGround.chi3p 7 (13 : ℤ) = K6pGround.chi6p 7 (13 : ℤ) * ZMod.χ₈ (13 : ℤ) := by
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  norm_num [K3pGround.chi3p, K6pGround.chi6p]

/-- Витрина разветвления 2 (НОВОЕ vs k6p): p = 7 — χ_{−84}(2) = 0. -/
example : K3pGround.chi3p 7 (2 : ℤ) = 0 := chi3p_two (p := 7)

/-- Витрина разветвления 2: p = 7 — f3 ≡ (X−1)² (mod 2), единственный корень x = 1. -/
example : ∀ x : ZMod 2, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 2) = 0 ↔ x = 1 :=
  f3_root_mod_two (p := 7)

/-- Витрина разветвления 2: x = 1 — корень f3 mod 2 для p = 7 (двойной). -/
example : (1 : ZMod 2) ^ 2 + (((3 * 7 : ℕ)) : ZMod 2) = 0 := by decide

/-- Витрина «слой тройки»: p = 7, q = 3 — χ_{−84}(3) = 0 (Лежандр (3/3) = 0). -/
example : K3pGround.chi3p 7 (3 : ℤ) = 0 := chi3p_three (p := 7)

/-- Витрина «слой тройки»: p = 7 — f3 ≡ X² (mod 3), единственный корень x = 0. -/
example : ∀ x : ZMod 3, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 3) = 0 ↔ x = 0 :=
  f3_root_mod_three (p := 7)

/-- Витрина разветвления p: p = 7 — χ_{−84}(7) = 0, f3 ≡ X² (mod 7). -/
example : K3pGround.chi3p 7 (7 : ℤ) = 0 := chi3p_self (p := 7)

example : ∀ x : ZMod 7, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 7) = 0 ↔ x = 0 :=
  f3_root_mod_p (p := 7)

end Showcases

end K3pQR
