import k2p_ground
import param_qr

/-!
# k2p_qr.lean — QR-МОСТ K2p = ℚ(√−2p): корень f2 mod q ⟺ χ_{−8p}(q) = χ₈(q)·(q/p) = 1

Второй файл K2p-конвейера (`OCTAL_CONDUIT_PLAN.md` §2.4; namespace `K2pQR`),
по образцу `param_qr.lean`/`k5p_qr.lean` — но для поля с D = −8p ≡ 0 (mod 4)
и с ДВУМЯ разветвлёнными простыми (2 и p; в K5p — 5 и p).

f2 = X² + 2p, ω² = −2p, p ≡ 3 (mod 4).

ЦЕПОЧКА (для простого q, q ≠ 2, q ≠ p):

  (1) корень f2 mod q ⟺ −2p — квадрат в ZMod q            [f2_root_iff_neg_2p_sq]
      — ЗДЕСЬ В ОТЛИЧИЕ ОТ T1-ПОЛЕЙ НЕТ СДВИГА: f2 = X² + c, поэтому корень x
      сразу даёт x² = −c (в K5p нужен был δ = 2x−1, дискриминант 1−4c);
  (2) −2p — квадрат ⟺ (−2p/q) = 1                          [neg_2p_sq_iff_legendreSym]
      (`legendreSym.eq_one_iff`; нужно q ∤ 2p, т.е. q ∉ {2, p});
  (3) КВАДРАТИЧНАЯ ВЗАИМНОСТЬ (2 и p фиксированы, q нечётно):
      (−2p/q) = (−1/q)(2/q)(p/q) = χ₄(q)·χ₈(q)·(p/q)
      = χ₄(q)·χ₈(q)·χ₄(q)·(q/p) = χ₈(q)·(q/p)   [neg_2p_eq_chi2p]
      ((p/q) = (−1)^{(p/2)(q/2)}·(q/p), p/2 нечётно, χ₄(q)² = 1;
      χ₄(q) = (−1)^{q/2} = `ZMod.χ₄_eq_neg_one_pow`,
      (2/q) = χ₈(q) = `legendreSym.at_two`);
  (4) ИТОГ (q ≠ 2, q ≠ p): корень f2 mod q ⟺ χ_{−8p}(q) = chi2p p q = 1  [root_iff_qr];
  (5) РАЗВЕТВЛЕНИЕ q = 2 (НОВОЕ vs K5p!): f2 ≡ X² (mod 2), единственный двойной
      корень x = 0, χ_{−8p}(2) = 0 (модуль 8p чётный)  [f2_root_mod_two, chi2p_two];
  (6) РАЗВЕТВЛЕНИЕ q = p: f2 ≡ X² (mod p), единственный двойной корень x = 0,
      χ_{−8p}(p) = 0  [f2_root_mod_p, chi2p_self];
  (7) СВОДКА для ЛЮБОГО простого q ∉ {2, p}: расщепляется ⟺ χ = 1 [split_iff_qr];
      инертен ⟺ χ = −1 [inert_iff_qr] (`chi8_odd_eq` + дихотомия χ ∈ {±1}).

ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K2pGround.ground_goal_qr` ЗАКРЫТА: [ground_goal_qr_proved].

Численные сверки (§6): p=7, q=3: χ_{−56}(3) = χ₈(3)·(3/7) = (−1)(−1) = 1,
корни X²+14 ≡ X²+2 mod 3 — x = 1, 2; p=23, q=3: χ_{−184}(3) = (−1)·(3/23) = −1 —
корней X²+46 mod 3 нет; p=7, q=2: X² mod 2 — корень x = 0 (разветвление);
p=7, q=7: X² mod 7 — корень x = 0 (разветвление).

0 sorry/axiom/admit/unsafe. Всё параметрически по p; [Fact p.Prime], [Fact (p % 4 = 3)].
-/

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section

open scoped Polynomial

namespace K2pQR

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

-- =====================================================================
-- §0. ВСПОМОГАТЕЛЬНЫЕ ФАКТЫ: НЕВЫРОЖДЕННОСТЬ −2p ПО МОДУЛЮ q, χ₈ НА НЕЧЁТНЫХ
-- =====================================================================

/-- −2p ≠ 0 в ZMod q для простого q ∉ {2, p} (иначе q | 2p ⟹ q = 2 или q = p). -/
lemma neg_2p_ne_zero {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hpq : q ≠ p) :
    -(((2 * p : ℕ)) : ZMod q) ≠ 0 := by
  intro hz
  have hz' : (((2 * p : ℕ)) : ZMod q) = 0 := neg_eq_zero.mp hz
  have hdn : q ∣ 2 * p := (ZMod.natCast_eq_zero_iff (2 * p) q).mp hz'
  rcases (Nat.Prime.dvd_mul (Fact.out : q.Prime)).mp hdn with h | h
  · have h2eq : 2 = q :=
      (Nat.Prime.dvd_iff_eq (p := 2) (a := q) (by norm_num : Nat.Prime 2)
        (Fact.out : q.Prime).ne_one).mp h
    exact hq2 h2eq.symm
  · have hpeq : p = q :=
      (Nat.Prime.dvd_iff_eq (p := p) (a := q) (Fact.out : p.Prime)
        (Fact.out : q.Prime).ne_one).mp h
    exact hpq hpeq.symm

/-- (q : ℤ) ≠ 0 в ZMod p для простого q ≠ p. -/
lemma q_cast_ne_zero_p {q : ℕ} [Fact q.Prime] (hpq : q ≠ p) :
    ((q : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mp hz
  have hdn : p ∣ q := Int.natCast_dvd_natCast.mp hd
  have hpq' : q = p :=
    (Nat.Prime.dvd_iff_eq (p := q) (a := p) (Fact.out : Nat.Prime q)
      (Fact.out : Nat.Prime p).ne_one).mp hdn
  exact hpq hpq'

/-- χ₈ на нечётных аргументах принимает значения ±1 (явная формула
`ZMod.χ₈_int_eq_if_mod_eight`: для n % 2 = 1 значение есть 1 или −1). -/
lemma chi8_odd_eq {n : ℤ} (hn : n % 2 = 1) : ZMod.χ₈ n = 1 ∨ ZMod.χ₈ n = -1 := by
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  rw [ite_eq_right (by omega : ¬ n % 2 = 0)]
  by_cases h : n % 8 = 1 ∨ n % 8 = 7 <;> simp [h]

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

/-- f2Z.eval₂ ↔ полиномиальная форма x² + 2p в ZMod q. -/
lemma f2Z_eval₂_eq (q : ℕ) (r : ZMod q) :
    (K2pGround.f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0 ↔
      r ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0 := by
  simp [K2pGround.f2Z]

-- =====================================================================
-- §1. (1)-(2) КОРЕНЬ f2 mod q ⟺ −2p — КВАДРАТ ⟺ (−2p/q) = 1
-- =====================================================================

/-- (1) ГЛАВНАЯ ЛЕММА (q ≠ 2 не нужно!): корень f2 = X² + 2p mod q ⟺ δ² = −2p
разрешимо. В T1-полях здесь требуется сдвиг δ = 2x−1; при f2 = X² + c сдвига нет:
корень x сразу даёт x² = −c, и наоборот. -/
theorem f2_root_iff_neg_2p_sq (q : ℕ) :
    (∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) ↔
      ∃ c : ZMod q, c ^ 2 = -(((2 * p : ℕ)) : ZMod q) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (eq_neg_iff_add_eq_zero).mpr hx⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩

/-- (2) −2p — квадрат в ZMod q ⟺ (−2p/q) = 1 (q ∉ {2, p}: −2p ≠ 0). -/
theorem neg_2p_sq_iff_legendreSym (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hpq : q ≠ p) :
    (∃ c : ZMod q, c ^ 2 = -(((2 * p : ℕ)) : ZMod q)) ↔
      legendreSym q (-(((2 * p : ℕ)) : ℤ)) = 1 := by
  have hne : -(((2 * p : ℕ)) : ZMod q) ≠ 0 := neg_2p_ne_zero hq2 hpq
  have heq : ((↑(-(((2 * p : ℕ)) : ℤ)) : ZMod q)) = -(((2 * p : ℕ)) : ZMod q) := by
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
    rcases (isSquare_iff_exists_sq (-(((2 * p : ℕ)) : ZMod q))).mp his with ⟨r, hr⟩
    exact ⟨r, hr.symm⟩

-- =====================================================================
-- §2. (3) ВЗАИМНОСТЬ: (−2p/q) = χ₄(q)·χ₈(q)·(p/q) = χ₈(q)·(q/p) = chi2p p q
-- =====================================================================

/-- (3) ГЛАВНАЯ QR-ЛЕММА: (−2p/q) = χ₈(q)·(q/p) = `chi2p` p q для нечётного q
(в т.ч. при q = p: обе части 0). Цепочка: (−2p/q) = χ₄(q)·(2/q)·(p/q)
(`at_neg`, `mul`) = χ₄(q)·χ₈(q)·(p/q) (`at_two`) = χ₄(q)²·χ₈(q)·(q/p)
(QR + p/2 нечётно) = χ₈(q)·(q/p) (χ₄(q)² = 1). -/
theorem neg_2p_eq_chi2p (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q (-(((2 * p : ℕ)) : ℤ)) = K2pGround.chi2p p (q : ℤ) := by
  have hp2 : p ≠ 2 := ParamQR.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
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
  calc
    legendreSym q (-(((2 * p : ℕ)) : ℤ))
        = legendreSym q ((-1 : ℤ) * 2 * (p : ℤ)) := by
          have harg : -(((2 * p : ℕ)) : ℤ) = (-1 : ℤ) * 2 * (p : ℤ) := by
            push_cast
            ring
          rw [harg]
    _ = legendreSym q (-1) * legendreSym q (2 : ℤ) * legendreSym q (p : ℤ) := by
          rw [legendreSym.mul, legendreSym.mul]
    _ = ZMod.χ₄ ↑q * ZMod.χ₈ ↑q * legendreSym q (p : ℤ) := by
          rw [legendreSym.at_neg_one hq2, legendreSym.at_two (p := q) hq2]
    _ = ZMod.χ₄ ↑q * ZMod.χ₈ ↑q *
          ((-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p (q : ℤ)) := by
          rw [legendreSym.quadratic_reciprocity' (p := p) (q := q) hp2 hq2]
    _ = K2pGround.chi2p p (q : ℤ) := by
          rw [hpow, ← ZMod.χ₄_eq_neg_one_pow hqodd]
          rw [show ZMod.χ₄ ↑q * ZMod.χ₈ ↑q * (ZMod.χ₄ ↑q * legendreSym p (q : ℤ)) =
              (ZMod.χ₄ ↑q * ZMod.χ₄ ↑q) * (ZMod.χ₈ ↑q * legendreSym p (q : ℤ)) by ring]
          rw [hχsq, one_mul]
          simp [K2pGround.chi2p]

-- =====================================================================
-- §3. (4) ИТОГ-МОСТ (q ≠ 2, q ≠ p)
-- =====================================================================

/-- (4) ГЛАВНЫЙ МОСТ (q ≠ 2, q ∉ {p}): корень f2 mod q ⟺ χ_{−8p}(q) = chi2p p q = 1. -/
theorem root_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hpq : q ≠ p) :
    (∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) ↔
      K2pGround.chi2p p (q : ℤ) = 1 := by
  calc
    (∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0)
        ↔ ∃ c : ZMod q, c ^ 2 = -(((2 * p : ℕ)) : ZMod q) :=
          f2_root_iff_neg_2p_sq q
    _ ↔ legendreSym q (-(((2 * p : ℕ)) : ℤ)) = 1 :=
          neg_2p_sq_iff_legendreSym q hq2 hpq
    _ ↔ K2pGround.chi2p p (q : ℤ) = 1 := by rw [neg_2p_eq_chi2p q hq2]

-- =====================================================================
-- §4. (5)-(6) РАЗВЕТВЛЕНИЯ: q = 2 И q = p (НОВОЕ vs K5p: 2 | D = −8p!)
-- =====================================================================

/-- (5) РАЗВЕТВЛЕНИЕ В 2: f2 ≡ X² (mod 2), единственный (двойной) корень x = 0:
2p ≡ 0, а x² + c = x² (x² = x в F₂). χ_{−8p}(2) = 0. -/
theorem f2_root_mod_two :
    ∀ x : ZMod 2, x ^ 2 + (((2 * p : ℕ)) : ZMod 2) = 0 ↔ x = 0 := by
  have hc : (((2 * p : ℕ)) : ZMod 2) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (2 * p) 2).mpr ⟨p, ?_⟩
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

/-- (5') χ_{−8p}(2) = 0 (чётный аргумент; χ₈(2) = 0). -/
theorem chi2p_two : K2pGround.chi2p p (2 : ℤ) = 0 := by
  rw [K2pGround.chi2p, ZMod.χ₈_int_eq_if_mod_eight]
  norm_num

/-- (6) РАЗВЕТВЛЕНИЕ В p: f2 ≡ X² (mod p), единственный (двойной) корень x = 0:
2p ≡ 0, ZMod p — область целостности, x² = 0 ⟹ x = 0. -/
theorem f2_root_mod_p :
    ∀ x : ZMod p, x ^ 2 + (((2 * p : ℕ)) : ZMod p) = 0 ↔ x = 0 := by
  have hc : (((2 * p : ℕ)) : ZMod p) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (2 * p) p).mpr ⟨2, ?_⟩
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

/-- (6') χ_{−8p}(p) = 0 (лежандр (p/p) = 0). -/
theorem chi2p_self : K2pGround.chi2p p (p : ℤ) = 0 := by
  have h : ((p : ℤ) : ZMod p) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  have hl : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr h
  rw [K2pGround.chi2p, hl, mul_zero]

-- =====================================================================
-- §5. СВОДКА: СТРОГИЙ КРИТЕРИЙ РАСЩЕПЛЕНИЯ/ИНЕРЦИИ ДЛЯ q ∉ {2, p}
-- =====================================================================

/-- ЦЕЛЬ k2p_qr (split): критерий Кронекера для q ∉ {2, p} — корень f2 mod q ⟺ χ = 1. -/
def goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ p →
    ((∃ r : ZMod q, (K2pGround.f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      K2pGround.chi2p p (q : ℤ) = 1)

/-- ЦЕЛЬ k2p_qr (inert): q ∉ {2, p} инертен (корней нет) ⟺ χ_{−8p}(q) = −1. -/
def goal_inert (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ p →
    (K2pGround.chi2p p (q : ℤ) = -1 ↔
      ¬ ∃ r : ZMod q, (K2pGround.f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0)

/-- ЦЕЛЬ k2p_qr (ramified-2): 2 разветвлено — единственный (двойной) корень x = 0. -/
def goal_ramified_two : Prop :=
  ∀ x : ZMod 2, x ^ 2 + (((2 * p : ℕ)) : ZMod 2) = 0 ↔ x = 0

/-- ЦЕЛЬ k2p_qr (ramified-p): p разветвлено — единственный (двойной) корень x = 0. -/
def goal_ramified_p : Prop :=
  ∀ x : ZMod p, x ^ 2 + (((2 * p : ℕ)) : ZMod p) = 0 ↔ x = 0

/-- (7) СВОДКА (split): для простого q ∉ {2, p} корень f2 mod q есть ⟺ χ = 1. -/
theorem split_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hpq : q ≠ p) :
    ((∃ r : ZMod q, (K2pGround.f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      K2pGround.chi2p p (q : ℤ) = 1) := by
  have hstd : (∃ r : ZMod q, (K2pGround.f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      (∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :=
    exists_congr (fun r => f2Z_eval₂_eq q r)
  rw [hstd]
  exact root_iff_qr q hq2 hpq

/-- (7) СВОДКА (inert): для простого q ∉ {2, p} корней f2 mod q нет ⟺ χ = −1
(дихотомия: χ₈(q) = ±1 [chi8_odd_eq] и (q/p) = ±1 [eq_one_or_neg_one]). -/
theorem inert_iff_qr (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hpq : q ≠ p) :
    (K2pGround.chi2p p (q : ℤ) = -1 ↔
      ¬ ∃ r : ZMod q, (K2pGround.f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) := by
  have hsplit := split_iff_qr q hq2 hpq
  have hdich : K2pGround.chi2p p (q : ℤ) = 1 ∨ K2pGround.chi2p p (q : ℤ) = -1 := by
    have hqodd : (q : ℤ) % 2 = 1 := by
      have h := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime q)).mpr hq2
      omega
    have hleg : legendreSym p (q : ℤ) = 1 ∨ legendreSym p (q : ℤ) = -1 :=
      legendreSym.eq_one_or_neg_one (p := p) (a := (q : ℤ)) (q_cast_ne_zero_p hpq)
    rcases chi8_odd_eq hqodd with h8 | h8 <;> rcases hleg with h1 | hm
    · left
      rw [K2pGround.chi2p, h8, h1]
      norm_num
    · right
      rw [K2pGround.chi2p, h8, hm]
      norm_num
    · right
      rw [K2pGround.chi2p, h8, h1]
      norm_num
    · left
      rw [K2pGround.chi2p, h8, hm]
      norm_num
  constructor
  · intro hm hroot
    have h1 : K2pGround.chi2p p (q : ℤ) = 1 := hsplit.mp hroot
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

/-- ЦЕЛЬ ramified-2 — ДОКАЗАНА (f2_root_mod_two). -/
theorem goal_ramified_two_proved : goal_ramified_two (p := p) :=
  f2_root_mod_two

/-- ЦЕЛЬ ramified-p — ДОКАЗАНА (f2_root_mod_p). -/
theorem goal_ramified_p_proved : goal_ramified_p (p := p) :=
  f2_root_mod_p

/-- ЦЕЛЬ ЗАЗЕМЛЕНИЯ `K2pGround.ground_goal_qr` ЗАКРЫТА: для каждого простого q
q ≠ 2 → q ≠ p → (корень f2 mod q ⟺ χ_{−8p}(q) = chi2p p q = 1). -/
theorem ground_goal_qr_proved (q : ℕ) [Fact q.Prime] :
    K2pGround.ground_goal_qr (p := p) q :=
  split_iff_qr q

end K2pQR

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 3, 23, 19) И СВЕРКИ
-- =====================================================================

namespace K2pQR

section Showcases

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина p = 7, q = 3: χ_{−56}(3) = χ₈(3)·(3/7) = (−1)·(−1) = 1 — расщепление. -/
example : K2pGround.chi2p 7 (3 : ℤ) = 1 := by norm_num [K2pGround.chi2p]

/-- Витрина p = 7, q = 3: корни X²+14 ≡ X²+2 mod 3 — это x = 1 и x = 2. -/
example : ∃ x : ZMod 3, x ^ 2 + (((2 * 7 : ℕ)) : ZMod 3) = 0 := ⟨1, by decide⟩

/-- Витрина p = 7, q = 3: корень извлекается ИЗ МОСТА root_iff_qr по χ = 1. -/
example : ∃ x : ZMod 3, x ^ 2 + (((2 * 7 : ℕ)) : ZMod 3) = 0 :=
  (root_iff_qr (p := 7) (q := 3) (by norm_num) (by norm_num)).mpr
    (by norm_num [K2pGround.chi2p])

/-- Витрина p = 7: цель заземления ground_goal_qr(3) закрыта. -/
example : K2pGround.ground_goal_qr (p := 7) 3 := ground_goal_qr_proved (p := 7) 3

/-- Витрина p = 3, q = 2: χ_{−24}(2) = 0 — чётный аргумент (разветвление 2). -/
example : K2pGround.chi2p 3 (2 : ℤ) = 0 := chi2p_two (p := 3)

/-- Витрина p = 3, q = 2: f2 ≡ X² (mod 2), единственный корень x = 0 (двойной). -/
example : ∃ x : ZMod 2, x ^ 2 + (((2 * 3 : ℕ)) : ZMod 2) = 0 := ⟨0, by decide⟩

/-- Витрина p = 7, q = 7: χ_{−56}(7) = 0 (лежандр (7/7) = 0; разветвление p). -/
example : K2pGround.chi2p 7 (7 : ℤ) = 0 := chi2p_self (p := 7)

/-- Витрина p = 7, q = 7: f2 ≡ X² (mod 7), единственный корень x = 0 (двойной). -/
example : ∀ x : ZMod 7, x ^ 2 + (((2 * 7 : ℕ)) : ZMod 7) = 0 ↔ x = 0 :=
  f2_root_mod_p (p := 7)

/-- Витрина p = 23, q = 3: χ_{−184}(3) = χ₈(3)·(3/23) = (−1)·(3/23) = −1 — инерция. -/
example : K2pGround.chi2p 23 (3 : ℤ) = -1 := by norm_num [K2pGround.chi2p]

/-- Витрина p = 23, q = 3: корней X²+46 mod 3 нет (мост inert_iff_qr). -/
example : ¬ ∃ r : ZMod 3, (K2pGround.f2Z 23).eval₂ (Int.castRingHom (ZMod 3)) r = 0 :=
  (inert_iff_qr (p := 23) (q := 3) (by norm_num) (by norm_num)).mp
    (by norm_num [K2pGround.chi2p])

/-- Витрина p = 19 (D = −152), q = 3: χ_{−152}(3) = χ₈(3)·(3/19) = (−1)·(−1) = 1. -/
example : K2pGround.chi2p 19 (3 : ℤ) = 1 := by norm_num [K2pGround.chi2p]

/-- Витрина p = 19, q = 3: корни X²+38 ≡ X²−1 mod 3 — это x = 1 и x = 2. -/
example : ∃ x : ZMod 3, x ^ 2 + (((2 * 19 : ℕ)) : ZMod 3) = 0 := ⟨1, by decide⟩

end Showcases

end K2pQR
