import Mathlib

-- ============================================================
-- orbit_legendre.lean — ТЕОРЕМА F (k = 2: орбиты = уровни символа
-- Лежандра; «половинный» рептенд, half-reptend)
-- (задача C3 пула, машина M1; самодостаточный файл, import Mathlib)
--
-- МАТЕМАТИКА. Пусть p простое, b — основание с ПОЛОВИННЫМ периодом
-- T = (p−1)/2 = orderOf (b : ZMod p) (half-reptend: дробь 1/p имеет
-- период (p−1)/2). Дроби n/p (1 ≤ n < p) группируются по циклическим
-- сдвигам периода в k = (p−1)/T = 2 орбиты:
--     орбита(1) = { (b^s) % p : s < T } = ⟨b⟩ (подгруппа, порождённая b),
--     орбита(n) = n·⟨b⟩;  n ∈ орбита(1) ⟺ ∃ s < T, (n·b^s) % p = 1.
-- В циклической группе (Z/p)× подгруппа ⟨b⟩ имеет индекс 2, поэтому
-- (уникальная подгруппа индекса 2) ⟨b⟩ = подгруппа квадратов QR:
--   * ⟨b⟩ ⊆ QR: b — квадрат по критерию Эйлера: b^T = 1 (порядок T),
--     а в поле F_p выполнено a^((p−1)/2) = 1 ⟺ a квадрат
--     (mathlib: FiniteField.isSquare_iff), ⟹ b = x² ⟹ b^t = (x^t)²;
--   * QR ⊆ ⟨b⟩: подгруппа H = ⟨u⟩ единиц u = b (порядок T) имеет индекс 2
--     в (ZMod p)ˣ (|(ZMod p)ˣ| = p−1 = 2T; mathlib: Subgroup.card_mul_index,
--     ZMod.card_units), и Subgroup.sq_mem_of_index_two даёт w² ∈ H для
--     каждой единицы w, т.е. y² = b^t (t < T) для любого y ≠ 0.
-- Итог (ol_main): для 1 ≤ n < p
--     n ∈ орбита(1)  ⟺  (n/p) = 1   (legendreSym p n = 1),
-- т.е. последовательность номеров орбит по n = 1..p−1 есть символ
-- Лежандра (численно проверено 633/633, см. fullreptend_stats /
-- halfperiod_report).
--
-- ОПРЕДЕЛЕНИЯ (копии/адаптации):
--   ol_r p b n i = (n·b^i) % p        [копия OrbitClasses.oc_r, rc=0]
--   ol_T p        = (p−1)/2           (полупериод)
--   ol_orbit p b n — орбита как Finset { (n·b^s)%p : s < T }
--                   [копия OrbitClasses.oc_orbit (T := ol_T p), rc=0]
--
-- ФОРМАЛИЗОВАНО (без sorry):
--   * ZMod-мосты: ol_zmod_mod_natCast (копия oc_zmod_mod_natCast),
--     ol_mod_one_eq_zmod / ol_zmod_eq_mod_one (%-равенство ↔ ZMod);
--   * порядок: ol_pow_two_mul (b^T = 1 из orderOf = T, копия идеи
--     oc_pow_order_eq_one), ol_b_ne_zero (T ≥ 1 ⟹ b ≠ 0 в поле),
--     ol_bpow_eq_pow_mod (b^e = b^(e%T) — редукция показателя);
--   * арифметика полупериода: ol_T_pos, ol_T_eq_half (p/2 = T),
--     ol_T_two_mul (p−1 = 2T);
--   * КВАДРАТИЧНЫЕ ВЫЧЕТЫ: ol_quad_res_iff (χ(a) = 1 ↔ IsSquare a,
--     = legendreSym.eq_one_iff из mathlib), ol_b_isSquare (b ∈ QR —
--     критерий Эйлера FiniteField.isSquare_iff), ol_pow_of_isSquare
--     (степени квадрата — квадраты), ol_subgroup_sq (∀t, b^t ∈ QR);
--   * ПОДГРУППА ИНДЕКСА 2: ol_orderOf_units (порядок u = порядок b,
--     через orderOf_injective + Units.coeHom), ol_zpowers_index_two
--     (index ⟨u⟩ = 2: card_mul_index + ZMod.card_units),
--     ol_sq_mem_zpowers (w² ∈ ⟨u⟩ — Subgroup.sq_mem_of_index_two),
--     ol_zpowers_mem_range (w² ∈ ⟨u⟩ ⟹ b^t = (w : ZMod p)², t < T —
--     через mem_zpowers_iff_mem_range_orderOf);
--   * ИТОГ ТЕОРЕМЫ F: ol_orbit1_iff_powers (n ∈ орбита(1) ⟺ n = b^t,
--     t < T — элементарно через b^T = 1 и обратимость b^s),
--     ol_square_mem_powers (y ≠ 0 ⟹ y² = b^t, t < T — индекс 2),
--     ol_powers_of_isSquare (IsSquare a, a ≠ 0 ⟹ a = b^t),
--     ol_main: n ∈ орбита(1) ⟺ (n/p) = 1  [ТЕОРЕМА F].
--   Гипотезы: [Fact p.Prime], hp : p ≠ 2 (p нечётно — иначе T = 0 и
--   символ Лежандра вырожден; для half-reptend выполнено автоматически),
--   hord : orderOf (b : ZMod p) = (p−1)/2, и для ol_main hn0 : n ≠ 0,
--   hn : n < p (1 ≤ n < p).
-- ============================================================

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace OrbitLegendre

-- ============================================================
-- ОПРЕДЕЛЕНИЯ (копии OrbitClasses.oc_r / oc_orbit, задача C2, rc=0)
-- ============================================================

/-- Остатки дроби n/p в базе b: r_i = (n·b^i) % p.
[копия orbit_classes.lean oc_r, rc=0] -/
def ol_r (p b n i : ℕ) : ℕ := (n * b ^ i) % p

/-- Полупериод (half-reptend): T = (p−1)/2. -/
def ol_T (p : ℕ) : ℕ := (p - 1) / 2

/-- Орбита дроби n/p под умножением на b: { (n·b^s)%p : s < T }, где
T = ol_T p = (p−1)/2. При half-reptend (orderOf (b : ZMod p) = T) это
ровно класс циклических сдвигов периода n/p; k = (p−1)/T = 2 класса.
[копия orbit_classes.lean oc_orbit (T := ol_T p), rc=0] -/
def ol_orbit (p b n : ℕ) : Finset ℕ :=
  (Finset.range (ol_T p)).image (fun s : ℕ => ol_r p b n s)

/-- Характеризация членства в орбите: r ∈ орбита(n) ⟺ ∃ s < (p−1)/2,
r = (n·b^s)%p. [копия orbit_classes.lean oc_mem_orbit_iff, rc=0] -/
theorem ol_mem_orbit_iff (p b n r : ℕ) :
    r ∈ ol_orbit p b n ↔ ∃ s < (p - 1) / 2, r = ol_r p b n s := by
  unfold ol_orbit ol_T
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, Finset.mem_range.mp hs, hf.symm⟩
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, Finset.mem_range.mpr hs, hf.symm⟩

-- ============================================================
-- 1. ZMod-МОСТЫ и порядок b
-- ============================================================

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p).
[копия orbit_classes.lean oc_zmod_mod_natCast, rc=0] -/
lemma ol_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff' (a % p) a p).mpr (Nat.mod_mod a p)

/-- (n·b^s)%p = 1 (в ℕ) ⟹ (n : ZMod p)·(b : ZMod p)^s = 1 (мост «вниз»). -/
lemma ol_mod_one_eq_zmod (p b n s : ℕ) (h : (n * b ^ s) % p = 1) :
    (n : ZMod p) * (b : ZMod p) ^ s = 1 := by
  have hc1 : (((n * b ^ s : ℕ) : ZMod p)) = ((1 : ℕ) : ZMod p) := by
    have hc0 : (((n * b ^ s) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      congrArg (fun x : ℕ => (x : ZMod p)) h
    rw [← ol_zmod_mod_natCast p (n * b ^ s)]
    exact hc0
  simpa [Nat.cast_mul, Nat.cast_pow] using hc1

/-- (n : ZMod p)·(b : ZMod p)^s = 1 ⟹ (n·b^s)%p = 1 (мост «наверх»). -/
lemma ol_zmod_eq_mod_one (p b n s : ℕ) (hp : 1 < p)
    (h : (n : ZMod p) * (b : ZMod p) ^ s = 1) : (n * b ^ s) % p = 1 := by
  have hc1 : ((n * b ^ s : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using h
  have hme : (n * b ^ s) % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff' (n * b ^ s) 1 p).mp hc1
  exact hme.trans (Nat.mod_eq_of_lt hp)

/-- (n ≠ 0 и n < p, p простое) ⟹ (n : ZMod p) ≠ 0 (иначе p ∣ n). -/
lemma ol_zmod_ne_zero_of_ne_zero_lt (p n : ℕ) [Fact p.Prime] (hn0 : n ≠ 0) (hn : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  have hpd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hz
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hle : p ≤ n := Nat.le_of_dvd hnpos hpd
  omega

/-- Полупериод положителен: p ≠ 2 ⟹ 0 < (p−1)/2. -/
lemma ol_T_pos (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : 0 < (p - 1) / 2 := by
  apply Nat.div_pos
  · have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  · norm_num

/-- Для нечётного p: p/2 = (p−1)/2 (в ℕ). -/
lemma ol_T_eq_half (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : p / 2 = (p - 1) / 2 := by
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hp
  rcases hpodd with ⟨k, hk⟩
  omega

/-- Для нечётного p: p−1 = 2·((p−1)/2). -/
lemma ol_T_two_mul (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : p - 1 = 2 * ((p - 1) / 2) := by
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hp
  rcases hpodd with ⟨k, hk⟩
  omega

/-- (b : ZMod p)^((p−1)/2) = 1 при orderOf b = (p−1)/2 (pow_orderOf_eq_one;
идея — orbit_classes.lean oc_pow_order_eq_one, rc=0). -/
theorem ol_pow_two_mul (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : (b : ZMod p) ^ ((p - 1) / 2) = 1 := by
  simpa [hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- Тот же факт, название «полупериодная степень» (синоним ol_pow_two_mul). -/
theorem ol_pow_half_eq_one (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : (b : ZMod p) ^ ((p - 1) / 2) = 1 :=
  ol_pow_two_mul p b hord

/-- b ≠ 0 в поле ZMod p: из orderOf b = T ≥ 1 (иначе 0^T = 0 ≠ 1 = b^T). -/
lemma ol_b_ne_zero (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : (b : ZMod p) ≠ 0 := by
  have hpowT : (b : ZMod p) ^ ((p - 1) / 2) = 1 := ol_pow_two_mul p b hord
  have hTpos : 0 < (p - 1) / 2 := ol_T_pos p hp
  intro hb0
  have h01 : (0 : ZMod p) = 1 := by
    have h0pow : (0 : ZMod p) ^ ((p - 1) / 2) = 1 := by simpa [hb0] using hpowT
    rw [zero_pow (ne_of_gt hTpos)] at h0pow
    exact h0pow
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact one_ne_zero h01.symm

/-- Редукция показателя по модулю полупериода: b^T = 1 ⟹ b^e = b^(e % T)
(запись e = (e/T)·T + e%T, pow_add + pow_mul). -/
lemma ol_bpow_eq_pow_mod (p b e : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (b : ZMod p) ^ e = (b : ZMod p) ^ (e % ((p - 1) / 2)) := by
  have hpowT : (b : ZMod p) ^ ((p - 1) / 2) = 1 := ol_pow_two_mul p b hord
  calc
    (b : ZMod p) ^ e
        = (b : ZMod p) ^ (((p - 1) / 2) * (e / ((p - 1) / 2)) + e % ((p - 1) / 2)) := by
            congr 1
            calc
              e = e % ((p - 1) / 2) + ((p - 1) / 2) * (e / ((p - 1) / 2)) :=
                (Nat.mod_add_div e ((p - 1) / 2)).symm
              _ = ((p - 1) / 2) * (e / ((p - 1) / 2)) + e % ((p - 1) / 2) := by
                rw [Nat.add_comm]
    _ = ((b : ZMod p) ^ ((p - 1) / 2)) ^ (e / ((p - 1) / 2))
        * (b : ZMod p) ^ (e % ((p - 1) / 2)) := by
            rw [pow_add, pow_mul]
    _ = (b : ZMod p) ^ (e % ((p - 1) / 2)) := by
            rw [hpowT]
            simp

-- ============================================================
-- 2. КВАДРАТИЧНЫЕ ВЫЧЕТЫ: χ(a) = 1 ⟺ IsSquare a (критерий Эйлера
--    в форме mathlib legendreSym.eq_one_iff)
-- ============================================================

/-- (a/p) = 1 ⟺ a — квадратичный вычет по модулю p (a ≢ 0 mod p).
[прямое использование legendreSym.eq_one_iff из
Mathlib.NumberTheory.LegendreSymbol.Basic, rc=0] -/
theorem ol_quad_res_iff (p : ℕ) [Fact p.Prime] {a : ℤ} (ha0 : (a : ZMod p) ≠ 0) :
    legendreSym p a = 1 ↔ IsSquare (a : ZMod p) :=
  legendreSym.eq_one_iff (p := p) (a := a) ha0

/-- Критерий Эйлера для half-reptend: b^((p−1)/2) = 1 (порядок b равен
(p−1)/2) ⟹ b ∈ QR: в поле F_p корни X^((p−1)/2)−1 суть квадраты
(mathlib: FiniteField.isSquare_iff: IsSquare a ↔ a^(card F/2) = 1). -/
theorem ol_b_isSquare (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : IsSquare (b : ZMod p) := by
  have hb0 := ol_b_ne_zero p b hp hord
  have hpow : (b : ZMod p) ^ ((p - 1) / 2) = 1 := ol_pow_two_mul p b hord
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  refine (FiniteField.isSquare_iff (F := ZMod p) hF (a := (b : ZMod p)) hb0).mpr ?_
  rw [ZMod.card p, ol_T_eq_half p hp]
  exact hpow

/-- Степени квадрата — квадраты: IsSquare a ⟹ IsSquare (a^t) (a = x² ⟹
a^t = (x^t)²; mul_pow). -/
lemma ol_pow_of_isSquare {p : ℕ} {a : ZMod p} (ha : IsSquare a) (t : ℕ) :
    IsSquare (a ^ t) := by
  rcases ha with ⟨x, hx⟩
  refine ⟨x ^ t, ?_⟩
  rw [hx, mul_pow]

/-- ⟨b⟩ ⊆ QR: каждая степень b^t — квадрат (b сам квадрат: критерий
Эйлера ol_b_isSquare, степени квадратов — квадраты: ol_pow_of_isSquare). -/
theorem ol_subgroup_sq (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (t : ℕ) :
    IsSquare ((b : ZMod p) ^ t) :=
  ol_pow_of_isSquare (ol_b_isSquare p b hp hord) t

-- ============================================================
-- 3. ПОДГРУППА ИНДЕКСА 2: ⟨u⟩ ⊴ (ZMod p)ˣ, u = b как единица
-- ============================================================

/-- Порядок единицы u = mk0 b равен порядку элемента b:
orderOf_injective по инъективному гомоморфизму Units.coeHom. -/
lemma ol_orderOf_units (p b : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0) :
    orderOf (Units.mk0 (b : ZMod p) hb0) = orderOf (b : ZMod p) := by
  have h1 := (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective
    (Units.mk0 (b : ZMod p) hb0)).symm
  simpa using h1

/-- Индекс подгруппы, порождённой единицей u = b, равен 2:
|(ZMod p)ˣ| = p−1 (ZMod.card_units), |⟨u⟩| = orderOf u = T = (p−1)/2
(Fintype.card_zpowers), и card_mul_index: T·index = p−1 = 2T. -/
private lemma ol_zpowers_index_two (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (Subgroup.zpowers (Units.mk0 (b : ZMod p) (ol_b_ne_zero p b hp hord))).index = 2 := by
  classical
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) (ol_b_ne_zero p b hp hord)
  have hu : orderOf u = (p - 1) / 2 := by
    have h1 := (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective u).symm
    simpa [u] using h1.trans hord
  have hcH : Nat.card (Subgroup.zpowers u) = (p - 1) / 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hu]
  have hcG : Nat.card ((ZMod p)ˣ) = p - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card_units p
  have hcm := Subgroup.card_mul_index (Subgroup.zpowers u)
  have hprod : ((p - 1) / 2) * (Subgroup.zpowers u).index = p - 1 := by
    rw [hcH, hcG] at hcm
    exact hcm
  have h2 : ((p - 1) / 2) * (Subgroup.zpowers u).index = ((p - 1) / 2) * 2 := by
    rw [Nat.mul_comm ((p - 1) / 2) 2]
    exact hprod.trans (ol_T_two_mul p hp)
  exact Nat.mul_left_cancel (ol_T_pos p hp) h2

/-- В подгруппе индекса 2 квадрат любой единицы лежит в подгруппе:
w² ∈ ⟨u⟩ (mathlib: Subgroup.sq_mem_of_index_two). -/
theorem ol_sq_mem_zpowers (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (w : (ZMod p)ˣ) :
    w ^ 2 ∈ Subgroup.zpowers (Units.mk0 (b : ZMod p) (ol_b_ne_zero p b hp hord)) := by
  exact Subgroup.sq_mem_of_index_two (ol_zpowers_index_two p b hp hord) w

/-- Членство в ⟨u⟩ даёт натуральную степень с показателем < T:
w² ∈ ⟨u⟩ ⟹ ∃ t < T, (b : ZMod p)^t = (w : ZMod p)² (u^t = w² в единицах,
переход к val: mem_zpowers_iff_mem_range_orderOf). -/
theorem ol_zpowers_mem_range (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (w : (ZMod p)ˣ)
    (hw : w ^ 2 ∈ Subgroup.zpowers (Units.mk0 (b : ZMod p) (ol_b_ne_zero p b hp hord))) :
    ∃ t < (p - 1) / 2, (b : ZMod p) ^ t = (w : ZMod p) ^ 2 := by
  classical
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) (ol_b_ne_zero p b hp hord)
  have hu : orderOf u = (p - 1) / 2 := by
    have h1 := (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective u).symm
    simpa [u] using h1.trans hord
  have hw' : w ^ 2 ∈ (Finset.range (orderOf u)).image (fun e : ℕ => u ^ e) :=
    (mem_zpowers_iff_mem_range_orderOf (x := u) (y := w ^ 2)).mp (by simpa [u] using hw)
  rcases Finset.mem_image.mp hw' with ⟨t, ht, htu⟩
  refine ⟨t, ?_, ?_⟩
  · have ht' : t < orderOf u := Finset.mem_range.mp ht
    simpa [hu] using ht'
  · have hval := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) htu
    simpa [u] using hval

/-- Всякий ненулевой квадрат лежит в ⟨b⟩: y ≠ 0 ⟹ ∃ t < T, b^t = y²
(единица w = y: w² ∈ ⟨u⟩ (индекс 2) ⟹ b^t = (w : ZMod p)² = y²). -/
theorem ol_square_mem_powers (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (y : ZMod p) (hy : y ≠ 0) :
    ∃ t < (p - 1) / 2, (b : ZMod p) ^ t = y ^ 2 := by
  classical
  let w : (ZMod p)ˣ := Units.mk0 y hy
  have hsq : w ^ 2 ∈ Subgroup.zpowers (Units.mk0 (b : ZMod p) (ol_b_ne_zero p b hp hord)) := by
    simpa [w] using (ol_sq_mem_zpowers p b hp hord w)
  rcases (ol_zpowers_mem_range p b hp hord w hsq) with ⟨t, ht, hval⟩
  refine ⟨t, ht, ?_⟩
  simpa [w] using hval

/-- QR ⊆ ⟨b⟩: IsSquare a и a ≠ 0 ⟹ ∃ t < T, (b : ZMod p)^t = a
(a = y², y ≠ 0, и ol_square_mem_powers). -/
theorem ol_powers_of_isSquare (p b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {a : ZMod p}
    (ha : IsSquare a) (ha0 : a ≠ 0) : ∃ t < (p - 1) / 2, (b : ZMod p) ^ t = a := by
  rcases ha with ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro hyz
    apply ha0
    rw [hy, hyz]
    simp
  rcases (ol_square_mem_powers p b hp hord y hy0) with ⟨t, ht, hval⟩
  refine ⟨t, ht, ?_⟩
  calc
    (b : ZMod p) ^ t = y ^ 2 := hval
    _ = y * y := by rw [pow_two]
    _ = a := hy.symm

-- ============================================================
-- 4. ОРБИТА(1) = ⟨b⟩: n ∈ орбита(1) ⟺ n = b^t (t < T)
-- ============================================================

/-- ТЕОРЕМА F (лемма 1): n ∈ орбита(1) ⟺ n — степень b с показателем
t < T (обе стороны — ∃ s < T, (n·b^s)%p = 1 ⟺ ∃ t < T, n = b^t).
(⇒) n·b^s = 1 ⟹ n = b^{T−s} (s = 0: n = 1 = b^0; s ≥ 1: умножение на
b^{T−s}, b^s·b^{T−s} = b^T = 1). (⇐) n = b^t: s := (T−t)%T, тогда
b^{t+s} = 1, т.е. n·b^s = 1. -/
theorem ol_orbit1_iff_powers (p b n : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (∃ s < (p - 1) / 2, (n * b ^ s) % p = 1)
      ↔ ∃ t < (p - 1) / 2, (n : ZMod p) = (b : ZMod p) ^ t := by
  have hTpos : 0 < (p - 1) / 2 := ol_T_pos p hp
  have hbT : (b : ZMod p) ^ ((p - 1) / 2) = 1 := ol_pow_two_mul p b hord
  have h1ltp : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  constructor
  · -- (⇒) n ∈ орбита(1): (n·b^s)%p = 1 ⟹ n = b^t, t < T
    rintro ⟨s, hslt, hs1⟩
    have hz : (n : ZMod p) * (b : ZMod p) ^ s = 1 := ol_mod_one_eq_zmod p b n s hs1
    by_cases hs0 : s = 0
    · -- s = 0: n·1 = 1 ⟹ n = 1 = b^0
      refine ⟨0, hTpos, ?_⟩
      have hn1 : (n : ZMod p) = 1 := by
        simpa [hs0] using hz
      simpa [hn1]
    · -- s ≥ 1: t := T−s < T и n = b^t (домножили n·b^s = 1 на b^{T−s})
      have hs1' : 1 ≤ s := by omega
      refine ⟨((p - 1) / 2) - s, ?_, ?_⟩
      · omega
      · have hprod : (b : ZMod p) ^ s * (b : ZMod p) ^ (((p - 1) / 2) - s) = 1 := by
          calc
            (b : ZMod p) ^ s * (b : ZMod p) ^ (((p - 1) / 2) - s)
                = (b : ZMod p) ^ (s + (((p - 1) / 2) - s)) := by rw [pow_add]
            _ = (b : ZMod p) ^ ((p - 1) / 2) := by congr 1; omega
            _ = 1 := hbT
        calc
          (n : ZMod p) = (n : ZMod p) * 1 := (mul_one _).symm
          _ = (n : ZMod p) * ((b : ZMod p) ^ s * (b : ZMod p) ^ (((p - 1) / 2) - s)) := by
              rw [← hprod]
          _ = ((n : ZMod p) * (b : ZMod p) ^ s) * (b : ZMod p) ^ (((p - 1) / 2) - s) := by
              rw [mul_assoc]
          _ = 1 * (b : ZMod p) ^ (((p - 1) / 2) - s) := by rw [hz]
          _ = (b : ZMod p) ^ (((p - 1) / 2) - s) := by rw [one_mul]
  · -- (⇐) n = b^t (t < T): s := (T−t)%T даёт n·b^s = b^{t+s} = 1
    rintro ⟨t, htlt, hnt⟩
    let s : ℕ := (((p - 1) / 2) - t) % ((p - 1) / 2)
    have hslt : s < (p - 1) / 2 := by
      dsimp [s]
      exact Nat.mod_lt (((p - 1) / 2) - t) hTpos
    have hsum : (t + s) % ((p - 1) / 2) = 0 := by
      dsimp [s]
      by_cases ht0 : t = 0
      · simp [ht0, Nat.mod_self]
      · have hTt : (((p - 1) / 2) - t) < (p - 1) / 2 := by omega
        have hmod : (((p - 1) / 2) - t) % ((p - 1) / 2) = ((p - 1) / 2) - t :=
          Nat.mod_eq_of_lt hTt
        rw [hmod]
        have hts : t + (((p - 1) / 2) - t) = (p - 1) / 2 := by omega
        rw [hts]
        exact Nat.mod_self ((p - 1) / 2)
    have hb1 : (b : ZMod p) ^ (t + s) = 1 := by
      have hred := ol_bpow_eq_pow_mod p b (t + s) hord
      rw [hsum] at hred
      simpa using hred
    have hz : (n : ZMod p) * (b : ZMod p) ^ s = 1 := by
      calc
        (n : ZMod p) * (b : ZMod p) ^ s = (b : ZMod p) ^ t * (b : ZMod p) ^ s := by
            rw [hnt]
        _ = (b : ZMod p) ^ (t + s) := by rw [pow_add]
        _ = 1 := hb1
    exact ⟨s, hslt, ol_zmod_eq_mod_one p b n s h1ltp hz⟩

-- ============================================================
-- 5. ИТОГ: ТЕОРЕМА F — n ∈ орбита(1) ⟺ (n/p) = 1
-- ============================================================

/-- ТЕОРЕМА F (k = 2, half-reptend): для 1 ≤ n < p
    n ∈ орбита(1) = { (n·b^s)%p = 1 : s < (p−1)/2 }  ⟺  legendreSym p n = 1,
т.е. орбита(1) = {n : (n/p) = 1} = квадратичные вычеты, а вторая орбита
(дополнение) = невычеты: последовательность номеров орбит по n = 1..p−1
есть символ Лежандра (n/p).
Цепочка: ol_orbit1_iff_powers (n ∈ орбита(1) ⟺ n = b^t) +
ol_subgroup_sq/ol_powers_of_isSquare (⟨b⟩ = QR: b ∈ QR по критерию
Эйлера, y² ∈ ⟨b⟩ по индексу 2) + ol_quad_res_iff (n ∈ QR ⟺ (n/p) = 1,
критерий Эйлера legendreSym.eq_one_iff). -/
theorem ol_main (p b n : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hn0 : n ≠ 0) (hn : n < p) :
    (∃ s < (p - 1) / 2, (n * b ^ s) % p = 1) ↔ legendreSym p (n : ℤ) = 1 := by
  have hzn : (n : ZMod p) ≠ 0 := ol_zmod_ne_zero_of_ne_zero_lt p n hn0 hn
  have hznz : ((n : ℤ) : ZMod p) ≠ 0 := by
    exact_mod_cast hzn
  -- транспорт каста: ((n : ℤ) : ZMod p) = (n : ZMod p) (n : ℕ)
  have hcast : (((n : ℤ) : ZMod p)) = (n : ZMod p) :=
    Int.cast_natCast (R := ZMod p) n
  constructor
  · -- (⇒) n ∈ орбита(1) ⟹ n = b^t ⟹ n квадрат (степени b — квадраты)
    --     ⟹ (n/p) = 1
    intro h1
    rcases (ol_orbit1_iff_powers p b n hp hord).mp h1 with ⟨t, ht, hnt⟩
    have hsqn : IsSquare (n : ZMod p) := by
      simpa [hnt] using (ol_subgroup_sq p b hp hord t)
    have hsqnz : IsSquare (((n : ℤ) : ZMod p)) := by
      rw [← hcast] at hsqn
      exact hsqn
    exact (ol_quad_res_iff p hznz).mpr hsqnz
  · -- (⇐) (n/p) = 1 ⟹ n квадрат ⟹ n = b^t (индекс 2: QR ⊆ ⟨b⟩)
    --     ⟹ n ∈ орбита(1)
    intro hχ
    have hsqnz : IsSquare (((n : ℤ) : ZMod p)) := (ol_quad_res_iff p hznz).mp hχ
    have hsqn : IsSquare (n : ZMod p) := by
      rw [hcast] at hsqnz
      exact hsqnz
    have hpows := ol_powers_of_isSquare p b hp hord hsqn hzn
    rcases hpows with ⟨t, ht, hbt⟩
    exact (ol_orbit1_iff_powers p b n hp hord).mpr ⟨t, ht, hbt.symm⟩

/-- Мост «остаток-степень»: r = (b^s)%p (s < T) ⟺ (r : ZMod p) = (b : ZMod p)^s
(при r < p; в обе стороны через каст остатка/значение). -/
lemma ol_residue_eq_pow_iff (p b r : ℕ) [Fact p.Prime] (hr : r < p) :
    (∃ s < (p - 1) / 2, r = (b ^ s) % p) ↔ ∃ s < (p - 1) / 2, (r : ZMod p) = (b : ZMod p) ^ s := by
  constructor
  · rintro ⟨s, hs, hrs⟩
    refine ⟨s, hs, ?_⟩
    calc
      (r : ZMod p) = (((b ^ s) % p : ℕ) : ZMod p) := by rw [hrs]
      _ = (b : ZMod p) ^ s := by
        simpa [ol_zmod_mod_natCast p (b ^ s), Nat.cast_pow]
  · rintro ⟨s, hs, hrs⟩
    refine ⟨s, hs, ?_⟩
    have hme : r % p = (b ^ s) % p := by
      have hc : (r : ZMod p) = (((b ^ s : ℕ) : ZMod p)) := by
        simpa [Nat.cast_pow] using hrs
      exact (ZMod.natCast_eq_natCast_iff' r (b ^ s) p).mp hc
    calc
      r = r % p := (Nat.mod_eq_of_lt hr).symm
      _ = (b ^ s) % p := hme

/-- Следствие (орбитальная форма теоремы F): r ∈ орбита(1) (как остаток
в Finset-орбите ol_orbit p b 1) ⟺ (r/p) = 1, для 1 ≤ r < p. -/
theorem ol_mem_orbit_one_iff_ls (p b r : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hr0 : r ≠ 0) (hr : r < p) :
    r ∈ ol_orbit p b 1 ↔ legendreSym p (r : ℤ) = 1 := by
  rw [ol_mem_orbit_iff]
  simp only [ol_r, one_mul]
  rw [ol_residue_eq_pow_iff p b r hr]
  rw [← ol_orbit1_iff_powers p b r hp hord]
  exact ol_main p b r hp hord hr0 hr

end OrbitLegendre
