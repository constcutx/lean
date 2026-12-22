import Mathlib

-- ============================================================
-- orbit_min_nqr.lean — ТЕОРЕМА 4 (k = 2, half-reptend): ОРБИТА 2
-- НАЧИНАЕТСЯ С МИНИМАЛЬНОГО КВАДРАТИЧНОГО НЕВЫЧЕТА
-- n2 = min {n : (n/P) = -1}
-- (theorems.md разд. II, Теорема 4; задача C2 пула; машина M1;
--  самодостаточный файл: import Mathlib, rc=0, 0 sorry/axiom/admit/unsafe)
--
-- СТРУКТУРА ФАЙЛА (namespace OrbitMinNQR):
--   * секции 1-5: внутренняя копия orbit_legendre.lean - ТЕОРЕМА F
--     (k = 2: n в орбите(1) <-> (n/p) = 1: ol_main /
--     ol_mem_orbit_one_iff_ls) с переименованным namespace
--     OrbitLegendre -> OrbitMinNQR (имена ol_* сохранены дословно;
--     импорт модуля orbit_legendre при `lake env lean` недоступен:
--     LEAN_PATH не содержит каталог проекта, поэтому файлы пула
--     самодостаточны - конвенция машины M1);
--   * секция 6: ТЕОРЕМА 4: мост n не в орбите(1) <-> (n/p) = -1
--     (omn_nqr_iff_not_orbit1, следствие теоремы F) и равенство
--     минимальных числителей n2 = min NQR (omn_n2_iff_minNQR,
--     omn_thm4_of_left);
--   * секция 7: численные свидетели 8/8 (python-таблица: P,
--     минимальная half-база b с orderOf (b : ZMod P) = (P-1)/2,
--     n2 = m = min NQR): (13,4,2) (31,7,3) (43,9,2) (67,4,2)
--     (71,2,7) (83,3,2) (89,5,3) (107,3,2); порядки bases -
--     orderOf-леммы omn_ord_P (orderOf_eq_iff + native_decide).
-- Компиляция: cwd = ath/lean: /home/cc/.elan/bin/lake env lean
-- orbit_min_nqr.lean (rc = 0).
--
-- МАТЕМАТИКА (общая). Пусть p простое, b - основание с ПОЛОВИННЫМ
-- периодом T = (p-1)/2 = orderOf (b : ZMod p) (half-reptend: дробь
-- 1/p имеет период (p-1)/2). Дроби n/p (1 <= n < p) группируются по
-- циклическим сдвигам периода в k = (p-1)/T = 2 орбиты:
--     орбита(1) = { (b^s) % p : s < T } = <b> (подгруппа, порожд. b),
--     орбита(n) = n*<b>;  n в орбите(1) <-> E s < T, (n*b^s) % p = 1.
-- В циклической группе (Z/p)^x подгруппа <b> имеет индекс 2, поэтому
-- (уникальная подгруппа индекса 2) <b> = подгруппа квадратов QR:
--   * <b> subset QR: b - квадрат по критерию Эйлера: b^T = 1 (порядок
--     T), а в поле F_p выполнено a^((p-1)/2) = 1 <-> a квадрат
--     (mathlib: FiniteField.isSquare_iff), откуда b = x^2 и b^t = (x^t)^2;
--   * QR subset <b>: подгруппа H = <u> единиц u = b (порядок T) имеет
--     индекс 2 в (ZMod p)^x (|(ZMod p)^x| = p-1 = 2T; mathlib:
--     Subgroup.card_mul_index, ZMod.card_units), и
--     Subgroup.sq_mem_of_index_two даёт w^2 в H для каждой единицы w,
--     т.е. y^2 = b^t (t < T) для любого y != 0.
-- Итог (ol_main, ТЕОРЕМА F): для 1 <= n < p
--     n в орбите(1)  <->  (n/p) = 1   (legendreSym p n = 1),
-- т.е. последовательность номеров орбит по n = 1..p-1 есть символ
-- Лежандра (численно проверено 633/633, fullreptend_stats /
-- halfperiod_report).
--
-- ТЕОРЕМА 4 (формализована в секции 6): орбиты нумеруются
-- минимальными числителями: n1 = 1 лежит в орбите(1), а
--     n2 = min { n : 1 <= n < p, n не в орбите(1) }   (omn_orbit2Cand)
-- - минимальный числитель орбиты 2. По теореме F орбита(1) = QR и
-- (n/p) = -1 <-> not IsSquare n (legendreSym.eq_neg_one_iff), поэтому
--     n не в орбите(1)  <->  (n/p) = -1       (omn_nqr_iff_not_orbit1),
-- откуда n2 = min NQR = min { n : (n/p) = -1 } (omn_n2_iff_minNQR):
-- орбита 2 начинается с минимального квадратичного невычета.
-- ============================================================

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace OrbitMinNQR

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


-- ============================================================
-- 6. ТЕОРЕМА 4 (k = 2, half-reptend): ОРБИТА 2 НАЧИНАЕТСЯ С
--    МИНИМАЛЬНОГО КВАДРАТИЧНОГО НЕВЫЧЕТА: n2 = min {n : (n/P) = -1}
--    (theorems.md разд. II, Теорема 4; машина M1; использует теорему F
--    из секций 1-5 (ol_main / ol_mem_orbit_one_iff_ls - внутренний слой
--    OrbitLegendre с переименованным namespace OrbitMinNQR; файл
--    самодостаточен: import Mathlib, rc=0)
--
-- МАТЕМАТИКА. half-reptend: p простое, orderOf (b : ZMod p) = (p-1)/2 =: T;
-- орбита(1) = { (b^s) % p : s < T } содержит 1; орбита 2 - вторая по
-- порядку n = 1..p-1; ее минимальный числитель
--     n2 = min { n : 1 <= n < p, n не в орбите(1) }   (omn_orbit2Cand)
-- (орбиты нумеруются минимальными числителями: n1 = 1 лежит в орбите(1)).
-- По теореме F орбита(1) = QR = {n : (n/p) = 1} (ol_mem_orbit_one_iff_ls),
-- и из (n/p) = 1 <-> IsSquare n (ol_quad_res_iff) и (n/p) = -1 <->
-- not IsSquare n (legendreSym.eq_neg_one_iff) получаем мост
--     n не в орбите(1)  <->  (n/p) = -1               (omn_nqr_iff_not_orbit1),
-- откуда n2 = min NQR (omn_n2_iff_minNQR) - дословно Теорема 4.
-- Численно проверено 8/8 (python, минимальные half-базы b; n2 = min NQR):
--   P =  13 (b =  4): n2 = 2     P =  31 (b =  7): n2 = 3
--   P =  43 (b =  9): n2 = 2     P =  67 (b =  4): n2 = 2
--   P =  71 (b =  2): n2 = 7     P =  83 (b =  3): n2 = 2
--   P =  89 (b =  5): n2 = 3     P = 107 (b =  3): n2 = 2
-- (для P = 13 и P = 31 half-базой является и b = 10: ord_13(10) = 6,
-- ord_31(10) = 15; ниже выбраны минимальные базы python-таблицы.)
-- ============================================================

/-- Множество кандидатов во вторую орбиту (дополнение орбиты 1 внутри
[1, p-1]): { n : 1 <= n < p, n не в орбите(1) }. -/
def omn_orbit2Cand (p b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun n => n ∉ ol_orbit p b 1)

/-- Множество квадратичных невычетов (по символу Лежандра):
{ n : 1 <= n < p, (n/p) = -1 }. -/
def omn_nqrSet (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun n => legendreSym p (n : ℤ) = -1)

/-- Минимальный числитель орбиты 2: n2 = min { n : n не в орбите(1) }.
(непустота - гипотеза hne; для half-reptend она всегда выполнена:
|орбита(1)| = T < p-1; в свидетелях предъявляется явным элементом). -/
def omn_n2 (p b : ℕ) (hne : (omn_orbit2Cand p b).Nonempty) : ℕ :=
  (omn_orbit2Cand p b).min' hne

/-- Минимальный квадратичный невычет: min { n : (n/p) = -1 }. -/
def omn_minNQR (p : ℕ) [Fact p.Prime] (hne : (omn_nqrSet p).Nonempty) : ℕ :=
  (omn_nqrSet p).min' hne

/-- Членство в Icc 1 (p-1) <-> 1 <= n и n < p (при 0 < p). -/
lemma omn_mem_Icc (p n : ℕ) (hp : 0 < p) :
    n ∈ Finset.Icc 1 (p - 1) ↔ 1 ≤ n ∧ n < p := by
  rw [Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨h.1, by omega⟩
  · intro h
    exact ⟨h.1, by omega⟩

/-- МОСТ для -1 (следствие теоремы F): n не в орбите(1) <-> (n/p) = -1
при 1 <= n < p. (=>) n не в орбите(1): если бы n был квадратом, то
(n/p) = 1 (ol_quad_res_iff) и n в орбите(1) (ol_mem_orbit_one_iff_ls) -
противоречие; not IsSquare n дает (n/p) = -1
(legendreSym.eq_neg_one_iff). (<=) (n/p) = -1 /= 1: по теореме F
n не в орбите(1). -/
theorem omn_nqr_iff_not_orbit1 (p b n : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (hnmem : n ∈ Finset.Icc 1 (p - 1)) :
    n ∉ ol_orbit p b 1 ↔ legendreSym p (n : ℤ) = -1 := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnmem).1
  have hnp : n < p := by
    have hle : n ≤ p - 1 := (Finset.mem_Icc.mp hnmem).2
    have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
    omega
  have hn0 : n ≠ 0 := by omega
  constructor
  · intro hnot
    rw [legendreSym.eq_neg_one_iff (p := p) (a := (n : ℤ))]
    intro hsq
    have hzn : (n : ZMod p) ≠ 0 := ol_zmod_ne_zero_of_ne_zero_lt p n hn0 hnp
    have hznz : ((n : ℤ) : ZMod p) ≠ 0 := by
      exact_mod_cast hzn
    have hls1 : legendreSym p (n : ℤ) = 1 := (ol_quad_res_iff p hznz).mpr hsq
    have hmem : n ∈ ol_orbit p b 1 :=
      (ol_mem_orbit_one_iff_ls p b n hp hord hn0 hnp).mpr hls1
    exact hnot hmem
  · intro hls hmem
    have hls1 : legendreSym p (n : ℤ) = 1 :=
      (ol_mem_orbit_one_iff_ls p b n hp hord hn0 hnp).mp hmem
    rw [hls1] at hls
    norm_num at hls

/-- ТЕОРЕМА 4 (форма с минимальностью): m - минимальный числитель
орбиты 2 (m не в орбите(1) и нет меньших n не в орбите(1)) ТОГДА И ТОЛЬКО
ТОГДА, когда m - минимальный квадратичный невычет ((m/p) = -1 и нет
меньших n >= 1 с (n/p) = -1). Равенство n2 = min NQR переносится с
орбитального языка на символ Лежандра мостом omn_nqr_iff_not_orbit1. -/
theorem omn_n2_iff_minNQR (p b m : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hmem : m ∈ Finset.Icc 1 (p - 1)) :
    (m ∉ ol_orbit p b 1 ∧
        ∀ n ∈ Finset.Icc 1 (p - 1), n ∉ ol_orbit p b 1 → m ≤ n)
      ↔ (legendreSym p (m : ℤ) = -1 ∧
        ∀ n ∈ Finset.Icc 1 (p - 1), legendreSym p (n : ℤ) = -1 → m ≤ n) := by
  constructor
  · rintro ⟨hmn2, hmin⟩
    constructor
    · exact (omn_nqr_iff_not_orbit1 p b m hp hord hmem).mp hmn2
    · intro n hnmem hls
      exact hmin n hnmem ((omn_nqr_iff_not_orbit1 p b n hp hord hnmem).mpr hls)
  · rintro ⟨hlsm, hmin⟩
    constructor
    · exact (omn_nqr_iff_not_orbit1 p b m hp hord hmem).mpr hlsm
    · intro n hnmem hnot
      exact hmin n hnmem ((omn_nqr_iff_not_orbit1 p b n hp hord hnmem).mp hnot)

/-- Направление «орбита => символ» теоремы 4: если m - минимальный
числитель орбиты 2 (левая часть), то m - минимальный квадратичный
невычет: (m/p) = -1 и все меньшие n (1 <= n < m) - вычеты. -/
theorem omn_thm4_of_left (p b m : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hmem : m ∈ Finset.Icc 1 (p - 1))
    (hl : m ∉ ol_orbit p b 1 ∧
        ∀ n ∈ Finset.Icc 1 (p - 1), n ∉ ol_orbit p b 1 → m ≤ n) :
    legendreSym p (m : ℤ) = -1 ∧
      ∀ n ∈ Finset.Icc 1 (p - 1), legendreSym p (n : ℤ) = -1 → m ≤ n :=
  (omn_n2_iff_minNQR p b m hp hord hmem).mp hl

/-- min' = m: из m ∈ s и минимальности m в s (Finset.min'_eq_iff). -/
lemma omn_min'_eq (s : Finset ℕ) (hne : s.Nonempty) (m : ℕ)
    (hmem : m ∈ s) (hmin : ∀ n ∈ s, m ≤ n) : s.min' hne = m :=
  (Finset.min'_eq_iff s hne m).mpr ⟨hmem, hmin⟩

-- ============================================================
-- 7. ЧИСЛЕННЫЕ СВИДЕТЕЛИ ТЕОРЕМЫ 4 (8/8; python-таблица: минимальная
--    half-база b: orderOf (b : ZMod P) = (P-1)/2; n2 = m = min NQR)
-- ============================================================
instance omn_prime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance omn_prime31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
instance omn_prime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance omn_prime67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩
instance omn_prime71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
instance omn_prime83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩
instance omn_prime89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩
instance omn_prime107 : Fact (Nat.Prime 107) := ⟨by norm_num⟩

/-- Минимальность порядка: если x^k = 1 возможно только при k = 0
среди k < T, то нет циклов x^k = 1 с k < T, 0 < k. -/
private lemma omn_no_cycle {G : Type} [Monoid G] (x : G) (T : ℕ)
    (hf : ∀ k : ℕ, k < T → x ^ k = 1 → k = 0) :
    ∀ k : ℕ, k < T → 0 < k → x ^ k ≠ 1 := by
  intro k hklt hkpos hk1
  have hk0 : k = 0 := hf k hklt hk1
  omega
/-- orderOf (b : ZMod p) = (p-1)/2: 4 - half-база по модулю 13
(orderOf_eq_iff: (4:ZMod 13)^6 = 1; циклов k < 6 нет: фильтр
(range 6) по x^k = 1 равен {0}). -/
private lemma omn_ord_13 : orderOf (4 : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (x := (4 : ZMod 13)) (n := 6) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (4 : ZMod 13) 6 (by
      intro k hklt hk1
      have hf : (Finset.range 6).filter (fun k => (4 : ZMod 13) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 6).filter (fun k => (4 : ZMod 13) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=13, b=4): орбитальная левая часть теоремы 4:
2 не в орбите(1) и минимален среди таких: n2 = 2. -/
theorem omn_left_13 : 2 ∉ ol_orbit 13 4 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (13 - 1) → n ∉ ol_orbit 13 4 1 → 2 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=13, b=4): n2 = 2 - минимальный квадратичный
невычет: (2/13) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_13 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w13 : legendreSym 13 (2 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (13 - 1) → legendreSym 13 (n : ℤ) = -1 → 2 ≤ n) := by
  exact omn_thm4_of_left (p := 13) (b := 4) (m := 2) (by norm_num : 13 ≠ 2)
    omn_ord_13 (by decide) omn_left_13

/-- (P=13, b=4): вторая орбита (класс минимального числителя 2) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 2; n2 = 2
(вычислительная проверка: native_decide). -/
theorem omn_eq_13 : ol_orbit 13 4 2 = omn_nqrSet 13 ∧
    (omn_orbit2Cand 13 4).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    (omn_nqrSet 13).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    omn_n2 13 4 (by exact ⟨2, by native_decide⟩) = 2 := by
  native_decide
/-- orderOf (b : ZMod p) = (p-1)/2: 7 - half-база по модулю 31
(orderOf_eq_iff: (7:ZMod 31)^15 = 1; циклов k < 15 нет: фильтр
(range 15) по x^k = 1 равен {0}). -/
private lemma omn_ord_31 : orderOf (7 : ZMod 31) = 15 := by
  rw [orderOf_eq_iff (x := (7 : ZMod 31)) (n := 15) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (7 : ZMod 31) 15 (by
      intro k hklt hk1
      have hf : (Finset.range 15).filter (fun k => (7 : ZMod 31) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 15).filter (fun k => (7 : ZMod 31) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=31, b=7): орбитальная левая часть теоремы 4:
3 не в орбите(1) и минимален среди таких: n2 = 3. -/
theorem omn_left_31 : 3 ∉ ol_orbit 31 7 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (31 - 1) → n ∉ ol_orbit 31 7 1 → 3 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=31, b=7): n2 = 3 - минимальный квадратичный
невычет: (3/31) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_31 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w31 : legendreSym 31 (3 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (31 - 1) → legendreSym 31 (n : ℤ) = -1 → 3 ≤ n) := by
  exact omn_thm4_of_left (p := 31) (b := 7) (m := 3) (by norm_num : 31 ≠ 2)
    omn_ord_31 (by decide) omn_left_31

/-- (P=31, b=7): вторая орбита (класс минимального числителя 3) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 3; n2 = 3
(вычислительная проверка: native_decide). -/
theorem omn_eq_31 : ol_orbit 31 7 3 = omn_nqrSet 31 ∧
    (omn_orbit2Cand 31 7).min' (by exact ⟨3, by native_decide⟩) = 3 ∧
    (omn_nqrSet 31).min' (by exact ⟨3, by native_decide⟩) = 3 ∧
    omn_n2 31 7 (by exact ⟨3, by native_decide⟩) = 3 := by
  native_decide
/-- orderOf (b : ZMod p) = (p-1)/2: 9 - half-база по модулю 43
(orderOf_eq_iff: (9:ZMod 43)^21 = 1; циклов k < 21 нет: фильтр
(range 21) по x^k = 1 равен {0}). -/
private lemma omn_ord_43 : orderOf (9 : ZMod 43) = 21 := by
  rw [orderOf_eq_iff (x := (9 : ZMod 43)) (n := 21) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (9 : ZMod 43) 21 (by
      intro k hklt hk1
      have hf : (Finset.range 21).filter (fun k => (9 : ZMod 43) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 21).filter (fun k => (9 : ZMod 43) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=43, b=9): орбитальная левая часть теоремы 4:
2 не в орбите(1) и минимален среди таких: n2 = 2. -/
theorem omn_left_43 : 2 ∉ ol_orbit 43 9 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (43 - 1) → n ∉ ol_orbit 43 9 1 → 2 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=43, b=9): n2 = 2 - минимальный квадратичный
невычет: (2/43) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_43 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w43 : legendreSym 43 (2 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (43 - 1) → legendreSym 43 (n : ℤ) = -1 → 2 ≤ n) := by
  exact omn_thm4_of_left (p := 43) (b := 9) (m := 2) (by norm_num : 43 ≠ 2)
    omn_ord_43 (by decide) omn_left_43

/-- (P=43, b=9): вторая орбита (класс минимального числителя 2) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 2; n2 = 2
(вычислительная проверка: native_decide). -/
theorem omn_eq_43 : ol_orbit 43 9 2 = omn_nqrSet 43 ∧
    (omn_orbit2Cand 43 9).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    (omn_nqrSet 43).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    omn_n2 43 9 (by exact ⟨2, by native_decide⟩) = 2 := by
  native_decide
/-- orderOf (b : ZMod p) = (p-1)/2: 4 - half-база по модулю 67
(orderOf_eq_iff: (4:ZMod 67)^33 = 1; циклов k < 33 нет: фильтр
(range 33) по x^k = 1 равен {0}). -/
private lemma omn_ord_67 : orderOf (4 : ZMod 67) = 33 := by
  rw [orderOf_eq_iff (x := (4 : ZMod 67)) (n := 33) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (4 : ZMod 67) 33 (by
      intro k hklt hk1
      have hf : (Finset.range 33).filter (fun k => (4 : ZMod 67) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 33).filter (fun k => (4 : ZMod 67) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=67, b=4): орбитальная левая часть теоремы 4:
2 не в орбите(1) и минимален среди таких: n2 = 2. -/
theorem omn_left_67 : 2 ∉ ol_orbit 67 4 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (67 - 1) → n ∉ ol_orbit 67 4 1 → 2 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=67, b=4): n2 = 2 - минимальный квадратичный
невычет: (2/67) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_67 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w67 : legendreSym 67 (2 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (67 - 1) → legendreSym 67 (n : ℤ) = -1 → 2 ≤ n) := by
  exact omn_thm4_of_left (p := 67) (b := 4) (m := 2) (by norm_num : 67 ≠ 2)
    omn_ord_67 (by decide) omn_left_67

/-- (P=67, b=4): вторая орбита (класс минимального числителя 2) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 2; n2 = 2
(вычислительная проверка: native_decide). -/
theorem omn_eq_67 : ol_orbit 67 4 2 = omn_nqrSet 67 ∧
    (omn_orbit2Cand 67 4).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    (omn_nqrSet 67).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    omn_n2 67 4 (by exact ⟨2, by native_decide⟩) = 2 := by
  native_decide
/-- orderOf (b : ZMod p) = (p-1)/2: 2 - half-база по модулю 71
(orderOf_eq_iff: (2:ZMod 71)^35 = 1; циклов k < 35 нет: фильтр
(range 35) по x^k = 1 равен {0}). -/
private lemma omn_ord_71 : orderOf (2 : ZMod 71) = 35 := by
  rw [orderOf_eq_iff (x := (2 : ZMod 71)) (n := 35) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (2 : ZMod 71) 35 (by
      intro k hklt hk1
      have hf : (Finset.range 35).filter (fun k => (2 : ZMod 71) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 35).filter (fun k => (2 : ZMod 71) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=71, b=2): орбитальная левая часть теоремы 4:
7 не в орбите(1) и минимален среди таких: n2 = 7. -/
theorem omn_left_71 : 7 ∉ ol_orbit 71 2 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (71 - 1) → n ∉ ol_orbit 71 2 1 → 7 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=71, b=2): n2 = 7 - минимальный квадратичный
невычет: (7/71) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_71 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w71 : legendreSym 71 (7 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (71 - 1) → legendreSym 71 (n : ℤ) = -1 → 7 ≤ n) := by
  exact omn_thm4_of_left (p := 71) (b := 2) (m := 7) (by norm_num : 71 ≠ 2)
    omn_ord_71 (by decide) omn_left_71

/-- (P=71, b=2): вторая орбита (класс минимального числителя 7) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 7; n2 = 7
(вычислительная проверка: native_decide). -/
theorem omn_eq_71 : ol_orbit 71 2 7 = omn_nqrSet 71 ∧
    (omn_orbit2Cand 71 2).min' (by exact ⟨7, by native_decide⟩) = 7 ∧
    (omn_nqrSet 71).min' (by exact ⟨7, by native_decide⟩) = 7 ∧
    omn_n2 71 2 (by exact ⟨7, by native_decide⟩) = 7 := by
  native_decide
/-- orderOf (b : ZMod p) = (p-1)/2: 3 - half-база по модулю 83
(orderOf_eq_iff: (3:ZMod 83)^41 = 1; циклов k < 41 нет: фильтр
(range 41) по x^k = 1 равен {0}). -/
private lemma omn_ord_83 : orderOf (3 : ZMod 83) = 41 := by
  rw [orderOf_eq_iff (x := (3 : ZMod 83)) (n := 41) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (3 : ZMod 83) 41 (by
      intro k hklt hk1
      have hf : (Finset.range 41).filter (fun k => (3 : ZMod 83) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 41).filter (fun k => (3 : ZMod 83) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=83, b=3): орбитальная левая часть теоремы 4:
2 не в орбите(1) и минимален среди таких: n2 = 2. -/
theorem omn_left_83 : 2 ∉ ol_orbit 83 3 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (83 - 1) → n ∉ ol_orbit 83 3 1 → 2 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=83, b=3): n2 = 2 - минимальный квадратичный
невычет: (2/83) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_83 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w83 : legendreSym 83 (2 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (83 - 1) → legendreSym 83 (n : ℤ) = -1 → 2 ≤ n) := by
  exact omn_thm4_of_left (p := 83) (b := 3) (m := 2) (by norm_num : 83 ≠ 2)
    omn_ord_83 (by decide) omn_left_83

/-- (P=83, b=3): вторая орбита (класс минимального числителя 2) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 2; n2 = 2
(вычислительная проверка: native_decide). -/
theorem omn_eq_83 : ol_orbit 83 3 2 = omn_nqrSet 83 ∧
    (omn_orbit2Cand 83 3).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    (omn_nqrSet 83).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    omn_n2 83 3 (by exact ⟨2, by native_decide⟩) = 2 := by
  native_decide
/-- orderOf (b : ZMod p) = (p-1)/2: 5 - half-база по модулю 89
(orderOf_eq_iff: (5:ZMod 89)^44 = 1; циклов k < 44 нет: фильтр
(range 44) по x^k = 1 равен {0}). -/
private lemma omn_ord_89 : orderOf (5 : ZMod 89) = 44 := by
  rw [orderOf_eq_iff (x := (5 : ZMod 89)) (n := 44) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (5 : ZMod 89) 44 (by
      intro k hklt hk1
      have hf : (Finset.range 44).filter (fun k => (5 : ZMod 89) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 44).filter (fun k => (5 : ZMod 89) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=89, b=5): орбитальная левая часть теоремы 4:
3 не в орбите(1) и минимален среди таких: n2 = 3. -/
theorem omn_left_89 : 3 ∉ ol_orbit 89 5 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (89 - 1) → n ∉ ol_orbit 89 5 1 → 3 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=89, b=5): n2 = 3 - минимальный квадратичный
невычет: (3/89) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_89 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w89 : legendreSym 89 (3 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (89 - 1) → legendreSym 89 (n : ℤ) = -1 → 3 ≤ n) := by
  exact omn_thm4_of_left (p := 89) (b := 5) (m := 3) (by norm_num : 89 ≠ 2)
    omn_ord_89 (by decide) omn_left_89

/-- (P=89, b=5): вторая орбита (класс минимального числителя 3) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 3; n2 = 3
(вычислительная проверка: native_decide). -/
theorem omn_eq_89 : ol_orbit 89 5 3 = omn_nqrSet 89 ∧
    (omn_orbit2Cand 89 5).min' (by exact ⟨3, by native_decide⟩) = 3 ∧
    (omn_nqrSet 89).min' (by exact ⟨3, by native_decide⟩) = 3 ∧
    omn_n2 89 5 (by exact ⟨3, by native_decide⟩) = 3 := by
  native_decide
/-- orderOf (b : ZMod p) = (p-1)/2: 3 - half-база по модулю 107
(orderOf_eq_iff: (3:ZMod 107)^53 = 1; циклов k < 53 нет: фильтр
(range 53) по x^k = 1 равен {0}). -/
private lemma omn_ord_107 : orderOf (3 : ZMod 107) = 53 := by
  rw [orderOf_eq_iff (x := (3 : ZMod 107)) (n := 53) (by norm_num)]
  constructor
  · native_decide
  · exact omn_no_cycle (3 : ZMod 107) 53 (by
      intro k hklt hk1
      have hf : (Finset.range 53).filter (fun k => (3 : ZMod 107) ^ k = 1) = {0} := by
        native_decide
      have hkf : k ∈ (Finset.range 53).filter (fun k => (3 : ZMod 107) ^ k = 1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
      rw [hf] at hkf
      simpa using hkf)
/-- Свидетель (P=107, b=3): орбитальная левая часть теоремы 4:
2 не в орбите(1) и минимален среди таких: n2 = 2. -/
theorem omn_left_107 : 2 ∉ ol_orbit 107 3 1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (107 - 1) → n ∉ ol_orbit 107 3 1 → 2 ≤ n) := by
  native_decide

/-- Теорема 4 для (P=107, b=3): n2 = 2 - минимальный квадратичный
невычет: (2/107) = -1 и все меньшие n >= 1 - вычеты. Вывод из
орбитального факта omn_left_107 через omn_thm4_of_left (символ Лежандра
в доказательстве не вычисляется - приходит из теоремы F). -/
theorem omn_w107 : legendreSym 107 (2 : ℤ) = -1 ∧
    (∀ n : ℕ, n ∈ Finset.Icc 1 (107 - 1) → legendreSym 107 (n : ℤ) = -1 → 2 ≤ n) := by
  exact omn_thm4_of_left (p := 107) (b := 3) (m := 2) (by norm_num : 107 ≠ 2)
    omn_ord_107 (by decide) omn_left_107

/-- (P=107, b=3): вторая орбита (класс минимального числителя 2) =
NQR-множество; min(кандидаты в орбиту 2) = min NQR = 2; n2 = 2
(вычислительная проверка: native_decide). -/
theorem omn_eq_107 : ol_orbit 107 3 2 = omn_nqrSet 107 ∧
    (omn_orbit2Cand 107 3).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    (omn_nqrSet 107).min' (by exact ⟨2, by native_decide⟩) = 2 ∧
    omn_n2 107 3 (by exact ⟨2, by native_decide⟩) = 2 := by
  native_decide
end OrbitMinNQR
