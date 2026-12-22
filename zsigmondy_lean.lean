import Mathlib.NumberTheory.Fermat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

set_option linter.style.haveILetI false

-- ============================================================
-- zsigmondy_lean.lean — ЗИГМОНДИ / ПРИМИТИВНЫЕ ДЕЛИТЕЛИ / СОФИ-ЖЕРМЕН / KAPREKAR
-- (namespace ZsigLean; машина M2, 08.09.2026; mathlib @5aedf732)
--
-- ФОРМУЛИРОВКИ ПОЛЬЗОВАТЕЛЯ (ath/docs/theorems.md; «не формализованы» —
-- см. theorems.md разд. XI и LEAN_STATUS.md):
--
-- §VI (Гнёзда Φ_T(b): компаньоны):
--   «**Теорема Зигмонди (Л).** Для a=10, n=T≥4 существует примитивный простой
--    делитель q числа 10^T−1 (ord_q(10)=T); исключения Зигмонди не наступают.
--    q ≡ 1 (mod T).»
--   «Следствие (компаньон существует): если P — full reptend и не Виферих
--    (10^T ≢ 1 mod P²), то Φ_T(10)/P > 1 и есть простой компаньон Q ≠ P с
--    ord_Q(10)=T.»
--   «**Структура компаньонов (Д + Ч).** Каждый примитивный делитель Φ_T(10)
--    имеет вид Q = 1 + m·T, причём m = k_Q — номер рептенда Q ((Q−1)/T). …»
--   (общая теорема Зигмонди: для gcd(a,b)=1, a>b≥1, n≥2 число a^n−b^n имеет
--    примитивный простой делитель, кроме исключений (n,a,b)=(6,2,1) и n=2 с
--    a+b = степень двойки; в mathlib ОТСУТСТВУЕТ — см. #check-отчёт в конце)
--
-- §VII (Пары «Софи-Жермен для примитивных корней»):
--   «**Определение.** Пара (P, Q=2P−1): оба простые, ord_P(b)=P−1 (P full),
--    ord_Q(b)=P−1 (Q 2-й рептенд с периодом P−1).»
--   «**Критерий (Ч, все найденные пары).** PQ | b^{(P−1)/2} + 1
--    (b^{(P−1)/2}≡−1 mod P и Q). Из него: (b/P) = −1, (b/Q) = +1.»
--
-- §II Теорема 5 (Kaprekar-характеризация, (Ч)):
--   «C — число Капрекара … ⟺ P | C−1 ⟺ b^{P−1} ≡ 1+P (mod P²) ⟺ частное
--    Ферма q_P(b) ≡ 1 (mod P) (слабое Вифериха). Base 10, P≤233: только P=7.»
--
-- ЧТО ДОКАЗАНО В ЭТОМ ФАЙЛЕ (0 sorry/axiom):
--   §1  мост Nat ↔ ZMod: p | b^e − 1 ⟺ (b : ZMod p)^e = 1 (b ≥ 1);
--   §2  (а) КРИТЕРИЙ ПРИМИТИВНОГО ДЕЛИТЕЛЯ: p | b^T − 1 и ∀ m<T: p ∤ b^m − 1
--       ⟺ orderOf (b : ZMod p) = T  (orderOf_eq_iff_primitive);
--   §3  (б) full reptend ord_p(b) = p−1 ⟹ p — примитивный делитель b^{p−1}−1;
--   §4  (в) следствие Зигмонди-структуры: примитивный делитель q (порядок T)
--       ⟹ T ∣ q−1, т.е. q = 1 + m·T (companion_form; theorems.md §VI);
--   §5  (г) Софи-Жермен: ord_p(b) = p−1 ⟹ b^{(p−1)/2} ≡ −1 (mod p);
--       пара (P, 2P−1): ord_Q(b) = P−1 ⟹ b^{(P−1)/2} ≡ −1 (mod Q);
--       ⟹ КРИТЕРИЙ ПОЛЬЗОВАТЕЛЯ PQ | b^{(P−1)/2} + 1 (sophie_pair_criterion);
--   §8  РАЗБОР ОБРАТНОГО НАПРАВЛЕНИЯ КРИТЕРИЯ (§VII; theorems.md цитата в §8):
--       из b^m ≡ −1 (mod p), m := (P−1)/2: ord_p(b) = (P−1)/k с НЕЧЁТНЫМ
--       k | m (pow_neg_one_order_form / pow_half_neg_one_order_form);
--       полный порядок P−1 ⟺ k = 1 ⟺ ∀ t < m: b^t ≢ −1 (pow_half_neg_one_full_order_iff);
--       НАИВНОЕ ОБРАТНОЕ критерия ЛОЖНО: P=13, b=5 (counterexample_naive_converse);
--       для пары (P, 2P−1): ord_Q(b) | P−1 и b^{(Q−1)/2} = 1 ((b/Q) = +1;
--       sg_criterion_ordQ_dvd_half), b — не-квадрат mod P ((b/P) = −1;
--       not_square_of_pow_half_neg_one); ИТОГ: IsSGPair ⟺ критерий (Ч) ∧
--       «нет полушагов» по обоим модулям (sophie_pair_iff_criterion_no_half).
--   §6  цели пользователя как определения: PrimitivePrimeDivisor10 (Зигмонди
--       для a=10, T), WeakWieferich (Kaprekar/Т.5), IsSGPair (Софи-Жермен);
--   §7  численный свидетель Зигмонди a=10, T=6: q=7 (ord_7(10)=6, 7 | 10^6−1).
-- ============================================================

namespace ZsigLean

-- ============================================================
-- §1. МОСТ Nat ↔ ZMod: делимость b^e − 1 на p ⟺ b^e ≡ 1 (mod p).
-- ============================================================

/-- 1 ≤ b^m для 1 ≤ b (вспомогательный факт: возведение в степень сохраняет ≥ 1). -/
lemma one_le_pow_of_one_le {b m : ℕ} (hb1 : 1 ≤ b) : 1 ≤ b ^ m := by
  exact Nat.succ_le_of_lt (pow_pos (by omega : 0 < b) m)

/-- p ∣ b^e − 1 ⟹ (b : ZMod p)^e = 1 (b^e ≥ 1, чтобы вычитание было настоящим). -/
lemma zmod_pow_eq_one_of_dvd_sub {p b e : ℕ} (hge : 1 ≤ b ^ e)
    (h : p ∣ b ^ e - 1) : (b : ZMod p) ^ e = 1 := by
  have hz : ((b ^ e - 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (b ^ e - 1) p).mpr h
  calc
    (b : ZMod p) ^ e = ((b ^ e : ℕ) : ZMod p) := by rw [← Nat.cast_pow]
    _ = ((b ^ e - 1 + 1 : ℕ) : ZMod p) :=
      congrArg (fun n : ℕ => (n : ZMod p)) (Nat.sub_add_cancel hge).symm
    _ = ((b ^ e - 1 : ℕ) : ZMod p) + 1 := by simp
    _ = 0 + 1 := by rw [hz]
    _ = 1 := by norm_num

/-- (b : ZMod p)^e = 1 ⟹ p ∣ b^e − 1 (для b ≥ 1). -/
lemma dvd_sub_of_pow_eq_one {p b e : ℕ} (hb1 : 1 ≤ b) (h : (b : ZMod p) ^ e = 1) :
    p ∣ b ^ e - 1 := by
  have hge : 1 ≤ b ^ e := one_le_pow_of_one_le (b := b) (m := e) hb1
  have hc : ((b ^ e : ℕ) : ZMod p) = 1 := by
    rw [← Nat.cast_pow] at h
    exact h
  have hz0 : ((b ^ e - 1 : ℕ) : ZMod p) = 0 := by
    refine add_right_cancel (a := ((b ^ e - 1 : ℕ) : ZMod p)) (b := (1 : ZMod p))
      (c := (0 : ZMod p)) ?_
    calc
      ((b ^ e - 1 : ℕ) : ZMod p) + 1 = ((b ^ e - 1 + 1 : ℕ) : ZMod p) := by simp
      _ = ((b ^ e : ℕ) : ZMod p) :=
        congrArg (fun n : ℕ => (n : ZMod p)) (Nat.sub_add_cancel hge)
      _ = 1 := hc
      _ = 0 + 1 := by norm_num
  exact (ZMod.natCast_eq_zero_iff (b ^ e - 1) p).mp hz0

-- ============================================================
-- §2. (а) КРИТЕРИЙ ПРИМИТИВНОГО ДЕЛИТЕЛЯ: «p | b^T−1 ∧ ∀ m<T: p ∤ b^m−1
--      ⟺ orderOf (b : ZMod p) = T». Это формализация понятия «примитивный
--      делитель репьюнита b^T−1» из theorems.md §VI (ord_q(b) = T).
-- ============================================================

/-- p — примитивный (простой) делитель b^T − 1: делит b^T − 1, но не делит
b^m − 1 ни для какого 1 ≤ m < T (т.е. ord_p(b) = T, см. orderOf_eq_iff_primitive). -/
def IsPrimitivePrimeDivisor (p b T : ℕ) : Prop :=
  p ∣ b ^ T - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < T → ¬ p ∣ b ^ m - 1

/-- (а) КРИТЕРИЙ: для b ≥ 1, T ≥ 1:
orderOf (b : ZMod p) = T  ⟺  p — примитивный делитель b^T − 1. -/
theorem orderOf_eq_iff_primitive {p b T : ℕ} (hb1 : 1 ≤ b) (hT : 1 ≤ T) :
    orderOf (b : ZMod p) = T ↔ IsPrimitivePrimeDivisor p b T := by
  constructor
  · intro hord
    constructor
    · have hpowT : (b : ZMod p) ^ T = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one (b : ZMod p)
      exact dvd_sub_of_pow_eq_one (p := p) (b := b) (e := T) hb1 hpowT
    · intro m hm1 hmlt hdiv
      have hpowm : (b : ZMod p) ^ m = 1 :=
        zmod_pow_eq_one_of_dvd_sub (p := p) (b := b) (e := m)
          (one_le_pow_of_one_le (b := b) (m := m) hb1) hdiv
      have hd : orderOf (b : ZMod p) ∣ m := orderOf_dvd_of_pow_eq_one hpowm
      rw [hord] at hd
      have hmle : T ≤ m := Nat.le_of_dvd (by omega : 0 < m) hd
      omega
  · intro hprim
    have hpowT : (b : ZMod p) ^ T = 1 :=
      zmod_pow_eq_one_of_dvd_sub (p := p) (b := b) (e := T)
        (one_le_pow_of_one_le (b := b) (m := T) hb1) hprim.1
    have h1 : orderOf (b : ZMod p) ∣ T := orderOf_dvd_of_pow_eq_one hpowT
    by_cases hlt : orderOf (b : ZMod p) < T
    · let d := orderOf (b : ZMod p)
      have hd1 : 1 ≤ d := by
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos h1 hT
        omega
      have hpowd : (b : ZMod p) ^ d = 1 := by
        dsimp [d]
        exact pow_orderOf_eq_one (b : ZMod p)
      have hdvd : p ∣ b ^ d - 1 :=
        dvd_sub_of_pow_eq_one (p := p) (b := b) (e := d) hb1 hpowd
      exact False.elim ((hprim.2 d hd1 hlt) hdvd)
    · have hge : T ≤ orderOf (b : ZMod p) := le_of_not_gt hlt
      have hle : orderOf (b : ZMod p) ≤ T := Nat.le_of_dvd hT h1
      exact le_antisymm hle hge

/-- направление ⟸ критерия (из примитивности — порядок равен T). -/
theorem orderOf_eq_of_primitive {p b T : ℕ} (hb1 : 1 ≤ b) (hT : 1 ≤ T)
    (hprim : IsPrimitivePrimeDivisor p b T) : orderOf (b : ZMod p) = T :=
  (orderOf_eq_iff_primitive (p := p) (b := b) (T := T) hb1 hT).mpr hprim

/-- направление ⟹ критерия (из порядка T — примитивный делитель). -/
theorem primitive_of_orderOf {p b T : ℕ} (hb1 : 1 ≤ b) (hT : 1 ≤ T)
    (hord : orderOf (b : ZMod p) = T) : IsPrimitivePrimeDivisor p b T :=
  (orderOf_eq_iff_primitive (p := p) (b := b) (T := T) hb1 hT).mp hord

-- ============================================================
-- §3. (б) FULL-REPTEND: ord_p(b) = p−1 ⟹ p — примитивный делитель b^{p−1}−1
--      (тривиальное следствие критерия §2: T = p−1).
-- ============================================================

/-- ZMod-форма (б): ord_p(b) = p−1: b^{p−1} = 1 и b^m ≠ 1 для всех 1 ≤ m < p−1
(степени базы до p−1-й не возвращаются к 1 — «примитивность» на уровне поля). -/
theorem full_reptend_primitive_condition {p b : ℕ} [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) :
    (b : ZMod p) ^ (p - 1) = 1 ∧ ∀ m : ℕ, 1 ≤ m → m < p - 1 → (b : ZMod p) ^ m ≠ 1 := by
  constructor
  · rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod p)
  · intro m hm1 hmlt hpow
    have hd : orderOf (b : ZMod p) ∣ m := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hd
    have hmle : p - 1 ≤ m := Nat.le_of_dvd (by omega : 0 < m) hd
    omega

/-- (б) FULL-REPTEND (theorems.md терминология: T = ord_p(b) = p−1 = период 1/p):
p — примитивный делитель b^{p−1} − 1: p | b^{p−1}−1 и для всех 1 ≤ m < p−1
выполнено p ∤ b^m − 1. -/
theorem primitive_divisor_of_full_reptend {p b : ℕ} [Fact p.Prime] (hb1 : 1 ≤ b)
    (hord : orderOf (b : ZMod p) = p - 1) : IsPrimitivePrimeDivisor p b (p - 1) := by
  have hT : 1 ≤ p - 1 := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  exact (orderOf_eq_iff_primitive (p := p) (b := b) (T := p - 1) hb1 hT).mp hord

-- ============================================================
-- §4. (в) СЛЕДСТВИЕ ЗИГМОНДИ-СТРУКТУРЫ (theorems.md §VI: «q ≡ 1 (mod T)»,
--      «Q = 1 + m·T»): примитивный делитель q числа b^T − 1 имеет порядок T в
--      (ZMod q)ˣ, а порядок элемента делит порядок группы q − 1 (Ферма/Лагранж).
-- ============================================================

/-- порядок элемента делит q − 1: T ∣ q − 1 (из ord_q(b) = T и малой теоремы
Ферма b^{q−1} = 1 в ZMod q). -/
theorem dvd_card_sub_one_of_order {q b T : ℕ} [Fact q.Prime] (hb0 : (b : ZMod q) ≠ 0)
    (hord : orderOf (b : ZMod q) = T) : T ∣ q - 1 := by
  have hfer : (b : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  have hd : orderOf (b : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfer
  simpa [hord] using hd

/-- «Структура компаньонов»: примитивный делитель q числа b^T − 1 имеет вид
q = 1 + m·T (m = k_Q = (q−1)/T — «номер рептенда» в терминологии theorems.md §VI). -/
theorem companion_form {q b T : ℕ} [Fact q.Prime] (hb0 : (b : ZMod q) ≠ 0)
    (hord : orderOf (b : ZMod q) = T) : ∃ m : ℕ, q = 1 + m * T := by
  rcases dvd_card_sub_one_of_order (q := q) (b := b) (T := T) hb0 hord with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  calc
    q = q - 1 + 1 := by
      exact (Nat.sub_add_cancel (Nat.Prime.pos (Fact.out : Nat.Prime q))).symm
    _ = T * m + 1 := by rw [hm]
    _ = 1 + m * T := by rw [Nat.add_comm, Nat.mul_comm]

-- ============================================================
-- §5. (г) СОФИ-ЖЕРМЕН ДЛЯ ПРИМИТИВНЫХ КОРНЕЙ (theorems.md §VII):
--      критерий пользователя «PQ | b^{(P−1)/2} + 1» — направление
--      (ord_P(b)=P−1 ∧ ord_Q(b)=P−1) ⟹ критерий доказано.
-- ============================================================

/-- в поле: x² = 1, x ≠ 1 ⟹ x = −1 (у X²−1 = (X−1)(X+1) только корни ±1). -/
lemma eq_neg_one_of_sq_eq_one {K : Type*} [Field K] {x : K} (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) :
    x = -1 := by
  have hmul : (x - 1) * (x + 1) = 0 := by
    calc
      (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx2]; norm_num
  rcases mul_eq_zero.mp hmul with hz | hp
  · exfalso
    exact hx1 (sub_eq_zero.mp hz)
  · calc
      x = x + 0 := by simp
      _ = x + (1 + -1) := by ring
      _ = (x + 1) + -1 := by rw [add_assoc]
      _ = -1 := by rw [hp]; norm_num

/-- (г1) FULL ⟹ КВАДРАТИЧЕСКИЙ НЕВЫЧЕТ: ord_p(b) = p−1 (p ≠ 2) ⟹
b^((p−1)/2) ≡ −1 (mod p): квадрат x := b^((p−1)/2) равен b^{p−1} = 1 (Ферма),
а x ≠ 1 (иначе порядок делил бы (p−1)/2 < p−1); в поле x = ±1 ⟹ x = −1.
(Ср. theorem_12jj.lean: primitive_root_not_square.) -/
theorem pow_half_eq_neg_one_of_order {p b : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (b : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out) hp
  have h2dvd : 2 ∣ p - 1 := by
    rcases hpodd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  have hbP1 : (b : ZMod p) ^ (p - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod p)
  have hx2 : ((b : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm ((p - 1) / 2) 2, Nat.mul_div_cancel' h2dvd]
    exact hbP1
  have hx1 : (b : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
    intro h
    have hd : orderOf (b : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hd
    have hlt : (p - 1) / 2 < p - 1 := by omega
    have hz : (p - 1) / 2 = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  exact eq_neg_one_of_sq_eq_one hx2 hx1

/-- (г2) ПАРА: Q = 2P−1 простое, ord_Q(b) = P−1 = (Q−1)/2 (Q — 2-й рептенд) ⟹
b^((P−1)/2) ≡ −1 (mod Q): y := b^((P−1)/2), y² = b^{P−1} = 1 (из порядка),
y ≠ 1 (иначе P−1 ∣ (P−1)/2); в поле y = ±1 ⟹ y = −1. -/
theorem pow_half_eq_neg_one_of_sg {P Q b : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (_hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P)
    (hordQ : orderOf (b : ZMod Q) = P - 1) :
    (b : ZMod Q) ^ ((P - 1) / 2) = -1 := by
  haveI : Fact P.Prime := ⟨hP⟩
  haveI : Fact Q.Prime := ⟨hQ⟩
  have hPodd : Odd P := Nat.Prime.odd_of_ne_two hP (by omega : P ≠ 2)
  have h2dvd : 2 ∣ P - 1 := by
    rcases hPodd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  have hbP1 : (b : ZMod Q) ^ (P - 1) = 1 := by
    rw [← hordQ]
    exact pow_orderOf_eq_one (b : ZMod Q)
  have hy2 : ((b : ZMod Q) ^ ((P - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm ((P - 1) / 2) 2, Nat.mul_div_cancel' h2dvd]
    exact hbP1
  have hy1 : (b : ZMod Q) ^ ((P - 1) / 2) ≠ 1 := by
    intro h
    have hd : orderOf (b : ZMod Q) ∣ (P - 1) / 2 := orderOf_dvd_of_pow_eq_one h
    rw [hordQ] at hd
    have hlt : (P - 1) / 2 < P - 1 := by omega
    have hz : (P - 1) / 2 = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  exact eq_neg_one_of_sq_eq_one (K := ZMod Q) hy2 hy1

/-- (г3) КРИТЕРИЙ ПАРЫ СОФИ-ЖЕРМЕН (theorems.md §VII; направление
«порядки полны ⟹ критерий» формализовано): P и Q = 2P−1 простые, 3 ≤ P,
P — full reptend (ord_P(b) = P−1), Q — 2-й рептенд (ord_Q(b) = P−1) ⟹
P·Q ∣ b^((P−1)/2) + 1. -/
theorem sophie_pair_criterion {P Q b : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P)
    (hordP : orderOf (b : ZMod P) = P - 1) (hordQ : orderOf (b : ZMod Q) = P - 1) :
    P * Q ∣ b ^ ((P - 1) / 2) + 1 := by
  haveI : Fact P.Prime := ⟨hP⟩
  haveI : Fact Q.Prime := ⟨hQ⟩
  have hnegP : (b : ZMod P) ^ ((P - 1) / 2) = -1 :=
    pow_half_eq_neg_one_of_order (p := P) (b := b) (by omega : P ≠ 2) hordP
  have hnegQ : (b : ZMod Q) ^ ((P - 1) / 2) = -1 :=
    pow_half_eq_neg_one_of_sg hP hQ hQeq hPge hordQ
  have hdivP : P ∣ b ^ ((P - 1) / 2) + 1 := by
    have hn0 : ((b ^ ((P - 1) / 2) + 1 : ℕ) : ZMod P) = 0 := by
      calc
        ((b ^ ((P - 1) / 2) + 1 : ℕ) : ZMod P) = (b : ZMod P) ^ ((P - 1) / 2) + 1 := by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        _ = 0 := by rw [hnegP]; norm_num
    exact (ZMod.natCast_eq_zero_iff (b ^ ((P - 1) / 2) + 1) P).mp hn0
  have hdivQ : Q ∣ b ^ ((P - 1) / 2) + 1 := by
    have hn0 : ((b ^ ((P - 1) / 2) + 1 : ℕ) : ZMod Q) = 0 := by
      calc
        ((b ^ ((P - 1) / 2) + 1 : ℕ) : ZMod Q) = (b : ZMod Q) ^ ((P - 1) / 2) + 1 := by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        _ = 0 := by rw [hnegQ]; norm_num
    exact (ZMod.natCast_eq_zero_iff (b ^ ((P - 1) / 2) + 1) Q).mp hn0
  have hPneqQ : P ≠ Q := by
    intro hpq
    rw [hpq] at hQeq
    omega
  have hcop : Nat.Coprime P Q := (Nat.coprime_primes hP hQ).mpr hPneqQ
  exact hcop.mul_dvd_of_dvd_of_dvd hdivP hdivQ

-- ============================================================
-- §6. ЦЕЛИ ПОЛЬЗОВАТЕЛЯ КАК ОПРЕДЕЛЕНИЯ (не доказаны — формулировки реестра;
--      полная теорема Зигмонди глубокого уровня, в mathlib отсутствует).
-- ============================================================

/-- Цель (theorems.md §VI «Теорема Зигмонди (Л)»): для a = 10, T ≥ 4 существует
примитивный простой делитель q числа 10^T − 1 (т.е. ord_q(10) = T; по критерию
orderOf_eq_iff_primitive это ровно «q | 10^T−1 ∧ ∀ m<T: q ∤ 10^m−1»);
«исключения Зигмонди не наступают». Следствие q ≡ 1 (mod T) — доказано
(dvd_card_sub_one_of_order / companion_form). -/
def PrimitivePrimeDivisor10 (T : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ 10 ^ T - 1 ∧ orderOf (10 : ZMod q) = T

/-- Цель (theorems.md §II Теорема 5 (Kaprekar), (Ч)): «слабое Вифериха» — частное
Ферма q_p(b) := (b^{p−1}−1)/p удовлетворяет q_p(b) ≡ 1 (mod p), т.е.
b^{p−1} ≡ 1 + p (mod p²). -/
def WeakWieferich (p b : ℕ) : Prop :=
  (b : ZMod (p * p)) ^ (p - 1) = (1 + p : ZMod (p * p))

/-- Определение пары Софи-Жермен для примитивных корней (theorems.md §VII):
(P, Q = 2P−1) — оба простые, P full (ord_P(b) = P−1), Q — 2-й рептенд
(ord_Q(b) = P−1). Критерий PQ | b^{(P−1)/2} + 1 — sophie_pair_criterion. -/
def IsSGPair (P Q b : ℕ) : Prop :=
  P.Prime ∧ Q.Prime ∧ Q = 2 * P - 1 ∧ orderOf (b : ZMod P) = P - 1 ∧
    orderOf (b : ZMod Q) = P - 1

-- ============================================================
-- §7. ЧИСЛЕННЫЙ СВИДЕТЕЛЬ (theorems.md §VI: a=10, n=T=6 ≥ 4): q = 7 —
--      примитивный делитель 10^6 − 1: 7 | 10^6−1, ord_7(10) = 6.
-- ============================================================

lemma prime_seven : Nat.Prime 7 := by
  rw [Nat.prime_def_lt]
  constructor
  · norm_num
  · intro d hd hdiv
    interval_cases d <;> simp at hdiv ⊢

/-- Свидетель Зигмонди (a=10, T=6): 7 — примитивный делитель 10^6 − 1
(10^6 − 1 = 999999 = 3^3·7·11·13·37; ord_7(10) = 6: 10 ≡ 3 (mod 7), 3^6 ≡ 1,
3^3 ≡ −1: наименьший период 6). -/
theorem witness_primitive_10_6 : PrimitivePrimeDivisor10 6 := by
  refine ⟨7, prime_seven, ?_, ?_⟩
  · norm_num
  · exact (orderOf_eq_iff_primitive (p := 7) (b := 10) (T := 6) (by norm_num)
      (by norm_num)).mpr (by
        constructor
        · norm_num
        · intro m hm1 hmlt
          have hm2 : m ≤ 5 := by omega
          interval_cases m <;> norm_num at hm1 ⊢)

-- ============================================================
-- #CHECK-ОТЧЁТ (машина M2, mathlib @5aedf732): API, доступный для
-- Зигмонди-типа теорем (все имена ниже проверены живыми #check):
--
--   • pow_orderOf_eq_one x            : x ^ orderOf x = 1
--   • orderOf_dvd_of_pow_eq_one       : x ^ n = 1 → orderOf x ∣ n
--   • orderOf_dvd_iff_pow_eq_one      : orderOf x ∣ n ↔ x ^ n = 1
--   • ZMod.pow_card_sub_one_eq_one    : малая теорема Ферма в ZMod p
--   • ZMod.natCast_eq_zero_iff        : (↑n : ZMod p) = 0 ↔ p ∣ n
--   • Nat.Prime.odd_of_ne_two         : p ≠ 2 → Odd p (для p.Prime)
--   • Nat.eq_zero_of_dvd_of_lt, Nat.coprime_primes, Nat.mul_div_cancel'
--
-- ПОЛНАЯ ТЕОРЕМА ЗИГМОНДИ В MATHLIB ОТСУТСТВУЕТ (08.09.2026):
--   grep -ri 'zsigmondy' по Mathlib (8487 файлов) — 0 совпадений;
--   файла Mathlib/NumberTheory/Zsigmondy.lean нет; имён zsigmondy /
--   zsigmondy_prime / exists_prime_..._primitive_divisor нет. Также нет
--   теорем о парах Софи-Жермен (2P−1) и о числах Капрекара (в mathlib есть
--   только алгебраическое тождество Sophie Germain x⁴ + 4y⁴ =
--   (x²−2xy+2y²)(x²+2xy+2y²) в Algebra/Ring/Identities.lean). Поэтому
--   пользовательские утверждения theorems.md §VI/§VII/§II(Т.5) формализованы
--   здесь как определения-цели (§6) + доказанные элементарные части
--   (§2–§5, §7).
-- ============================================================
#check pow_orderOf_eq_one
#check orderOf_dvd_of_pow_eq_one
#check orderOf_dvd_iff_pow_eq_one
#check ZMod.pow_card_sub_one_eq_one
#check ZMod.natCast_eq_zero_iff
#check Nat.Prime.odd_of_ne_two
#check Nat.eq_zero_of_dvd_of_lt
#check Nat.coprime_primes
#check Nat.mul_div_cancel'

-- ============================================================
-- §8. ОБРАТНОЕ НАПРАВЛЕНИЕ КРИТЕРИЯ СОФИ-ЖЕРМЕН (theorems.md §VII):
--      ТОЧНЫЙ РАЗБОР: что критерий (Ч) даёт для порядков и чего НЕ даёт.
--
-- ТОЧНАЯ ЦИТАТА theorems.md §VII (строки 227–234; раздел «VII. ПАРЫ
-- „СОФИ-ЖЕРМЕН ДЛЯ ПРИМИТИВНЫХ КОРНЕЙ“ (05.09; nth_reptend_orbits §8.4, 11)»):
--   «**Определение.** Пара (P, Q=2P−1): оба простые, ord_P(b)=P−1 (P full),
--    ord_Q(b)=P−1 (Q 2-й рептенд с периодом P−1).
--    **Критерий (Ч, все найденные пары).** PQ | b^{(P−1)/2} + 1
--    (b^{(P−1)/2}≡−1 mod P и Q). Из него: (b/P) = −1, (b/Q) = +1.
--    Пары base 10 до 2·10^5: 93 (первые: 7, 727, 2221, 2539, …).»
--
-- NB: критерий помечен (Ч) — «проверено численно (на всех найденных парах)»;
-- ОБРАТНОЕ в theorems.md НЕ заявлено: критерий не характеризует пары и не
-- является достаточным условием полных порядков. НАИВНОЕ ОБРАТНОЕ ЛОЖНО:
-- контрпример P=13, b=5: 13 | 5^6+1, т.е. 5^((13−1)/2) ≡ −1 (mod 13), НО
-- ord_13(5) = 4 ≠ 12 = P−1 (формальный свидетель counterexample_naive_converse
-- ниже; здесь k = 2m/d = 12/4 = 3 — нечётный делитель m = 6).
--
-- ТОЧНАЯ МАТЕМАТИКА направления «критерий ⟹ порядки» (формализована ниже):
--   Пусть p простое, p ≠ 2, b^m ≡ −1 (mod p) (для критерия: m = (P−1)/2).
--   Тогда d := ord_p(b) делит 2m (ибо b^{2m} = (b^m)² = 1), но НЕ делит m
--   (иначе b^m = (b^d)^{m/d} = 1, противоречие с b^m = −1 ≠ 1). Пишем d·k = 2m
--   (k = 2m/d целый): k НЕЧЁТЕН (k = 2c дал бы m = d·c, т.е. d | m) и k | m
--   (2m = d·k и 2 ∤ k ⟹ 2 | d ⟹ d = 2t ⟹ m = k·t). Итог:
--     pow_neg_one_order_form:  ∃ k, k | m ∧ Odd k ∧ ord_p(b)·k = 2m,
--   т.е. ord_p(b) = 2m/k = (P−1)/k с НЕЧЁТНЫМ k | m = (P−1)/2.
--   Полный порядок 2m ⟺ k = 1 ⟺ НЕТ меньшего t < m с b^t ≡ −1 (mod p)
--   (pow_neg_one_full_order_iff_generic, pow_half_neg_one_full_order_iff;
--   эквивалент в форме пользователя: b^{m/q} ≢ −1 для всех q | m, q ≥ 2 —
--   «нет −1 на полпути»; из b^t = −1 следует 2m | 2t, а 2t < 2m при t < m).
--
-- ПРИМЕНЕНИЕ К ПАРЕ (P, Q = 2P−1) (в): критерий (Ч) даёт b^m ≡ −1 (mod P)
--   И (mod Q), m := (P−1)/2. По форме: ord_P(b) = (P−1)/k_P и
--   ord_Q(b) = (P−1)/k_Q, где k_P, k_Q — нечётные делители m; ПОЛНЫЕ ПОРЯДКИ
--   P−1 требуют k_P = k_Q = 1 — из одного лишь критерия НЕ следуют.
--   Дополнительно для Q: (Q−1)/2 = P−1, поэтому из b^m ≡ −1 (mod Q):
--   b^{(Q−1)/2} = b^{P−1} = (b^m)² ≡ 1 (mod Q) — порядок делит (Q−1)/2 = P−1
--   (sg_criterion_ordQ_dvd_half), и по критерию Эйлера b — квадрат mod Q —
--   это и есть строка theorems.md «(b/Q) = +1». Для P: b^m ≡ −1 ≢ 1 ⟹ b —
--   НЕ квадрат mod P (not_square_of_pow_half_neg_one) — строка «(b/P) = −1».
--   (Формальный символ Лежандра mathlib выражает через IsSquare/legendreSym;
--   здесь зафиксировано его содержание: не-квадрат по модулю P, квадрат по
--   модулю Q — обе посылки — прямые следствия критерия (Ч).)
--
-- ИТОГ (sophie_pair_iff_criterion_no_half): для пары (P, Q = 2P−1), 3 ≤ P:
--   IsSGPair P Q b (оба порядка = P−1, определение §VII) ⟺ критерий (Ч)
--   И НЕТ «полушагов»: ∀ t < (P−1)/2: b^t ≢ −1 (mod P) и (mod Q).
-- Вместе с §5 (sophie_pair_criterion: «полные порядки ⟹ критерий») это
-- замыкает разбор §VII: критерий (Ч) точен С ТОЧНОСТЬЮ до условия
-- отсутствия −1 на полпути; наивное обратное ложно (контрпример P=13, b=5).
-- ============================================================

/-- p ≠ 2 (p простое) ⟹ в ZMod p элемент −1 отличен от 1 (иначе 2 = 0, и p | 2). -/
lemma neg_one_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have hz : (2 : ZMod p) = 0 := by
    calc
      (2 : ZMod p) = (-1 : ZMod p) + 1 := by rw [h]; norm_num
      _ = 0 := by ring
  have hp2 : ¬ p ∣ 2 := by
    intro hd
    rcases hd with ⟨c, hc⟩
    have hc2 : c ≤ 1 := by
      have hle : 2 * c ≤ p * c := Nat.mul_le_mul_right c (Nat.Prime.two_le (Fact.out : Nat.Prime p))
      omega
    interval_cases c <;> omega
  exact hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp hz)

/-- 2 ∤ k ⟹ k нечётно (Even k ↔ 2 | k; Odd k ↔ ¬ Even k). -/
lemma odd_of_not_two_dvd {k : ℕ} (h : ¬ 2 ∣ k) : Odd k := by
  have hne : ¬ Even k := by
    intro hE
    exact h ((even_iff_two_dvd).mp hE)
  exact (Nat.not_even_iff_odd).mp hne

/-- Nat-мост для критерия (Ч): p ∣ b^m + 1 ⟹ (b : ZMod p)^m = −1. -/
lemma zmod_neg_one_of_dvd_add {p b m : ℕ} (h : p ∣ b ^ m + 1) :
    (b : ZMod p) ^ m = -1 := by
  have hz : ((b ^ m + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (b ^ m + 1) p).mpr h
  have hcast : ((b ^ m + 1 : ℕ) : ZMod p) = (b : ZMod p) ^ m + 1 := by
    calc
      ((b ^ m + 1 : ℕ) : ZMod p) = ((b ^ m : ℕ) : ZMod p) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = (b : ZMod p) ^ m + 1 := by rw [Nat.cast_pow]
  rw [hcast] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- (а) ГЛАВНАЯ ЛЕММА ФОРМЫ ПОРЯДКА: p простое, p ≠ 2, b^m ≡ −1 (mod p) ⟹
порядок d := ord_p(b) имеет вид d·k = 2m с НЕЧЁТНЫМ k ∣ m, т.е.
ord_p(b) = 2m/k (для m = (P−1)/2: ord = (P−1)/k, k — нечётный делитель m).
Доказательство: b^{2m} = (b^m)² = 1 ⟹ d | 2m; d | m дал бы b^m = 1 —
противоречие с b^m = −1 ≠ 1; k := 2m/d: если k чётный, k = 2c, то
d·k = 2m ⟹ m = d·c — противоречие с d ∤ m, значит k нечётен; k | m:
из 2m = d·k и 2 ∤ k (2 простое) получаем 2 | d, d = 2t, откуда m = k·t. -/
theorem pow_neg_one_order_form {p b m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hbm : (b : ZMod p) ^ m = -1) :
    ∃ k : ℕ, k ∣ m ∧ Odd k ∧ orderOf (b : ZMod p) * k = 2 * m := by
  have hne : (-1 : ZMod p) ≠ 1 := neg_one_ne_one (p := p) hp
  have hb2m : (b : ZMod p) ^ (2 * m) = 1 := by
    calc
      (b : ZMod p) ^ (2 * m) = ((b : ZMod p) ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      _ = 1 := by rw [hbm]; norm_num
  let d := orderOf (b : ZMod p)
  have hd2m : d ∣ 2 * m := by
    simpa [d] using (orderOf_dvd_of_pow_eq_one hb2m)
  have hndm : ¬ d ∣ m := by
    intro hdm
    rcases hdm with ⟨c, hc⟩
    have hb1 : (b : ZMod p) ^ m = 1 := by
      calc
        (b : ZMod p) ^ m = (b : ZMod p) ^ (d * c) := by rw [hc]
        _ = ((b : ZMod p) ^ d) ^ c := by rw [pow_mul]
        _ = 1 := by rw [pow_orderOf_eq_one]; simp
    exact hne (hbm.symm.trans hb1)
  let k := 2 * m / d
  have hk2 : d * k = 2 * m := by
    dsimp [k]
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel hd2m)
  have hnot2k : ¬ 2 ∣ k := by
    intro h2k
    rcases h2k with ⟨c, hc⟩
    have hmdc : d * c = m := by
      have hh : 2 * (d * c) = 2 * m := by
        calc
          2 * (d * c) = d * (2 * c) := by ring
          _ = d * k := by rw [hc]
          _ = 2 * m := hk2
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hh
    exact hndm ⟨c, hmdc.symm⟩
  have h2d : 2 ∣ d := by
    have h2dk : 2 ∣ d * k := ⟨m, hk2⟩
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp h2dk with h2d' | h2k'
    · exact h2d'
    · exact False.elim (hnot2k h2k')
  rcases h2d with ⟨t, ht⟩
  have hkt : k * t = m := by
    have hh : 2 * (t * k) = 2 * m := by
      calc
        2 * (t * k) = (2 * t) * k := by ring
        _ = d * k := by rw [← ht]
        _ = 2 * m := hk2
    simpa [Nat.mul_comm] using (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hh)
  refine ⟨k, ?_, ?_, hk2⟩
  · exact ⟨t, hkt.symm⟩
  · exact odd_of_not_two_dvd hnot2k

/-- (б) из b^m ≡ −1 (mod p): ПОЛНЫЙ порядок ord_p(b) = 2m ⟺ НЕТ меньшего
t < m с b^t ≡ −1 (mod p) — «нет −1 на полпути» (для m = (P−1)/2 это
условие «b^{(P−1)/2q} ≢ −1 для q ≥ 2, q | m» в форме пользователя).
(⟹) b^t = −1 ⟹ b^{2t} = 1 ⟹ 2m | 2t; но 2t < 2m при t < m ⟹ 2t = 0 ⟹
t = 0 ⟹ b^0 = 1 = −1 — противоречие. (⟸) по форме pow_neg_one_order_form:
d·k = 2m; если k ≠ 1, то k ≥ 2 и m = k·c с c < m: d = 2c (сокращение k),
(b^c)² = b^d = 1, b^c ≠ 1 (иначе d | c ⟹ c = d·j ⟹ d = 2c = 2dj ⟹ 1 = 2j),
значит b^c = −1 при c < m — противоречие с посылкой. -/
theorem pow_neg_one_full_order_iff_generic {p b m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hbm : (b : ZMod p) ^ m = -1) :
    orderOf (b : ZMod p) = 2 * m ↔ ∀ t : ℕ, t < m → (b : ZMod p) ^ t ≠ -1 := by
  have hne : (-1 : ZMod p) ≠ 1 := neg_one_ne_one (p := p) hp
  constructor
  · intro hord t ht hbt
    have hpow2t : (b : ZMod p) ^ (2 * t) = 1 := by
      calc
        (b : ZMod p) ^ (2 * t) = ((b : ZMod p) ^ t) ^ 2 := by rw [Nat.mul_comm, pow_mul]
        _ = 1 := by rw [hbt]; norm_num
    have hdvd : orderOf (b : ZMod p) ∣ 2 * t := orderOf_dvd_of_pow_eq_one hpow2t
    rw [hord] at hdvd
    rcases hdvd with ⟨c, hc⟩
    by_cases hc0 : c = 0
    · have ht0 : t = 0 := by
        have hc' : 2 * t = 0 := by simpa [hc0] using hc
        omega
      exact hne (by simpa [ht0] using hbt.symm)
    · have hc1 : 1 ≤ c := by omega
      have hge : 2 * m ≤ 2 * t := by
        calc
          2 * m ≤ (2 * m) * c := by
            simpa using (Nat.mul_le_mul_left (2 * m) hc1)
          _ = 2 * t := hc.symm
      have hlt2 : 2 * t < 2 * m := by omega
      omega
  · intro hnh
    by_contra hne2
    rcases pow_neg_one_order_form (p := p) (b := b) (m := m) hp hbm with ⟨k, hkm, hkodd, hk2⟩
    have hk1 : k ≠ 1 := by
      intro hk1
      exact hne2 (by simpa [hk1] using hk2)
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hmz : m = 0 := by omega
      exact hne (by simpa [hmz] using hbm.symm)
    rcases hkm with ⟨c, hc⟩
    have hk0 : k ≠ 0 := by
      intro hk0
      have hmz : m = 0 := by simpa [hk0] using hc
      omega
    have hkge2 : 2 ≤ k := by omega
    have hcpos : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      have hmz : m = 0 := by simpa [hcz] using hc
      omega
    have hcm : c < m := by
      calc
        c < 2 * c := by omega
        _ ≤ k * c := Nat.mul_le_mul_right c hkge2
        _ = m := hc.symm
    have hd2c : orderOf (b : ZMod p) = 2 * c := by
      have hh : k * orderOf (b : ZMod p) = k * (2 * c) := by
        calc
          k * orderOf (b : ZMod p) = orderOf (b : ZMod p) * k := by rw [Nat.mul_comm]
          _ = 2 * m := hk2
          _ = 2 * (k * c) := by rw [hc]
          _ = k * (2 * c) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hh
    have hx2 : ((b : ZMod p) ^ c) ^ 2 = 1 := by
      calc
        ((b : ZMod p) ^ c) ^ 2 = (b : ZMod p) ^ (2 * c) := by rw [← pow_mul, Nat.mul_comm]
        _ = (b : ZMod p) ^ orderOf (b : ZMod p) := by rw [← hd2c]
        _ = 1 := pow_orderOf_eq_one (b : ZMod p)
    have hx1 : (b : ZMod p) ^ c ≠ 1 := by
      intro hbc
      have hdv : orderOf (b : ZMod p) ∣ c := orderOf_dvd_of_pow_eq_one hbc
      rcases hdv with ⟨j, hj⟩
      have hj' : c = (2 * c) * j := by simpa [hd2c] using hj
      have hh : c * 1 = c * (2 * j) := by
        calc
          c * 1 = c := by simp
          _ = (2 * c) * j := hj'
          _ = c * (2 * j) := by ring
      have h12 : 1 = 2 * j := Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) hh
      omega
    have hbc : (b : ZMod p) ^ c = -1 := eq_neg_one_of_sq_eq_one (K := ZMod p) hx2 hx1
    exact (hnh c hcm) hbc

/-- (а-P) форма для m = (P−1)/2: b^m ≡ −1 (mod P), m := (P−1)/2 ⟹
∃ НЕЧЁТНЫЙ k | m: ord_P(b)·k = P−1, т.е. ord_P(b) = (P−1)/k. -/
theorem pow_half_neg_one_order_form {P b : ℕ} [Fact P.Prime] (hP : P ≠ 2)
    (hb : (b : ZMod P) ^ ((P - 1) / 2) = -1) :
    ∃ k : ℕ, k ∣ (P - 1) / 2 ∧ Odd k ∧ orderOf (b : ZMod P) * k = P - 1 := by
  have h2dvd : 2 ∣ P - 1 := by
    rcases (Nat.Prime.odd_of_ne_two (Fact.out : Nat.Prime P) hP) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    omega
  rcases pow_neg_one_order_form (p := P) (b := b) (m := (P - 1) / 2) hP hb with ⟨k, hkm, hkodd, hk2⟩
  refine ⟨k, hkm, hkodd, ?_⟩
  calc
    orderOf (b : ZMod P) * k = 2 * ((P - 1) / 2) := hk2
    _ = P - 1 := Nat.mul_div_cancel' h2dvd

/-- (б-P) из b^m ≡ −1 (mod P), m := (P−1)/2: ПОЛНЫЙ порядок ord_P(b) = P−1
⟺ ∀ t < m: b^t ≢ −1 (mod P) (нет «−1 на полпути»; эквивалент формы
пользователя: b^{(P−1)/2q} ≢ −1 для всех q | m, q ≥ 2). -/
theorem pow_half_neg_one_full_order_iff {P b : ℕ} [Fact P.Prime] (hP : P ≠ 2)
    (hb : (b : ZMod P) ^ ((P - 1) / 2) = -1) :
    orderOf (b : ZMod P) = P - 1 ↔
      ∀ t : ℕ, t < (P - 1) / 2 → (b : ZMod P) ^ t ≠ -1 := by
  have h2dvd : 2 ∣ P - 1 := by
    rcases (Nat.Prime.odd_of_ne_two (Fact.out : Nat.Prime P) hP) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    omega
  have hif := pow_neg_one_full_order_iff_generic (p := P) (b := b) (m := (P - 1) / 2) hP hb
  rw [Nat.mul_div_cancel' h2dvd] at hif
  exact hif

/-- (P-итог (а)+(б)): ord_P(b) = P−1 ⟺ b^m ≡ −1 (mod P), m := (P−1)/2
(это ровно P-часть критерия (Ч)), И нет «−1 на полпути»: ∀ t < m: b^t ≢ −1.
(⟹) — pow_half_eq_neg_one_of_order из §5; (⟸) — pow_half_neg_one_full_order_iff.) -/
theorem full_order_iff_half_neg_one_no_smaller {P b : ℕ} [Fact P.Prime] (hP : P ≠ 2) :
    orderOf (b : ZMod P) = P - 1 ↔
      (b : ZMod P) ^ ((P - 1) / 2) = -1 ∧
        ∀ t : ℕ, t < (P - 1) / 2 → (b : ZMod P) ^ t ≠ -1 := by
  constructor
  · intro hord
    constructor
    · exact pow_half_eq_neg_one_of_order (p := P) (b := b) hP hord
    · exact (pow_half_neg_one_full_order_iff hP
        (pow_half_eq_neg_one_of_order (p := P) (b := b) hP hord)).mp hord
  · intro hc
    exact (pow_half_neg_one_full_order_iff hP hc.1).mpr hc.2

/-- (P-Лежандр; содержание строки theorems.md «(b/P) = −1»): из
b^((P−1)/2) ≡ −1 (mod P) следует, что b — НЕ квадрат по модулю P (по
критерию Эйлера это в точности (b/P) = −1). Если b = c·c, то c ≠ 0
(иначе b = 0 и b^m = 0 ≠ −1), и b^m = c^{2m} = c^{P−1} = 1 (малая теорема
Ферма) — противоречие с b^m = −1. -/
theorem not_square_of_pow_half_neg_one {P b : ℕ} [Fact P.Prime] (hP : P ≠ 2)
    (hb : (b : ZMod P) ^ ((P - 1) / 2) = -1) :
    ¬ IsSquare (b : ZMod P) := by
  intro hsq
  have hm1 : 1 ≤ (P - 1) / 2 := by
    have hP3 : 3 ≤ P := by
      have hP2 : 2 ≤ P := (Fact.out : Nat.Prime P).two_le
      omega
    omega
  rcases hsq with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro hc0
    have hb0 : (b : ZMod P) = 0 := by
      calc
        (b : ZMod P) = c * c := hc
        _ = 0 := by rw [hc0]; simp
    have hz : (b : ZMod P) ^ ((P - 1) / 2) = 0 := by
      rw [hb0]
      exact zero_pow (by omega : (P - 1) / 2 ≠ 0)
    have hz' : (0 : ZMod P) = -1 := by
      rw [hb] at hz
      exact hz.symm
    exact (by norm_num : (0 : ZMod P) ≠ -1) hz'
  have hfer : c ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
  have h2dvd : 2 ∣ P - 1 := by
    rcases (Nat.Prime.odd_of_ne_two (Fact.out : Nat.Prime P) hP) with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    omega
  have hpow : c ^ (P - 1) = (c * c) ^ ((P - 1) / 2) := by
    rw [show c * c = c ^ 2 by ring]
    rw [← pow_mul]
    congr
    exact (Nat.mul_div_cancel' h2dvd).symm
  have h1 : (b : ZMod P) ^ ((P - 1) / 2) = 1 := by
    calc
      (b : ZMod P) ^ ((P - 1) / 2) = (c * c) ^ ((P - 1) / 2) := by rw [hc]
      _ = c ^ (P - 1) := hpow.symm
      _ = 1 := hfer
  rw [h1] at hb
  exfalso
  exact (neg_one_ne_one (p := P) hP) hb.symm

/-- КОНТРПРИМЕР к наивному обратному критерия (Ч) (P-часть): P = 13, b = 5.
13 | 5^((13−1)/2) + 1 = 5^6 + 1, т.е. 5^6 ≡ −1 (mod 13), НО ord_13(5) = 4 ≠ 12:
из одного лишь b^m ≡ −1 (mod P) полный порядок P−1 НЕ следует (в форме
pow_neg_one_order_form здесь k = 2m/d = 12/4 = 3 — нечётный делитель m = 6). -/
theorem counterexample_naive_converse :
    13 ∣ 5 ^ ((13 - 1) / 2) + 1 ∧ orderOf (5 : ZMod 13) = 4 := by
  constructor
  · norm_num
  · -- ord_13(5) = 4: критерий примитивности §2 с T = 4 (5^4 = 1, 5^m ≠ 1 для m = 1, 2, 3)
    exact orderOf_eq_of_primitive (p := 13) (b := 5) (T := 4) (by norm_num) (by norm_num) (by
      constructor
      · norm_num
      · intro m hm1 hmlt
        interval_cases m <;> norm_num at hm1 ⊢)

-- ------------------------------------------------------------------
-- §8.3 ПРИМЕНЕНИЕ К ПАРЕ (P, Q = 2P−1) — направление (в)
-- ------------------------------------------------------------------

/-- (в1) для Q = 2P−1: критерий по модулю Q (b^m ≡ −1 (mod Q), m := (P−1)/2)
даёт ту же форму порядка, что и для P: ord_Q(b) = (P−1)/k' с НЕЧЁТНЫМ
k' | (P−1)/2. (Заметим: (Q−1)/2 = P−1, так что b^{(Q−1)/2} = b^{P−1} = 1 —
см. sg_criterion_ordQ_dvd_half; полный порядок P−1 требует k' = 1 и из
одного лишь критерия НЕ выводится.) -/
theorem sg_ordQ_order_form {P Q b : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P)
    (hb : (b : ZMod Q) ^ ((P - 1) / 2) = -1) :
    ∃ k : ℕ, k ∣ (P - 1) / 2 ∧ Odd k ∧ orderOf (b : ZMod Q) * k = P - 1 := by
  haveI : Fact Q.Prime := ⟨hQ⟩
  have hQn2 : Q ≠ 2 := by omega
  have h2dvd : 2 ∣ P - 1 := by
    rcases (Nat.Prime.odd_of_ne_two hP (by omega : P ≠ 2)) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    omega
  rcases pow_neg_one_order_form (p := Q) (b := b) (m := (P - 1) / 2) hQn2 hb with ⟨k, hkm, hkodd, hk2⟩
  refine ⟨k, hkm, hkodd, ?_⟩
  calc
    orderOf (b : ZMod Q) * k = 2 * ((P - 1) / 2) := hk2
    _ = P - 1 := Nat.mul_div_cancel' h2dvd

/-- (в2) Q = 2P−1: из критерия по модулю Q (b^m ≡ −1, m := (P−1)/2):
b^{(Q−1)/2} = b^{P−1} = (b^m)² = 1 (mod Q) ⟹ ord_Q(b) | (Q−1)/2 = P−1.
По критерию Эйлера b^{(Q−1)/2} ≡ 1 означает (b/Q) = +1 (b — квадрат mod Q):
формальное содержание строки theorems.md «Из него: (b/Q) = +1» (в отличие
от P: b^m ≡ −1 даёт (b/P) = −1, см. not_square_of_pow_half_neg_one). -/
theorem sg_criterion_ordQ_dvd_half {P Q b : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (_hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P)
    (hb : (b : ZMod Q) ^ ((P - 1) / 2) = -1) :
    orderOf (b : ZMod Q) ∣ P - 1 := by
  haveI : Fact Q.Prime := ⟨hQ⟩
  have h2dvd : 2 ∣ P - 1 := by
    rcases (Nat.Prime.odd_of_ne_two hP (by omega : P ≠ 2)) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    omega
  have heq : (b : ZMod Q) ^ (P - 1) = ((b : ZMod Q) ^ ((P - 1) / 2)) ^ 2 := by
    have heq' : ((b : ZMod Q) ^ ((P - 1) / 2)) ^ 2 = (b : ZMod Q) ^ (P - 1) := by
      rw [← pow_mul, Nat.div_mul_cancel h2dvd]
    exact heq'.symm
  have hbP1 : (b : ZMod Q) ^ (P - 1) = 1 := by
    rw [heq]
    rw [hb]
    norm_num
  exact orderOf_dvd_of_pow_eq_one hbP1

/-- (в3) для Q = 2P−1: ord_Q(b) = P−1 ⟺ нет «−1 на полпути» по модулю Q:
∀ t < (P−1)/2: b^t ≢ −1 (mod Q) (вместе с (в1): k' = 1 ⟺ это условие). -/
theorem sg_ordQ_full_order_iff {P Q b : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P)
    (hb : (b : ZMod Q) ^ ((P - 1) / 2) = -1) :
    orderOf (b : ZMod Q) = P - 1 ↔
      ∀ t : ℕ, t < (P - 1) / 2 → (b : ZMod Q) ^ t ≠ -1 := by
  haveI : Fact Q.Prime := ⟨hQ⟩
  have hQn2 : Q ≠ 2 := by omega
  have h2dvd : 2 ∣ P - 1 := by
    rcases (Nat.Prime.odd_of_ne_two hP (by omega : P ≠ 2)) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    omega
  have hif := pow_neg_one_full_order_iff_generic (p := Q) (b := b) (m := (P - 1) / 2) hQn2 hb
  rw [Nat.mul_div_cancel' h2dvd] at hif
  exact hif

/-- ИТОГ РАЗБОРА §VII (формальная характеризация пар Софи-Жермен):
P, Q = 2P−1 простые, 3 ≤ P. Тогда
    IsSGPair P Q b   (т.е. ord_P(b) = P−1 и ord_Q(b) = P−1 — определение §VII)
      ⟺  PQ | b^{(P−1)/2} + 1    (критерий (Ч))
      ∧  ∀ t < (P−1)/2: (b : ZMod P)^t ≠ −1    (нет «полушага» mod P)
      ∧  ∀ t < (P−1)/2: (b : ZMod Q)^t ≠ −1    (нет «полушага» mod Q).
(⟸) — прямое направление sophie_pair_criterion (§5); (⟹) — обратное:
критерий (Ч) даёт b^m ≡ −1 по обоим модулям, а «нет полушагов» добавляет
k_P = k_Q = 1 в форме pow_neg_one_order_form. Без «нет полушагов» обратное
ЛОЖНО: P=13, b=5 (counterexample_naive_converse). -/
theorem sophie_pair_iff_criterion_no_half {P Q b : ℕ} (hP : P.Prime) (hQ : Q.Prime)
    (hQeq : Q = 2 * P - 1) (hPge : 3 ≤ P) :
    IsSGPair P Q b ↔
      P * Q ∣ b ^ ((P - 1) / 2) + 1 ∧
        (∀ t : ℕ, t < (P - 1) / 2 → (b : ZMod P) ^ t ≠ -1) ∧
        (∀ t : ℕ, t < (P - 1) / 2 → (b : ZMod Q) ^ t ≠ -1) := by
  haveI : Fact P.Prime := ⟨hP⟩
  haveI : Fact Q.Prime := ⟨hQ⟩
  have hPn2 : P ≠ 2 := by omega
  have hQn2 : Q ≠ 2 := by omega
  constructor
  · intro hSG
    rcases hSG with ⟨_, _, _, hordP, hordQ⟩
    constructor
    · exact sophie_pair_criterion hP hQ hQeq hPge hordP hordQ
    · constructor
      · have hbmP : (b : ZMod P) ^ ((P - 1) / 2) = -1 :=
          pow_half_eq_neg_one_of_order (p := P) (b := b) hPn2 hordP
        exact (pow_half_neg_one_full_order_iff hPn2 hbmP).mp hordP
      · have hbmQ : (b : ZMod Q) ^ ((P - 1) / 2) = -1 :=
          pow_half_eq_neg_one_of_sg hP hQ hQeq hPge hordQ
        exact (sg_ordQ_full_order_iff hP hQ hQeq hPge hbmQ).mp hordQ
  · intro hcrit
    rcases hcrit with ⟨hdiv, hnoP, hnoQ⟩
    have hdvdP : P ∣ b ^ ((P - 1) / 2) + 1 := by
      rcases hdiv with ⟨c, hc⟩
      refine ⟨Q * c, ?_⟩
      calc
        b ^ ((P - 1) / 2) + 1 = P * Q * c := hc
        _ = P * (Q * c) := by ring
    have hnegP : (b : ZMod P) ^ ((P - 1) / 2) = -1 := zmod_neg_one_of_dvd_add hdvdP
    have hordP : orderOf (b : ZMod P) = P - 1 :=
      (pow_half_neg_one_full_order_iff hPn2 hnegP).mpr hnoP
    have hdvdQ : Q ∣ b ^ ((P - 1) / 2) + 1 := by
      rcases hdiv with ⟨c, hc⟩
      refine ⟨P * c, ?_⟩
      calc
        b ^ ((P - 1) / 2) + 1 = P * Q * c := hc
        _ = Q * (P * c) := by ring
    have hnegQ : (b : ZMod Q) ^ ((P - 1) / 2) = -1 := zmod_neg_one_of_dvd_add hdvdQ
    have hordQ : orderOf (b : ZMod Q) = P - 1 :=
      (sg_ordQ_full_order_iff hP hQ hQeq hPge hnegQ).mpr hnoQ
    exact ⟨hP, hQ, hQeq, hordP, hordQ⟩

end ZsigLean
