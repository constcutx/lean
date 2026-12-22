import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import zsigmondy_lean

set_option linter.style.haveILetI false

-- ============================================================
-- zsigmondy_full.lean — ПОЛНАЯ ЗИГМОНДИ ДЛЯ (10, 1): циклотомический маршрут
-- (namespace ZsigFull; машина M2, 08.09.2026; mathlib @5aedf732)
--
-- РЕЕСТРОВАЯ ЦЕЛЬ (theorems.md §VI «Теорема Зигмонди (Л)», строки 211–214;
-- левый остаток zsigmondy_lean.lean §6 / leftover_lean.lean §1
-- Zsigmondy10ByOrder): для a = 10, b = 1, ЛЮБОГО T ≥ 2 существует примитивный
-- простой делитель q числа 10^T − 1 (ord_q(10) = T). Исключения Зигмонди
-- для (10, 1) не наступают: (n, a, b) = (6, 2, 1) не про нас (a = 10), а
-- исключение n = 2 требует a + b = 11 — степень двойки (ложно).
-- Численно подтверждено для T = 2..200: ath/research/zsigmondy_full_probe.py
-- (таблица T → наименьший примитивный q, 0 исключений; см.
--  ath/docs/zsigmondy_full_probe.md).
--
-- ЦИКЛОТОМИЧЕСКИЙ МАРШРУТ (что ДОКАЗАНО в этом файле, 0 sorry/axiom):
--   Шаг 1. 10^T − 1 = ∏_{d | T} Φ_d(10)   (ten_pow_sub_one_eq_prod_cyclotomic10;
--           из mathlib: prod_cyclotomic_eq_X_pow_sub_one, подстановка X = 10);
--   Шаг 2. q | Φ_T(10) ⟹ (10 : ZMod q) — корень Φ_T по модулю q
--           (isRoot_cyclotomic_zmod10_of_dvd: мост ℤ-делимость ↔ ZMod через
--           cyclotomic.eval_apply + ZMod.intCast_zmod_eq_zero_iff_dvd);
--   Шаг 3. ГЛАВНАЯ ЛЕММА (в): q | Φ_T(10) ∧ q ∤ T ∧ q простое ⟹ ord_q(10) = T
--           (orderOf_eq_T_of_dvd_cyclotomic10): корень Φ_T в поле ZMod q с
--           q ∤ T (= NeZero (T : ZMod q)) — примитивный T-корень
--           (mathlib: Polynomial.isRoot_cyclotomic_iff), а
--           IsPrimitiveRoot.iff_orderOf даёт orderOf (10 : ZMod q) = T;
--   Шаг 4. (обратное, (б')) ord_q(10) = T ⟹ q | Φ_T(10)
--           (dvd_cyclotomic10_of_orderOf: примитивный T-корень — корень Φ_T
--           (IsPrimitiveRoot.isRoot_cyclotomic), обратный мост ℤ ↔ ZMod);
--   Шаг 5. Φ_T(10) > 1 при T ≥ 2 (cyclotomic10_gt_one: из mathlib
--           sub_one_lt_natAbs_cyclotomic_eval: 9 < |Φ_T(10)|)
--           ⟹ Φ_T(10) имеет простой делитель (exists_prime_dvd_cyclotomic10);
--   Шаг 6. композиция: из «у Φ_T(10) есть простой делитель q ∤ T» следует
--           ПОЛНАЯ Зигмонди-10 (zsigmondy10_full_of_cyclotomic10);
--           эквивалентность реестровой форме (zsigmondy10_full_iff_primitive,
--           мост ZsigLean.orderOf_eq_iff_primitive);
--   Шаг 7. BV-ШАГ для T = p^k (простая степень): у Φ_{p^k}(10) есть простой
--           делитель q ∤ p^k — доказан БЕЗУСЛОВНО (§7):
--           cyclotomic10_prime_pow_mul_sub_one (значение-тождество (∗)),
--           cyclotomic10_lower_bound (9^{φ(T)} < Φ_T(10)), cyclotomic10_cast_zmod;
--           p ≠ 3 (вкл. p = 2, 5): p ∤ Φ_{p^k}(10) (Ферма-степень x^{p^k} = x
--           в ZMod p: ZMod.pow_card_pow) ⟹ любой простой делитель Φ ≠ p
--           (prime_not_dvd_ten_pow_sub_one, prime_not_dvd_cyclotomic10_prime_pow,
--           bv_cyclotomic10_prime_pow_of_ne_three);
--           p = 3: Φ_{3^k}(10) ≡ 3 (mod 9) (в ZMod 9 точка 10 = 1, а
--           eval 1 (Φ_{3^k}) = 3: eval_one_cyclotomic_prime_pow) ⟹ 3 | Φ и
--           ¬ 9 | Φ, и Φ > 3 (нижняя грань + φ(3^k) ≥ 2) ⟹ Φ/3 > 1 имеет
--           простой делитель q ≠ 3 (cyclotomic10_three_pow_zmod9,
--           nine_dvd_cyclotomic10_three_pow_sub_three, bv_cyclotomic10_three_pow);
--           итог: bv_cyclotomic10_prime_pow : Cyclotomic10HasFactorNotDvdT (p^k);
--   Шаг 8. ПОЛНАЯ Зигмонди-10 для простых степеней: zsigmondy10_prime_pow
--           (bv_cyclotomic10_prime_pow + orderOf_eq_T_of_dvd_cyclotomic10);
--           численные свидетели для составных T (q | Φ_T(10) через
--           ord_q(10) = T: orderOf_eq_of_pow_check по проверке степеней):
--           zsigmondy10_six/fifteen/eighteen/twentyone/twentytwo/twentyeight
--           и bv_cyclotomic10_{...} (T = 6, 15, 18, 21, 22, 28).
--
-- ЕДИНСТВЕННЫЙ ОСТАТОК (НЕ доказан — def-цель Cyclotomic10HasFactorNotDvdT;
-- «gcd/оценочный шаг» Биркгофа–Вандивера для ПРОИЗВОЛЬНОГО T):
--   «у Φ_T(10) есть простой делитель q с q ∤ T» (для всех T ≥ 2;
--   для T = p^k доказано в §7, для составных T — численные свидетели §8).
--   (Если все простые делители Φ_T(10) делили T, то Φ_T(10) = ∏ p^{e_p},
--    p | T, и оценка |Φ_T(10)| ≥ 9^{φ(T)} (нижняя грань, в mathlib:
--    Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval) противоречила бы
--    верхней оценке ∏_{p | T} p^{e_p} ≤ T^{deg}: нужен разбор v_p(Φ_T(10)) —
--    LTE-анализ — НЕ сведён к mathlib. Численно: выполняется для всех
--    T ≤ 200 (зонд: q_min ∤ T всегда).)
--
-- МАТЕМАТИЧЕСКАЯ ЗАМЕТКА о шаге 3: q | Φ_T(10), q ∤ T ⟹ ord_q(10) = T
--   верно потому, что в поле ZMod q (q ∤ T) многочлен X^T − 1 сепарабелен и
--   корни Φ_T — ровно примитивные T-корни; mathlib формализует это как
--   isRoot_cyclotomic_iff [NeZero (n : R)] (Roots.lean). Отдельно
--   orderOf_root_cyclotomic_dvd (Basic.lean) даёт всегда: корень Φ_T ⟹
--   порядок | T (без q ∤ T). Случай q | T действительно «нечист»:
--   T = 9: Φ_9(10) = 3·333667, q = 3 | 9: ord_3(10) = 1 ≠ 9.
-- ============================================================

open Polynomial

namespace ZsigFull

-- ============================================================
-- §0. ФОРМУЛИРОВКИ (def-цели)
-- ============================================================

/-- Φ_T(10) — значение кругового многочлена Φ_T(X) ∈ ℤ[X] в точке X = 10. -/
noncomputable def cyclotomic10 (T : ℕ) : ℤ := (Polynomial.cyclotomic T ℤ).eval (10 : ℤ)

/-- ЦЕЛЬ (полная Зигмонди a=10, b=1, все T ≥ 2; theorems.md §VI; в форме
порядка, как в ZsigLean/Leftover): для каждого T ≥ 2 существует простое q
с ord_q(10) = T (примитивный делитель 10^T − 1: ord_q(10) = T ⟹ 10^T ≡ 1
(mod q) ⟹ q | 10^T − 1 по мосту ZsigLean.dvd_sub_of_pow_eq_one). -/
def Zsigmondy10FullGoal : Prop :=
  ∀ T : ℕ, 2 ≤ T → ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = T

/-- q — «хороший» простой делитель Φ_T(10): простое, q ∤ T, q | Φ_T(10).
По главной лемме (orderOf_eq_T_of_dvd_cyclotomic10) такой q примитивен:
ord_q(10) = T. -/
def IsCyclotomic10Prime (T q : ℕ) : Prop :=
  q.Prime ∧ ¬ q ∣ T ∧ (q : ℤ) ∣ cyclotomic10 T

/-- ОСТАТОК BV (Birkhoff–Vandiver; НЕ доказан для ПРОИЗВОЛЬНОГО T, см. шапку;
для T = p^k — простая степень — доказан в §7: bv_cyclotomic10_prime_pow):
у Φ_T(10) есть простой делитель, не делящий T. Вместе с
orderOf_eq_T_of_dvd_cyclotomic10 (шаг 3) это немедленно даёт полную
Зигмонди-10 (zsigmondy10_full_of_cyclotomic10). -/
def Cyclotomic10HasFactorNotDvdT (T : ℕ) : Prop :=
  ∃ q : ℕ, IsCyclotomic10Prime T q

/-- Цель-«остаток» в реестровой форме: ∀ T ≥ 2 выполнен BV-шаг. -/
def Zsigmondy10RemainingBV : Prop :=
  ∀ T : ℕ, 2 ≤ T → Cyclotomic10HasFactorNotDvdT T

-- ============================================================
-- §1. ШАГ 5: Φ_T(10) положителен и > 1 при T ≥ 2; есть простой делитель.
-- ============================================================

/-- 0 < Φ_T(10) для любого T (cyclotomic_pos': круговые многочлены
положительны в точках > 1; здесь R = ℤ, x = 10). -/
theorem cyclotomic10_pos (T : ℕ) : 0 < cyclotomic10 T := by
  simpa [cyclotomic10] using
    (Polynomial.cyclotomic_pos' (n := T) (R := ℤ) (x := (10 : ℤ)) (by norm_num))

/-- 1 < Φ_T(10) для T ≥ 2: mathlib даёт 9 < |Φ_T(10)| (все |10 − ζ| ≥ 9,
ζ — примитивный корень: |10 − ζ| ≥ 10 − |ζ| = 9, φ(T) ≥ 1 сомножителей),
а Φ_T(10) > 0 по cyclotomic10_pos. -/
theorem cyclotomic10_gt_one {T : ℕ} (hT : 2 ≤ T) : 1 < cyclotomic10 T := by
  have hbigN : 9 < (cyclotomic10 T).natAbs := by
    simpa [cyclotomic10] using
      (Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := T) (q := 10)
        (by omega : 1 < T) (by norm_num : 10 ≠ 1))
  have hpos : 0 < cyclotomic10 T := cyclotomic10_pos T
  have hz : ((cyclotomic10 T).natAbs : ℤ) = cyclotomic10 T :=
    Int.natAbs_of_nonneg (le_of_lt hpos)
  have hbig : (9 : ℤ) < cyclotomic10 T := by
    have hc : (9 : ℤ) < ((cyclotomic10 T).natAbs : ℤ) := by exact_mod_cast hbigN
    simpa [hz] using hc
  linarith

/-- любое целое a > 1 имеет простой делитель (мост ℕ ↔ ℤ через a.toNat). -/
theorem exists_prime_dvd_of_one_lt_int {a : ℤ} (ha : 1 < a) :
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a := by
  have ha0 : 0 ≤ a := by omega
  let n := a.toNat
  have hto : (n : ℤ) = a := by simpa [n] using Int.toNat_of_nonneg ha0
  have hcast : (1 : ℤ) < (n : ℤ) := (Eq.symm hto) ▸ ha
  have hn : 1 < n := by exact_mod_cast hcast
  rcases Nat.exists_prime_and_dvd (n := n) (by omega : n ≠ 1) with ⟨q, hq, hqd⟩
  refine ⟨q, hq, ?_⟩
  have hqdZ : (q : ℤ) ∣ (n : ℤ) := by exact_mod_cast hqd
  simpa [hto] using hqdZ

/-- Φ_T(10) > 1 (T ≥ 2) ⟹ у Φ_T(10) есть простой делитель q.
(Без условия q ∤ T; «снять» q | T — это остаток BV, def Cyclotomic10HasFactorNotDvdT.) -/
theorem exists_prime_dvd_cyclotomic10 {T : ℕ} (hT : 2 ≤ T) :
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ cyclotomic10 T :=
  exists_prime_dvd_of_one_lt_int (cyclotomic10_gt_one hT)

-- ============================================================
-- §2. ШАГ 2: МОСТ q | Φ_T(10) (ℤ-делимость) ⟹ корень Φ_T в ZMod q.
--      (cyclotomic.eval_apply + ZMod.intCast_zmod_eq_zero_iff_dvd)
-- ============================================================

/-- (10 : ZMod q) численно совпадает с Int.cast (10 : ℤ) — формальный мост. -/
lemma zmod10_eq_intCast (q : ℕ) : (10 : ZMod q) = (Int.castRingHom (ZMod q)) (10 : ℤ) := by
  simp

/-- q | Φ_T(10) (в ℤ) ⟹ (10 : ZMod q) — корень cyclotomic T (ZMod q):
значение (cyclotomic T (ZMod q)) в точке (10 : ZMod q) равно нулю. -/
lemma isRoot_cyclotomic_zmod10_of_dvd {T q : ℕ} [Fact q.Prime]
    (hdiv : (q : ℤ) ∣ cyclotomic10 T) :
    (Polynomial.cyclotomic T (ZMod q)).IsRoot (10 : ZMod q) := by
  rw [IsRoot.def]
  rw [zmod10_eq_intCast]
  rw [Polynomial.cyclotomic.eval_apply (R := ℤ) (S := ZMod q) (q := (10 : ℤ)) (n := T)
    (f := Int.castRingHom (ZMod q))]
  simpa [cyclotomic10] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (cyclotomic10 T) q).mpr hdiv

-- ============================================================
-- §3. ШАГ 3: ГЛАВНАЯ ЛЕММА (в): q | Φ_T(10) ∧ q ∤ T ⟹ ord_q(10) = T.
--      (корень Φ_T в поле + q ∤ T = NeZero (T : ZMod q) ⟹ примитивный корень
--      ⟹ порядок = T; mathlib: Polynomial.isRoot_cyclotomic_iff,
--      IsPrimitiveRoot.iff_orderOf)
-- ============================================================

/-- ГЛАВНАЯ ЛЕММА: q простое, T ≥ 1, q | Φ_T(10) (в ℤ), q ∤ T
⟹ orderOf (10 : ZMod q) = T, т.е. q — примитивный делитель 10^T − 1. -/
theorem orderOf_eq_T_of_dvd_cyclotomic10 {T q : ℕ} [Fact q.Prime] (hT : 1 ≤ T)
    (hqT : ¬ q ∣ T) (hdiv : (q : ℤ) ∣ cyclotomic10 T) :
    orderOf (10 : ZMod q) = T := by
  haveI : NeZero (T : ZMod q) := by
    refine ⟨?h0⟩
    intro hz
    exact hqT ((ZMod.natCast_eq_zero_iff T q).mp hz)
  have hroot : (Polynomial.cyclotomic T (ZMod q)).IsRoot (10 : ZMod q) :=
    isRoot_cyclotomic_zmod10_of_dvd (T := T) (q := q) hdiv
  have hprim : IsPrimitiveRoot (10 : ZMod q) T :=
    (isRoot_cyclotomic_iff (n := T) (R := ZMod q) (μ := (10 : ZMod q))).mp hroot
  exact (IsPrimitiveRoot.iff_orderOf (ζ := (10 : ZMod q)) (k := T)).mp hprim

/-- (в') следствие в форме реестра (ZsigLean.IsPrimitivePrimeDivisor):
q | Φ_T(10), q ∤ T ⟹ q — примитивный простой делитель 10^T − 1. -/
theorem primitive_divisor10_of_dvd_cyclotomic10 {T q : ℕ} [Fact q.Prime] (hT : 1 ≤ T)
    (hqT : ¬ q ∣ T) (hdiv : (q : ℤ) ∣ cyclotomic10 T) :
    ZsigLean.IsPrimitivePrimeDivisor q 10 T :=
  ZsigLean.primitive_of_orderOf (p := q) (b := 10) (T := T) (by norm_num) hT
    (orderOf_eq_T_of_dvd_cyclotomic10 hT hqT hdiv)

-- ============================================================
-- §4. ШАГ 4 (обратное, (б')): ord_q(10) = T ⟹ q | Φ_T(10).
--      (примитивный T-корень — корень Φ_T: IsPrimitiveRoot.isRoot_cyclotomic;
--      обратный мост ZMod ↔ ℤ)
-- ============================================================

/-- (10 : ZMod q)^T = 1 из q | Φ_T(10): Φ_T ∣ X^T − 1 в ℤ[X] (mathlib:
cyclotomic.dvd_X_pow_sub_one), корень Φ_T — корень X^T − 1, а в точке 10
это ровно (10)^T = 1 в ZMod q. (Это «порядок делит T» на уровне степеней.) -/
theorem pow_ten_eq_one_zmod_of_dvd_cyclotomic10 {T q : ℕ} [Fact q.Prime] (hT : 1 ≤ T)
    (hdiv : (q : ℤ) ∣ cyclotomic10 T) : (10 : ZMod q) ^ T = 1 := by
  have hroot := isRoot_cyclotomic_zmod10_of_dvd (T := T) (q := q) hdiv
  have hdvd : Polynomial.cyclotomic T (ZMod q) ∣ (X ^ T - 1 : (ZMod q)[X]) :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one T (ZMod q)
  have hrootXT : ((X ^ T - 1 : (ZMod q)[X])).IsRoot (10 : ZMod q) := by
    rw [IsRoot.def]
    rw [IsRoot.def] at hroot
    -- X^T − 1 = Φ_T · (частное): значение в корне Φ_T равно 0
    rcases hdvd with ⟨P, hP⟩
    rw [hP]
    simp [hroot]
  rw [IsRoot.def] at hrootXT
  -- eval (10) (X^T − 1) = (10)^T − 1 = 0 ⟹ 10^T = 1
  have hz : (10 : ZMod q) ^ T - 1 = 0 := by simpa using hrootXT
  exact sub_eq_zero.mp hz

/-- (б') обратное направление: ord_q(10) = T (T ≥ 1) ⟹ q | Φ_T(10).
Примитивный корень порядка T — корень Φ_T (IsPrimitiveRoot.isRoot_cyclotomic),
далее обратный мост ℤ ↔ ZMod. NB: ord_q(10) = T автоматически даёт q ∤ T
(T | q − 1, см. ZsigLean.companion_form), так что противоречия с «q | T» нет. -/
theorem dvd_cyclotomic10_of_orderOf {T q : ℕ} [Fact q.Prime] (hT : 1 ≤ T)
    (hord : orderOf (10 : ZMod q) = T) : (q : ℤ) ∣ cyclotomic10 T := by
  have hprim : IsPrimitiveRoot (10 : ZMod q) T :=
    (IsPrimitiveRoot.iff_orderOf (ζ := (10 : ZMod q)) (k := T)).mpr hord
  have hroot : (Polynomial.cyclotomic T (ZMod q)).IsRoot (10 : ZMod q) :=
    hprim.isRoot_cyclotomic (by omega : 0 < T)
  rw [IsRoot.def] at hroot
  rw [zmod10_eq_intCast] at hroot
  rw [Polynomial.cyclotomic.eval_apply (R := ℤ) (S := ZMod q) (q := (10 : ℤ)) (n := T)
    (f := Int.castRingHom (ZMod q))] at hroot
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (cyclotomic10 T) q).mp
    (by simpa [cyclotomic10] using hroot)

-- ============================================================
-- §5. ШАГ 1: РАЗЛОЖЕНИЕ 10^T − 1 = ∏_{d | T} Φ_d(10)  (в ℤ)
--      (из mathlib: prod_cyclotomic_eq_X_pow_sub_one, подстановка X = 10)
-- ============================================================

/-- X^T − 1 = ∏_{d | T} Φ_d(X) (mathlib, любой T > 0) после подстановки X = 10:
10^T − 1 = ∏_{d ∈ T.divisors} Φ_d(10)  (в ℤ). -/
theorem ten_pow_sub_one_eq_prod_cyclotomic10 {T : ℕ} (hT : 0 < T) :
    (10 : ℤ) ^ T - 1 = ∏ d ∈ Nat.divisors T, cyclotomic10 d := by
  have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := T) (R := ℤ) hT
  -- h : ∏ x ∈ Nat.divisors T, cyclotomic x ℤ = X ^ T - 1
  apply_fun (fun P : ℤ[X] => P.eval (10 : ℤ)) at h
  simpa [cyclotomic10, eval_prod, eval_sub, eval_pow] using h.symm

-- ============================================================
-- §6. ШАГ 6: КОМПОЗИЦИЯ — из BV-остатка следует полная Зигмонди-10;
--      эквивалентность реестровой форме примитивности.
-- ============================================================

/-- Композиция: если для каждого T ≥ 2 у Φ_T(10) есть простой делитель
q ∤ T (остаток BV, def Cyclotomic10HasFactorNotDvdT), то полная
Зигмонди-10 доказана: шаг 3 даёт ord_q(10) = T. -/
theorem zsigmondy10_full_of_cyclotomic10
    (hBV : ∀ T : ℕ, 2 ≤ T → Cyclotomic10HasFactorNotDvdT T) :
    Zsigmondy10FullGoal := by
  intro T hT
  rcases hBV T hT with ⟨q, hqprime, hqT, hdiv⟩
  haveI : Fact q.Prime := ⟨hqprime⟩
  exact ⟨q, hqprime, orderOf_eq_T_of_dvd_cyclotomic10 (T := T) (q := q) (by omega) hqT hdiv⟩

/-- Эквивалентность реестровой форме ZsigLean.PrimitivePrimeDivisor10
(та же цель с явным «q | 10^T − 1»; мост — критерий ZsigLean §2
orderOf_eq_iff_primitive). -/
theorem zsigmondy10_full_iff_primitive :
    Zsigmondy10FullGoal ↔ ∀ T : ℕ, 2 ≤ T → ZsigLean.PrimitivePrimeDivisor10 T := by
  constructor
  · intro h T hT
    rcases h T hT with ⟨q, hq, hord⟩
    exact ⟨q, hq,
      (ZsigLean.primitive_of_orderOf (p := q) (b := 10) (T := T) (by norm_num)
        (by omega : 1 ≤ T) hord).1, hord⟩
  · intro h
    intro T hT
    rcases h T hT with ⟨q, hq, _hdiv, hord⟩
    exact ⟨q, hq, hord⟩

-- ============================================================
-- #CHECK-ОТЧЁТ (циклотомическая инфраструктура mathlib @5aedf732;
-- все имена проверены живыми #check; подробный разбор — в шапке и
-- в ath/docs/zsigmondy_full_probe.md):
--
--   ∏-разложение X^T − 1 = ∏_{d|T} Φ_d  (любое кольцо):
--     Polynomial.prod_cyclotomic_eq_X_pow_sub_one
--     Polynomial.cyclotomic.dvd_X_pow_sub_one  (Φ_T ∣ X^T − 1)
--   корни и порядки:
--     Polynomial.isRoot_cyclotomic_iff [NeZero (n : R)]:
--       корень Φ_n ⟺ примитивный n-корень (нужно q ∤ T!)
--     IsPrimitiveRoot.isRoot_cyclotomic, IsPrimitiveRoot.iff_orderOf
--     Polynomial.orderOf_root_cyclotomic_dvd: корень Φ_n ⟹ порядок | n
--       (в (ZMod p)ˣ: через ZMod.unitOfCoprime + orderOf_units)
--     Polynomial.coprime_of_root_cyclotomic: корень Φ_n ⟹ gcd(a, p) = 1
--   неприводимость/попарная взаимная простота (для gcd-шага BV):
--     Polynomial.cyclotomic.irreducible / irreducible_rat (n > 0)
--     Polynomial.cyclotomic.isCoprime_rat {n ≠ m}: IsCoprime (Φ_n) (Φ_m) в ℚ[X]
--   степень/положительность/оценки:
--     Polynomial.natDegree_cyclotomic = φ(n); Polynomial.cyclotomic.monic
--     Polynomial.cyclotomic_pos' (x > 1 ⟹ Φ_n(x) > 0)
--     Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval:
--       (q−1)^{φ(n)} < |Φ_n(q)|  — нижняя грань для BV-оценки
--     Polynomial.sub_one_lt_natAbs_cyclotomic_eval: q−1 < |Φ_n(q)|
--   мосты ℤ ↔ ZMod: Polynomial.cyclotomic.eval_apply,
--     ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.natCast_eq_zero_iff
-- ============================================================
#check Polynomial.prod_cyclotomic_eq_X_pow_sub_one
#check Polynomial.cyclotomic.dvd_X_pow_sub_one
#check isRoot_cyclotomic_iff
#check IsPrimitiveRoot.isRoot_cyclotomic
#check IsPrimitiveRoot.iff_orderOf
#check orderOf_root_cyclotomic_dvd
#check coprime_of_root_cyclotomic
#check Polynomial.cyclotomic.irreducible
#check Polynomial.cyclotomic.irreducible_rat
#check Polynomial.cyclotomic.isCoprime_rat
#check Polynomial.natDegree_cyclotomic
#check Polynomial.cyclotomic_pos'
#check Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval
#check Polynomial.sub_one_lt_natAbs_cyclotomic_eval
#check Polynomial.cyclotomic.eval_apply
#check ZMod.intCast_zmod_eq_zero_iff_dvd
#check ZMod.natCast_eq_zero_iff
#check Int.natAbs_of_nonneg
#check Int.toNat_of_nonneg
#check Nat.exists_prime_and_dvd

-- ============================================================
-- §7. BV-ШАГ для T = p^k (простая степень): у Φ_{p^k}(10) есть
--      простой делитель q ≠ p (тогда q ∤ p^k — примитивный делитель).
--
-- МАТЕМАТИКА. Φ_{p^k}(X)·(X^{p^{k−1}} − 1) = X^{p^k} − 1 (mathlib
-- cyclotomic_prime_pow_mul_X_pow_sub_one); при X = 10:
--   Φ_{p^k}(10)·(10^{p^{k−1}} − 1) = 10^{p^k} − 1.                 (∗)
-- p ≠ 3: 10^{p^k} ≡ 10 ≢ 1 (mod p) (Ферма в ZMod p: x^{p^k} = x),
--   значит p ∤ (10^{p^k} − 1), а из (∗) и p ∤ Φ_{p^k}(10): любой
--   простой делитель Φ_{p^k}(10) (Φ > 1) ≠ p.  p = 3 — единственное
--   исключение (10 ≡ 1 mod 3): Φ_{3^k}(10) ≡ 3 (mod 9), т.е.
--   3 | Φ ровно один раз, и Φ > 3 ⟹ частное Φ/3 > 1 имеет простой
--   делитель q ≠ 3.
-- ============================================================

/-- значение-тождество Φ_{p^(k+1)}(10)·(10^{p^k} − 1) = 10^{p^(k+1)} − 1 (в ℤ),
из mathlib Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one подстановкой X = 10. -/
theorem cyclotomic10_prime_pow_mul_sub_one (p k : ℕ) [Fact p.Prime] :
    cyclotomic10 (p ^ (k + 1)) * ((10 : ℤ) ^ p ^ k - 1) = (10 : ℤ) ^ p ^ (k + 1) - 1 := by
  have h := Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one (R := ℤ) (p := p) (k := k)
  apply_fun (fun P : ℤ[X] => P.eval (10 : ℤ)) at h
  simpa [cyclotomic10, eval_mul, eval_sub, eval_pow] using h

/-- нижняя грань BV: 9^{φ(T)} < Φ_T(10) при T ≥ 2. -/
theorem cyclotomic10_lower_bound {T : ℕ} (hT : 2 ≤ T) :
    (9 : ℤ) ^ T.totient < cyclotomic10 T := by
  have hbigN : (9 : ℕ) ^ T.totient < (cyclotomic10 T).natAbs := by
    simpa [cyclotomic10] using
      (Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := T) (q := 10)
        (by omega : 1 < T) (by norm_num : 10 ≠ 1))
  have hpos : 0 < cyclotomic10 T := cyclotomic10_pos T
  have hz : ((cyclotomic10 T).natAbs : ℤ) = cyclotomic10 T :=
    Int.natAbs_of_nonneg (le_of_lt hpos)
  have hbig : (9 : ℤ) ^ T.totient < cyclotomic10 T := by
    have hc : ((9 : ℕ) ^ T.totient : ℤ) < ((cyclotomic10 T).natAbs : ℤ) := by
      exact_mod_cast hbigN
    simpa [hz] using hc
  exact hbig

/-- мост-переброс значения в ZMod: (cyclotomic10 T : ZMod q)
= (cyclotomic T (ZMod q)).eval (10 : ZMod q). -/
lemma cyclotomic10_cast_zmod (T q : ℕ) :
    ((cyclotomic10 T : ℤ) : ZMod q) =
      (Polynomial.cyclotomic T (ZMod q)).eval (10 : ZMod q) := by
  rw [zmod10_eq_intCast q]
  rw [Polynomial.cyclotomic.eval_apply (q := (10 : ℤ)) (n := T) (f := Int.castRingHom (ZMod q))]
  simp [cyclotomic10]

/-- Φ_{p^k}(10) ≥ 2 при p простом, k ≥ 1 (нужно: Φ > 1 ⟹ есть простой
делитель). -/
lemma prime_pow_two_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : 2 ≤ p ^ k := by
  have hpk : p ≤ p ^ k := by
    simpa using (pow_le_pow_right₀ hp.one_lt.le hk)
  exact le_trans hp.two_le hpk

/-- p ≠ 3 простое ⟹ p ∤ (10^{p^k} − 1) в ℤ: 10^{p^k} ≡ 10 (mod p)
(ZMod.pow_card_pow), а 10 ≢ 1 (mod p) (иначе p | 9 и p = 3). -/
theorem prime_not_dvd_ten_pow_sub_one {p k : ℕ} [Fact p.Prime] (_hk : 1 ≤ k)
    (hp3 : p ≠ 3) : ¬ (p : ℤ) ∣ (10 : ℤ) ^ p ^ k - 1 := by
  have hp : p.Prime := Fact.out
  intro hpA
  have hz0 : (10 : ZMod p) ^ p ^ k - 1 = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((10 : ℤ) ^ p ^ k - 1) p).mpr hpA
    simpa using hz
  have h10e : (10 : ZMod p) ^ p ^ k = (10 : ZMod p) := by simp
  have hz0' : (10 : ZMod p) - 1 = 0 := by
    simpa [h10e] using hz0
  have h10eq1 : (10 : ZMod p) = 1 := sub_eq_zero.mp hz0'
  have hmodeq : 10 ≡ 1 [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff 10 1 p).mp (by simpa using h10eq1)
  have hmodeq' : 1 ≡ 10 [MOD p] := hmodeq.symm
  have hp9 : p ∣ 9 := by
    have hd : p ∣ 10 - 1 := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 10)).mp hmodeq'
    norm_num at hd
    exact hd
  have hp3dvd : p ∣ 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num] at hp9
    exact hp.dvd_of_dvd_pow hp9
  have hp3' : p = 3 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hp3dvd with h1 | h3
    · exact False.elim (hp.ne_one h1)
    · exact h3
  exact hp3 hp3'

/-- p ≠ 3 простое, k ≥ 1 ⟹ p ∤ Φ_{p^k}(10): Φ_{p^k}(10)·(10^{p^{k−1}} − 1)
= 10^{p^k} − 1 (cyclotomic10_prime_pow_mul_sub_one), а правая часть не
делится на p (prime_not_dvd_ten_pow_sub_one). -/
theorem prime_not_dvd_cyclotomic10_prime_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hp3 : p ≠ 3) : ¬ (p : ℤ) ∣ cyclotomic10 (p ^ k) := by
  have hk' : k - 1 + 1 = k := by omega
  have hA : ¬ (p : ℤ) ∣ (10 : ℤ) ^ p ^ k - 1 := prime_not_dvd_ten_pow_sub_one hk hp3
  intro hdiv
  have hId := cyclotomic10_prime_pow_mul_sub_one (p := p) (k := k - 1)
  rw [hk'] at hId
  have hpAb : (p : ℤ) ∣ cyclotomic10 (p ^ k) * ((10 : ℤ) ^ p ^ (k - 1) - 1) :=
    dvd_mul_of_dvd_left hdiv _
  exact hA (by simpa [hId] using hpAb)

/-- Φ_{3^k}(10) ≡ 3 (mod 9) при k ≥ 1: в ZMod 9 точка 10 = 1, а
eval 1 (Φ_{3^k}) = 3 (mathlib eval_one_cyclotomic_prime_pow). -/
lemma cyclotomic10_three_pow_zmod9 {k : ℕ} (hk : 1 ≤ k) :
    ((cyclotomic10 (3 ^ k) : ℤ) : ZMod 9) = (3 : ZMod 9) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [show 3 ^ k = 3 ^ (k - 1 + 1) by
    congr 1
    omega]
  rw [cyclotomic10_cast_zmod (3 ^ (k - 1 + 1)) 9]
  have hx : (10 : ZMod 9) = 1 := by decide
  rw [hx]
  rw [Polynomial.eval_one_cyclotomic_prime_pow (R := ZMod 9) (p := 3) (k := k - 1)]
  norm_num

/-- 9 | (Φ_{3^k}(10) − 3) при k ≥ 1: Φ_{3^k}(10) ≡ 3 (mod 9)
(cyclotomic10_three_pow_zmod9); отсюда и 3 | Φ, и ¬ 9 | Φ (чисто над ℤ). -/
lemma nine_dvd_cyclotomic10_three_pow_sub_three {k : ℕ} (hk : 1 ≤ k) :
    (9 : ℤ) ∣ cyclotomic10 (3 ^ k) - 3 := by
  have hz := cyclotomic10_three_pow_zmod9 hk
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (cyclotomic10 (3 ^ k) - 3) 9).mp
  rw [Int.cast_sub]
  rw [hz]
  norm_num

/-- φ(3^k) = 2·3^{k−1} ≥ 2 при k ≥ 1 (mathlib totient_prime_pow). -/
lemma totient_three_pow_two_le {k : ℕ} (hk : 1 ≤ k) : 2 ≤ (3 ^ k).totient := by
  rw [Nat.totient_prime_pow (p := 3) (by norm_num : Nat.Prime 3) hk]
  rw [show (3 - 1 : ℕ) = 2 by norm_num]
  have h1 : 1 ≤ 3 ^ (k - 1) := by
    exact Nat.succ_le_of_lt (pow_pos (by norm_num : 0 < 3) (k - 1))
  omega

/-- Φ_{3^k}(10) > 3 при k ≥ 1: 9^{φ(3^k)} < Φ (cyclotomic10_lower_bound),
φ(3^k) ≥ 2 ⟹ 81 ≤ 9^{φ} < Φ. -/
lemma cyclotomic10_three_pow_gt_three {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℤ) < cyclotomic10 (3 ^ k) := by
  have hT : 2 ≤ 3 ^ k := prime_pow_two_le (by norm_num : Nat.Prime 3) hk
  have hlb := cyclotomic10_lower_bound (T := 3 ^ k) hT
  have hφ : 2 ≤ (3 ^ k).totient := totient_three_pow_two_le hk
  have hpow : (9 : ℤ) ^ 2 ≤ (9 : ℤ) ^ (3 ^ k).totient := by
    exact pow_le_pow_right₀ (by norm_num : 1 ≤ (9 : ℤ)) hφ
  nlinarith

/-- BV для p ≠ 3: любой простой делитель Φ_{p^k}(10) не равен p. -/
theorem bv_cyclotomic10_prime_pow_of_ne_three {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hp3 : p ≠ 3) : Cyclotomic10HasFactorNotDvdT (p ^ k) := by
  have hp : p.Prime := Fact.out
  have hnd : ¬ (p : ℤ) ∣ cyclotomic10 (p ^ k) := prime_not_dvd_cyclotomic10_prime_pow hk hp3
  have hT : 2 ≤ p ^ k := prime_pow_two_le hp hk
  rcases exists_prime_dvd_cyclotomic10 hT with ⟨q, hqprime, hqd⟩
  refine ⟨q, hqprime, ?_, hqd⟩
  intro hqT
  have hqeq : q = p := by
    have hqp : q ∣ p := hqprime.dvd_of_dvd_pow hqT
    rcases (Nat.dvd_prime hp).mp hqp with hq1 | hqp'
    · exact False.elim (hqprime.ne_one hq1)
    · exact hqp'
  exact hnd (by simpa [hqeq] using hqd)

/-- BV для p = 3: 3 | Φ_{3^k}(10) ровно один раз (¬ 9 | Φ) и Φ > 3,
значит Φ/3 > 1 имеет простой делитель q ≠ 3. -/
theorem bv_cyclotomic10_three_pow {k : ℕ} (hk : 1 ≤ k) :
    Cyclotomic10HasFactorNotDvdT (3 ^ k) := by
  have h9sub : (9 : ℤ) ∣ cyclotomic10 (3 ^ k) - 3 := nine_dvd_cyclotomic10_three_pow_sub_three hk
  have h3dvd : (3 : ℤ) ∣ cyclotomic10 (3 ^ k) := by
    have h3_9 : (3 : ℤ) ∣ (9 : ℤ) := by norm_num
    have h3sub : (3 : ℤ) ∣ cyclotomic10 (3 ^ k) - 3 := dvd_trans h3_9 h9sub
    have hsum : (3 : ℤ) ∣ (cyclotomic10 (3 ^ k) - 3) + 3 := dvd_add h3sub dvd_rfl
    have hnorm : (cyclotomic10 (3 ^ k) - 3) + 3 = cyclotomic10 (3 ^ k) := by ring
    simpa [hnorm] using hsum
  have h9ndvd : ¬ (9 : ℤ) ∣ cyclotomic10 (3 ^ k) := by
    intro h9
    have hsub : (9 : ℤ) ∣ cyclotomic10 (3 ^ k) - (cyclotomic10 (3 ^ k) - 3) := dvd_sub h9 h9sub
    have hnorm : cyclotomic10 (3 ^ k) - (cyclotomic10 (3 ^ k) - 3) = 3 := by ring
    have hsub' : (9 : ℤ) ∣ (3 : ℤ) := by
      rw [← hnorm]
      exact hsub
    exact (by norm_num : ¬ (9 : ℤ) ∣ (3 : ℤ)) hsub'
  have hgt : (3 : ℤ) < cyclotomic10 (3 ^ k) := cyclotomic10_three_pow_gt_three hk
  rcases h3dvd with ⟨M, hM⟩
  have hMgt1 : 1 < M := by
    have : (3 : ℤ) < (3 : ℤ) * M := by simpa [hM] using hgt
    omega
  rcases exists_prime_dvd_of_one_lt_int hMgt1 with ⟨q, hqprime, hqM⟩
  have hqΦ : (q : ℤ) ∣ cyclotomic10 (3 ^ k) := by
    have hmul : (q : ℤ) ∣ M * (3 : ℤ) := dvd_mul_of_dvd_left hqM (3 : ℤ)
    simpa [hM, mul_comm] using hmul
  have hqne3 : q ≠ 3 := by
    intro hq3'
    have h3M : (3 : ℤ) ∣ M := by simpa [hq3'] using hqM
    rcases h3M with ⟨N, hN⟩
    have h9Φ : (9 : ℤ) ∣ cyclotomic10 (3 ^ k) := by
      refine ⟨N, ?_⟩
      rw [hM, hN]
      ring
    exact h9ndvd h9Φ
  have hqnot : ¬ q ∣ 3 ^ k := by
    intro hqk
    have hq3dvd : q ∣ 3 := hqprime.dvd_of_dvd_pow hqk
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hq3dvd with hq1 | hq3'
    · exact hqprime.ne_one hq1
    · exact hqne3 hq3'
  exact ⟨q, hqprime, hqnot, hqΦ⟩

/-- ГЛАВНЫЙ ИТОГ BV-ШАГА для простых степеней: для p простого, k ≥ 1
у Φ_{p^k}(10) есть простой делитель q, не делящий p^k. -/
theorem bv_cyclotomic10_prime_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    Cyclotomic10HasFactorNotDvdT (p ^ k) := by
  by_cases hp3 : p = 3
  · subst p
    exact bv_cyclotomic10_three_pow hk
  · exact bv_cyclotomic10_prime_pow_of_ne_three hk hp3

-- ============================================================
-- §8. ИТОГ BV-ШАГА: ПОЛНАЯ ЗИГМОНДИ-10 ДЛЯ T = p^k (простая степень);
--      численные свидетели BV-шага для конкретных T (составные, q ∤ T).
-- ============================================================

/-- из BV-свидетеля для конкретного T (q простое, q | Φ_T(10), q ∤ T)
сразу получается примитивный q: orderOf (10 : ZMod q) = T (главная лемма §3). -/
theorem zsigmondy10_of_bv {T : ℕ} (hT : 1 ≤ T) (h : Cyclotomic10HasFactorNotDvdT T) :
    ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = T := by
  rcases h with ⟨q, hqprime, hqT, hqd⟩
  haveI : Fact q.Prime := ⟨hqprime⟩
  exact ⟨q, hqprime, orderOf_eq_T_of_dvd_cyclotomic10 hT hqT hqd⟩

/-- ПОЛНАЯ ЗИГМОНДИ-10 ДЛЯ ПРОСТЫХ СТЕПЕНЕЙ: p простое, k ≥ 1
⟹ существует простое q с orderOf (10 : ZMod q) = p^k (BV-шаг §7 +
главная лемма §3; q — примитивный делитель 10^{p^k} − 1). -/
theorem zsigmondy10_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = p ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact zsigmondy10_of_bv (T := p ^ k)
    (by
      have h2 := prime_pow_two_le hp hk
      omega)
    (bv_cyclotomic10_prime_pow (p := p) (k := k) hk)

/-- orderOf (b : ZMod p) = N по проверке степеней: b^N = 1 (N ≠ 0) и
b^d ≠ 1 для всех собственных делителей d | N, d < N
(установленный в проекте приём численных свидетелей, ср. x_alt_kn). -/
lemma orderOf_eq_of_pow_check {p b N : ℕ} (hN : N ≠ 0)
    (hpow : (b : ZMod p) ^ N = 1)
    (hne : ∀ d : ℕ, d ∣ N → d < N → (b : ZMod p) ^ d ≠ 1) :
    orderOf (b : ZMod p) = N := by
  have hdvd : orderOf (b : ZMod p) ∣ N :=
    (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpow
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · by_contra hlt
    have hord_ne : orderOf (b : ZMod p) ≠ N := by
      intro heq
      exact hlt (le_of_eq heq.symm)
    have hlt' : orderOf (b : ZMod p) < N :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hord_ne
    exact (hne (orderOf (b : ZMod p)) hdvd hlt') (pow_orderOf_eq_one (x := (b : ZMod p)))

-- численные свидетели ПОЛНОЙ Зигмонди-10 для конкретных T (в т.ч. составных,
-- не простых степеней): q берём из зонда T → q_min (ath/docs/zsigmondy_full_probe.md,
-- q_min | Φ_T(10), q_min ∤ T всегда); в Lean порядок проверяется по степеням
-- (orderOf_eq_of_pow_check, decide), а q | Φ_T(10) следует из
-- dvd_cyclotomic10_of_orderOf (шаг 4, обратный мост).

/-- ord_7(10) = 6. -/
lemma hord_six : orderOf (10 : ZMod 7) = 6 := by
  refine orderOf_eq_of_pow_check (p := 7) (b := 10) (N := 6) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

theorem zsigmondy10_six : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 6 :=
  ⟨7, by norm_num, hord_six⟩

theorem bv_cyclotomic10_six : Cyclotomic10HasFactorNotDvdT 6 := by
  haveI : Fact (7).Prime := ⟨by norm_num⟩
  have hdiv : (7 : ℤ) ∣ cyclotomic10 6 := dvd_cyclotomic10_of_orderOf (T := 6) (q := 7)
    (by norm_num) hord_six
  exact ⟨7, by norm_num, by norm_num, hdiv⟩

/-- ord_31(10) = 15. -/
lemma hord_fifteen : orderOf (10 : ZMod 31) = 15 := by
  refine orderOf_eq_of_pow_check (p := 31) (b := 10) (N := 15) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 3 ∨ d = 5 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

theorem zsigmondy10_fifteen : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 15 :=
  ⟨31, by norm_num, hord_fifteen⟩

theorem bv_cyclotomic10_fifteen : Cyclotomic10HasFactorNotDvdT 15 := by
  haveI : Fact (31).Prime := ⟨by norm_num⟩
  have hdiv : (31 : ℤ) ∣ cyclotomic10 15 := dvd_cyclotomic10_of_orderOf (T := 15) (q := 31)
    (by norm_num) hord_fifteen
  exact ⟨31, by norm_num, by norm_num, hdiv⟩

/-- ord_19(10) = 18. -/
lemma hord_eighteen : orderOf (10 : ZMod 19) = 18 := by
  refine orderOf_eq_of_pow_check (p := 19) (b := 10) (N := 18) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

theorem zsigmondy10_eighteen : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 18 :=
  ⟨19, by norm_num, hord_eighteen⟩

theorem bv_cyclotomic10_eighteen : Cyclotomic10HasFactorNotDvdT 18 := by
  haveI : Fact (19).Prime := ⟨by norm_num⟩
  have hdiv : (19 : ℤ) ∣ cyclotomic10 18 := dvd_cyclotomic10_of_orderOf (T := 18) (q := 19)
    (by norm_num) hord_eighteen
  exact ⟨19, by norm_num, by norm_num, hdiv⟩

/-- ord_43(10) = 21. -/
lemma hord_twentyone : orderOf (10 : ZMod 43) = 21 := by
  refine orderOf_eq_of_pow_check (p := 43) (b := 10) (N := 21) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 3 ∨ d = 7 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

theorem zsigmondy10_twentyone : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 21 :=
  ⟨43, by norm_num, hord_twentyone⟩

theorem bv_cyclotomic10_twentyone : Cyclotomic10HasFactorNotDvdT 21 := by
  haveI : Fact (43).Prime := ⟨by norm_num⟩
  have hdiv : (43 : ℤ) ∣ cyclotomic10 21 := dvd_cyclotomic10_of_orderOf (T := 21) (q := 43)
    (by norm_num) hord_twentyone
  exact ⟨43, by norm_num, by norm_num, hdiv⟩

/-- ord_23(10) = 22. -/
lemma hord_twentytwo : orderOf (10 : ZMod 23) = 22 := by
  refine orderOf_eq_of_pow_check (p := 23) (b := 10) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

theorem zsigmondy10_twentytwo : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 22 :=
  ⟨23, by norm_num, hord_twentytwo⟩

theorem bv_cyclotomic10_twentytwo : Cyclotomic10HasFactorNotDvdT 22 := by
  haveI : Fact (23).Prime := ⟨by norm_num⟩
  have hdiv : (23 : ℤ) ∣ cyclotomic10 22 := dvd_cyclotomic10_of_orderOf (T := 22) (q := 23)
    (by norm_num) hord_twentytwo
  exact ⟨23, by norm_num, by norm_num, hdiv⟩

/-- ord_29(10) = 28. -/
lemma hord_twentyeight : orderOf (10 : ZMod 29) = 28 := by
  refine orderOf_eq_of_pow_check (p := 29) (b := 10) (N := 28) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 7 ∨ d = 14 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

theorem zsigmondy10_twentyeight : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 28 :=
  ⟨29, by norm_num, hord_twentyeight⟩

theorem bv_cyclotomic10_twentyeight : Cyclotomic10HasFactorNotDvdT 28 := by
  haveI : Fact (29).Prime := ⟨by norm_num⟩
  have hdiv : (29 : ℤ) ∣ cyclotomic10 28 := dvd_cyclotomic10_of_orderOf (T := 28) (q := 29)
    (by norm_num) hord_twentyeight
  exact ⟨29, by norm_num, by norm_num, hdiv⟩

-- ============================================================
-- §9. МАССОВЫЕ ЧИСЛЕННЫЕ СВИДЕТЕЛИ BV-ШАГА (СОСТАВНЫЕ T ≤ 100)
--      + СТРУКТУРА LTE-ПЛАНА ДЛЯ ПРОИЗВОЛЬНОГО T (комментарий)
--
-- ПОКРЫТИЕ (вместе с §7, §8). Для T = p^k (в т.ч. простые T = p^1) BV-шаг
-- доказан безусловно: bv_cyclotomic10_prime_pow (§7). Ниже — численные
-- свидетели для КАЖДОГО составного T с ≥ 2 различными простыми делителями
-- из диапазона 10 ≤ T ≤ 100. «Тяжёлый» список зонда (q_min > 7.5·10^8; ср.
-- q_min-таблицу в ath/docs/zsigmondy_full_probe.md) был
-- {36, 38, 39, 48, 62, 65, 76, 82, 93}; из него в конце §9 (§9C) добавлены
-- kernel-свидетели для T = 36 (q = 999999000001 ≈ 10^12) и T = 65
-- (q = 162503518711 ≈ 1.6·10^11): norm_num-проверка простоты перебором до
-- √q ≈ 10^6 — практический предел приёма (~1 мин на число). Оставшиеся
-- T ∈ {38, 39, 48, 62, 76, 82, 93} остаются без kernel-свидетеля: их q_min
-- ≥ 1.6·10^16 (перебор до √q ≥ 10^8 вне практики; для них нужен
-- Pocklington-сертификат — см. §9C). Итог: Cyclotomic10HasFactorNotDvdT T
-- доказан/засвидетельствован для всех T ≤ 100, кроме семи: {38, 39, 48,
-- 62, 76, 82, 93}.
--
-- МЕТОД СВИДЕТЕЛЯ (q — из зонда: q_min = наименьший q ≡ 1 (mod T) с
-- ord_q(10) = T; python-верификация каждого q: простое, 10^T ≡ 1 (mod q),
-- 10^{T/p} ≢ 1 (mod q) для всех простых p | T):
--   hord_wT : orderOf (10 : ZMod q) = T — проверка степеней по всем
--     собственным делителям d | T (orderOf_eq_of_pow_check, decide);
--   q | Φ_T(10) — обратный мост dvd_cyclotomic10_of_orderOf (§4);
--   bv_cyclotomic10_wT : Cyclotomic10HasFactorNotDvdT T.
-- set_option maxRecDepth 100000 нужно для kernel-проверки простоты q
-- (norm_num; q вплоть до 6·10^8 — перебор делителей до √q).
--
-- LTE-ПЛАН ДЛЯ ПРОИЗВОЛЬНОГО T (остаток def-цели Cyclotomic10HasFactorNotDvdT;
-- НЕ формализован; кирпичи mathlib — см. #check-отчёт и Expand.lean):
--   (A) q-редукция: T = q^e·m (q^e || T, q ∤ m) ⟹ в ℤ[X]
--       Φ_{q^e m}(X) = Φ_m(X^{q^e}) / Φ_m(X^{q^{e−1}}), т.е.
--       Φ_T(X)·Φ_m(X^{q^{e−1}}) = Φ_m(X^{q^e}) — из mathlib
--       (Cyclotomic/Expand.lean): cyclotomic_expand_eq_cyclotomic_mul
--       (p ∤ n: expand p Φ_n = Φ_{np}·Φ_n) + cyclotomic_expand_eq_cyclotomic
--       (p ∣ n: expand p Φ_n = Φ_{np}) + expand_eval; при X = 10 — первый шаг
--       формализован ниже (cyclotomic10_expand_mul_prime).
--   (B) 10^{q^j} ≡ 10 (mod q) (q^j ≡ 1 (mod q−1)) ⟹
--       Φ_m(10^{q^j}) ≡ Φ_m(10) (mod q); поэтому для q | T, q ∤ 10:
--       v_q(Φ_T(10)) > 0 ⟹ q | Φ_m(10) ⟹ ord_q(10) = m (главная лемма §3,
--       q ∤ m) ⟹ m | q − 1. (q = 3 — особый: 3 | Φ_m(10) лишь при m = 1,
--       т.е. T = 3^e — уже §7.)
--   (C) показатель: при ord_q(b) = m из ∏_{d | m} Φ_d(b) = b^m − 1
--       (обобщение §5 на b) собственные d | m не дают q-вклада (иначе
--       ord_q(b) = d < m), ⟹ v_q(Φ_m(b)) = v_q(b^m − 1); LTE
--       v_q(10^{m·q^j} − 1) = v_q(10^m − 1) + j (q нечётно, q ∤ 10) даёт
--       v_q(Φ_T(10)) = v_q(Φ_m(10^{q^e})) − v_q(Φ_m(10^{q^{e−1}})) = 1.
--   (D) BV-противоречие: если все простые делители Φ_T(10) делят T, то по (C)
--       Φ_T(10) = ∏_{q | T} q^{v_q}, v_q ∈ {0,1}, ≤ rad(T) ≤ T, а нижняя
--       грань cyclotomic10_lower_bound (§7) даёт 9^{φ(T)} < Φ_T(10); остаётся
--       несведённая арифметическая оценка «T < 9^{φ(T)} для всех T ≥ 2»
--       (Nat-лемма о φ). Формализация (A)–(C) требует: LTE для ℕ
--       (v_q(10^{Nq} − 1) = v_q(10^N − 1) + 1), Nat.factorization-арифметику,
--       обобщение §3/§4 на базу b = 10^{q^j}.
-- ============================================================
set_option maxRecDepth 100000

/-- ord_{9091}(10) = 10: q = 9091 — примитивный делитель 10^10 − 1,
(q | Φ_{10}(10), q ∤ 10; значение q из зонда T → q_min). -/
lemma hord_w10 : orderOf (10 : ZMod 9091) = 10 := by
  refine orderOf_eq_of_pow_check (p := 9091) (b := 10) (N := 10) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w10 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 10 :=
  ⟨9091, by norm_num, hord_w10⟩

theorem bv_cyclotomic10_w10 : Cyclotomic10HasFactorNotDvdT 10 := by
  haveI : Fact (9091).Prime := ⟨by norm_num⟩
  have hdiv : (9091 : ℤ) ∣ cyclotomic10 10 := dvd_cyclotomic10_of_orderOf (T := 10) (q := 9091)
    (by norm_num) hord_w10
  exact ⟨9091, Fact.out, by norm_num, hdiv⟩

/-- ord_{9901}(10) = 12: q = 9901 — примитивный делитель 10^12 − 1,
(q | Φ_{12}(10), q ∤ 12; значение q из зонда T → q_min). -/
lemma hord_w12 : orderOf (10 : ZMod 9901) = 12 := by
  refine orderOf_eq_of_pow_check (p := 9901) (b := 10) (N := 12) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w12 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 12 :=
  ⟨9901, by norm_num, hord_w12⟩

theorem bv_cyclotomic10_w12 : Cyclotomic10HasFactorNotDvdT 12 := by
  haveI : Fact (9901).Prime := ⟨by norm_num⟩
  have hdiv : (9901 : ℤ) ∣ cyclotomic10 12 := dvd_cyclotomic10_of_orderOf (T := 12) (q := 9901)
    (by norm_num) hord_w12
  exact ⟨9901, Fact.out, by norm_num, hdiv⟩

/-- ord_{909091}(10) = 14: q = 909091 — примитивный делитель 10^14 − 1,
(q | Φ_{14}(10), q ∤ 14; значение q из зонда T → q_min). -/
lemma hord_w14 : orderOf (10 : ZMod 909091) = 14 := by
  refine orderOf_eq_of_pow_check (p := 909091) (b := 10) (N := 14) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w14 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 14 :=
  ⟨909091, by norm_num, hord_w14⟩

theorem bv_cyclotomic10_w14 : Cyclotomic10HasFactorNotDvdT 14 := by
  haveI : Fact (909091).Prime := ⟨by norm_num⟩
  have hdiv : (909091 : ℤ) ∣ cyclotomic10 14 := dvd_cyclotomic10_of_orderOf (T := 14) (q := 909091)
    (by norm_num) hord_w14
  exact ⟨909091, Fact.out, by norm_num, hdiv⟩

/-- ord_{3541}(10) = 20: q = 3541 — примитивный делитель 10^20 − 1,
(q | Φ_{20}(10), q ∤ 20; значение q из зонда T → q_min). -/
lemma hord_w20 : orderOf (10 : ZMod 3541) = 20 := by
  refine orderOf_eq_of_pow_check (p := 3541) (b := 10) (N := 20) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w20 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 20 :=
  ⟨3541, by norm_num, hord_w20⟩

theorem bv_cyclotomic10_w20 : Cyclotomic10HasFactorNotDvdT 20 := by
  haveI : Fact (3541).Prime := ⟨by norm_num⟩
  have hdiv : (3541 : ℤ) ∣ cyclotomic10 20 := dvd_cyclotomic10_of_orderOf (T := 20) (q := 3541)
    (by norm_num) hord_w20
  exact ⟨3541, Fact.out, by norm_num, hdiv⟩

/-- ord_{99990001}(10) = 24: q = 99990001 — примитивный делитель 10^24 − 1,
(q | Φ_{24}(10), q ∤ 24; значение q из зонда T → q_min). -/
lemma hord_w24 : orderOf (10 : ZMod 99990001) = 24 := by
  refine orderOf_eq_of_pow_check (p := 99990001) (b := 10) (N := 24) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w24 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 24 :=
  ⟨99990001, by norm_num, hord_w24⟩

theorem bv_cyclotomic10_w24 : Cyclotomic10HasFactorNotDvdT 24 := by
  haveI : Fact (99990001).Prime := ⟨by norm_num⟩
  have hdiv : (99990001 : ℤ) ∣ cyclotomic10 24 := dvd_cyclotomic10_of_orderOf (T := 24) (q := 99990001)
    (by norm_num) hord_w24
  exact ⟨99990001, Fact.out, by norm_num, hdiv⟩

/-- ord_{859}(10) = 26: q = 859 — примитивный делитель 10^26 − 1,
(q | Φ_{26}(10), q ∤ 26; значение q из зонда T → q_min). -/
lemma hord_w26 : orderOf (10 : ZMod 859) = 26 := by
  refine orderOf_eq_of_pow_check (p := 859) (b := 10) (N := 26) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w26 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 26 :=
  ⟨859, by norm_num, hord_w26⟩

theorem bv_cyclotomic10_w26 : Cyclotomic10HasFactorNotDvdT 26 := by
  haveI : Fact (859).Prime := ⟨by norm_num⟩
  have hdiv : (859 : ℤ) ∣ cyclotomic10 26 := dvd_cyclotomic10_of_orderOf (T := 26) (q := 859)
    (by norm_num) hord_w26
  exact ⟨859, Fact.out, by norm_num, hdiv⟩

/-- ord_{211}(10) = 30: q = 211 — примитивный делитель 10^30 − 1,
(q | Φ_{30}(10), q ∤ 30; значение q из зонда T → q_min). -/
lemma hord_w30 : orderOf (10 : ZMod 211) = 30 := by
  refine orderOf_eq_of_pow_check (p := 211) (b := 10) (N := 30) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w30 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 30 :=
  ⟨211, by norm_num, hord_w30⟩

theorem bv_cyclotomic10_w30 : Cyclotomic10HasFactorNotDvdT 30 := by
  haveI : Fact (211).Prime := ⟨by norm_num⟩
  have hdiv : (211 : ℤ) ∣ cyclotomic10 30 := dvd_cyclotomic10_of_orderOf (T := 30) (q := 211)
    (by norm_num) hord_w30
  exact ⟨211, Fact.out, by norm_num, hdiv⟩

/-- ord_{67}(10) = 33: q = 67 — примитивный делитель 10^33 − 1,
(q | Φ_{33}(10), q ∤ 33; значение q из зонда T → q_min). -/
lemma hord_w33 : orderOf (10 : ZMod 67) = 33 := by
  refine orderOf_eq_of_pow_check (p := 67) (b := 10) (N := 33) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w33 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 33 :=
  ⟨67, by norm_num, hord_w33⟩

theorem bv_cyclotomic10_w33 : Cyclotomic10HasFactorNotDvdT 33 := by
  haveI : Fact (67).Prime := ⟨by norm_num⟩
  have hdiv : (67 : ℤ) ∣ cyclotomic10 33 := dvd_cyclotomic10_of_orderOf (T := 33) (q := 67)
    (by norm_num) hord_w33
  exact ⟨67, Fact.out, by norm_num, hdiv⟩

/-- ord_{103}(10) = 34: q = 103 — примитивный делитель 10^34 − 1,
(q | Φ_{34}(10), q ∤ 34; значение q из зонда T → q_min). -/
lemma hord_w34 : orderOf (10 : ZMod 103) = 34 := by
  refine orderOf_eq_of_pow_check (p := 103) (b := 10) (N := 34) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w34 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 34 :=
  ⟨103, by norm_num, hord_w34⟩

theorem bv_cyclotomic10_w34 : Cyclotomic10HasFactorNotDvdT 34 := by
  haveI : Fact (103).Prime := ⟨by norm_num⟩
  have hdiv : (103 : ℤ) ∣ cyclotomic10 34 := dvd_cyclotomic10_of_orderOf (T := 34) (q := 103)
    (by norm_num) hord_w34
  exact ⟨103, Fact.out, by norm_num, hdiv⟩

/-- ord_{71}(10) = 35: q = 71 — примитивный делитель 10^35 − 1,
(q | Φ_{35}(10), q ∤ 35; значение q из зонда T → q_min). -/
lemma hord_w35 : orderOf (10 : ZMod 71) = 35 := by
  refine orderOf_eq_of_pow_check (p := 71) (b := 10) (N := 35) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w35 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 35 :=
  ⟨71, by norm_num, hord_w35⟩

theorem bv_cyclotomic10_w35 : Cyclotomic10HasFactorNotDvdT 35 := by
  haveI : Fact (71).Prime := ⟨by norm_num⟩
  have hdiv : (71 : ℤ) ∣ cyclotomic10 35 := dvd_cyclotomic10_of_orderOf (T := 35) (q := 71)
    (by norm_num) hord_w35
  exact ⟨71, Fact.out, by norm_num, hdiv⟩

/-- ord_{1676321}(10) = 40: q = 1676321 — примитивный делитель 10^40 − 1,
(q | Φ_{40}(10), q ∤ 40; значение q из зонда T → q_min). -/
lemma hord_w40 : orderOf (10 : ZMod 1676321) = 40 := by
  refine orderOf_eq_of_pow_check (p := 1676321) (b := 10) (N := 40) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w40 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 40 :=
  ⟨1676321, by norm_num, hord_w40⟩

theorem bv_cyclotomic10_w40 : Cyclotomic10HasFactorNotDvdT 40 := by
  haveI : Fact (1676321).Prime := ⟨by norm_num⟩
  have hdiv : (1676321 : ℤ) ∣ cyclotomic10 40 := dvd_cyclotomic10_of_orderOf (T := 40) (q := 1676321)
    (by norm_num) hord_w40
  exact ⟨1676321, Fact.out, by norm_num, hdiv⟩

/-- ord_{127}(10) = 42: q = 127 — примитивный делитель 10^42 − 1,
(q | Φ_{42}(10), q ∤ 42; значение q из зонда T → q_min). -/
lemma hord_w42 : orderOf (10 : ZMod 127) = 42 := by
  refine orderOf_eq_of_pow_check (p := 127) (b := 10) (N := 42) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w42 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 42 :=
  ⟨127, by norm_num, hord_w42⟩

theorem bv_cyclotomic10_w42 : Cyclotomic10HasFactorNotDvdT 42 := by
  haveI : Fact (127).Prime := ⟨by norm_num⟩
  have hdiv : (127 : ℤ) ∣ cyclotomic10 42 := dvd_cyclotomic10_of_orderOf (T := 42) (q := 127)
    (by norm_num) hord_w42
  exact ⟨127, Fact.out, by norm_num, hdiv⟩

/-- ord_{89}(10) = 44: q = 89 — примитивный делитель 10^44 − 1,
(q | Φ_{44}(10), q ∤ 44; значение q из зонда T → q_min). -/
lemma hord_w44 : orderOf (10 : ZMod 89) = 44 := by
  refine orderOf_eq_of_pow_check (p := 89) (b := 10) (N := 44) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w44 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 44 :=
  ⟨89, by norm_num, hord_w44⟩

theorem bv_cyclotomic10_w44 : Cyclotomic10HasFactorNotDvdT 44 := by
  haveI : Fact (89).Prime := ⟨by norm_num⟩
  have hdiv : (89 : ℤ) ∣ cyclotomic10 44 := dvd_cyclotomic10_of_orderOf (T := 44) (q := 89)
    (by norm_num) hord_w44
  exact ⟨89, Fact.out, by norm_num, hdiv⟩

/-- ord_{238681}(10) = 45: q = 238681 — примитивный делитель 10^45 − 1,
(q | Φ_{45}(10), q ∤ 45; значение q из зонда T → q_min). -/
lemma hord_w45 : orderOf (10 : ZMod 238681) = 45 := by
  refine orderOf_eq_of_pow_check (p := 238681) (b := 10) (N := 45) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w45 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 45 :=
  ⟨238681, by norm_num, hord_w45⟩

theorem bv_cyclotomic10_w45 : Cyclotomic10HasFactorNotDvdT 45 := by
  haveI : Fact (238681).Prime := ⟨by norm_num⟩
  have hdiv : (238681 : ℤ) ∣ cyclotomic10 45 := dvd_cyclotomic10_of_orderOf (T := 45) (q := 238681)
    (by norm_num) hord_w45
  exact ⟨238681, Fact.out, by norm_num, hdiv⟩

/-- ord_{47}(10) = 46: q = 47 — примитивный делитель 10^46 − 1,
(q | Φ_{46}(10), q ∤ 46; значение q из зонда T → q_min). -/
lemma hord_w46 : orderOf (10 : ZMod 47) = 46 := by
  refine orderOf_eq_of_pow_check (p := 47) (b := 10) (N := 46) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w46 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 46 :=
  ⟨47, by norm_num, hord_w46⟩

theorem bv_cyclotomic10_w46 : Cyclotomic10HasFactorNotDvdT 46 := by
  haveI : Fact (47).Prime := ⟨by norm_num⟩
  have hdiv : (47 : ℤ) ∣ cyclotomic10 46 := dvd_cyclotomic10_of_orderOf (T := 46) (q := 47)
    (by norm_num) hord_w46
  exact ⟨47, Fact.out, by norm_num, hdiv⟩

/-- ord_{251}(10) = 50: q = 251 — примитивный делитель 10^50 − 1,
(q | Φ_{50}(10), q ∤ 50; значение q из зонда T → q_min). -/
lemma hord_w50 : orderOf (10 : ZMod 251) = 50 := by
  refine orderOf_eq_of_pow_check (p := 251) (b := 10) (N := 50) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w50 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 50 :=
  ⟨251, by norm_num, hord_w50⟩

theorem bv_cyclotomic10_w50 : Cyclotomic10HasFactorNotDvdT 50 := by
  haveI : Fact (251).Prime := ⟨by norm_num⟩
  have hdiv : (251 : ℤ) ∣ cyclotomic10 50 := dvd_cyclotomic10_of_orderOf (T := 50) (q := 251)
    (by norm_num) hord_w50
  exact ⟨251, Fact.out, by norm_num, hdiv⟩

/-- ord_{613}(10) = 51: q = 613 — примитивный делитель 10^51 − 1,
(q | Φ_{51}(10), q ∤ 51; значение q из зонда T → q_min). -/
lemma hord_w51 : orderOf (10 : ZMod 613) = 51 := by
  refine orderOf_eq_of_pow_check (p := 613) (b := 10) (N := 51) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w51 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 51 :=
  ⟨613, by norm_num, hord_w51⟩

theorem bv_cyclotomic10_w51 : Cyclotomic10HasFactorNotDvdT 51 := by
  haveI : Fact (613).Prime := ⟨by norm_num⟩
  have hdiv : (613 : ℤ) ∣ cyclotomic10 51 := dvd_cyclotomic10_of_orderOf (T := 51) (q := 613)
    (by norm_num) hord_w51
  exact ⟨613, Fact.out, by norm_num, hdiv⟩

/-- ord_{521}(10) = 52: q = 521 — примитивный делитель 10^52 − 1,
(q | Φ_{52}(10), q ∤ 52; значение q из зонда T → q_min). -/
lemma hord_w52 : orderOf (10 : ZMod 521) = 52 := by
  refine orderOf_eq_of_pow_check (p := 521) (b := 10) (N := 52) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w52 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 52 :=
  ⟨521, by norm_num, hord_w52⟩

theorem bv_cyclotomic10_w52 : Cyclotomic10HasFactorNotDvdT 52 := by
  haveI : Fact (521).Prime := ⟨by norm_num⟩
  have hdiv : (521 : ℤ) ∣ cyclotomic10 52 := dvd_cyclotomic10_of_orderOf (T := 52) (q := 521)
    (by norm_num) hord_w52
  exact ⟨521, Fact.out, by norm_num, hdiv⟩

/-- ord_{70541929}(10) = 54: q = 70541929 — примитивный делитель 10^54 − 1,
(q | Φ_{54}(10), q ∤ 54; значение q из зонда T → q_min). -/
lemma hord_w54 : orderOf (10 : ZMod 70541929) = 54 := by
  refine orderOf_eq_of_pow_check (p := 70541929) (b := 10) (N := 54) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w54 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 54 :=
  ⟨70541929, by norm_num, hord_w54⟩

theorem bv_cyclotomic10_w54 : Cyclotomic10HasFactorNotDvdT 54 := by
  haveI : Fact (70541929).Prime := ⟨by norm_num⟩
  have hdiv : (70541929 : ℤ) ∣ cyclotomic10 54 := dvd_cyclotomic10_of_orderOf (T := 54) (q := 70541929)
    (by norm_num) hord_w54
  exact ⟨70541929, Fact.out, by norm_num, hdiv⟩

/-- ord_{1321}(10) = 55: q = 1321 — примитивный делитель 10^55 − 1,
(q | Φ_{55}(10), q ∤ 55; значение q из зонда T → q_min). -/
lemma hord_w55 : orderOf (10 : ZMod 1321) = 55 := by
  refine orderOf_eq_of_pow_check (p := 1321) (b := 10) (N := 55) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w55 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 55 :=
  ⟨1321, by norm_num, hord_w55⟩

theorem bv_cyclotomic10_w55 : Cyclotomic10HasFactorNotDvdT 55 := by
  haveI : Fact (1321).Prime := ⟨by norm_num⟩
  have hdiv : (1321 : ℤ) ∣ cyclotomic10 55 := dvd_cyclotomic10_of_orderOf (T := 55) (q := 1321)
    (by norm_num) hord_w55
  exact ⟨1321, Fact.out, by norm_num, hdiv⟩

/-- ord_{7841}(10) = 56: q = 7841 — примитивный делитель 10^56 − 1,
(q | Φ_{56}(10), q ∤ 56; значение q из зонда T → q_min). -/
lemma hord_w56 : orderOf (10 : ZMod 7841) = 56 := by
  refine orderOf_eq_of_pow_check (p := 7841) (b := 10) (N := 56) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w56 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 56 :=
  ⟨7841, by norm_num, hord_w56⟩

theorem bv_cyclotomic10_w56 : Cyclotomic10HasFactorNotDvdT 56 := by
  haveI : Fact (7841).Prime := ⟨by norm_num⟩
  have hdiv : (7841 : ℤ) ∣ cyclotomic10 56 := dvd_cyclotomic10_of_orderOf (T := 56) (q := 7841)
    (by norm_num) hord_w56
  exact ⟨7841, Fact.out, by norm_num, hdiv⟩

/-- ord_{21319}(10) = 57: q = 21319 — примитивный делитель 10^57 − 1,
(q | Φ_{57}(10), q ∤ 57; значение q из зонда T → q_min). -/
lemma hord_w57 : orderOf (10 : ZMod 21319) = 57 := by
  refine orderOf_eq_of_pow_check (p := 21319) (b := 10) (N := 57) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w57 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 57 :=
  ⟨21319, by norm_num, hord_w57⟩

theorem bv_cyclotomic10_w57 : Cyclotomic10HasFactorNotDvdT 57 := by
  haveI : Fact (21319).Prime := ⟨by norm_num⟩
  have hdiv : (21319 : ℤ) ∣ cyclotomic10 57 := dvd_cyclotomic10_of_orderOf (T := 57) (q := 21319)
    (by norm_num) hord_w57
  exact ⟨21319, Fact.out, by norm_num, hdiv⟩

/-- ord_{59}(10) = 58: q = 59 — примитивный делитель 10^58 − 1,
(q | Φ_{58}(10), q ∤ 58; значение q из зонда T → q_min). -/
lemma hord_w58 : orderOf (10 : ZMod 59) = 58 := by
  refine orderOf_eq_of_pow_check (p := 59) (b := 10) (N := 58) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w58 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 58 :=
  ⟨59, by norm_num, hord_w58⟩

theorem bv_cyclotomic10_w58 : Cyclotomic10HasFactorNotDvdT 58 := by
  haveI : Fact (59).Prime := ⟨by norm_num⟩
  have hdiv : (59 : ℤ) ∣ cyclotomic10 58 := dvd_cyclotomic10_of_orderOf (T := 58) (q := 59)
    (by norm_num) hord_w58
  exact ⟨59, Fact.out, by norm_num, hdiv⟩

/-- ord_{61}(10) = 60: q = 61 — примитивный делитель 10^60 − 1,
(q | Φ_{60}(10), q ∤ 60; значение q из зонда T → q_min). -/
lemma hord_w60 : orderOf (10 : ZMod 61) = 60 := by
  refine orderOf_eq_of_pow_check (p := 61) (b := 10) (N := 60) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w60 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 60 :=
  ⟨61, by norm_num, hord_w60⟩

theorem bv_cyclotomic10_w60 : Cyclotomic10HasFactorNotDvdT 60 := by
  haveI : Fact (61).Prime := ⟨by norm_num⟩
  have hdiv : (61 : ℤ) ∣ cyclotomic10 60 := dvd_cyclotomic10_of_orderOf (T := 60) (q := 61)
    (by norm_num) hord_w60
  exact ⟨61, Fact.out, by norm_num, hdiv⟩

/-- ord_{10837}(10) = 63: q = 10837 — примитивный делитель 10^63 − 1,
(q | Φ_{63}(10), q ∤ 63; значение q из зонда T → q_min). -/
lemma hord_w63 : orderOf (10 : ZMod 10837) = 63 := by
  refine orderOf_eq_of_pow_check (p := 10837) (b := 10) (N := 63) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w63 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 63 :=
  ⟨10837, by norm_num, hord_w63⟩

theorem bv_cyclotomic10_w63 : Cyclotomic10HasFactorNotDvdT 63 := by
  haveI : Fact (10837).Prime := ⟨by norm_num⟩
  have hdiv : (10837 : ℤ) ∣ cyclotomic10 63 := dvd_cyclotomic10_of_orderOf (T := 63) (q := 10837)
    (by norm_num) hord_w63
  exact ⟨10837, Fact.out, by norm_num, hdiv⟩

/-- ord_{599144041}(10) = 66: q = 599144041 — примитивный делитель 10^66 − 1,
(q | Φ_{66}(10), q ∤ 66; значение q из зонда T → q_min). -/
lemma hord_w66 : orderOf (10 : ZMod 599144041) = 66 := by
  refine orderOf_eq_of_pow_check (p := 599144041) (b := 10) (N := 66) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w66 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 66 :=
  ⟨599144041, by norm_num, hord_w66⟩

theorem bv_cyclotomic10_w66 : Cyclotomic10HasFactorNotDvdT 66 := by
  haveI : Fact (599144041).Prime := ⟨by norm_num⟩
  have hdiv : (599144041 : ℤ) ∣ cyclotomic10 66 := dvd_cyclotomic10_of_orderOf (T := 66) (q := 599144041)
    (by norm_num) hord_w66
  exact ⟨599144041, Fact.out, by norm_num, hdiv⟩

/-- ord_{28559389}(10) = 68: q = 28559389 — примитивный делитель 10^68 − 1,
(q | Φ_{68}(10), q ∤ 68; значение q из зонда T → q_min). -/
lemma hord_w68 : orderOf (10 : ZMod 28559389) = 68 := by
  refine orderOf_eq_of_pow_check (p := 28559389) (b := 10) (N := 68) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w68 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 68 :=
  ⟨28559389, by norm_num, hord_w68⟩

theorem bv_cyclotomic10_w68 : Cyclotomic10HasFactorNotDvdT 68 := by
  haveI : Fact (28559389).Prime := ⟨by norm_num⟩
  have hdiv : (28559389 : ℤ) ∣ cyclotomic10 68 := dvd_cyclotomic10_of_orderOf (T := 68) (q := 28559389)
    (by norm_num) hord_w68
  exact ⟨28559389, Fact.out, by norm_num, hdiv⟩

/-- ord_{277}(10) = 69: q = 277 — примитивный делитель 10^69 − 1,
(q | Φ_{69}(10), q ∤ 69; значение q из зонда T → q_min). -/
lemma hord_w69 : orderOf (10 : ZMod 277) = 69 := by
  refine orderOf_eq_of_pow_check (p := 277) (b := 10) (N := 69) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w69 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 69 :=
  ⟨277, by norm_num, hord_w69⟩

theorem bv_cyclotomic10_w69 : Cyclotomic10HasFactorNotDvdT 69 := by
  haveI : Fact (277).Prime := ⟨by norm_num⟩
  have hdiv : (277 : ℤ) ∣ cyclotomic10 69 := dvd_cyclotomic10_of_orderOf (T := 69) (q := 277)
    (by norm_num) hord_w69
  exact ⟨277, Fact.out, by norm_num, hdiv⟩

/-- ord_{4147571}(10) = 70: q = 4147571 — примитивный делитель 10^70 − 1,
(q | Φ_{70}(10), q ∤ 70; значение q из зонда T → q_min). -/
lemma hord_w70 : orderOf (10 : ZMod 4147571) = 70 := by
  refine orderOf_eq_of_pow_check (p := 4147571) (b := 10) (N := 70) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w70 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 70 :=
  ⟨4147571, by norm_num, hord_w70⟩

theorem bv_cyclotomic10_w70 : Cyclotomic10HasFactorNotDvdT 70 := by
  haveI : Fact (4147571).Prime := ⟨by norm_num⟩
  have hdiv : (4147571 : ℤ) ∣ cyclotomic10 70 := dvd_cyclotomic10_of_orderOf (T := 70) (q := 4147571)
    (by norm_num) hord_w70
  exact ⟨4147571, Fact.out, by norm_num, hdiv⟩

/-- ord_{3169}(10) = 72: q = 3169 — примитивный делитель 10^72 − 1,
(q | Φ_{72}(10), q ∤ 72; значение q из зонда T → q_min). -/
lemma hord_w72 : orderOf (10 : ZMod 3169) = 72 := by
  refine orderOf_eq_of_pow_check (p := 3169) (b := 10) (N := 72) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w72 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 72 :=
  ⟨3169, by norm_num, hord_w72⟩

theorem bv_cyclotomic10_w72 : Cyclotomic10HasFactorNotDvdT 72 := by
  haveI : Fact (3169).Prime := ⟨by norm_num⟩
  have hdiv : (3169 : ℤ) ∣ cyclotomic10 72 := dvd_cyclotomic10_of_orderOf (T := 72) (q := 3169)
    (by norm_num) hord_w72
  exact ⟨3169, Fact.out, by norm_num, hdiv⟩

/-- ord_{7253}(10) = 74: q = 7253 — примитивный делитель 10^74 − 1,
(q | Φ_{74}(10), q ∤ 74; значение q из зонда T → q_min). -/
lemma hord_w74 : orderOf (10 : ZMod 7253) = 74 := by
  refine orderOf_eq_of_pow_check (p := 7253) (b := 10) (N := 74) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w74 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 74 :=
  ⟨7253, by norm_num, hord_w74⟩

theorem bv_cyclotomic10_w74 : Cyclotomic10HasFactorNotDvdT 74 := by
  haveI : Fact (7253).Prime := ⟨by norm_num⟩
  have hdiv : (7253 : ℤ) ∣ cyclotomic10 74 := dvd_cyclotomic10_of_orderOf (T := 74) (q := 7253)
    (by norm_num) hord_w74
  exact ⟨7253, Fact.out, by norm_num, hdiv⟩

/-- ord_{151}(10) = 75: q = 151 — примитивный делитель 10^75 − 1,
(q | Φ_{75}(10), q ∤ 75; значение q из зонда T → q_min). -/
lemma hord_w75 : orderOf (10 : ZMod 151) = 75 := by
  refine orderOf_eq_of_pow_check (p := 151) (b := 10) (N := 75) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w75 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 75 :=
  ⟨151, by norm_num, hord_w75⟩

theorem bv_cyclotomic10_w75 : Cyclotomic10HasFactorNotDvdT 75 := by
  haveI : Fact (151).Prime := ⟨by norm_num⟩
  have hdiv : (151 : ℤ) ∣ cyclotomic10 75 := dvd_cyclotomic10_of_orderOf (T := 75) (q := 151)
    (by norm_num) hord_w75
  exact ⟨151, Fact.out, by norm_num, hdiv⟩

/-- ord_{5237}(10) = 77: q = 5237 — примитивный делитель 10^77 − 1,
(q | Φ_{77}(10), q ∤ 77; значение q из зонда T → q_min). -/
lemma hord_w77 : orderOf (10 : ZMod 5237) = 77 := by
  refine orderOf_eq_of_pow_check (p := 5237) (b := 10) (N := 77) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w77 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 77 :=
  ⟨5237, by norm_num, hord_w77⟩

theorem bv_cyclotomic10_w77 : Cyclotomic10HasFactorNotDvdT 77 := by
  haveI : Fact (5237).Prime := ⟨by norm_num⟩
  have hdiv : (5237 : ℤ) ∣ cyclotomic10 77 := dvd_cyclotomic10_of_orderOf (T := 77) (q := 5237)
    (by norm_num) hord_w77
  exact ⟨5237, Fact.out, by norm_num, hdiv⟩

/-- ord_{157}(10) = 78: q = 157 — примитивный делитель 10^78 − 1,
(q | Φ_{78}(10), q ∤ 78; значение q из зонда T → q_min). -/
lemma hord_w78 : orderOf (10 : ZMod 157) = 78 := by
  refine orderOf_eq_of_pow_check (p := 157) (b := 10) (N := 78) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w78 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 78 :=
  ⟨157, by norm_num, hord_w78⟩

theorem bv_cyclotomic10_w78 : Cyclotomic10HasFactorNotDvdT 78 := by
  haveI : Fact (157).Prime := ⟨by norm_num⟩
  have hdiv : (157 : ℤ) ∣ cyclotomic10 78 := dvd_cyclotomic10_of_orderOf (T := 78) (q := 157)
    (by norm_num) hord_w78
  exact ⟨157, Fact.out, by norm_num, hdiv⟩

/-- ord_{5070721}(10) = 80: q = 5070721 — примитивный делитель 10^80 − 1,
(q | Φ_{80}(10), q ∤ 80; значение q из зонда T → q_min). -/
lemma hord_w80 : orderOf (10 : ZMod 5070721) = 80 := by
  refine orderOf_eq_of_pow_check (p := 5070721) (b := 10) (N := 80) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w80 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 80 :=
  ⟨5070721, by norm_num, hord_w80⟩

theorem bv_cyclotomic10_w80 : Cyclotomic10HasFactorNotDvdT 80 := by
  haveI : Fact (5070721).Prime := ⟨by norm_num⟩
  have hdiv : (5070721 : ℤ) ∣ cyclotomic10 80 := dvd_cyclotomic10_of_orderOf (T := 80) (q := 5070721)
    (by norm_num) hord_w80
  exact ⟨5070721, Fact.out, by norm_num, hdiv⟩

/-- ord_{226549}(10) = 84: q = 226549 — примитивный делитель 10^84 − 1,
(q | Φ_{84}(10), q ∤ 84; значение q из зонда T → q_min). -/
lemma hord_w84 : orderOf (10 : ZMod 226549) = 84 := by
  refine orderOf_eq_of_pow_check (p := 226549) (b := 10) (N := 84) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w84 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 84 :=
  ⟨226549, by norm_num, hord_w84⟩

theorem bv_cyclotomic10_w84 : Cyclotomic10HasFactorNotDvdT 84 := by
  haveI : Fact (226549).Prime := ⟨by norm_num⟩
  have hdiv : (226549 : ℤ) ∣ cyclotomic10 84 := dvd_cyclotomic10_of_orderOf (T := 84) (q := 226549)
    (by norm_num) hord_w84
  exact ⟨226549, Fact.out, by norm_num, hdiv⟩

/-- ord_{262533041}(10) = 85: q = 262533041 — примитивный делитель 10^85 − 1,
(q | Φ_{85}(10), q ∤ 85; значение q из зонда T → q_min). -/
lemma hord_w85 : orderOf (10 : ZMod 262533041) = 85 := by
  refine orderOf_eq_of_pow_check (p := 262533041) (b := 10) (N := 85) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w85 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 85 :=
  ⟨262533041, by norm_num, hord_w85⟩

theorem bv_cyclotomic10_w85 : Cyclotomic10HasFactorNotDvdT 85 := by
  haveI : Fact (262533041).Prime := ⟨by norm_num⟩
  have hdiv : (262533041 : ℤ) ∣ cyclotomic10 85 := dvd_cyclotomic10_of_orderOf (T := 85) (q := 262533041)
    (by norm_num) hord_w85
  exact ⟨262533041, Fact.out, by norm_num, hdiv⟩

/-- ord_{57009401}(10) = 86: q = 57009401 — примитивный делитель 10^86 − 1,
(q | Φ_{86}(10), q ∤ 86; значение q из зонда T → q_min). -/
lemma hord_w86 : orderOf (10 : ZMod 57009401) = 86 := by
  refine orderOf_eq_of_pow_check (p := 57009401) (b := 10) (N := 86) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w86 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 86 :=
  ⟨57009401, by norm_num, hord_w86⟩

theorem bv_cyclotomic10_w86 : Cyclotomic10HasFactorNotDvdT 86 := by
  haveI : Fact (57009401).Prime := ⟨by norm_num⟩
  have hdiv : (57009401 : ℤ) ∣ cyclotomic10 86 := dvd_cyclotomic10_of_orderOf (T := 86) (q := 57009401)
    (by norm_num) hord_w86
  exact ⟨57009401, Fact.out, by norm_num, hdiv⟩

/-- ord_{4003}(10) = 87: q = 4003 — примитивный делитель 10^87 − 1,
(q | Φ_{87}(10), q ∤ 87; значение q из зонда T → q_min). -/
lemma hord_w87 : orderOf (10 : ZMod 4003) = 87 := by
  refine orderOf_eq_of_pow_check (p := 4003) (b := 10) (N := 87) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w87 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 87 :=
  ⟨4003, by norm_num, hord_w87⟩

theorem bv_cyclotomic10_w87 : Cyclotomic10HasFactorNotDvdT 87 := by
  haveI : Fact (4003).Prime := ⟨by norm_num⟩
  have hdiv : (4003 : ℤ) ∣ cyclotomic10 87 := dvd_cyclotomic10_of_orderOf (T := 87) (q := 4003)
    (by norm_num) hord_w87
  exact ⟨4003, Fact.out, by norm_num, hdiv⟩

/-- ord_{617}(10) = 88: q = 617 — примитивный делитель 10^88 − 1,
(q | Φ_{88}(10), q ∤ 88; значение q из зонда T → q_min). -/
lemma hord_w88 : orderOf (10 : ZMod 617) = 88 := by
  refine orderOf_eq_of_pow_check (p := 617) (b := 10) (N := 88) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w88 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 88 :=
  ⟨617, by norm_num, hord_w88⟩

theorem bv_cyclotomic10_w88 : Cyclotomic10HasFactorNotDvdT 88 := by
  haveI : Fact (617).Prime := ⟨by norm_num⟩
  have hdiv : (617 : ℤ) ∣ cyclotomic10 88 := dvd_cyclotomic10_of_orderOf (T := 88) (q := 617)
    (by norm_num) hord_w88
  exact ⟨617, Fact.out, by norm_num, hdiv⟩

/-- ord_{29611}(10) = 90: q = 29611 — примитивный делитель 10^90 − 1,
(q | Φ_{90}(10), q ∤ 90; значение q из зонда T → q_min). -/
lemma hord_w90 : orderOf (10 : ZMod 29611) = 90 := by
  refine orderOf_eq_of_pow_check (p := 29611) (b := 10) (N := 90) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w90 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 90 :=
  ⟨29611, by norm_num, hord_w90⟩

theorem bv_cyclotomic10_w90 : Cyclotomic10HasFactorNotDvdT 90 := by
  haveI : Fact (29611).Prime := ⟨by norm_num⟩
  have hdiv : (29611 : ℤ) ∣ cyclotomic10 90 := dvd_cyclotomic10_of_orderOf (T := 90) (q := 29611)
    (by norm_num) hord_w90
  exact ⟨29611, Fact.out, by norm_num, hdiv⟩

/-- ord_{547}(10) = 91: q = 547 — примитивный делитель 10^91 − 1,
(q | Φ_{91}(10), q ∤ 91; значение q из зонда T → q_min). -/
lemma hord_w91 : orderOf (10 : ZMod 547) = 91 := by
  refine orderOf_eq_of_pow_check (p := 547) (b := 10) (N := 91) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w91 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 91 :=
  ⟨547, by norm_num, hord_w91⟩

theorem bv_cyclotomic10_w91 : Cyclotomic10HasFactorNotDvdT 91 := by
  haveI : Fact (547).Prime := ⟨by norm_num⟩
  have hdiv : (547 : ℤ) ∣ cyclotomic10 91 := dvd_cyclotomic10_of_orderOf (T := 91) (q := 547)
    (by norm_num) hord_w91
  exact ⟨547, Fact.out, by norm_num, hdiv⟩

/-- ord_{1289}(10) = 92: q = 1289 — примитивный делитель 10^92 − 1,
(q | Φ_{92}(10), q ∤ 92; значение q из зонда T → q_min). -/
lemma hord_w92 : orderOf (10 : ZMod 1289) = 92 := by
  refine orderOf_eq_of_pow_check (p := 1289) (b := 10) (N := 92) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w92 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 92 :=
  ⟨1289, by norm_num, hord_w92⟩

theorem bv_cyclotomic10_w92 : Cyclotomic10HasFactorNotDvdT 92 := by
  haveI : Fact (1289).Prime := ⟨by norm_num⟩
  have hdiv : (1289 : ℤ) ∣ cyclotomic10 92 := dvd_cyclotomic10_of_orderOf (T := 92) (q := 1289)
    (by norm_num) hord_w92
  exact ⟨1289, Fact.out, by norm_num, hdiv⟩

/-- ord_{6299}(10) = 94: q = 6299 — примитивный делитель 10^94 − 1,
(q | Φ_{94}(10), q ∤ 94; значение q из зонда T → q_min). -/
lemma hord_w94 : orderOf (10 : ZMod 6299) = 94 := by
  refine orderOf_eq_of_pow_check (p := 6299) (b := 10) (N := 94) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w94 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 94 :=
  ⟨6299, by norm_num, hord_w94⟩

theorem bv_cyclotomic10_w94 : Cyclotomic10HasFactorNotDvdT 94 := by
  haveI : Fact (6299).Prime := ⟨by norm_num⟩
  have hdiv : (6299 : ℤ) ∣ cyclotomic10 94 := dvd_cyclotomic10_of_orderOf (T := 94) (q := 6299)
    (by norm_num) hord_w94
  exact ⟨6299, Fact.out, by norm_num, hdiv⟩

/-- ord_{191}(10) = 95: q = 191 — примитивный делитель 10^95 − 1,
(q | Φ_{95}(10), q ∤ 95; значение q из зонда T → q_min). -/
lemma hord_w95 : orderOf (10 : ZMod 191) = 95 := by
  refine orderOf_eq_of_pow_check (p := 191) (b := 10) (N := 95) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w95 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 95 :=
  ⟨191, by norm_num, hord_w95⟩

theorem bv_cyclotomic10_w95 : Cyclotomic10HasFactorNotDvdT 95 := by
  haveI : Fact (191).Prime := ⟨by norm_num⟩
  have hdiv : (191 : ℤ) ∣ cyclotomic10 95 := dvd_cyclotomic10_of_orderOf (T := 95) (q := 191)
    (by norm_num) hord_w95
  exact ⟨191, Fact.out, by norm_num, hdiv⟩

/-- ord_{97}(10) = 96: q = 97 — примитивный делитель 10^96 − 1,
(q | Φ_{96}(10), q ∤ 96; значение q из зонда T → q_min). -/
lemma hord_w96 : orderOf (10 : ZMod 97) = 96 := by
  refine orderOf_eq_of_pow_check (p := 97) (b := 10) (N := 96) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w96 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 96 :=
  ⟨97, by norm_num, hord_w96⟩

theorem bv_cyclotomic10_w96 : Cyclotomic10HasFactorNotDvdT 96 := by
  haveI : Fact (97).Prime := ⟨by norm_num⟩
  have hdiv : (97 : ℤ) ∣ cyclotomic10 96 := dvd_cyclotomic10_of_orderOf (T := 96) (q := 97)
    (by norm_num) hord_w96
  exact ⟨97, Fact.out, by norm_num, hdiv⟩

/-- ord_{197}(10) = 98: q = 197 — примитивный делитель 10^98 − 1,
(q | Φ_{98}(10), q ∤ 98; значение q из зонда T → q_min). -/
lemma hord_w98 : orderOf (10 : ZMod 197) = 98 := by
  refine orderOf_eq_of_pow_check (p := 197) (b := 10) (N := 98) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w98 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 98 :=
  ⟨197, by norm_num, hord_w98⟩

theorem bv_cyclotomic10_w98 : Cyclotomic10HasFactorNotDvdT 98 := by
  haveI : Fact (197).Prime := ⟨by norm_num⟩
  have hdiv : (197 : ℤ) ∣ cyclotomic10 98 := dvd_cyclotomic10_of_orderOf (T := 98) (q := 197)
    (by norm_num) hord_w98
  exact ⟨197, Fact.out, by norm_num, hdiv⟩

/-- ord_{199}(10) = 99: q = 199 — примитивный делитель 10^99 − 1,
(q | Φ_{99}(10), q ∤ 99; значение q из зонда T → q_min). -/
lemma hord_w99 : orderOf (10 : ZMod 199) = 99 := by
  refine orderOf_eq_of_pow_check (p := 199) (b := 10) (N := 99) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w99 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 99 :=
  ⟨199, by norm_num, hord_w99⟩

theorem bv_cyclotomic10_w99 : Cyclotomic10HasFactorNotDvdT 99 := by
  haveI : Fact (199).Prime := ⟨by norm_num⟩
  have hdiv : (199 : ℤ) ∣ cyclotomic10 99 := dvd_cyclotomic10_of_orderOf (T := 99) (q := 199)
    (by norm_num) hord_w99
  exact ⟨199, Fact.out, by norm_num, hdiv⟩

/-- ord_{60101}(10) = 100: q = 60101 — примитивный делитель 10^100 − 1,
(q | Φ_{100}(10), q ∤ 100; значение q из зонда T → q_min). -/
lemma hord_w100 : orderOf (10 : ZMod 60101) = 100 := by
  refine orderOf_eq_of_pow_check (p := 60101) (b := 10) (N := 100) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    interval_cases d <;> norm_num at hd <;> decide

theorem zsigmondy10_w100 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 100 :=
  ⟨60101, by norm_num, hord_w100⟩

theorem bv_cyclotomic10_w100 : Cyclotomic10HasFactorNotDvdT 100 := by
  haveI : Fact (60101).Prime := ⟨by norm_num⟩
  have hdiv : (60101 : ℤ) ∣ cyclotomic10 100 := dvd_cyclotomic10_of_orderOf (T := 100) (q := 60101)
    (by norm_num) hord_w100
  exact ⟨60101, Fact.out, by norm_num, hdiv⟩

-- ============================================================
-- §9A. ФОРМАЛЬНЫЕ КИРПИЧИ q-РЕДУКЦИИ (шаг (A) LTE-плана; mathlib
--       Polynomial.Cyclotomic.Expand: cyclotomic_expand_eq_cyclotomic_mul /
--       cyclotomic_expand_eq_cyclotomic + Polynomial.expand_eval).
-- ============================================================

/-- значение-тождество q-редукции, первый шаг (p ∤ m):
Φ_{m·p}(10)·Φ_m(10) = Φ_m(10^p).
Из mathlib: expand p Φ_m = Φ_{m p}·Φ_m (cyclotomic_expand_eq_cyclotomic_mul,
p простое, p ∤ m); подстановка X = 10 с expand_eval:
(expand p P).eval 10 = P.eval (10^p). -/
theorem cyclotomic10_expand_mul_prime {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    cyclotomic10 (m * p) * cyclotomic10 m =
      (Polynomial.cyclotomic m ℤ).eval ((10 : ℤ) ^ p) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) hp hpm
  -- h : expand ℤ p (cyclotomic m ℤ) = cyclotomic (m * p) ℤ * cyclotomic m ℤ
  simp [cyclotomic10]
  rw [← Polynomial.eval_mul, ← h, Polynomial.expand_eval]

/-- значение-тождество q-редукции, повторный шаг (p ∣ n): при p | n
Φ_n(10^p) = Φ_{n·p}(10): из mathlib cyclotomic_expand_eq_cyclotomic
(p | n: expand p Φ_n = Φ_{np}) + expand_eval. -/
theorem cyclotomic10_expand_mul_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    (Polynomial.cyclotomic n ℤ).eval ((10 : ℤ) ^ p) = cyclotomic10 (n * p) := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic (R := ℤ) hp hpn
  -- h : expand ℤ p (cyclotomic n ℤ) = cyclotomic (n * p) ℤ
  rw [cyclotomic10]
  rw [← Polynomial.expand_eval (p := p) (P := Polynomial.cyclotomic n ℤ) (r := (10 : ℤ))]
  rw [h]

-- (Третий кирпич (A) — «телескоп» Φ_m(10^{p^k}) = Φ_{m·p^k}(10)·Φ_m(10^{p^{k−1}}),
--  индукция по k через expand p^k Φ_m = ∏_{j ≤ k} Φ_{m·p^j} (cyclotomic_expand_
--  eq_cyclotomic_mul/eq_cyclotomic + expand-гомоморфизм) — оставлен в LTE-плане
--  шапки §9 как неформализованный шаг.)

-- ============================================================
-- §9C. СВИДЕТЕЛИ ДЛЯ T = 36 И T = 65 ИЗ «ТЯЖЁЛОГО» СПИСКА
--      (q_min ≈ 10^11..10^12; norm_num-простота ~25..70 с на число —
--       практический предел kernel-перебора делителей до √q)
-- ============================================================

-- T = 36: q_min = 999999000001 = Φ_36(10) = 10^12 − 10^6 + 1 (простое;
-- зонд: T → q_min = 999999000001, m = (q−1)/36 = 27777750000).
-- ord: 36 = 2^2·3^2; собственные делители d | 36, d < 36: 1, 2, 3, 4, 6, 9, 12, 18.

/-- простота свидетеля T = 36: q = 999999000001 (norm_num: перебор до √q < 10^6,
~70 с). -/
lemma prime_w36 : (999999000001 : ℕ).Prime := by norm_num

/-- ord_{999999000001}(10) = 36: q — примитивный делитель 10^36 − 1. -/
lemma hord_w36 : orderOf (10 : ZMod 999999000001) = 36 := by
  refine orderOf_eq_of_pow_check (p := 999999000001) (b := 10) (N := 36) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 9 ∨ d = 12 ∨ d = 18 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem zsigmondy10_w36 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 36 :=
  ⟨999999000001, prime_w36, hord_w36⟩

theorem bv_cyclotomic10_w36 : Cyclotomic10HasFactorNotDvdT 36 := by
  haveI : Fact (999999000001).Prime := ⟨prime_w36⟩
  have hdiv : (999999000001 : ℤ) ∣ cyclotomic10 36 :=
    dvd_cyclotomic10_of_orderOf (T := 36) (q := 999999000001) (by norm_num) hord_w36
  exact ⟨999999000001, Fact.out, by norm_num, hdiv⟩

-- T = 65: q_min = 162503518711 (простое; зонд: T → q_min = 162503518711,
-- m = (q−1)/65 = 2500054134; q_min | Φ_65(10) — собственный простой делитель).
-- ord: 65 = 5·13; собственные делители d | 65, d < 65: 1, 5, 13.

/-- простота свидетеля T = 65: q = 162503518711 (norm_num: перебор до
√q ≈ 4·10^5, ~25 с). -/
lemma prime_w65 : (162503518711 : ℕ).Prime := by norm_num

/-- ord_{162503518711}(10) = 65: q — примитивный делитель 10^65 − 1. -/
lemma hord_w65 : orderOf (10 : ZMod 162503518711) = 65 := by
  refine orderOf_eq_of_pow_check (p := 162503518711) (b := 10) (N := 65) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 5 ∨ d = 13 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

theorem zsigmondy10_w65 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 65 :=
  ⟨162503518711, prime_w65, hord_w65⟩

theorem bv_cyclotomic10_w65 : Cyclotomic10HasFactorNotDvdT 65 := by
  haveI : Fact (162503518711).Prime := ⟨prime_w65⟩
  have hdiv : (162503518711 : ℤ) ∣ cyclotomic10 65 :=
    dvd_cyclotomic10_of_orderOf (T := 65) (q := 162503518711) (by norm_num) hord_w65
  exact ⟨162503518711, Fact.out, by norm_num, hdiv⟩

-- ОСТАВШИЕСЯ 7 T БЕЗ KERNEL-СВИДЕТЕЛЯ (def-цель Cyclotomic10HasFactorNotDvdT
-- для них не доказана; нужен Pocklington-сертификат простоты или BV-оценка):
-- наименьшие примитивные q_min (зонд; python-подтверждение: isprime +
-- критерий 10^T ≡ 1 (mod q), 10^{T/p} ≢ 1 (mod q) ∀ p | T + q ≡ 1 (mod T)):
--   T = 38: q_min = 909090909090909091 = Φ_38(10) = (10^19+1)/11 (18 цифр),
--   T = 39: q_min = 900900900900990990990991 (24 цифры),
--   T = 48: q_min = 9999999900000001 = Φ_48(10) = 10^16 − 10^8 + 1 (16 цифр),
--   T = 62: q_min = 909090909090909090909090909091 (30 цифр),
--   T = 76: q_min = 722817036322379041 (18 цифр),
--   T = 82: q_min = 2670502781396266997 (19 цифр),
--   T = 93: q_min = 900900900900900900900900900900990990990990990990990990990991
--           (60 цифр; m = (q−1)/93).
-- Эксперимент: norm_num-простота даже минимального из них, q_min(48) (√q = 10^8),
-- не завершилась за 7 минут (процесс остановлен) — kernel-перебор до √q ≥ 10^8
-- вне практики; T = 36/65 выше (√q ≤ 10^6) — предел достижимого этим приёмом.
-- Все значения q_min — из ath/docs/zsigmondy_full_probe.md (finalize: точная
-- факторизация Φ_T(10)).
-- ⚠️ ДОПОЛНЕНО В §10: для всех семи T = {38, 39, 48, 62, 76, 82, 93} добавлены
-- Поклингтоновские сертификаты простоты q_min (native_decide) + свидетели
-- bv_cyclotomic10_wT (см. §10C ниже). Вместе с §9C (T = 36, 65) покрыты ВСЕ
-- составные T ≤ 100 с ≥ 2 простыми делителями.

-- ============================================================
-- §10. BV-КИРПИЧИ ДЛЯ ПРОИЗВОЛЬНОГО T: (1) q ∤ 10-делители не входят в
--      Φ_T(10) (cyclotomic_zero: Φ_T(0) = 1 ⟹ 2, 5 ∤ Φ_T(10));
--      (2) ПОКЛИНГТОНОВСКИЙ СЕРТИФИКАТ ПРОСТОТЫ q (q−1-тест) — машинерия
--      для численных свидетелей с q ≥ 10^16 (kernel-norm_num-простота
--      перебором до √q ≥ 10^8 недостижима, см. §9C);
--      (3) СВИДЕТЕЛИ BV-ШАГА для T = {38, 39, 48, 62, 76, 82, 93}.
-- МАТЕМАТИКА Поклингтона (q−1-тест): если q−1 = ∏ ms (ms — список простых
-- с кратностями) и ∃ a: a^{q−1} ≡ 1 (mod q) и для каждого простого p | q−1
-- остаток a^{(q−1)/p} mod q взаимно прост с q (т.е. a^{(q−1)/p} ≢ 1 mod r
-- для всех простых r | q), то q простое: для простого r | q: ord_r(a) | q−1,
-- а условие «взаимно прост» даёт ord_r(a) ∤ (q−1)/p ни для какого простого
-- p | q−1 ⟹ ord_r(a) = q−1 ⟹ q−1 | r−1 (Ферма) ⟹ r ≥ q ⟹ r = q.
-- Численные проверки (hmain, hstep) — native_decide: возведение в степень в
-- ZMod q редуцирует по модулю на каждом шаге, так что показатели ~10^60
-- (200 бит) считаются мгновенно, в отличие от kernel-decide (линейная
-- рекурсия Nat.pow) и norm_num (выталкивание степени в Nat).
-- ============================================================

-- ============================================================
-- §10A. cyclotomic_zero: Φ_T(0) = 1 при T ≥ 2; следствия 2 ∤ Φ_T(10),
--       5 ∤ Φ_T(10) (для BV-остатка: q | 10 (т.е. q = 2, 5) никогда не
--       является простым делителем Φ_T(10)).
-- ============================================================

/-- Φ_T(0) = 1 при T ≥ 2 (mathlib: cyclotomic_coeff_zero — постоянный член
равен 1; coeff_zero_eq_eval_zero переводит его в значение в точке 0). -/
theorem cyclotomic10_eval_zero {T : ℕ} (hT : 2 ≤ T) :
    (Polynomial.cyclotomic T ℤ).eval (0 : ℤ) = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.cyclotomic_coeff_zero ℤ hT

/-- Φ_T(10) ≡ 1 (mod 2) при T ≥ 2: 10 ≡ 0 (mod 2), а Φ_T(0) = 1. -/
theorem cyclotomic10_mod_two {T : ℕ} (hT : 2 ≤ T) : ((cyclotomic10 T) : ZMod 2) = 1 := by
  rw [cyclotomic10_cast_zmod T 2]
  have h10 : (10 : ZMod 2) = (0 : ZMod 2) := by decide
  rw [h10]
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.cyclotomic_coeff_zero (ZMod 2) hT

/-- Φ_T(10) ≡ 1 (mod 5) при T ≥ 2: 10 ≡ 0 (mod 5), а Φ_T(0) = 1. -/
theorem cyclotomic10_mod_five {T : ℕ} (hT : 2 ≤ T) : ((cyclotomic10 T) : ZMod 5) = 1 := by
  rw [cyclotomic10_cast_zmod T 5]
  have h10 : (10 : ZMod 5) = (0 : ZMod 5) := by decide
  rw [h10]
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.cyclotomic_coeff_zero (ZMod 5) hT

/-- 2 ∤ Φ_T(10) при T ≥ 2. -/
theorem two_not_dvd_cyclotomic10 {T : ℕ} (hT : 2 ≤ T) : ¬ (2 : ℤ) ∣ cyclotomic10 T := by
  intro hdiv
  have hz : (cyclotomic10 T : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (cyclotomic10 T) 2).mpr hdiv
  have h1 : (cyclotomic10 T : ZMod 2) = 1 := cyclotomic10_mod_two hT
  exact (by decide : (0 : ZMod 2) ≠ 1) (hz.symm.trans h1)

/-- 5 ∤ Φ_T(10) при T ≥ 2. -/
theorem five_not_dvd_cyclotomic10 {T : ℕ} (hT : 2 ≤ T) : ¬ (5 : ℤ) ∣ cyclotomic10 T := by
  intro hdiv
  have hz : (cyclotomic10 T : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (cyclotomic10 T) 5).mpr hdiv
  have h1 : (cyclotomic10 T : ZMod 5) = 1 := cyclotomic10_mod_five hT
  exact (by decide : (0 : ZMod 5) ≠ 1) (hz.symm.trans h1)

-- ============================================================
-- §10B. ПОКЛИНГТОНОВСКИЙ СЕРТИФИКАТ ПРОСТОТЫ (q−1-тест, один свидетель a)
-- ============================================================

/-- трансляция сравнения по модулю q в сравнение по модулю r | q:
a ≡ b (mod q), a ≤ b, r | q ⟹ a ≡ b (mod r) (через делимость разности). -/
lemma nat_modEq_of_le_of_dvd_modulus {q r a b : ℕ} (h : a ≡ b [MOD q]) (hle : a ≤ b)
    (hrq : r ∣ q) : a ≡ b [MOD r] := by
  have hq : q ∣ b - a := (Nat.modEq_iff_dvd' hle).mp h
  exact (Nat.modEq_iff_dvd' hle).mpr (dvd_trans hrq hq)

/-- p простое, p | (произведение списка) ⟹ p делит некоторый элемент списка. -/
lemma exists_mem_prime_dvd_of_prime_dvd_prod {ms : List ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ ms.prod) : ∃ m ∈ ms, p ∣ m := by
  induction ms with
  | nil =>
      exact False.elim (hp.ne_one (Nat.dvd_one.mp (by simpa using h)))
  | cons m ms ih =>
      simp at h
      rcases (Nat.Prime.dvd_mul hp).mp h with hpm | hrest
      · exact ⟨m, by simp, hpm⟩
      · rcases ih hrest with ⟨m', hm', hpm'⟩
        exact ⟨m', by simp [hm'], hpm'⟩

/-- мост: остаток x = (a mod q)^e − 1 обратим по модулю q (gcd(x.val, q) = 1)
⟹ gcd(a^e − 1, q) = 1 (a ≥ 1; x.val — канонический представитель 0..q−1). -/
lemma coprime_pow_sub_one_of_coprime_val {q a e : ℕ} (ha : 1 ≤ a)
    (h : Nat.Coprime (((a : ZMod q) ^ e - 1).val) q) : Nat.Coprime (a ^ e - 1) q := by
  have hae : 1 ≤ a ^ e := Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < a))
  have hcast : ((a ^ e - 1 : ℕ) : ZMod q) = (a : ZMod q) ^ e - 1 := by
    rw [Nat.cast_sub hae, Nat.cast_pow, Nat.cast_one]
  have hval : (((a : ZMod q) ^ e - 1).val) = (a ^ e - 1) % q := by
    rw [← hcast, ZMod.val_natCast]
  exact (ZMod.coprime_mod_iff_coprime (a ^ e - 1) q).mp (by simpa [hval] using h)

/-- ГЛАВНАЯ ТЕОРЕМА §10B: сертификат Поклингтона. q ≥ 2, q−1 = ms.prod
(ms — простые с кратностями), a^{q−1} ≡ 1 (mod q), и для каждого m ∈ ms
остаток a^{(q−1)/m} mod q взаимно прост с q ⟹ q простое.
Численные проверки hmain/hstep — native_decide (показатели до ~200 бит). -/
theorem prime_of_pocklington_cert {q a : ℕ} (ms : List ℕ) (hq : 2 ≤ q)
    (hms : ∀ m ∈ ms, m.Prime) (hfac : ms.prod = q - 1)
    (hmain : (a : ZMod q) ^ (q - 1) = 1)
    (hstep : ∀ m ∈ ms, Nat.Coprime (((a : ZMod q) ^ ((q - 1) / m) - 1).val) q) :
    q.Prime := by
  classical
  have hq1 : q ≠ 1 := by omega
  have ha1 : 1 ≤ a := by
    by_contra hnot
    have ha0 : a = 0 := by omega
    have hz : (0 : ZMod q) ^ (q - 1) = 0 := zero_pow (by omega : q - 1 ≠ 0)
    have h01 : (0 : ZMod q) ≠ 1 := by
      intro h
      have hqdiv : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h.symm)
      have hqeq : q = 1 := Nat.dvd_one.mp hqdiv
      omega
    exact h01 (by simpa [ha0, hz] using hmain)
  rcases Nat.exists_prime_and_dvd hq1 with ⟨r, hr, hrq⟩
  haveI : Fact r.Prime := ⟨hr⟩
  -- hmain по модулю r:
  have hmain_modEq_q : a ^ (q - 1) ≡ 1 [MOD q] := by
    have hc : ((a ^ (q - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      simpa [Nat.cast_pow] using (show (a : ZMod q) ^ (q - 1) = 1 from hmain)
    exact (ZMod.natCast_eq_natCast_iff (a ^ (q - 1)) 1 q).mp hc
  have hmain_modEq_r : a ^ (q - 1) ≡ 1 [MOD r] := by
    have hle : 1 ≤ a ^ (q - 1) := by
      exact Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < a))
    exact (nat_modEq_of_le_of_dvd_modulus (a := 1) (b := a ^ (q - 1))
      hmain_modEq_q.symm hle hrq).symm
  have hmain_r : (a : ZMod r) ^ (q - 1) = 1 := by
    have hc : ((a ^ (q - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff (a ^ (q - 1)) 1 r).mpr hmain_modEq_r
    simpa [← Nat.cast_pow] using hc
  -- ord_r(a) | q−1:
  have ho_dvd : orderOf (a : ZMod r) ∣ q - 1 :=
    (orderOf_dvd_iff_pow_eq_one (x := (a : ZMod r))).mpr hmain_r
  have ho_le : orderOf (a : ZMod r) ≤ q - 1 :=
    Nat.le_of_dvd (by omega : 0 < q - 1) ho_dvd
  -- ord_r(a) = q−1:
  have ho_eq : orderOf (a : ZMod r) = q - 1 := by
    apply le_antisymm
    · exact ho_le
    · by_contra hnot
      have hone : orderOf (a : ZMod r) ≠ q - 1 := by
        intro heq
        exact hnot (le_of_eq heq.symm)
      have hlt : orderOf (a : ZMod r) < q - 1 := lt_of_le_of_ne ho_le hone
      rcases ho_dvd with ⟨c, hc⟩
      have hc_ne1 : c ≠ 1 := by
        intro hc1
        exact hnot (le_of_eq (by simpa [hc1] using hc))
      rcases Nat.exists_prime_and_dvd hc_ne1 with ⟨p, hp, hpc⟩
      rcases hpc with ⟨c2, hc2⟩
      have hq1p : q - 1 = p * (orderOf (a : ZMod r) * c2) := by
        calc q - 1 = orderOf (a : ZMod r) * c := hc
          _ = orderOf (a : ZMod r) * (p * c2) := by rw [hc2]
          _ = p * (orderOf (a : ZMod r) * c2) := by ring
      have hdiv_e : (q - 1) / p = orderOf (a : ZMod r) * c2 := by
        rw [hq1p]
        exact Nat.mul_div_right (orderOf (a : ZMod r) * c2) (by have := hp.two_le; omega)
      rcases exists_mem_prime_dvd_of_prime_dvd_prod hp (by
        rw [hfac]
        exact ⟨orderOf (a : ZMod r) * c2, hq1p⟩) with ⟨m, hm, hpm⟩
      have hpm_eq : p = m := by
        rcases (Nat.dvd_prime (hms m hm)).mp hpm with h1 | heq
        · exact False.elim (hp.ne_one h1)
        · exact heq
      have hstep_p : Nat.Coprime (((a : ZMod q) ^ ((q - 1) / p) - 1).val) q := by
        simpa [hpm_eq] using (hstep m hm)
      have hcop : Nat.Coprime (a ^ ((q - 1) / p) - 1) q :=
        coprime_pow_sub_one_of_coprime_val ha1 hstep_p
      have hpow_e : (a : ZMod r) ^ ((q - 1) / p) = 1 := by
        rw [hdiv_e, pow_mul]
        rw [pow_orderOf_eq_one (x := (a : ZMod r))]
        simp
      have hmodEq_e : a ^ ((q - 1) / p) ≡ 1 [MOD r] := by
        have hc' : ((a ^ ((q - 1) / p) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
          simpa [Nat.cast_pow] using hpow_e
        exact (ZMod.natCast_eq_natCast_iff (a ^ ((q - 1) / p)) 1 r).mp hc'
      have hr_sub : r ∣ a ^ ((q - 1) / p) - 1 := by
        have hle : 1 ≤ a ^ ((q - 1) / p) := by
          exact Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < a))
        exact (Nat.modEq_iff_dvd' (a := 1) (b := a ^ ((q - 1) / p)) hle).mp hmodEq_e.symm
      have hr_gcd : r ∣ Nat.gcd (a ^ ((q - 1) / p) - 1) q := Nat.dvd_gcd hr_sub hrq
      have hr_ne1 : r ≠ 1 := by
        intro h
        have := hr.two_le
        omega
      exact hr_ne1 (Nat.dvd_one.mp (by simpa [hcop] using hr_gcd))
  -- Ферма в поле ZMod r: a^{r−1} = 1:
  have ha_r_ne0 : (a : ZMod r) ≠ 0 := by
    intro ha0
    have hz : (0 : ZMod r) ^ (q - 1) = 0 := zero_pow (by omega : q - 1 ≠ 0)
    have h01 : (1 : ZMod r) ≠ 0 := one_ne_zero
    have hz1 : (0 : ZMod r) = 1 := by
      rw [ha0] at hmain_r
      rwa [hz] at hmain_r
    exact h01 hz1.symm
  have hfer : (a : ZMod r) ^ (r - 1) = 1 := by
    have hpow_r : (a : ZMod r) ^ r = (a : ZMod r) := by simp
    have hr2 : 2 ≤ r := hr.two_le
    have hstep1 : (a : ZMod r) ^ (r - 1 + 1) = (a : ZMod r) ^ (r - 1) * (a : ZMod r) := by
      rw [pow_succ']
      ring
    have hmain_r_fer : (a : ZMod r) ^ (r - 1) * (a : ZMod r) = (a : ZMod r) := by
      rw [← hstep1, show r - 1 + 1 = r by omega]
      exact hpow_r
    exact mul_right_cancel₀ ha_r_ne0 (by
      calc (a : ZMod r) ^ (r - 1) * (a : ZMod r) = (a : ZMod r) := hmain_r_fer
        _ = (1 : ZMod r) * (a : ZMod r) := by simp)
  have ho_dvd_r1 : orderOf (a : ZMod r) ∣ r - 1 :=
    (orderOf_dvd_iff_pow_eq_one (x := (a : ZMod r))).mpr hfer
  -- r = q:
  have hqr : r = q := by
    have h1 : q - 1 ≤ r - 1 := by
      rw [← ho_eq]
      exact Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) ho_dvd_r1
    have hq_le_r : q ≤ r := by omega
    have hr_le_q : r ≤ q := by
      rcases hrq with ⟨c, hc⟩
      have hcpos : 0 < c := by
        by_contra hc0
        have hc0' : c = 0 := by omega
        have : q = 0 := by simpa [hc0'] using hc
        omega
      rw [hc]
      exact Nat.le_mul_of_pos_right r hcpos
    exact le_antisymm hr_le_q hq_le_r
  exact hqr ▸ hr

-- ============================================================
-- §10C. ПОКЛИНГТОНОВСКИЕ СЕРТИФИКАТЫ ПРОСТОТЫ q_min + BV-СВИДЕТЕЛИ
--      для T = {38, 39, 48, 62, 76, 82, 93} (q_min ≥ 1.6·10^16;
--      norm_num-перебор до √q ≥ 10^8 недостижим — нужен q−1-тест §10B).
--
-- Данные (python/MR-проверка, зонд zsigmondy_full_probe):
--   T = 38: q = 909090909090909091 = Φ_38(10) = (10^19+1)/11, a = 22,
--           q−1 = 2·3^4·5·7·13·19·37·52579·333667;
--   T = 39: q = 900900900900990990990991, a = 17,
--           q−1 = 2·3^3·5·7^2·11·13·101·9901·168037·2833843;
--   T = 48: q = 9999999900000001 = Φ_48(10) = 10^16−10^8+1, a = 7,
--           q−1 = 2^8·3^2·5^8·11·73·101·137;
--   T = 62: q = 909090909090909090909090909091, a = 7,
--           q−1 = 2·3^3·5·7·13·31·37·41·211·241·271·2161·9091·2906161;
--   T = 76: q = 722817036322379041, a = 11,
--           q−1 = 2^5·3·5·7·19·193327·58565653;
--   T = 82: q = 2670502781396266997, a = 2,
--           q−1 = 2^2·41·p, где p = 16283553545099189 простое
--           (p−1 = 2^2·23·163·13577·79977889 — сертификат ниже);
--   T = 93: q = 900900900900900900900900900900990990990990990990990990990991, a = 23,
--           q−1 = 2·3^3·5·7^2·11·13·31·41·53·211·241·271·2161·9091·2906161·
--                 20278493·P, где P = 443066748887998794079 простое
--           (P−1 = 2·3^2·13·227·32183·259179661687; 259179661687 простое,
--            его q−1 = 2·3·11·4231·928141 — двухуровневый сертификат).
-- Порядок ord_q(10) = T подтверждён проверкой степеней
-- (orderOf_eq_of_pow_check); q | Φ_T(10) — обратный мост
-- dvd_cyclotomic10_of_orderOf (§4).
-- ============================================================

-- ---------- T = 38 ----------

/-- простота q(38) = 909090909090909091 по Поклингтону (a = 22). -/
lemma prime_w38 : (909090909090909091 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 909090909090909091) (a := 22)
    (ms := [2,3,3,3,3,5,7,13,19,37,52579,333667]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- ord_{909090909090909091}(10) = 38. -/
lemma hord_w38 : orderOf (10 : ZMod 909090909090909091) = 38 := by
  refine orderOf_eq_of_pow_check (p := 909090909090909091) (b := 10) (N := 38) (by norm_num) ?_ ?_
  · native_decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 19 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> native_decide

theorem zsigmondy10_w38 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 38 :=
  ⟨909090909090909091, prime_w38, hord_w38⟩

theorem bv_cyclotomic10_w38 : Cyclotomic10HasFactorNotDvdT 38 := by
  haveI : Fact (909090909090909091).Prime := ⟨prime_w38⟩
  have hdiv : (909090909090909091 : ℤ) ∣ cyclotomic10 38 :=
    dvd_cyclotomic10_of_orderOf (T := 38) (q := 909090909090909091) (by norm_num) hord_w38
  exact ⟨909090909090909091, Fact.out, by norm_num, hdiv⟩

-- ---------- T = 39 ----------

/-- простота q(39) = 900900900900990990990991 по Поклингтону (a = 17). -/
lemma prime_w39 : (900900900900990990990991 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 900900900900990990990991) (a := 17)
    (ms := [2,3,3,3,5,7,7,11,13,101,9901,168037,2833843]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- ord_{900900900900990990990991}(10) = 39. -/
lemma hord_w39 : orderOf (10 : ZMod 900900900900990990990991) = 39 := by
  refine orderOf_eq_of_pow_check (p := 900900900900990990990991) (b := 10) (N := 39) (by norm_num) ?_ ?_
  · native_decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 3 ∨ d = 13 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> native_decide

theorem zsigmondy10_w39 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 39 :=
  ⟨900900900900990990990991, prime_w39, hord_w39⟩

theorem bv_cyclotomic10_w39 : Cyclotomic10HasFactorNotDvdT 39 := by
  haveI : Fact (900900900900990990990991).Prime := ⟨prime_w39⟩
  have hdiv : (900900900900990990990991 : ℤ) ∣ cyclotomic10 39 :=
    dvd_cyclotomic10_of_orderOf (T := 39) (q := 900900900900990990990991) (by norm_num) hord_w39
  exact ⟨900900900900990990990991, Fact.out, by norm_num, hdiv⟩

-- ---------- T = 48 ----------

/-- простота q(48) = 9999999900000001 = Φ_48(10) по Поклингтону (a = 7). -/
lemma prime_w48 : (9999999900000001 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 9999999900000001) (a := 7)
    (ms := [2,2,2,2,2,2,2,2,3,3,5,5,5,5,5,5,5,5,11,73,101,137]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- ord_{9999999900000001}(10) = 48. -/
lemma hord_w48 : orderOf (10 : ZMod 9999999900000001) = 48 := by
  refine orderOf_eq_of_pow_check (p := 9999999900000001) (b := 10) (N := 48) (by norm_num) ?_ ?_
  · native_decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 16 ∨ d = 24 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

theorem zsigmondy10_w48 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 48 :=
  ⟨9999999900000001, prime_w48, hord_w48⟩

theorem bv_cyclotomic10_w48 : Cyclotomic10HasFactorNotDvdT 48 := by
  haveI : Fact (9999999900000001).Prime := ⟨prime_w48⟩
  have hdiv : (9999999900000001 : ℤ) ∣ cyclotomic10 48 :=
    dvd_cyclotomic10_of_orderOf (T := 48) (q := 9999999900000001) (by norm_num) hord_w48
  exact ⟨9999999900000001, Fact.out, by norm_num, hdiv⟩

-- ---------- T = 62 ----------

/-- простота q(62) = 909090909090909090909090909091 по Поклингтону (a = 7). -/
lemma prime_w62 : (909090909090909090909090909091 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 909090909090909090909090909091) (a := 7)
    (ms := [2,3,3,3,5,7,13,31,37,41,211,241,271,2161,9091,2906161]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- ord_{909090909090909090909090909091}(10) = 62. -/
lemma hord_w62 : orderOf (10 : ZMod 909090909090909090909090909091) = 62 := by
  refine orderOf_eq_of_pow_check (p := 909090909090909090909090909091) (b := 10) (N := 62) (by norm_num) ?_ ?_
  · native_decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 31 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> native_decide

theorem zsigmondy10_w62 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 62 :=
  ⟨909090909090909090909090909091, prime_w62, hord_w62⟩

theorem bv_cyclotomic10_w62 : Cyclotomic10HasFactorNotDvdT 62 := by
  haveI : Fact (909090909090909090909090909091).Prime := ⟨prime_w62⟩
  have hdiv : (909090909090909090909090909091 : ℤ) ∣ cyclotomic10 62 :=
    dvd_cyclotomic10_of_orderOf (T := 62) (q := 909090909090909090909090909091) (by norm_num) hord_w62
  exact ⟨909090909090909090909090909091, Fact.out, by norm_num, hdiv⟩

-- ---------- T = 76 ----------

/-- простота q(76) = 722817036322379041 по Поклингтону (a = 11). -/
lemma prime_w76 : (722817036322379041 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 722817036322379041) (a := 11)
    (ms := [2,2,2,2,2,3,5,7,19,193327,58565653]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- ord_{722817036322379041}(10) = 76. -/
lemma hord_w76 : orderOf (10 : ZMod 722817036322379041) = 76 := by
  refine orderOf_eq_of_pow_check (p := 722817036322379041) (b := 10) (N := 76) (by norm_num) ?_ ?_
  · native_decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 19 ∨ d = 38 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> native_decide

theorem zsigmondy10_w76 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 76 :=
  ⟨722817036322379041, prime_w76, hord_w76⟩

theorem bv_cyclotomic10_w76 : Cyclotomic10HasFactorNotDvdT 76 := by
  haveI : Fact (722817036322379041).Prime := ⟨prime_w76⟩
  have hdiv : (722817036322379041 : ℤ) ∣ cyclotomic10 76 :=
    dvd_cyclotomic10_of_orderOf (T := 76) (q := 722817036322379041) (by norm_num) hord_w76
  exact ⟨722817036322379041, Fact.out, by norm_num, hdiv⟩

-- ---------- T = 82 (с внутренним простым p = 16283553545099189 | q−1) ----------

/-- простота p = 16283553545099189 (большой простой делитель q(82)−1)
по Поклингтону (a = 2; p−1 = 2^2·23·163·13577·79977889). -/
lemma prime_w82_factor : (16283553545099189 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 16283553545099189) (a := 2)
    (ms := [2,2,23,163,13577,79977889]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- простота q(82) = 2670502781396266997 по Поклингтону (a = 2;
q−1 = 2^2·41·16283553545099189, последний множитель — prime_w82_factor). -/
lemma prime_w82 : (2670502781396266997 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 2670502781396266997) (a := 2)
    (ms := [2,2,41,16283553545099189]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_w82_factor
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl <;> native_decide

/-- ord_{2670502781396266997}(10) = 82. -/
lemma hord_w82 : orderOf (10 : ZMod 2670502781396266997) = 82 := by
  refine orderOf_eq_of_pow_check (p := 2670502781396266997) (b := 10) (N := 82) (by norm_num) ?_ ?_
  · native_decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 41 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> native_decide

theorem zsigmondy10_w82 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 82 :=
  ⟨2670502781396266997, prime_w82, hord_w82⟩

theorem bv_cyclotomic10_w82 : Cyclotomic10HasFactorNotDvdT 82 := by
  haveI : Fact (2670502781396266997).Prime := ⟨prime_w82⟩
  have hdiv : (2670502781396266997 : ℤ) ∣ cyclotomic10 82 :=
    dvd_cyclotomic10_of_orderOf (T := 82) (q := 2670502781396266997) (by norm_num) hord_w82
  exact ⟨2670502781396266997, Fact.out, by norm_num, hdiv⟩

-- ---------- T = 93 (двухуровневый сертификат: P | q−1, 259179661687 | P−1) ----------

/-- простота 259179661687 (большой простой делитель P−1, P | q(93)−1)
по Поклингтону (a = 3; q−1 = 2·3·11·4231·928141). -/
lemma prime_w93_factor2 : (259179661687 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 259179661687) (a := 3)
    (ms := [2,3,11,4231,928141]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- простота P = 443066748887998794079 (большой простой делитель q(93)−1)
по Поклингтону (a = 6; P−1 = 2·3^2·13·227·32183·259179661687). -/
lemma prime_w93_factor : (443066748887998794079 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 443066748887998794079) (a := 6)
    (ms := [2,3,3,13,227,32183,259179661687]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_w93_factor2
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- простота q(93) = 900900900900900900900900900900990990990990990990990990990991
по Поклингтону (a = 23; q−1 = 2·3^3·5·7^2·11·13·31·41·53·211·241·271·2161·9091·
2906161·20278493·443066748887998794079). -/
lemma prime_w93 : (900900900900900900900900900900990990990990990990990990990991 : ℕ).Prime := by
  refine prime_of_pocklington_cert (q := 900900900900900900900900900900990990990990990990990990990991) (a := 23)
    (ms := [2,3,3,3,5,7,7,11,13,31,41,53,211,241,271,2161,9091,2906161,20278493,443066748887998794079]) ?_ ?_ ?_ ?_ ?_
  · norm_num
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_w93_factor
  · native_decide
  · native_decide
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- ord_{900900900900900900900900900900990990990990990990990990990991}(10) = 93. -/
lemma hord_w93 : orderOf (10 : ZMod 900900900900900900900900900900990990990990990990990990990991) = 93 := by
  refine orderOf_eq_of_pow_check (p := 900900900900900900900900900900990990990990990990990990990991) (b := 10) (N := 93) (by norm_num) ?_ ?_
  · native_decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 3 ∨ d = 31 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> native_decide

theorem zsigmondy10_w93 : ∃ q : ℕ, q.Prime ∧ orderOf (10 : ZMod q) = 93 :=
  ⟨900900900900900900900900900900990990990990990990990990990991, prime_w93, hord_w93⟩

theorem bv_cyclotomic10_w93 : Cyclotomic10HasFactorNotDvdT 93 := by
  haveI : Fact (900900900900900900900900900900990990990990990990990990990991).Prime := ⟨prime_w93⟩
  have hdiv : (900900900900900900900900900900990990990990990990990990990991 : ℤ) ∣ cyclotomic10 93 :=
    dvd_cyclotomic10_of_orderOf (T := 93) (q := 900900900900900900900900900900990990990990990990990990990991) (by norm_num) hord_w93
  exact ⟨900900900900900900900900900900990990990990990990990990990991, Fact.out, by norm_num, hdiv⟩

-- ============================================================
-- §10D. ИТОГ ПОКРЫТИЯ BV-ШАГА. Вместе с §7 (T = p^k) и §8/§9/§9C
-- (T = 6, 10, 12, 14, 15, 18, 20, 21, 22, 24, 26, 28, 30, 33, 34, 35,
-- 36, 40, 42, 44, 45, 46, 50, 51, 52, 54, 55, 56, 57, 58, 60, 63, 65,
-- 66, 68, 69, 70, 72, 74, 75, 77, 78, 80, 84, 85, 86, 87, 88, 90, 91,
-- 92, 94, 95, 96, 98, 99, 100) свойство Cyclotomic10HasFactorNotDvdT
-- доказано для КАЖДОГО составного T ≤ 100 с ≥ 2 различными простыми
-- делителями (остаток: def-цель для ПРОИЗВОЛЬНОГО T — LTE-план шапки §9:
-- шаги (A)–(D), формализация (A) начата в §9A; (B) опирается на §10A:
-- q ∤ 10-делители (2, 5) в Φ_T(10) не входят; (C) LTE-показатели;
-- (D) арифметическая оценка T < 9^{φ(T)}).
-- ============================================================

-- ============================================================
-- §11. LTE ДЛЯ ℕ И СЛЕДСТВИЯ ДЛЯ Φ (шаги (C) LTE-плана §9).
--
-- §11A. Базовая LTE-лемма для нечётного простого q и x ≡ 1 (mod q):
--   v_q(x^q − 1) = v_q(x − 1) + 1
-- через разложение x^q − 1 = (x−1)·F, F = Σ_{i<q} x^i и показ v_q(F) = 1:
--   F = q + (x−1)·R,  R = Σ_{i<q} Σ_{j<i} x^j,  q | R
--   (в ZMod q: R ≡ Σ_{i<q} i = q(q−1)/2 ≡ 0, т.к. q нечётно),
--   значит q² | (x−1)·R, т.е. F ≡ q (mod q²) ⟹ v_q(F) = 1.
-- Итерация (шаг (C) плана): v_q(x^{q^j} − 1) = v_q(x − 1) + j,
-- и при x = 10^N с q | 10^N − 1: v_q(10^{N·q^j} − 1) = v_q(10^N − 1) + j.
--
-- §11B. Следствия для круговых значений (перегородка «собственного»
-- q-вклада; ключевая часть шага (C), в которой v_q(Φ_T(10)) = 1):
--   (1) q | Φ_d(10) ⟹ ord_q(10) | d (orderOf_dvd_of_dvd_cyclotomic10);
--   (2) Σ_{d | T} v_q(Φ_d(10)) = v_q(10^T − 1) (прологарифмированное §5);
--   (3) при m = ord_q(10), q ≠ 2, 5:
--       Σ_{i ≤ s} v_q(Φ_{m·q^i}(10)) = v_q(10^{m·q^s} − 1)
--       (все прочие делители T = m·q^s не могут делиться на q, ибо тогда
--        m | d и d = m·q^i) ⟹ v_q(Φ_{m·q^s}(10)) = 1 при s ≥ 1.
-- ============================================================

-- ============================================================
-- §11A. LTE
-- ============================================================

/-- F = Σ_{i<q} x^i ≠ 0 при q ≥ 2, x > 0. -/
lemma geom_sum_self_pos {q x : ℕ} (hq : 2 ≤ q) (hx : 0 < x) :
    0 < ∑ i ∈ Finset.range q, x ^ i := by
  apply Finset.sum_pos
  · intro i _
    exact Nat.pow_pos hx
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- ТОЖДЕСТВО «выделения q»: Σ_{i<q} x^i = q + (x−1)·Σ_{i<q} Σ_{j<i} x^j
(из geom_sum_mul_of_one_le: x^i − 1 = (x−1)·Σ_{j<i} x^j, почленное
суммирование). -/
theorem geom_sum_eq_self (q x : ℕ) (hx : 0 < x) :
    (∑ i ∈ Finset.range q, x ^ i) =
      q + (x - 1) * (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, x ^ j) := by
  have h1 : (∑ i ∈ Finset.range q, x ^ i)
      = ∑ i ∈ Finset.range q, (1 + (x ^ i - 1)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : 1 ≤ x ^ i := Nat.one_le_pow i x hx
    omega
  rw [h1, Finset.sum_add_distrib]
  have h2 : (∑ i ∈ Finset.range q, (1 : ℕ)) = q := by simp
  rw [h2]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (geom_sum_mul_of_one_le (x := x) (by omega : 1 ≤ x) i).symm.trans (mul_comm _ _)

/-- q | R, R = Σ_{i<q} Σ_{j<i} x^j, при x ≡ 1 (mod q) и q нечётном простом:
в ZMod q внутренние суммы равны i, R ↦ Σ_{i<q} i = q(q−1)/2 ≡ 0 (q | q(q−1)/2). -/
theorem dvd_geom_sum_correction {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hxq : x % q = 1) :
    q ∣ (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, x ^ j) := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  have hx1 : (x : ZMod q) = 1 := by
    have h0 : (x : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hxq]
      exact (Nat.mod_eq_of_lt hq.one_lt).symm
    simpa using h0
  have key : ((∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, x ^ j : ℕ) : ZMod q)
      = ∑ i ∈ Finset.range q, (i : ZMod q) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    simp [hx1]
  rw [key, ← Nat.cast_sum, Finset.sum_range_id]
  have hodd : Odd q := hq.odd_of_ne_two hq2
  rcases hodd with ⟨k, hk⟩
  have h2dvd : 2 ∣ q - 1 := ⟨k, by omega⟩
  rw [Nat.mul_div_assoc q h2dvd]
  push_cast
  rw [ZMod.natCast_self]
  simp

/-- v_q(Σ_{i<q} x^i) = 1 (q нечётное простое, x ≡ 1 mod q, x > 1):
F = q + (x−1)R с q² | (x−1)R, поэтому q | F и ¬q² | F. -/
theorem lte_geom_sum {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : 1 < x) (hxq : x % q = 1) :
    padicValNat q (∑ i ∈ Finset.range q, x ^ i) = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hF := geom_sum_eq_self q x (by omega)
  have hxsub : q ∣ x - 1 := by
    have hxdec : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
    rw [hxq] at hxdec
    exact ⟨x / q, by omega⟩
  have hqR : q ∣ (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, x ^ j) :=
    dvd_geom_sum_correction hq hq2 hxq
  have hFne : (∑ i ∈ Finset.range q, x ^ i) ≠ 0 :=
    ne_of_gt (geom_sum_self_pos hq.two_le (by omega))
  have hqF : q ∣ (∑ i ∈ Finset.range q, x ^ i) := by
    rw [hF]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left hxsub _)
  have hnot : ¬ q ^ 2 ∣ (∑ i ∈ Finset.range q, x ^ i) := by
    intro h2
    have hM : q ^ 2 ∣ (x - 1) * (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, x ^ j) := by
      have := mul_dvd_mul hxsub hqR
      simpa [pow_two] using this
    have hsub : q ^ 2 ∣ q := by
      have := Nat.dvd_sub h2 hM
      simpa [hF, Nat.add_sub_cancel] using this
    have hle : q * q ≤ q := by simpa [pow_two] using Nat.le_of_dvd hq.pos hsub
    have hcontra : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq.two_le
    have hq2le : 2 ≤ q := hq.two_le
    omega
  have htwo : padicValNat q (∑ i ∈ Finset.range q, x ^ i) < 2 := by
    by_contra h
    have hle : 2 ≤ padicValNat q (∑ i ∈ Finset.range q, x ^ i) := by omega
    exact hnot ((padicValNat_dvd_iff_le hFne).mpr hle)
  have hone : 1 ≤ padicValNat q (∑ i ∈ Finset.range q, x ^ i) :=
    one_le_padicValNat_of_dvd hFne hqF
  exact le_antisymm (by omega) hone

/-- БАЗОВАЯ LTE-ЛЕММА: v_q(x^q − 1) = v_q(x − 1) + 1
(q нечётное простое, x > 1, x ≡ 1 (mod q)). -/
theorem lte_pow_self {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : 1 < x) (hxq : x % q = 1) :
    padicValNat q (x ^ q - 1) = padicValNat q (x - 1) + 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hgeom := geom_sum_mul_of_one_le (x := x) (le_of_lt hx) q
  have hF := lte_geom_sum hq hq2 hx hxq
  have hFne : (∑ i ∈ Finset.range q, x ^ i) ≠ 0 :=
    ne_of_gt (geom_sum_self_pos hq.two_le (by omega))
  have hmul : padicValNat q ((∑ i ∈ Finset.range q, x ^ i) * (x - 1))
      = padicValNat q (∑ i ∈ Finset.range q, x ^ i) + padicValNat q (x - 1) :=
    padicValNat.mul hFne (by omega)
  calc padicValNat q (x ^ q - 1)
      = padicValNat q ((∑ i ∈ Finset.range q, x ^ i) * (x - 1)) := by rw [hgeom]
    _ = padicValNat q (∑ i ∈ Finset.range q, x ^ i) + padicValNat q (x - 1) := hmul
    _ = 1 + padicValNat q (x - 1) := by rw [hF]
    _ = padicValNat q (x - 1) + 1 := by ring

/-- ИТЕРАЦИЯ LTE: v_q(x^{q^j} − 1) = v_q(x − 1) + j
(база x^{q^{j+1}} = (x^{q^j})^q и x^{q^j} ≡ 1 mod q). -/
theorem lte_pow_iterate {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : 1 < x) (hxq : x % q = 1)
    (j : ℕ) :
    padicValNat q (x ^ q ^ j - 1) = padicValNat q (x - 1) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hxmod : x ≡ 1 [MOD q] := by
        rw [Nat.ModEq, hxq]
        exact (Nat.mod_eq_of_lt hq.one_lt).symm
      have hmod' : (x ^ q ^ j) % q = 1 := by
        have h2 := hxmod.pow (q ^ j)
        simp only [one_pow] at h2
        rw [Nat.ModEq] at h2
        rwa [Nat.mod_eq_of_lt hq.one_lt] at h2
      have hx' : 1 < x ^ q ^ j := Nat.one_lt_pow (pow_ne_zero j hq.ne_zero) hx
      have hstep := lte_pow_self (q := q) (x := x ^ q ^ j) hq hq2 hx' hmod'
      have hpow : x ^ q ^ (j + 1) = (x ^ q ^ j) ^ q := by
        rw [pow_succ, pow_mul]
      rw [hpow, hstep, ih]
      ring

/-- LTE для x = x^N: v_q(x^{N·q^j} − 1) = v_q(x^N − 1) + j
(x > 1, x^N ≡ 1 (mod q)). -/
theorem lte_pow_mul {q x N j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : 1 < x) (hN : 1 ≤ N)
    (hmod : (x ^ N) % q = 1) :
    padicValNat q (x ^ (N * q ^ j) - 1) = padicValNat q (x ^ N - 1) + j := by
  have hx' : 1 < x ^ N := Nat.one_lt_pow (by omega) hx
  have h := lte_pow_iterate (q := q) (x := x ^ N) hq hq2 hx' hmod j
  rw [← pow_mul] at h
  exact h

/-- LTE для базы 10 (шаг (C) плана в применении к 10^{N·q^j}):
q нечётное простое, q | 10^N − 1 (N ≥ 1) ⟹
v_q(10^{N·q^j} − 1) = v_q(10^N − 1) + j. -/
theorem lte_ten_pow {q N j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hN : 1 ≤ N)
    (hdvd : q ∣ 10 ^ N - 1) :
    padicValNat q (10 ^ (N * q ^ j) - 1) = padicValNat q (10 ^ N - 1) + j := by
  have hmod : (10 ^ N) % q = 1 := by
    have h10 : 10 ^ N = (10 ^ N - 1) + 1 := by
      have := Nat.one_le_pow N 10 (by norm_num)
      omega
    calc (10 ^ N) % q = ((10 ^ N - 1) + 1) % q := congrArg (fun m => m % q) h10
      _ = ((10 ^ N - 1) % q + 1 % q) % q := by rw [Nat.add_mod]
      _ = (0 + 1 % q) % q := by rw [Nat.mod_eq_zero_of_dvd hdvd]
      _ = 1 := by
            rw [Nat.mod_eq_of_lt hq.one_lt, Nat.zero_add, Nat.mod_eq_of_lt hq.one_lt]
  exact lte_pow_mul (q := q) (x := 10) (N := N) (j := j) hq hq2 (by norm_num) hN hmod

-- ============================================================
-- §11B. СЛЕДСТВИЯ ДЛЯ Φ_T(10)
-- ============================================================

/-- q | Φ_d(10) ⟹ ord_q(10) | d (10^d ≡ 1 (mod q) и порядок делит). -/
theorem orderOf_dvd_of_dvd_cyclotomic10 {d q : ℕ} [Fact q.Prime] (hd : 1 ≤ d)
    (hdiv : (q : ℤ) ∣ cyclotomic10 d) : orderOf (10 : ZMod q) ∣ d :=
  orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_zmod_of_dvd_cyclotomic10 hd hdiv)

/-- v_q произведения = сумма v_q (индукция по Finset, padicValInt.mul). -/
theorem padicValInt_prod {ι : Type*} [DecidableEq ι] {q : ℕ} [Fact q.Prime] (s : Finset ι)
    (f : ι → ℤ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [padicValInt.mul hfa (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

/-- ЛОГАРИФМ §5: Σ_{d | T} v_q(Φ_d(10)) = v_q(10^T − 1) (T ≥ 1). -/
theorem sum_padicValInt_cyclotomic10 {q T : ℕ} [Fact q.Prime] (hT : 1 ≤ T) :
    ∑ d ∈ Nat.divisors T, padicValInt q (cyclotomic10 d) = padicValNat q (10 ^ T - 1) := by
  have hprod := ten_pow_sub_one_eq_prod_cyclotomic10 (T := T) (by omega)
  have h10pos : 1 ≤ 10 ^ T := Nat.one_le_pow T 10 (by norm_num)
  have hcast : (10 : ℤ) ^ T - 1 = ((10 ^ T - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h10pos]
    push_cast
    ring
  calc ∑ d ∈ Nat.divisors T, padicValInt q (cyclotomic10 d)
      = padicValInt q (∏ d ∈ Nat.divisors T, cyclotomic10 d) :=
        (padicValInt_prod _ _ (fun d _ => ne_of_gt (cyclotomic10_pos d))).symm
    _ = padicValInt q ((10 : ℤ) ^ T - 1) := by rw [hprod]
    _ = padicValInt q ((10 ^ T - 1 : ℕ) : ℤ) := by rw [hcast]
    _ = padicValNat q (10 ^ T - 1) := padicValInt.of_nat

/-- q ∤ 10 для простого q ≠ 2, 5. -/
lemma not_dvd_ten_of_ne {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5) : ¬ q ∣ 10 := by
  have hq : q.Prime := Fact.out
  intro h
  have h25 : q ∣ 2 ∨ q ∣ 5 := by
    have h' : q ∣ 2 * 5 := by simpa using h
    exact hq.dvd_mul.mp h'
  rcases h25 with h2 | h5
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2 with h1 | heq
    · exact hq.ne_one h1
    · exact hq2 heq
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5 with h1 | heq
    · exact hq.ne_one h1
    · exact hq5 heq

/-- ord_q(10) = m ≥ 1 при q ∤ 10 (в частности q ∉ {2, 5}): порядок делит
q − 1 (Ферма), значит m ≠ 0. -/
lemma orderOf_pos_of_ne {q m : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hord : orderOf (10 : ZMod q) = m) : 1 ≤ m := by
  have hq : q.Prime := Fact.out
  have hq10 : ¬ q ∣ 10 := not_dvd_ten_of_ne hq2 hq5
  have h10ne : (10 : ZMod q) ≠ 0 := fun h => hq10 ((ZMod.natCast_eq_zero_iff 10 q).mp h)
  have hdvd : m ∣ q - 1 := by
    rw [← hord]
    exact (orderOf_dvd_iff_pow_eq_one).mpr (ZMod.pow_card_sub_one_eq_one h10ne)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exfalso
    subst h0
    have h : q - 1 = 0 := Nat.zero_dvd.mp hdvd
    have := hq.two_le
    omega
  · exact hpos

/-- КЛЮЧЕВОЕ ТОЖДЕСТВО (шаг (C)): при m = ord_q(10), q ≠ 2, 5
Σ_{i ≤ s} v_q(Φ_{m·q^i}(10)) = v_q(10^{m·q^s} − 1).
Единственные делители d | m·q^s, которые могут делиться на q (т.е. q | Φ_d),
имеют вид d = m·q^i (ибо тогда m | d), остальные дают нулевой v_q-вклад. -/
theorem sum_geom_padicValInt_cyclotomic10 {q m s : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (hord : orderOf (10 : ZMod q) = m) :
    ∑ i ∈ Finset.range (s + 1), padicValInt q (cyclotomic10 (m * q ^ i))
      = padicValNat q (10 ^ (m * q ^ s) - 1) := by
  have hq : q.Prime := Fact.out
  have hm_pos : 1 ≤ m := orderOf_pos_of_ne hq2 hq5 hord
  have hTpos : 1 ≤ m * q ^ s := by
    have : 0 < m * q ^ s := mul_pos (by omega) (pow_pos hq.pos s)
    omega
  have hbase := sum_padicValInt_cyclotomic10 (q := q) (T := m * q ^ s) hTpos
  rw [← hbase]
  symm
  have hinj : Set.InjOn (fun i => m * q ^ i) (Finset.range (s + 1)) := by
    intro a _ b _ hab
    have hqe : q ^ a = q ^ b := mul_left_cancel₀ (by omega : m ≠ 0) hab
    exact Nat.pow_right_injective hq.two_le hqe
  have hsub : (Finset.range (s + 1)).image (fun i => m * q ^ i) ⊆ Nat.divisors (m * q ^ s) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul_left m (pow_dvd_pow q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))),
      mul_ne_zero (by omega) (pow_ne_zero s hq.ne_zero)⟩
  have hzero : ∀ d ∈ Nat.divisors (m * q ^ s),
      d ∉ (Finset.range (s + 1)).image (fun i => m * q ^ i) → padicValInt q (cyclotomic10 d) = 0 := by
    intro d hd hnotin
    rw [padicValInt.eq_zero_of_not_dvd]
    intro hdiv
    have hdvd : d ∣ m * q ^ s := (Nat.mem_divisors.mp hd).1
    have hdpos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0
        rw [zero_dvd_iff] at hdvd
        have hpos : 0 < m * q ^ s := mul_pos (by omega) (pow_pos hq.pos s)
        omega
      · exact hpos
    have hmdvd : m ∣ d := by
      rw [← hord]
      exact orderOf_dvd_of_dvd_cyclotomic10 hdpos hdiv
    rcases hmdvd with ⟨e, he⟩
    have he_dvd : e ∣ q ^ s := by
      have h' : m * e ∣ m * q ^ s := he ▸ hdvd
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < m) h'
    rcases (Nat.dvd_prime_pow hq).mp he_dvd with ⟨i, his, hi⟩
    exact hnotin (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by rw [he, hi]⟩)
  calc ∑ d ∈ Nat.divisors (m * q ^ s), padicValInt q (cyclotomic10 d)
      = ∑ d ∈ (Finset.range (s + 1)).image (fun i => m * q ^ i),
          padicValInt q (cyclotomic10 d) :=
        (Finset.sum_subset hsub hzero).symm
    _ = ∑ i ∈ Finset.range (s + 1), padicValInt q (cyclotomic10 ((fun i => m * q ^ i) i)) :=
        Finset.sum_image hinj
    _ = ∑ i ∈ Finset.range (s + 1), padicValInt q (cyclotomic10 (m * q ^ i)) := rfl

/-- «Собственный» вклад: при m = ord_q(10) (q ≠ 2, 5) v_q(Φ_m(10)) = v_q(10^m − 1)
(случай s = 0 предыдущего тождества). -/
theorem padicValInt_cyclotomic10_eq {q m : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hord : orderOf (10 : ZMod q) = m) :
    padicValInt q (cyclotomic10 m) = padicValNat q (10 ^ m - 1) := by
  have h := sum_geom_padicValInt_cyclotomic10 (q := q) (m := m) (s := 0) hq2 hq5 hord
  simpa using h

/-- ГЛАВНОЕ СЛЕДСТВИЕ (LTE-часть шага (C) плана): если m = ord_q(10), q ≠ 2, 5,
то v_q(Φ_{m·q^s}(10)) = 1 для всех s ≥ 1 (телескоп: разность тождеств для s и s−1
и LTE v_q(10^{m·q^s} − 1) = v_q(10^m − 1) + s). -/
theorem padicValInt_cyclotomic10_mul_prime_pow {q m s : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (hord : orderOf (10 : ZMod q) = m) (hs : 1 ≤ s) :
    padicValInt q (cyclotomic10 (m * q ^ s)) = 1 := by
  have hq : q.Prime := Fact.out
  have hm_pos : 1 ≤ m := orderOf_pos_of_ne hq2 hq5 hord
  have hq10 : ¬ q ∣ 10 := not_dvd_ten_of_ne hq2 hq5
  have h10ne : (10 : ZMod q) ≠ 0 := fun h => hq10 ((ZMod.natCast_eq_zero_iff 10 q).mp h)
  have hpow : (10 : ZMod q) ^ m = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have hdvd : q ∣ 10 ^ m - 1 := by
    have hcast : ((10 ^ m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      simpa [Nat.cast_pow] using hpow
    have hmod : 10 ^ m ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff (10 ^ m) 1 q).mp hcast
    have hm1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
    exact (Nat.modEq_iff_dvd' (a := 1) (b := 10 ^ m) hm1).mp hmod.symm
  have hSs := sum_geom_padicValInt_cyclotomic10 (q := q) (m := m) (s := s) hq2 hq5 hord
  have hSs1 := sum_geom_padicValInt_cyclotomic10 (q := q) (m := m) (s := s - 1) hq2 hq5 hord
  have hlte_s := lte_ten_pow (q := q) (N := m) (j := s) hq hq2 hm_pos hdvd
  have hlte_s1 := lte_ten_pow (q := q) (N := m) (j := s - 1) hq hq2 hm_pos hdvd
  have hidx : s - 1 + 1 = s := by omega
  rw [hidx] at hSs1
  have hsplit := Finset.sum_range_succ (fun i => padicValInt q (cyclotomic10 (m * q ^ i))) s
  rw [hSs] at hsplit
  rw [hSs1] at hsplit
  rw [hlte_s] at hsplit
  rw [hlte_s1] at hsplit
  have hvs : padicValInt q (cyclotomic10 (m * q ^ s)) = 1 := by omega
  exact hvs

-- ============================================================
-- §11C. ЧТО ЭТИМ ЗАКРЫТО И ЧТО ОСТАЛОСЬ ДЛЯ ПОЛНОГО BV.
-- Закрыто (0 sorry):
--   • LTE-ядро шага (C): lte_pow_self / lte_pow_iterate / lte_ten_pow;
--   • «собственный» вклад делителя: padicValInt_cyclotomic10_eq;
--   • v_q(Φ_{m·q^s}(10)) = 1 при m = ord_q(10), s ≥ 1
--     (padicValInt_cyclotomic10_mul_prime_pow) — это ровно тот q-показатель,
--     который в шаге (C) плана нужно ограничивать сверху единицей.
-- ОСТАЛОСЬ для полного def-цели Cyclotomic10HasFactorNotDvdT (произв. T):
--   (C') общий случай T = m·q^e с q ∤ m: свести к m' = ord_q(10) (аналог
--       тождества Σ_{i≤e} v_q(Φ_{m'·q^i}) = v_q(10^{m'·q^e} − 1) с заменой
--       «m = ord» на «m' = ord | m», т.е. разбор делителей T, кратных m');
--   (D)  арифметика шага (D): если все простые делители Φ_T(10) делят T,
--       то Φ_T(10) = ∏_{q | T} q^{v_q}, v_q ≤ 1 (из (C')), значит
--       Φ_T(10) ≤ rad(T) ≤ T, что противоречит нижней грани
--       cyclotomic10_lower_bound: 9^{φ(T)} < Φ_T(10) (§7) при T < 9^{φ(T)};
--       требуется Nat-лемма T < 9^{φ(T)} для всех T ≥ 2 (не сведена).
-- ============================================================

-- ============================================================
-- §12. ФИНАЛ BV: def-цель Cyclotomic10HasFactorNotDvdT ДЛЯ ПРОИЗВОЛЬНОГО T.
-- (шаги (C′)/(D) плана §9/§11C; 0 sorry/axiom.)
--
-- §12A. Обобщённая LTE (шаг (C′)): при m = ord_q(10), q ≠ 2, 5
--   v_q(10^{m·N} − 1) = v_q(10^m − 1) + v_q(N)
--   (lte_ten_pow_mul_general): N = q^s·u (q ∤ u): q-часть — итерация
--   lte_pow_iterate на x = 10^{m·u}; «q ∤ u»-часть — геометрическая сумма
--   S = Σ_{i<u} (10^m)^i ≡ u (mod q) ⟹ q ∤ S и v_q((10^m)^u − 1) = v_q(10^m − 1).
-- §12B. Сумма по делителям N (кратные m): Σ_{e | N} v_q(Φ_{m·e}(10)) =
--   v_q(10^{m·N} − 1) (sum_padicValInt_cyclotomic10_mul): делители d | m·N
--   с q | Φ_d(10) обязаны делиться на m (orderOf_dvd_of_dvd_cyclotomic10),
--   остальные дают нулевой вклад (биекция e ↦ m·e + sum_subset).
-- §12C. (C′)-ИТОГ: q | T ∧ q | Φ_T(10) (q ≠ 2, 5) ⟹ v_q(Φ_T(10)) = 1
--   (padicValInt_cyclotomic10_eq_one_of_dvd_total): m = ord_q(10) | T,
--   T = m·N, q ∤ m ⟹ q | N; в сумме §12B слагаемые e = q^i (i ≤ v_q(N))
--   дают ровно c + v_q(N) (c = v_q(10^m − 1) — собственный вклад §11B,
--   остальные степени — по 1), значит все прочие слагаемые нулевые; но
--   q | Φ_T(10) ⟹ слагаемое e = N ненулевое ⟹ N = q^{v_q(N)} (не более
--   и не менее) ⟹ T = m·q^s и §11B даёт v_q(Φ_T(10)) = 1.
-- §12D. Арифметика (D): T < 9^{φ(T)} при T ≥ 2 (lt_nine_pow_totient) —
--   ядро: индукция «2m < 9^{φ(m)} для нечётного m ≥ 3» по наименьшему
--   простому делителю p = minFac m, m = p·m₁ (two_mul_lt_nine_pow_totient_odd);
--   вспомогательные: 2n < 2^n (n ≥ 3) и 2^n ≤ 9^{n−1} (n ≥ 3).
-- §12E. Сборка: если все простые делители N = Φ_T(10) делят T (T ≥ 2),
--   то v_q(N) = 1 для каждого простого q | N (§12C) ⟹ N | T (числовая
--   лемма dvd_of_prime_valuation_eq_one) ⟹ N ≤ T < 9^{φ(T)} < N —
--   противоречие. Итог: bv_cyclotomic10_all (∀ T ≥ 2 — def-цель),
--   zsigmondy10_remaining_bv, zsigmondy10_full (ПОЛНАЯ Зигмонди-10).
-- ============================================================

/-- Мост «(p : ℤ) | z ⟹ 1 ≤ v_p(z)» для ненулевого z. -/
lemma one_le_padicValInt_of_dvd {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0)
    (h : (p : ℤ) ∣ z) : 1 ≤ padicValInt p z := by
  have h' : p ∣ z.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := z)).mpr h
  have := one_le_padicValNat_of_dvd (p := p) (n := z.natAbs) (Int.natAbs_ne_zero.mpr hz) h'
  simpa [padicValInt] using this

-- ============================================================
-- §12A. Обобщённая LTE: v_q(10^{m·N} − 1) = v_q(10^m − 1) + v_q(N).
-- ============================================================

/-- ОБОБЩЁННАЯ LTE (шаг (C′) плана §11C): при m = ord_q(10), q ≠ 2, 5
v_q(10^{m·N} − 1) = v_q(10^m − 1) + v_q(N). -/
theorem lte_ten_pow_mul_general {q m N : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hord : orderOf (10 : ZMod q) = m) (hN : 1 ≤ N) :
    padicValNat q (10 ^ (m * N) - 1) = padicValNat q (10 ^ m - 1) + padicValNat q N := by
  have hq : q.Prime := Fact.out
  have hm_pos : 1 ≤ m := orderOf_pos_of_ne hq2 hq5 hord
  -- N = q^s · u, q ∤ u
  obtain ⟨s, u, hqu, hNu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) q hq.ne_one
  have hu_ne : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hNu
    omega
  have h10m : (10 : ZMod q) ^ m = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  -- v_q(N) = s
  have hvalN : padicValNat q N = s := by
    rw [hNu, padicValNat.mul (pow_ne_zero s hq.ne_zero) hu_ne,
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hqu, Nat.add_zero]
  -- 10^{m·N} = (10^{m·u})^{q^s}
  have hmul : m * N = (m * u) * q ^ s := by
    rw [hNu]
    ring
  have hpoweq : 10 ^ (m * N) = (10 ^ (m * u)) ^ (q ^ s) := by
    rw [hmul, pow_mul]
  -- (10^{m·u}) % q = 1
  have hxmod : (10 ^ (m * u)) % q = 1 := by
    have hpu : (10 : ZMod q) ^ (m * u) = 1 := by
      rw [pow_mul, h10m, one_pow]
    have hcast : ((10 ^ (m * u) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, hpu, Nat.cast_one]
    have hmodeq : 10 ^ (m * u) ≡ 1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    rw [Nat.ModEq] at hmodeq
    rwa [Nat.mod_eq_of_lt hq.one_lt] at hmodeq
  have hx1 : 1 < 10 ^ (m * u) :=
    Nat.one_lt_pow (mul_ne_zero (by omega) hu_ne) (by norm_num)
  have hiter := lte_pow_iterate (q := q) (x := 10 ^ (m * u)) hq hq2 hx1 hxmod s
  rw [hpoweq, hiter, hvalN]
  congr 1
  -- v_q(10^{m·u} − 1) = v_q(10^m − 1): S ≡ u ≢ 0 (mod q)
  have h10m1 : 10 ^ m - 1 ≠ 0 :=
    ne_of_gt (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by norm_num)))
  have hgeom := geom_sum_mul_of_one_le (x := 10 ^ m) (Nat.one_le_pow m 10 (by norm_num)) u
  have hSpos : 0 < ∑ i ∈ Finset.range u, (10 ^ m) ^ i := by
    apply Finset.sum_pos
    · intro i _
      exact Nat.pow_pos (by norm_num)
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hS_eq : 10 ^ (m * u) - 1 = (10 ^ m - 1) * (∑ i ∈ Finset.range u, (10 ^ m) ^ i) := by
    have hpu : 10 ^ (m * u) = (10 ^ m) ^ u := pow_mul 10 m u
    rw [hpu, ← hgeom, mul_comm]
  have hqS : ¬ q ∣ ∑ i ∈ Finset.range u, (10 ^ m) ^ i := by
    intro hdvd
    have hmod0 : (∑ i ∈ Finset.range u, (10 ^ m) ^ i) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmodu : (∑ i ∈ Finset.range u, (10 ^ m) ^ i) % q = u % q := by
      have hterm : ∀ i : ℕ, (((10 ^ m : ℕ) : ZMod q)) ^ i = 1 := by
        intro i
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [h10m, one_pow]
      have hcast : (((∑ i ∈ Finset.range u, (10 ^ m : ℕ) ^ i : ℕ)) : ZMod q) = (u : ZMod q) := by
        calc (((∑ i ∈ Finset.range u, (10 ^ m : ℕ) ^ i : ℕ)) : ZMod q)
            = ∑ i ∈ Finset.range u, (((10 ^ m : ℕ) : ZMod q)) ^ i := by
              rw [Nat.cast_sum]
              exact Finset.sum_congr rfl (fun i _ => Nat.cast_pow (10 ^ m) i)
          _ = ∑ i ∈ Finset.range u, (1 : ZMod q) :=
              Finset.sum_congr rfl (fun i _ => hterm i)
          _ = (u : ZMod q) := by simp
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have huz : u % q = 0 := by rw [← hmodu]; exact hmod0
    exact hqu (Nat.dvd_of_mod_eq_zero huz)
  rw [hS_eq, padicValNat.mul h10m1 (ne_of_gt hSpos), padicValNat.eq_zero_of_not_dvd hqS,
    Nat.add_zero]

-- ============================================================
-- §12B. Сумма по кратным m: Σ_{e | N} v_q(Φ_{m·e}(10)) = v_q(10^{m·N} − 1).
-- ============================================================

/-- Σ_{e | N} v_q(Φ_{m·e}(10)) = v_q(10^{m·N} − 1) при m = ord_q(10), q ≠ 2, 5. -/
theorem sum_padicValInt_cyclotomic10_mul {q m N : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hord : orderOf (10 : ZMod q) = m) (hN : 1 ≤ N) :
    ∑ e ∈ Nat.divisors N, padicValInt q (cyclotomic10 (m * e))
      = padicValNat q (10 ^ (m * N) - 1) := by
  have hq : q.Prime := Fact.out
  have hm_pos : 1 ≤ m := orderOf_pos_of_ne hq2 hq5 hord
  have hTpos : 1 ≤ m * N := by
    have h2 := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < N)
    omega
  rw [← sum_padicValInt_cyclotomic10 (q := q) (T := m * N) hTpos]
  have hinj : Set.InjOn (fun e => m * e) ↑(Nat.divisors N) := by
    intro a _ b _ hab
    exact Nat.mul_left_cancel (by omega : 0 < m) hab
  have hsub : (Nat.divisors N).image (fun e => m * e) ⊆ Nat.divisors (m * N) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul_left m (Nat.dvd_of_mem_divisors he),
      mul_ne_zero (by omega) (by omega)⟩
  have hzero : ∀ d ∈ Nat.divisors (m * N), d ∉ (Nat.divisors N).image (fun e => m * e) →
      padicValInt q (cyclotomic10 d) = 0 := by
    intro d hd hnotin
    rw [padicValInt.eq_zero_of_not_dvd]
    intro hdiv
    have hdvd : d ∣ m * N := (Nat.mem_divisors.mp hd).1
    have hdpos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h0 | h
      · rw [h0, zero_dvd_iff] at hdvd
        exact absurd hdvd (mul_ne_zero (by omega) (by omega))
      · exact h
    have hmdvd : m ∣ d := by
      rw [← hord]
      exact orderOf_dvd_of_dvd_cyclotomic10 hdpos hdiv
    rcases hmdvd with ⟨e, he⟩
    have hee : e ∣ N := by
      have h' : m * e ∣ m * N := he ▸ hdvd
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < m) h'
    have hene : e ≠ 0 := by
      rcases Nat.eq_zero_or_pos e with h0 | h
      · rw [h0, zero_dvd_iff] at hee
        omega
      · omega
    exact hnotin (Finset.mem_image.mpr
      ⟨e, Nat.mem_divisors.mpr ⟨hee, by omega⟩, he.symm⟩)
  calc ∑ e ∈ Nat.divisors N, padicValInt q (cyclotomic10 (m * e))
      = ∑ d ∈ (Nat.divisors N).image (fun e => m * e), padicValInt q (cyclotomic10 d) :=
        (Finset.sum_image (f := fun y => padicValInt q (cyclotomic10 y)) hinj).symm
    _ = ∑ d ∈ Nat.divisors (m * N), padicValInt q (cyclotomic10 d) :=
        Finset.sum_subset hsub hzero

-- ============================================================
-- §12C. (C′): q | T ∧ q | Φ_T(10) (q ≠ 2, 5) ⟹ v_q(Φ_T(10)) = 1.
-- ============================================================

/-- ШАГ (C′) [§11C]: если q | T (q ≠ 2, 5) и q | Φ_T(10), то v_q(Φ_T(10)) = 1. -/
theorem padicValInt_cyclotomic10_eq_one_of_dvd_total {q T : ℕ} [Fact q.Prime]
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hT : 1 ≤ T) (hqT : q ∣ T)
    (hdiv : (q : ℤ) ∣ cyclotomic10 T) :
    padicValInt q (cyclotomic10 T) = 1 := by
  have hq : q.Prime := Fact.out
  have hq10 : ¬ q ∣ 10 := not_dvd_ten_of_ne hq2 hq5
  have h10ne : (10 : ZMod q) ≠ 0 := fun h => hq10 ((ZMod.natCast_eq_zero_iff 10 q).mp h)
  -- m = ord_q(10) делит T
  have hm_dvd_T : orderOf (10 : ZMod q) ∣ T :=
    orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_zmod_of_dvd_cyclotomic10 hT hdiv)
  have hm_dvd_q1 : orderOf (10 : ZMod q) ∣ q - 1 :=
    (orderOf_dvd_iff_pow_eq_one).mpr (ZMod.pow_card_sub_one_eq_one h10ne)
  have hm_pos : 1 ≤ orderOf (10 : ZMod q) := orderOf_pos_of_ne hq2 hq5 rfl
  have hq_not_dvd_m : ¬ q ∣ orderOf (10 : ZMod q) := by
    intro h
    have hq2le : 2 ≤ q := hq.two_le
    have h1 : q ≤ orderOf (10 : ZMod q) := Nat.le_of_dvd hm_pos h
    have h2 : orderOf (10 : ZMod q) ≤ q - 1 := by
      rcases Nat.eq_zero_or_pos (q - 1) with h0 | h0
      · omega
      · exact Nat.le_of_dvd h0 hm_dvd_q1
    omega
  obtain ⟨N, hTN⟩ : ∃ N, T = orderOf (10 : ZMod q) * N := hm_dvd_T
  have hN_pos : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h
    · rw [h0, mul_zero] at hTN
      omega
    · exact h
  -- q | N (так как q | T = m·N и q ∤ m)
  have hqN : q ∣ N := by
    have h' : q ∣ orderOf (10 : ZMod q) * N := by rw [← hTN]; exact hqT
    rcases hq.dvd_mul.mp h' with hcase | hcase
    · exact absurd hcase hq_not_dvd_m
    · exact hcase
  -- N = q^s · u, q ∤ u; s = v_q(N) ≥ 1
  obtain ⟨s, u, hqu, hNu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) q hq.ne_one
  have hu_ne : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hNu
    omega
  have hs_eq : padicValNat q N = s := by
    rw [hNu, padicValNat.mul (pow_ne_zero s hq.ne_zero) hu_ne,
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hqu, Nat.add_zero]
  have hs1 : 1 ≤ s := by
    rw [← hs_eq]
    exact one_le_padicValNat_of_dvd (by omega) hqN
  -- (★) полная сумма и LTE
  have hstar := sum_padicValInt_cyclotomic10_mul (q := q) (m := orderOf (10 : ZMod q)) (N := N)
    hq2 hq5 rfl hN_pos
  have hlte := lte_ten_pow_mul_general (q := q) (m := orderOf (10 : ZMod q)) (N := N)
    hq2 hq5 rfl hN_pos
  have htot : ∑ e ∈ Nat.divisors N, padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * e))
      = padicValNat q (10 ^ orderOf (10 : ZMod q) - 1) + s := by
    rw [hstar, hlte, hs_eq]
  -- сумма по q-степеням даёт ровно c + s
  have hinj_pow : Set.InjOn (fun i => q ^ i) ↑(Finset.range (s + 1)) := by
    intro a _ b _ hab
    exact Nat.pow_right_injective hq.two_le hab
  have hsub_pow : (Finset.range (s + 1)).image (fun i => q ^ i) ⊆ Nat.divisors N := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rw [padicValNat_dvd_iff_le (by omega : N ≠ 0), hs_eq]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow_sum : ∑ i ∈ Finset.range (s + 1),
      padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * q ^ i))
      = padicValNat q (10 ^ orderOf (10 : ZMod q) - 1) + s := by
    rw [Finset.sum_range_succ']
    have h0 : padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * q ^ 0))
        = padicValNat q (10 ^ orderOf (10 : ZMod q) - 1) := by
      simpa using padicValInt_cyclotomic10_eq (q := q) (m := orderOf (10 : ZMod q)) hq2 hq5 rfl
    have htail : ∑ i ∈ Finset.range s,
        padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * q ^ (i + 1))) = s := by
      have hcongr : ∀ i ∈ Finset.range s,
          padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * q ^ (i + 1))) = 1 :=
        fun i _ => padicValInt_cyclotomic10_mul_prime_pow (q := q)
          (m := orderOf (10 : ZMod q)) (s := i + 1) hq2 hq5 rfl (by omega)
      rw [Finset.sum_congr rfl hcongr]
      simp
    rw [htail, h0]
    omega
  have himg : ∑ d ∈ (Finset.range (s + 1)).image (fun i => q ^ i),
      padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * d))
      = padicValNat q (10 ^ orderOf (10 : ZMod q) - 1) + s := by
    rw [Finset.sum_image (f := fun d => padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * d)))
      hinj_pow]
    exact hpow_sum
  -- остаток равен нулю (сумма по «не-степеням»)
  have hsdiff := Finset.sum_sdiff
    (f := fun d => padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * d))) hsub_pow
  rw [himg, htot] at hsdiff
  have hrest : ∑ d ∈ Nat.divisors N \ (Finset.range (s + 1)).image (fun i => q ^ i),
      padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * d)) = 0 := by
    omega
  have hsingle : ∀ d ∈ Nat.divisors N \ (Finset.range (s + 1)).image (fun i => q ^ i),
      padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * d)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => Nat.zero_le _)).mp hrest
  by_cases hNin : N ∈ (Finset.range (s + 1)).image (fun i => q ^ i)
  · -- N = q^s ⟹ T = m·q^s ⟹ v_q = 1 (§11B)
    rcases Finset.mem_image.mp hNin with ⟨i, hi, hqi⟩
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_eq : i = s := by
      have h1 : padicValNat q N = i := by
        rw [← hqi, padicValNat.prime_pow]
      omega
    have hNs : N = q ^ s := by
      rw [← hqi, hi_eq]
    rw [hTN, hNs]
    exact padicValInt_cyclotomic10_mul_prime_pow (q := q) (m := orderOf (10 : ZMod q))
      (s := s) hq2 hq5 rfl hs1
  · -- иначе слагаемое e = N нулевое, что противоречит q | Φ_T(10)
    exfalso
    have hNd : N ∈ Nat.divisors N \ (Finset.range (s + 1)).image (fun i => q ^ i) := by
      rw [Finset.mem_sdiff]
      exact ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hNin⟩
    have hzero := hsingle N hNd
    have hpos : 1 ≤ padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * N)) := by
      have h1 : padicValInt q (cyclotomic10 T)
          = padicValInt q (cyclotomic10 (orderOf (10 : ZMod q) * N)) := by
        rw [hTN]
      rw [← h1]
      exact one_le_padicValInt_of_dvd (p := q) (ne_of_gt (cyclotomic10_pos T)) hdiv
    omega

-- ============================================================
-- §12D. Арифметика (D): T < 9^{φ(T)} при T ≥ 2.
-- ============================================================

/-- 2n < 2^n при n ≥ 3. -/
lemma two_mul_lt_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => norm_num
  | succ j ih =>
      calc 2 * (3 + (j + 1)) = 2 * (3 + j) + 2 := by ring
        _ < 2 ^ (3 + j) + 2 := by omega
        _ ≤ 2 ^ (3 + j) + 2 ^ (3 + j) := by
              have h2 : 2 ≤ 2 ^ (3 + j) := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (3 + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
        _ = 2 ^ (3 + (j + 1)) := by
              rw [show 3 + (j + 1) = (3 + j) + 1 by omega, pow_succ]
              ring

/-- 2^{n+1} ≤ 9^n при n ≥ 2. -/
lemma two_pow_succ_le_nine_pow {n : ℕ} (hn : 2 ≤ n) : 2 ^ (n + 1) ≤ 9 ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => norm_num
  | succ j ih =>
      calc 2 ^ (2 + (j + 1) + 1) = 2 * 2 ^ (2 + j + 1) := by
              rw [show 2 + (j + 1) + 1 = (2 + j + 1) + 1 by omega, pow_succ]
              ring
        _ ≤ 2 * 9 ^ (2 + j) := Nat.mul_le_mul_left 2 ih
        _ ≤ 9 * 9 ^ (2 + j) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 9 ^ (2 + (j + 1)) := by
              rw [show 2 + (j + 1) = (2 + j) + 1 by omega, pow_succ]
              ring

/-- 2^n ≤ 9^{n−1} при n ≥ 3. -/
lemma two_pow_le_nine_pow_sub_one {n : ℕ} (hn : 3 ≤ n) : 2 ^ n ≤ 9 ^ (n - 1) := by
  have h := two_pow_succ_le_nine_pow (n := n - 1) (by omega)
  rwa [show n - 1 + 1 = n by omega] at h

/-- (D)-ядро: 2m < 9^{φ(m)} для нечётного m ≥ 3 (индукция по minFac). -/
theorem two_mul_lt_nine_pow_totient_odd : ∀ m : ℕ, Odd m → 3 ≤ m → 2 * m < 9 ^ m.totient := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm_odd hm3
    have hm_ne1 : m ≠ 1 := by omega
    let p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_ne1
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hpmin : ∀ r : ℕ, r.Prime → r ∣ m → p ≤ r :=
      fun r hr hrd => Nat.minFac_le_of_dvd hr.two_le hrd
    have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
    have hp_ne2 : p ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ m := h2 ▸ hpdvd
      have h0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨m₁, hm_eq⟩ := hpdvd
    have hm1_pos : 1 ≤ m₁ := by
      rcases Nat.eq_zero_or_pos m₁ with h0 | h
      · rw [h0, mul_zero] at hm_eq
        omega
      · exact h
    have hm1_dvd_m : m₁ ∣ m := ⟨p, by rw [hm_eq, mul_comm]⟩
    have hm1_odd : Odd m₁ := Odd.of_dvd_nat hm_odd hm1_dvd_m
    have hm1_lt : m₁ < m := by
      rw [hm_eq]
      calc m₁ = 1 * m₁ := by ring
        _ < p * m₁ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [hm_eq]
    by_cases hcase : p ∣ m₁
    · -- p | m₁: (9^{φ(m₁)})^p > (2m₁)^p ≥ p·(2m₁)
      obtain ⟨k, rfl⟩ := hcase
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h
        · rw [h0, mul_zero] at hm1_pos
          omega
        · exact h
      have hm1_ge3 : 3 ≤ p * k :=
        le_trans hp3 (Nat.le_mul_of_pos_right p (by omega))
      have ihk : 2 * (p * k) < 9 ^ (p * k).totient := ih (p * k) hm1_lt hm1_odd hm1_ge3
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p k)]
      have h2p_le : 2 * p ≤ 2 * (p * k) := by
        calc 2 * p = 2 * (p * 1) := by ring
          _ ≤ 2 * (p * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p hk1)
      have hpk : p ≤ (2 * (p * k)) ^ (p - 1) := by
        calc p ≤ 2 * p := by omega
          _ ≤ (2 * p) ^ (p - 1) := by
              calc 2 * p = (2 * p) ^ 1 := by ring
                _ ≤ (2 * p) ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ (2 * (p * k)) ^ (p - 1) := Nat.pow_le_pow_left h2p_le (p - 1)
      have hA2 : p * (2 * (p * k)) ≤ (2 * (p * k)) ^ p := by
        calc p * (2 * (p * k)) ≤ (2 * (p * k)) ^ (p - 1) * (2 * (p * k)) :=
              Nat.mul_le_mul_right (2 * (p * k)) hpk
          _ = (2 * (p * k)) ^ p := by
              have h : (2 * (p * k)) ^ p = (2 * (p * k)) ^ ((p - 1) + 1) :=
                congrArg (fun e => (2 * (p * k)) ^ e) (by omega : p = (p - 1) + 1)
              rw [h, pow_succ]
      have hA1 : (2 * (p * k)) ^ p < (9 ^ (p * k).totient) ^ p :=
        pow_lt_pow_left₀ ihk (Nat.zero_le _) (by omega : p ≠ 0)
      have hfin : 2 * (p * (p * k)) < (9 ^ (p * k).totient) ^ p := by
        have h1 : 2 * (p * (p * k)) = p * (2 * (p * k)) := by ring
        rw [h1]
        exact lt_of_le_of_lt hA2 hA1
      rw [Nat.mul_comm p (p * k).totient, pow_mul]
      exact hfin
    · by_cases hone : m₁ = 1
      · -- m = p простое: 2p < 2^p ≤ 9^{p−1}
        subst hone
        rw [mul_one, Nat.totient_prime hp]
        exact lt_of_lt_of_le (two_mul_lt_two_pow hp3) (two_pow_le_nine_pow_sub_one hp3)
      · -- m₁ ≥ 3, m₁ ≥ p: (9^{φ(m₁)})^{p−1} > (2m₁)^{p−1} ≥ p·(2m₁)
        have hm1_ge3 : 3 ≤ m₁ := by
          have hne2 : m₁ ≠ 2 := by
            intro h2
            have hmod : m₁ % 2 = 1 := Nat.odd_iff.mp hm1_odd
            rw [h2] at hmod
            norm_num at hmod
          omega
        have hm1_ge_p : p ≤ m₁ := by
          obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hone
          have hrdm : r ∣ m := dvd_trans hrd hm1_dvd_m
          have hpr : p ≤ r := hpmin r hr hrdm
          have hrle : r ≤ m₁ := Nat.le_of_dvd (by omega) hrd
          omega
        have ihk : 2 * m₁ < 9 ^ m₁.totient := ih m₁ hm1_lt hm1_odd hm1_ge3
        rw [Nat.totient_mul_of_prime_of_not_dvd hp hcase]
        have h2p_le : 2 * p ≤ 2 * m₁ := Nat.mul_le_mul_left 2 hm1_ge_p
        have hpk : p ≤ (2 * p) ^ (p - 2) := by
          calc p ≤ 2 * p := by omega
            _ = (2 * p) ^ 1 := by ring
            _ ≤ (2 * p) ^ (p - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpk2 : p ≤ (2 * m₁) ^ (p - 2) :=
          le_trans hpk (Nat.pow_le_pow_left h2p_le (p - 2))
        have hA2 : 2 * p * m₁ ≤ (2 * m₁) ^ (p - 1) := by
          calc 2 * p * m₁ = p * (2 * m₁) := by ring
            _ ≤ (2 * m₁) ^ (p - 2) * (2 * m₁) := Nat.mul_le_mul_right (2 * m₁) hpk2
            _ = (2 * m₁) ^ (p - 1) := by
                have h : (2 * m₁) ^ (p - 1) = (2 * m₁) ^ ((p - 2) + 1) :=
                  congrArg (fun e => (2 * m₁) ^ e) (by omega : p - 1 = (p - 2) + 1)
                rw [h, pow_succ]
        have hA1 : (2 * m₁) ^ (p - 1) < (9 ^ m₁.totient) ^ (p - 1) :=
          pow_lt_pow_left₀ ihk (Nat.zero_le _) (by omega : p - 1 ≠ 0)
        have hfin : 2 * (p * m₁) < (9 ^ m₁.totient) ^ (p - 1) := by
          have h1 : 2 * (p * m₁) = 2 * p * m₁ := by ring
          rw [h1]
          exact lt_of_le_of_lt hA2 hA1
        rw [Nat.mul_comm (p - 1) m₁.totient, pow_mul]
        exact hfin

/-- (D): T < 9^{φ(T)} для всех T ≥ 2. -/
theorem lt_nine_pow_totient {T : ℕ} (hT : 2 ≤ T) : T < 9 ^ T.totient := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    rcases Nat.even_or_odd T with hev | hodd
    · obtain ⟨M, hM⟩ := hev
      have hTeq : T = 2 * M := by rw [hM]; ring
      rw [hTeq] at hT ⊢
      have hM1 : 1 ≤ M := by
        rcases Nat.eq_zero_or_pos M with h0 | h
        · rw [h0, mul_zero] at hT
          omega
        · exact h
      rcases Nat.lt_or_ge M 2 with hM2 | hM2
      · -- M = 1: T = 2
        have hM1' : M = 1 := by omega
        rw [hM1', mul_one, Nat.totient_two]
        norm_num
      · rcases Nat.even_or_odd M with hevM | hoddM
        · -- M чётно: φ(2M) = 2φ(M), (9^{φ(M)})² ≥ 9·9^{φ(M)} > 9M ≥ 2M
          rw [Nat.totient_two_mul_of_even hevM,
            show 2 * M.totient = M.totient + M.totient by omega, pow_add]
          have ihM : M < 9 ^ M.totient := ih M (by omega) hM2
          have h9 : 9 ≤ 9 ^ M.totient := by
            calc 9 = 9 ^ 1 := by norm_num
              _ ≤ 9 ^ M.totient :=
                  Nat.pow_le_pow_right (by norm_num) (Nat.totient_pos.mpr (by omega))
          calc 2 * M < 2 * 9 ^ M.totient := Nat.mul_lt_mul_of_pos_left ihM (by norm_num)
            _ ≤ 9 * 9 ^ M.totient := Nat.mul_le_mul_right _ (by norm_num)
            _ ≤ 9 ^ M.totient * 9 ^ M.totient := Nat.mul_le_mul_right _ h9
        · -- M нечётно: φ(2M) = φ(M) и 2M < 9^{φ(M)}
          rw [Nat.totient_two_mul_of_odd hoddM]
          have hM3 : 3 ≤ M := by
            have hne2 : M ≠ 2 := by
              intro h2
              have hmod : M % 2 = 1 := Nat.odd_iff.mp hoddM
              rw [h2] at hmod
              norm_num at hmod
            omega
          exact two_mul_lt_nine_pow_totient_odd M hoddM hM3
    · -- T нечётно: 2T < 9^{φ(T)} ⟹ T < 9^{φ(T)}
      have hT3 : 3 ≤ T := by
        have hne2 : T ≠ 2 := by
          intro h2
          have hmod : T % 2 = 1 := Nat.odd_iff.mp hodd
          rw [h2] at hmod
          norm_num at hmod
        omega
      have h2T := two_mul_lt_nine_pow_totient_odd T hodd hT3
      omega

-- ============================================================
-- §12E. Сборка: def-цель BV для произвольного T.
-- ============================================================

/-- Числовая лемма: если у N ≠ 0 каждый простой делитель входит ровно
в первой степени и делит M, то N | M (индукция по N: minFac-шаг). -/
theorem dvd_of_prime_valuation_eq_one {N M : ℕ} (hN : N ≠ 0)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ N → padicValNat p N = 1)
    (h2 : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ M) : N ∣ M := by
  revert hN h1 h2
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN h1 h2
    by_cases hN1 : N = 1
    · rw [hN1]
      exact one_dvd M
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hN1
      haveI : Fact p.Prime := ⟨hp⟩
      have hpv : padicValNat p N = 1 := h1 p hp hpd
      have hNp0 : N / p ≠ 0 := by
        rcases Nat.eq_zero_or_pos (N / p) with h0 | h
        · exfalso
          have hc := Nat.mul_div_cancel' hpd
          rw [h0, mul_zero] at hc
          exact hN hc.symm
        · omega
      have hnotd : ¬ p ∣ N / p := by
        intro h
        have hle : 1 ≤ padicValNat p (N / p) := one_le_padicValNat_of_dvd hNp0 h
        have h0 : padicValNat p (N / p) = 0 := by
          rw [padicValNat.div hpd, hpv, Nat.sub_self]
        omega
      have hlt : N / p < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN) hp.one_lt
      have h1' : ∀ r : ℕ, r.Prime → r ∣ N / p → padicValNat r (N / p) = 1 := by
        intro r hr hrd
        haveI : Fact r.Prime := ⟨hr⟩
        have hrdN : r ∣ N := dvd_trans hrd (Nat.div_dvd_of_dvd hpd)
        have hne : r ≠ p := by
          rintro rfl
          exact hnotd hrd
        have hmul : padicValNat r N = padicValNat r p + padicValNat r (N / p) := by
          have h' := padicValNat.mul (p := r) (a := p) (b := N / p) hp.ne_zero hNp0
          rwa [Nat.mul_div_cancel' hpd] at h'
        rw [padicValNat_primes hne, Nat.zero_add] at hmul
        rw [← hmul]
        exact h1 r hr hrdN
      have h2' : ∀ r : ℕ, r.Prime → r ∣ N / p → r ∣ M :=
        fun r hr hrd => h2 r hr (dvd_trans hrd (Nat.div_dvd_of_dvd hpd))
      have ih' : N / p ∣ M := ih (N / p) hlt hNp0 h1' h2'
      have hpM : p ∣ M := h2 p hp hpd
      have hcop : p.Coprime (N / p) := (hp.coprime_iff_not_dvd).mpr hnotd
      have hprod := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpM ih'
      rwa [Nat.mul_div_cancel' hpd] at hprod

/-- ФИНАЛ (D): предположение «все простые делители Φ_T(10) делят T» (T ≥ 2)
противоречиво: тогда Φ_T(10) | T, но T < 9^{φ(T)} < Φ_T(10). -/
theorem not_forall_prime_dvd {T : ℕ} (hT : 2 ≤ T)
    (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ cyclotomic10 T → q ∣ T) : False := by
  have hpos : 0 < cyclotomic10 T := cyclotomic10_pos T
  have hNne : (cyclotomic10 T).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hpos)
  have hdivZ : ∀ p : ℕ, p ∣ (cyclotomic10 T).natAbs → (p : ℤ) ∣ cyclotomic10 T := by
    intro p hpdvd
    have h' := (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := cyclotomic10 T)).mp
      (by simpa using hpdvd)
    simpa using h'
  have h1 : ∀ p : ℕ, p.Prime → p ∣ (cyclotomic10 T).natAbs →
      padicValNat p (cyclotomic10 T).natAbs = 1 := by
    intro p hp hpdvd
    haveI : Fact p.Prime := ⟨hp⟩
    have hdZ : (p : ℤ) ∣ cyclotomic10 T := hdivZ p hpdvd
    have hpT : p ∣ T := h p hp hdZ
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hdZ
      exact two_not_dvd_cyclotomic10 hT hdZ
    have hp5 : p ≠ 5 := by
      intro h5
      rw [h5] at hdZ
      exact five_not_dvd_cyclotomic10 hT hdZ
    have hmain := padicValInt_cyclotomic10_eq_one_of_dvd_total (q := p) (T := T)
      hp2 hp5 (by omega) hpT hdZ
    simpa [padicValInt] using hmain
  have h2 : ∀ p : ℕ, p.Prime → p ∣ (cyclotomic10 T).natAbs → p ∣ T :=
    fun p hp hpdvd => h p hp (hdivZ p hpdvd)
  have hdvd : (cyclotomic10 T).natAbs ∣ T := dvd_of_prime_valuation_eq_one hNne h1 h2
  have hle : (cyclotomic10 T).natAbs ≤ T := Nat.le_of_dvd (by omega) hdvd
  have hbig : (9 : ℕ) ^ T.totient < (cyclotomic10 T).natAbs := by
    have h9 : ((9 : ℕ) ^ T.totient : ℤ) < cyclotomic10 T := by
      simpa using cyclotomic10_lower_bound (T := T) hT
    have hz : (((cyclotomic10 T).natAbs : ℕ) : ℤ) = cyclotomic10 T :=
      Int.natAbs_of_nonneg (le_of_lt hpos)
    have h9' : ((9 : ℕ) ^ T.totient : ℤ) < (((cyclotomic10 T).natAbs : ℕ) : ℤ) := by
      rwa [hz]
    exact_mod_cast h9'
  have hTlt : T < 9 ^ T.totient := lt_nine_pow_totient hT
  omega

/-- ⭐ ФИНАЛ BV: def-цель Зигмонди для ПРОИЗВОЛЬНОГО T ≥ 2: у Φ_T(10) есть
простой делитель q ∤ T (q — примитивный делитель 10^T − 1 по §3). -/
theorem bv_cyclotomic10_all (T : ℕ) (hT : 2 ≤ T) : Cyclotomic10HasFactorNotDvdT T := by
  by_contra hcon
  have h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ cyclotomic10 T → q ∣ T := by
    intro q hq hd
    by_contra hqT
    exact hcon ⟨q, hq, hqT, hd⟩
  exact not_forall_prime_dvd hT h

/-- Реестровая форма остатка BV (закрыта). -/
theorem zsigmondy10_remaining_bv : Zsigmondy10RemainingBV :=
  fun T hT => bv_cyclotomic10_all T hT

/-- ⭐ ПОЛНАЯ ЗИГМОНДИ-10 (a = 10, b = 1): ∀ T ≥ 2 существует простое q
с ord_q(10) = T (примитивный простой делитель 10^T − 1). 0 sorry. -/
theorem zsigmondy10_full : Zsigmondy10FullGoal :=
  zsigmondy10_full_of_cyclotomic10 (fun T hT => bv_cyclotomic10_all T hT)

/-- Реестровая форма примитивного делителя для всех T ≥ 2. -/
theorem zsigmondy10_prime_divisor_all (T : ℕ) (hT : 2 ≤ T) :
    ZsigLean.PrimitivePrimeDivisor10 T :=
  (zsigmondy10_full_iff_primitive.mp zsigmondy10_full) T hT

-- ============================================================
-- §12F. ИТОГ. Открытый вопрос §11C («ОСТАЛОСЬ») закрыт полностью:
--   (C′) padicValInt_cyclotomic10_eq_one_of_dvd_total (плюс обобщённая LTE
--        lte_ten_pow_mul_general и сумма sum_padicValInt_cyclotomic10_mul);
--   (D)  lt_nine_pow_totient: T < 9^{φ(T)} при T ≥ 2
--        (ядро two_mul_lt_nine_pow_totient_odd для нечётных m ≥ 3);
--   def-цель: bv_cyclotomic10_all : ∀ T ≥ 2, Cyclotomic10HasFactorNotDvdT T
--        ⟹ zsigmondy10_full : Zsigmondy10FullGoal, zsigmondy10_remaining_bv,
--        zsigmondy10_prime_divisor_all (реестровая форма).
--   В сочетании с §3 (orderOf_eq_T_of_dvd_cyclotomic10) это полная
--   Зигмонди для (10, 1) для всех T ≥ 2: единственный простой q с
--   ord_q(10) = T — примитивный делитель. Численные свидетели §8/§9
--   остаются совместимыми (примеры, не используемые в доказательстве).
-- ============================================================

end ZsigFull
