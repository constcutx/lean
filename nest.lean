import companion_nest
import ramanujan_misc
import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option maxRecDepth 100000

-- ============================================================
-- nest.lean — «ГНЁЗДА ЗИГМОНДИ» (узел zig: Q = 1+mT, (10/Q) = (−1)^m)
-- (namespace Nest; машина M2, 13.09.2026; mathlib @5aedf732;
--  0 sorry/axiom/native_decide — только стандартные аксиомы mathlib)
--
-- ============================================================
-- ТОЧНЫЕ ОПРЕДЕЛЕНИЯ ИЗ ОТЧЁТОВ (цитаты; ничего не додумано)
-- ============================================================
--
-- (1) ath/research/nest_data.py, шапка (и ath/docs/nest_data.md §1,
--     «Определения и метод»):
--   «* full-reptend P: ord_P(10) = P − 1 = T (10 — первообразный корень);
--    * **гнездо** P: примитивные делители Φ_T(10), т.е. простые Q с
--      ord_Q(10) = T ровно. ord_Q(10) = T ⟹ T | Q − 1, Q = 1 + m·T;
--      сам P отвечает m = 1, компаньоны — m ≥ 2;
--    * критерий компаньона (Q простое, Q = 1 + mT): 10^T ≡ 1 (mod Q) и
--      10^{T/p} ≢ 1 (mod Q) для всех простых p | T (⟹ ord_Q(10) | T, но ни
--      для какого T/p ⟹ ord_Q(10) = T);
--    * сверка: ord = T чётно ⟹ 10^{T/2} ≡ −1 (mod Q) ⟹
--      (10/Q) = 10^{(Q−1)/2} ≡ (−1)^m — проверяется для каждого компаньона».
--
-- (2) ath/docs/nth_reptend_orbits.tex §9 «Примитивные гнёзда Φ_T(b):
--     компаньоны и m-множества» (см. также ath/paper/SECTION5_ORBITS_DRAFT.md
--     §5.7.1, Theorem 5.16):
--   «Для full reptend P (base b, T=P−1) рассмотрим круговой многочлен Φ_T(b).
--    Его простые делители q с ord_q(b)=T назовём примитивными; они образуют
--    гнездо G(P)={P,Q_1,…,Q_r} (P всегда примитивен).
--    …Каждый компаньон имеет вид Q = 1 + m·T, m = k_Q = (Q−1)/T, т.е. m —
--    номер рептенда Q (его период равен T = (Q−1)/m). Сам P отвечает m = 1.
--    Квадратичный символ: (10/Q) = (−1)^m, поскольку
--    10^{(Q−1)/2} = (10^{T/2})^m ≡ (−1)^m (mod Q) (10^{T/2} ≡ −1).
--    Проверено для всех найденных компаньонов (0 нарушений).»
--   «Примеры гнёзд (base 10). G(7)={7,13} (m=2); G(23)={23,4093,8779}
--    (m=186,399); G(47)={47,139,2531,549797184491917} (m=3,55,11952112706346)».
--   «Статистика и модель Пуассона. Полный скан P<2000 (m ≤ 20000): 63 из 116
--    full P (54%) имеют компаньона; распределение числа компаньонов
--    {0:53, 1:43, 2:17, 3:2, 5:1}; рекорд P=1621: m ∈ {5,12,17,42,74}. …
--    Число компаньонов с m ≤ M моделируется распределением Пуассона с
--    интенсивностью λ(p,M) = Σ_{m=2}^{M} 1/(m·ln(1+mT)) … Σλ=102.5 против
--    Σc=88; P(c=0)=0.47 против 0.42 (Пуассон); среднее 0.75 против 0.86.
--    Вывод: закономерностей в m-множествах нет и быть не должно — они
--    пуассоновские; жёсткие структурные факты только Q = 1+mT, m = k_Q,
--    (b/Q) = (−1)^m.»
--
-- (3) ath/docs/nest_data.md §2 (полный перебор): full-reptend P < 10^4 — 467;
--     компаньонов 2 ≤ Q = 1+mT ≤ 10^8 — 320; max r = 5 (P = 1621);
--     0 из 320 нарушений (10/Q) = (−1)^m. Таблица P=1621: компаньоны
--     8101 (m=5), 19441 (m=12), 27541 (m=17), 68041 (m=42), 119881 (m=74).
--
-- (4) Реестровая формулировка (companion_nest.lean, шапка, цитата
--     ath/docs/theorems.md §VI, строки 216–219):
--   «Структура компаньонов (Д + Ч). Каждый примитивный делитель Φ_T(10)
--    имеет вид Q = 1 + m·T, причём m = k_Q — номер рептенда Q ((Q−1)/T).
--    Сам P отвечает m = 1. Квадратичный символ: (10/Q) = (−1)^m (ибо
--    10^{T/2} ≡ −1 mod Q). Проверено: 16 компаньонов, 0 нарушений.»
--
-- ТЕРМИНОЛОГИЧЕСКОЕ ЗАМЕЧАНИЕ («R_T-компаньон»). R_T := (10^T−1)/9 —
-- репьюнит. Примитивный делитель Q (ord_Q(10) = T) всегда делит R_T:
-- Q ≠ 3 (ord_3(10) = 1 ≠ T при T ≥ 2), 9 | 10^T−1 и gcd(Q,9) = 1
-- (см. primitive_dvd_repunit ниже); обратно, Q | R_T и ord_Q(10) = T даёт
-- Q = 1+mT. Ниже эта эквивалентность Q|Φ_T(10) ⟺ Q|R_T (для примитивных Q)
-- формализована в направлении «⟹» (primitive_dvd_repunit).
--
-- ============================================================
-- ЧТО ДОКАЗАНО В ЭТОМ ФАЙЛЕ (0 sorry/axiom/native_decide)
-- ============================================================
--   §1  определения гнезда/компаньона/номера рептенда (по цитатам выше);
--   §2  СТРУКТУРНАЯ ЧАСТЬ: примитивный делитель Q делит Φ_T(10) и 10^T−1;
--       обратно — Q | Φ_T(10), Q ∤ T ⟹ ord_Q(10) = T (мост ZsigFull §3/§4);
--       формула компаньона Q = 1 + reptendIndex·T (из T | Q−1 — Лагранж);
--       Q делит репьюнит R_T = (10^T−1)/9;
--   §3  СИМВОЛ ЛЕЖАНДРА: если Q простое, Q = 1+mT, T = 2t (t ≥ 1) и
--       ord_Q(10) = T (эквивалентно: Q | Φ_T(10), Q ∤ T — см. §2), то
--       (10/Q) = (−1)^m. Это в точности формула пользователя из §VI:
--       полушаг 10^t ≡ −1 (mod Q) (§1 companion_nest) + критерий Эйлера
--       (10/Q) ≡ 10^{(Q−1)/2} = (10^t)^m (mod Q) + подъём ±1 в ℤ;
--       — ядро: CompanionNest.companion_legendre (переиспользовано),
--       здесь — версии «через делимость Q | Φ_T(10)» и «через IsCompanion»,
--       плюс чётность m (m нечётно ⟹ −1, m чётно ⟹ +1);
--   §4  ВИТРИНЫ: 7 (13, m=2), 23 (4093, m=186; 8779, m=399),
--       P=47 (139, m=3; 2531, m=55 — «гнездо Φ₄₆», магическая константа
--       квадрата Рамануджана 139 = 1+3·46), РЕКОРД P=1621 (пять компаньонов
--       m = 5,12,17,42,74: 8101, 19441, 27541, 68041, 119881, полное гнездо
--       размера 6 = max по переписи P < 2000 / r = 5 по переписи P < 10^4).
--       Для каждого Q — порядок ord_Q(10) = T (ядро, через
--       orderOf_eq_of_pow_and_pow_div_prime + decide / Ферма) и символ
--       (10/Q) = (−1)^m (теорема §3; отдельно для чётных/нечётных m).
--   §5  ДАННЫЕ (не Lean): статистика 63/116, распределение {0:53,1:43,
--       2:17,3:2,5:1}, Пуассон-модель λ — комментарий в конце файла.
--
-- ПРИМЕЧАНИЕ О ЗАВИСИМОСТЯХ: zsigmondy_full.lean даёт полную Зигмонди-10
-- (zsigmondy10_full: ∀ T ≥ 2 у Φ_T(10) есть простой делитель q ∤ T, откуда
-- ord_q(10) = T) — существование гнезда и компаньонов безусловно;
-- companion_nest.lean даёт companion_legendre и порядки-свидетели;
-- ramanujan_misc.lean §65 даёт точное гнездо Φ₄₆(10) = 47·139·2531·549797184491917.
-- ============================================================

namespace Nest

-- ============================================================
-- §0. ОПРЕДЕЛЕНИЯ (точные формулировки отчётов — цитаты в шапке)
-- ============================================================

/-- Q — примитивный простой делитель 10^T − 1: Q простое и ord_Q(10) = T
ровно («элемент гнезда»; цитата nest_data.md §1: «примитивные делители
Φ_T(10), т.е. простые Q с ord_Q(10) = T ровно»). -/
def IsPrimitiveDivisor (T Q : ℕ) : Prop := Q.Prime ∧ orderOf (10 : ZMod Q) = T

/-- ГНЕЗДО индекса T: множество примитивных простых делителей 10^T − 1
(цитата nth_reptend_orbits.tex §9: «Его простые делители q с ord_q(b)=T
назовём примитивными; они образуют гнездо G(P)={P,Q_1,…,Q_r}»). -/
def Nest (T : ℕ) : Set ℕ := {Q | IsPrimitiveDivisor T Q}

/-- Номер рептенда m = k_Q = (Q−1)/T (цитата §9: «m = k_Q = (Q−1)/T — номер
рептенда Q (его период равен T = (Q−1)/m)»). -/
def reptendIndex (T Q : ℕ) : ℕ := (Q - 1) / T

/-- КОМПАНЬОН: элемент гнезда с номером рептенда m ≥ 2 (цитата nest_data.md
§1: «сам P отвечает m = 1, компаньоны — m ≥ 2»). -/
def IsCompanion (T Q : ℕ) : Prop := IsPrimitiveDivisor T Q ∧ 2 ≤ reptendIndex T Q

/-- Q лежит в гнезде full-reptend P (T = P−1). -/
def IsNestOf (P Q : ℕ) : Prop := IsPrimitiveDivisor (P - 1) Q

@[simp] theorem mem_Nest {T Q : ℕ} : Q ∈ Nest T ↔ IsPrimitiveDivisor T Q := Iff.rfl

theorem isNestOf_iff {P Q : ℕ} : Q ∈ Nest (P - 1) ↔ IsNestOf P Q := Iff.rfl

-- ============================================================
-- §1. ВСПОМОГАТЕЛЬНОЕ: 10 — обратимый элемент ZMod Q для примитивного Q
-- ============================================================

/-- (10 : ZMod Q) ≠ 0 для Q простого, ord_Q(10) = T ≥ 1: если Q | 10, то
Q = 2 или 5; но в ZMod 2 и ZMod 5 точка 10 = 0 и порядок нуля равен 0
(ноль не становится единицей ни в какой степени), что противоречит T ≥ 1. -/
lemma ten_ne_zero_of_orderOf {T Q : ℕ} (hT : 1 ≤ T) (hQ : Q.Prime)
    (hord : orderOf (10 : ZMod Q) = T) : (10 : ZMod Q) ≠ 0 := by
  intro h0
  have hQ10 : Q ∣ 10 := (ZMod.natCast_eq_zero_iff 10 Q).mp h0
  have h25 : Q ∣ 2 ∨ Q ∣ 5 := by
    exact (Nat.Prime.dvd_mul hQ).mp (by
      rw [show (10 : ℕ) = 2 * 5 by norm_num] at hQ10
      exact hQ10)
  rcases h25 with h2 | h5
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2 with h1 | heq
    · exact hQ.ne_one h1
    · subst heq
      have h10 : (10 : ZMod 2) = 0 := by decide
      have hz : orderOf (10 : ZMod 2) = 0 := orderOf_eq_zero_iff'.mpr (by
        intro n hn
        rw [h10, zero_pow (by omega : n ≠ 0)]
        decide)
      omega
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5 with h1 | heq
    · exact hQ.ne_one h1
    · subst heq
      have h10 : (10 : ZMod 5) = 0 := by decide
      have hz : orderOf (10 : ZMod 5) = 0 := orderOf_eq_zero_iff'.mpr (by
        intro n hn
        rw [h10, zero_pow (by omega : n ≠ 0)]
        decide)
      omega

-- ============================================================
-- §2. СТРУКТУРНАЯ ЧАСТЬ: Q | Φ_T(10) ⟺ ord_Q(10) = T (при Q ∤ T),
--     Q = 1 + m·T, делимость на репьюнит и круговое значение
-- ============================================================

/-- Элемент гнезда делит круговое значение: Q | Φ_T(10)
(ZsigFull.dvd_cyclotomic10_of_orderOf — обратный мост §4). -/
theorem primitive_dvd_cyclotomic {T Q : ℕ} (hT : 1 ≤ T) (h : IsPrimitiveDivisor T Q) :
    (Q : ℤ) ∣ ZsigFull.cyclotomic10 T := by
  haveI : Fact Q.Prime := ⟨h.1⟩
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := T) (q := Q) hT h.2

/-- КРИТЕРИЙ ЭЛЕМЕНТА ГНЕЗДА (в точности критерий компаньона из nest_data.py):
Q ∤ T ⟹ (Q ∈ гнездо T ⟺ Q | Φ_T(10)). Прямой мост — ZsigFull §3
(корень Φ_T в поле + q ∤ T ⟹ примитивный корень ⟹ ord = T). -/
theorem isPrimitiveDivisor_iff_dvd_cyclotomic {T Q : ℕ} [Fact Q.Prime] (hT : 1 ≤ T)
    (hQT : ¬ Q ∣ T) :
    IsPrimitiveDivisor T Q ↔ (Q : ℤ) ∣ ZsigFull.cyclotomic10 T := by
  constructor
  · intro h
    exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := T) (q := Q) hT h.2
  · intro h
    exact ⟨Fact.out, ZsigFull.orderOf_eq_T_of_dvd_cyclotomic10 (T := T) (q := Q) hT hQT h⟩

/-- СЛЕДСТВИЕ ЗИГМОНДИ-СТРУКТУРЫ: T | Q − 1, т.е. Q ≡ 1 (mod T)
(Лагранж: порядок элемента делит порядок группы (ZMod Q)ˣ = Q−1;
ZsigLean.dvd_card_sub_one_of_order). -/
theorem dvd_sub_one_of_primitive {T Q : ℕ} (hT : 2 ≤ T) (h : IsPrimitiveDivisor T Q) :
    T ∣ Q - 1 := by
  haveI : Fact Q.Prime := ⟨h.1⟩
  exact ZsigLean.dvd_card_sub_one_of_order (q := Q) (b := 10) (T := T)
    (ten_ne_zero_of_orderOf (by omega) h.1 h.2) h.2

/-- СТРУКТУРА КОМПАНЬОНОВ (theorems.md §VI; точная формула): каждый
примитивный делитель имеет вид Q = 1 + m·T, где m = reptendIndex T Q =
(Q−1)/T — «номер рептенда» Q. -/
theorem companion_form {T Q : ℕ} (hT : 2 ≤ T) (h : IsPrimitiveDivisor T Q) :
    Q = 1 + reptendIndex T Q * T := by
  have hTpos : 0 < T := by omega
  rcases dvd_sub_one_of_primitive hT h with ⟨m, hm⟩
  have hidx : reptendIndex T Q = m := by
    show (Q - 1) / T = m
    rw [hm]
    exact Nat.mul_div_right m hTpos
  have hQ : Q = T * m + 1 := by
    have h1 : 1 ≤ Q := h.1.pos
    omega
  calc Q = T * m + 1 := hQ
    _ = 1 + m * T := by ring
    _ = 1 + reptendIndex T Q * T := by rw [hidx]

/-- Номер рептенда компаньона всегда ≥ 1 (= 1 ровно у самого P). -/
theorem one_le_reptendIndex {T Q : ℕ} (hT : 2 ≤ T) (h : IsPrimitiveDivisor T Q) :
    1 ≤ reptendIndex T Q := by
  have hcf := companion_form hT h
  by_contra hcon
  have h0 : reptendIndex T Q = 0 := by omega
  simp [h0] at hcf
  have hQ2 : 2 ≤ Q := h.1.two_le
  omega

/-- Элемент гнезда делит 10^T − 1 (ord_Q(10) = T ⟹ 10^T ≡ 1 (mod Q)). -/
theorem primitive_dvd_ten_pow_sub_one {T Q : ℕ} (_hT : 1 ≤ T)
    (h : IsPrimitiveDivisor T Q) : Q ∣ 10 ^ T - 1 := by
  haveI : Fact Q.Prime := ⟨h.1⟩
  have hpow : (10 : ZMod Q) ^ T = 1 := by
    rw [← h.2]
    exact pow_orderOf_eq_one _
  exact ZsigLean.dvd_sub_of_pow_eq_one (p := Q) (b := 10) (e := T) (by norm_num) hpow

/-- Элемент гнезда делит РЕПЬЮНИТ R_T = (10^T−1)/9 («R_T-компаньон»):
Q | 10^T−1, 9 | 10^T−1 (10 ≡ 1 mod 9), Q ≠ 3 (иначе ord = 1 ≠ T ≥ 2)
⟹ Q | (10^T−1)/9 по лемме Евклида. -/
theorem primitive_dvd_repunit {T Q : ℕ} (hT : 2 ≤ T) (h : IsPrimitiveDivisor T Q) :
    Q ∣ (10 ^ T - 1) / 9 := by
  have hdiv10 := primitive_dvd_ten_pow_sub_one (by omega) h
  have h9 : 9 ∣ 10 ^ T - 1 := by
    have hpow9 : (10 : ZMod 9) ^ T = 1 := by
      have h10 : (10 : ZMod 9) = 1 := by decide
      rw [h10, one_pow]
    exact ZsigLean.dvd_sub_of_pow_eq_one (p := 9) (b := 10) (e := T) (by norm_num) hpow9
  have hQ3 : Q ≠ 3 := by
    intro h3
    subst h3
    have h10 : (10 : ZMod 3) = 1 := by decide
    have h2' := h.2
    rw [h10] at h2'
    simp at h2'
    omega
  have hdec : 10 ^ T - 1 = 9 * ((10 ^ T - 1) / 9) :=
    (Nat.mul_div_cancel' h9).symm
  have hmul : Q ∣ 9 * ((10 ^ T - 1) / 9) := by
    rw [← hdec]
    exact hdiv10
  rcases (Nat.Prime.dvd_mul h.1).mp hmul with h9Q | hR
  · have h3dvd : Q ∣ 3 := by
      have h9Q' : Q ∣ 3 ^ 2 := by
        simpa [show (9 : ℕ) = 3 ^ 2 by norm_num] using h9Q
      exact h.1.dvd_of_dvd_pow h9Q'
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3dvd with h1 | heq
    · exact absurd h1 h.1.ne_one
    · exact absurd heq hQ3
  · exact hR

-- ============================================================
-- §3. СИМВОЛ ЛЕЖАНДРА: (10/Q) = (−1)^m ДЛЯ КОМПАНЬОНА Q = 1 + m·T
--
-- Маршрут (в точности §9 манускрипта: «10^{(Q−1)/2} = (10^{T/2})^m ≡ (−1)^m»):
--   (1) полушаг: T = 2t, ord_Q(10) = T ⟹ 10^t ≡ −1 (mod Q)
--       (CompanionNest.pow_half_neg_one_of_order_eq: x = 10^t, x² = 10^T = 1,
--       x ≠ 1, в поле x = ±1);
--   (2) критерий Эйлера (legendreSym.eq_pow): (10/Q) ≡ 10^{(Q−1)/2} (mod Q);
--   (3) Q − 1 = m·T = 2mt ⟹ (Q−1)/2 = m·t
--       (10^{(Q−1)/2} = (10^t)^m ≡ (−1)^m);
--   (4) подъём конгруэнции ±1 из ZMod Q в ℤ (Q ≠ 2).
-- Полная машинерия — companion_nest.companion_legendre (переиспользуется).
-- ============================================================

/-- ГЛАВНАЯ ТЕОРЕМА (примитивная форма; theorems.md §VI): Q — примитивный
делитель (ord_Q(10) = T), T = 2t (t ≥ 1), Q − 1 = m·T ⟹ (10/Q) = (−1)^m. -/
theorem legendre_of_primitive {T t Q m : ℕ} [Fact Q.Prime] (hQ2 : Q ≠ 2) (ht : 1 ≤ t)
    (hT : T = 2 * t) (h : IsPrimitiveDivisor T Q) (hm : Q - 1 = m * T) :
    legendreSym Q 10 = (-1 : ℤ) ^ m :=
  CompanionNest.companion_legendre (Q := Q) (T := T) (t := t) (m := m)
    hQ2 ht hT h.2 hm

/-- ГЛАВНАЯ ТЕОРЕМА (форма через круговое значение — «Q = 1+mT простое и
Q | Φ_T(10)»): Q простое, Q ≠ 2, T = 2t (t ≥ 1), Q ∤ T, Q | Φ_T(10),
Q − 1 = m·T ⟹ (10/Q) = (−1)^m. (ord_Q(10) = T — из моста ZsigFull §3.) -/
theorem legendre_of_dvd_cyclotomic {T t Q m : ℕ} [Fact Q.Prime] (hQ2 : Q ≠ 2)
    (ht : 1 ≤ t) (hT : T = 2 * t) (hQT : ¬ Q ∣ T)
    (hdiv : (Q : ℤ) ∣ ZsigFull.cyclotomic10 T) (hm : Q - 1 = m * T) :
    legendreSym Q 10 = (-1 : ℤ) ^ m := by
  have hord := ZsigFull.orderOf_eq_T_of_dvd_cyclotomic10 (T := T) (q := Q)
    (by omega) hQT hdiv
  exact CompanionNest.companion_legendre (Q := Q) (T := T) (t := t) (m := m)
    hQ2 ht hT hord hm

/-- ГЛАВНАЯ ТЕОРЕМА (форма «компаньона» с номером рептенда m = reptendIndex):
Q ∈ гнездо T (ord_Q(10) = T), T = 2t (t ≥ 1), T ≥ 2 ⟹
(10/Q) = (−1)^m, где m = (Q−1)/T — номер рептенда Q. -/
theorem legendre_of_companion {T t Q : ℕ} [Fact Q.Prime] (hQ2 : Q ≠ 2) (ht : 1 ≤ t)
    (hT : T = 2 * t) (hT2 : 2 ≤ T) (h : IsPrimitiveDivisor T Q) :
    legendreSym Q 10 = (-1 : ℤ) ^ reptendIndex T Q := by
  have hcf := companion_form hT2 h
  have hsub : Q - 1 = reptendIndex T Q * T := by
    have hQ1 : 1 ≤ Q := h.1.pos
    omega
  exact legendre_of_primitive hQ2 ht hT h hsub

/-- Нечётный номер рептенда: (10/Q) = −1. -/
theorem legendre_eq_neg_one_of_odd_index {T t Q m : ℕ} [Fact Q.Prime] (hQ2 : Q ≠ 2)
    (ht : 1 ≤ t) (hT : T = 2 * t)
    (h : IsPrimitiveDivisor T Q) (hm : Q - 1 = m * T) (hodd : Odd m) :
    legendreSym Q 10 = -1 := by
  rw [legendre_of_primitive (Q := Q) (T := T) (t := t) (m := m) hQ2 ht hT h hm,
    CompanionNest.neg_one_pow_odd (R := ℤ) hodd]

/-- Чётный номер рептенда: (10/Q) = +1. -/
theorem legendre_eq_one_of_even_index {T t Q m : ℕ} [Fact Q.Prime] (hQ2 : Q ≠ 2)
    (ht : 1 ≤ t) (hT : T = 2 * t)
    (h : IsPrimitiveDivisor T Q) (hm : Q - 1 = m * T) (heven : Even m) :
    legendreSym Q 10 = 1 := by
  rw [legendre_of_primitive (Q := Q) (T := T) (t := t) (m := m) hQ2 ht hT h hm,
    CompanionNest.neg_one_pow_even (R := ℤ) heven]

-- ============================================================
-- §4. ВИТРИНЫ
--
-- Экземпляры простоты (Fact) для чисел, которых нет в companion_nest.
-- ============================================================

instance fact_prime_47 : Fact (Nat.Prime 47) := ⟨by norm_num⟩
instance fact_prime_139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩
instance fact_prime_2531 : Fact (Nat.Prime 2531) := ⟨by norm_num⟩
instance fact_prime_1621 : Fact (Nat.Prime 1621) := ⟨by norm_num⟩
instance fact_prime_8101 : Fact (Nat.Prime 8101) := ⟨by norm_num⟩
instance fact_prime_19441 : Fact (Nat.Prime 19441) := ⟨by norm_num⟩
instance fact_prime_27541 : Fact (Nat.Prime 27541) := ⟨by norm_num⟩
instance fact_prime_68041 : Fact (Nat.Prime 68041) := ⟨by norm_num⟩
instance fact_prime_119881 : Fact (Nat.Prime 119881) := ⟨by norm_num⟩

-- ---------- §4.1. Малое гнездо: P = 7 (T = 6), компаньон 13 (m = 2) ----------

/-- 7 ∈ гнездо: ord_7(10) = 6 (ZsigFull.hord_six). -/
theorem seven_mem_nest_six : (7 : ℕ) ∈ Nest 6 := ⟨by norm_num, ZsigFull.hord_six⟩

/-- 13 ∈ гнездо P=7: ord_13(10) = 6 (CompanionNest.orderOf_10_13). -/
theorem thirteen_mem_nest_six : (13 : ℕ) ∈ Nest 6 :=
  ⟨by norm_num, CompanionNest.orderOf_10_13⟩

/-- 13 — компаньон (m = (13−1)/6 = 2 ≥ 2). -/
theorem thirteen_isCompanion : IsCompanion 6 13 := by
  refine ⟨thirteen_mem_nest_six, ?_⟩
  norm_num [reptendIndex]

/-- Сам 7 — НЕ компаньон (m = 1). -/
theorem seven_not_isCompanion : ¬ IsCompanion 6 7 := by
  intro h
  have h2 := h.2
  have h1 : reptendIndex 6 7 = 1 := by norm_num [reptendIndex]
  omega

/-- (10/7) = −1 (переиспользование CompanionNest). -/
theorem legendre_ten_7 : legendreSym 7 10 = -1 := CompanionNest.legendre_ten_7

/-- (10/13) = +1 = (−1)^2 (переиспользование CompanionNest). -/
theorem legendre_ten_13 : legendreSym 13 10 = 1 := CompanionNest.legendre_ten_13

-- ---------- §4.2. Гнездо P = 23 (T = 22): компаньоны 4093 (m=186), 8779 (m=399) ----------

theorem twentythree_mem_nest_22 : (23 : ℕ) ∈ Nest 22 :=
  ⟨by norm_num, ZsigFull.hord_twentytwo⟩

theorem q4093_mem_nest_22 : (4093 : ℕ) ∈ Nest 22 :=
  ⟨by norm_num, CompanionNest.orderOf_10_4093⟩

theorem q8779_mem_nest_22 : (8779 : ℕ) ∈ Nest 22 :=
  ⟨by norm_num, CompanionNest.orderOf_10_8779⟩

theorem q4093_isCompanion : IsCompanion 22 4093 := by
  refine ⟨q4093_mem_nest_22, ?_⟩
  norm_num [reptendIndex]

theorem q8779_isCompanion : IsCompanion 22 8779 := by
  refine ⟨q8779_mem_nest_22, ?_⟩
  norm_num [reptendIndex]

/-- (10/4093) = +1 (m = 186 чётно) — через общую теорему §3. -/
theorem legendre_ten_4093_via_nest : legendreSym 4093 10 = 1 := by
  rw [legendre_of_companion (T := 22) (t := 11) (Q := 4093)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) q4093_mem_nest_22]
  norm_num [reptendIndex]

/-- (10/8779) = −1 (m = 399 нечётно) — через общую теорему §3. -/
theorem legendre_ten_8779_via_nest : legendreSym 8779 10 = -1 := by
  rw [legendre_of_companion (T := 22) (t := 11) (Q := 8779)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) q8779_mem_nest_22]
  norm_num [reptendIndex]

-- ---------- §4.3. Гнездо P = 47 (T = 46): компаньоны 139 (m=3), 2531 (m=55),
--                549797184491917 (m = 11952112706346, чётное) ----------

theorem fortyseven_mem_nest_46 : (47 : ℕ) ∈ Nest 46 :=
  ⟨by norm_num, ZsigFull.hord_w46⟩

theorem fortyseven_isCompanion_false : ¬ IsCompanion 46 47 := by
  intro h
  have h2 := h.2
  have h1 : reptendIndex 46 47 = 1 := by norm_num [reptendIndex]
  omega

/-- 47 | Φ₄₆(10) — образующий гнезда (m = 1), из точного равенства §65. -/
theorem q47_dvd_cyclotomic : (47 : ℤ) ∣ ZsigFull.cyclotomic10 46 := by
  rw [ZsigFull.cyclotomic10, RamanujanMisc.nest_P47]
  exact ⟨139 * (2531 * 549797184491917), by ring⟩

/-- 139 | Φ₄₆(10) — ключевая витрина (магическая константа квадрата
Рамануджана 22-12-1887: 139 = 1 + 3·46), из точного равенства §65. -/
theorem q139_dvd_cyclotomic : (139 : ℤ) ∣ ZsigFull.cyclotomic10 46 := by
  rw [ZsigFull.cyclotomic10, RamanujanMisc.nest_P47]
  exact ⟨47 * 2531 * 549797184491917, by ring⟩

/-- 2531 | Φ₄₆(10) (2531 = 1 + 55·46), из точного равенства §65. -/
theorem q2531_dvd_cyclotomic : (2531 : ℤ) ∣ ZsigFull.cyclotomic10 46 := by
  rw [ZsigFull.cyclotomic10, RamanujanMisc.nest_P47]
  exact ⟨47 * 139 * 549797184491917, by ring⟩

/-- 139 ∈ гнездо P=47: 139 ∤ 46 и 139 | Φ₄₆(10) ⟹ ord_139(10) = 46
(мост ZsigFull §3: корень Φ₄₆ + q ∤ T ⟹ примитивный корень). -/
theorem q139_mem_nest_46 : (139 : ℕ) ∈ Nest 46 :=
  ⟨by norm_num,
    ZsigFull.orderOf_eq_T_of_dvd_cyclotomic10 (T := 46) (q := 139)
      (by norm_num) (by norm_num) q139_dvd_cyclotomic⟩

/-- 2531 ∈ гнездо P=47. -/
theorem q2531_mem_nest_46 : (2531 : ℕ) ∈ Nest 46 :=
  ⟨by norm_num,
    ZsigFull.orderOf_eq_T_of_dvd_cyclotomic10 (T := 46) (q := 2531)
      (by norm_num) (by norm_num) q2531_dvd_cyclotomic⟩

theorem q139_isCompanion : IsCompanion 46 139 := by
  refine ⟨q139_mem_nest_46, ?_⟩
  norm_num [reptendIndex]

theorem q2531_isCompanion : IsCompanion 46 2531 := by
  refine ⟨q2531_mem_nest_46, ?_⟩
  norm_num [reptendIndex]

/-- Номера рептенда в гнезде P=47: m(47)=1, m(139)=3, m(2531)=55,
m(549797184491917)=11952112706346 (все Q ≡ 1 mod 46; данные §65/nest_data.md
§3.4 — для последнего числа доказана только арифметика m, простота — данные). -/
theorem nest_P47_indices :
    47 - 1 = 1 * 46 ∧ 139 - 1 = 3 * 46 ∧ 2531 - 1 = 55 * 46 ∧
      549797184491917 - 1 = 11952112706346 * 46 := by
  norm_num

/-- (10/47) = −1: сам P (m = 1, нечётно). -/
theorem legendre_ten_47 : legendreSym 47 10 = -1 := by
  rw [legendre_of_primitive (T := 46) (t := 23) (Q := 47) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) fortyseven_mem_nest_46 (by norm_num)]
  norm_num

/-- (10/139) = −1: магическая константа Рамануджана — КОМПАНЬОН с m = 3
(нечётный номер рептенда) — через делимость 139 | Φ₄₆(10). -/
theorem legendre_ten_139 : legendreSym 139 10 = -1 := by
  rw [legendre_of_dvd_cyclotomic (T := 46) (t := 23) (Q := 139) (m := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) q139_dvd_cyclotomic
    (by norm_num)]
  norm_num

/-- (10/2531) = −1 (m = 55 нечётно). -/
theorem legendre_ten_2531 : legendreSym 2531 10 = -1 := by
  rw [legendre_of_dvd_cyclotomic (T := 46) (t := 23) (Q := 2531) (m := 55)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) q2531_dvd_cyclotomic
    (by norm_num)]
  norm_num

-- ---------- §4.4. РЕКОРД P = 1621 (T = 1620): пять компаньонов
--                m = 5, 12, 17, 42, 74 (max r = 5 по переписи P < 10^4;
--                полное гнездо размера 6 — рекорд P < 2000) ----------

/-- Простые делители 1620 = 2²·3⁴·5: только 2, 3, 5. -/
lemma prime_dvd_1620 {r : ℕ} (hr : r.Prime) (h : r ∣ 1620) : r = 2 ∨ r = 3 ∨ r = 5 := by
  have h1620 : (1620 : ℕ) = 2 ^ 2 * (3 ^ 4 * 5) := by norm_num
  rw [h1620] at h
  rcases (Nat.Prime.dvd_mul hr).mp h with h2 | h35
  · have h2' : r ∣ 2 := hr.dvd_of_dvd_pow h2
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2' with h1 | heq
    · exact absurd h1 hr.ne_one
    · exact Or.inl heq
  · rcases (Nat.Prime.dvd_mul hr).mp h35 with h3 | h5
    · have h3' : r ∣ 3 := hr.dvd_of_dvd_pow h3
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3' with h1 | heq
      · exact absurd h1 hr.ne_one
      · exact Or.inr (Or.inl heq)
    · have h5'' : r ∣ 5 ^ 1 := by simpa using h5
      have h5' : r ∣ 5 := hr.dvd_of_dvd_pow h5''
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5' with h1 | heq
      · exact absurd h1 hr.ne_one
      · exact Or.inr (Or.inr heq)

/-- ord_1621(10) = 1620: P = 1621 full reptend (T = 1620 = 2²·3⁴·5;
проверки 10^810, 10^540, 10^324 ≢ 1 (mod 1621)). -/
theorem hord_1621 : orderOf (10 : ZMod 1621) = 1620 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 1620) ?_ ?_
  · decide
  · intro p hp hpd
    rcases prime_dvd_1620 hp hpd with rfl | rfl | rfl <;> decide

/-- ord_8101(10) = 1620 (8101 = 1 + 5·1620). -/
theorem hord_8101 : orderOf (10 : ZMod 8101) = 1620 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 1620) ?_ ?_
  · decide
  · intro p hp hpd
    rcases prime_dvd_1620 hp hpd with rfl | rfl | rfl <;> decide

/-- ord_19441(10) = 1620 (19441 = 1 + 12·1620). -/
theorem hord_19441 : orderOf (10 : ZMod 19441) = 1620 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 1620) ?_ ?_
  · decide
  · intro p hp hpd
    rcases prime_dvd_1620 hp hpd with rfl | rfl | rfl <;> decide

/-- ord_27541(10) = 1620 (27541 = 1 + 17·1620). -/
theorem hord_27541 : orderOf (10 : ZMod 27541) = 1620 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 1620) ?_ ?_
  · decide
  · intro p hp hpd
    rcases prime_dvd_1620 hp hpd with rfl | rfl | rfl <;> decide

/-- ord_68041(10) = 1620 (68041 = 1 + 42·1620). -/
theorem hord_68041 : orderOf (10 : ZMod 68041) = 1620 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 1620) ?_ ?_
  · decide
  · intro p hp hpd
    rcases prime_dvd_1620 hp hpd with rfl | rfl | rfl <;> decide

/-- ord_119881(10) = 1620 (119881 = 1 + 74·1620). -/
theorem hord_119881 : orderOf (10 : ZMod 119881) = 1620 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num : 0 < 1620) ?_ ?_
  · decide
  · intro p hp hpd
    rcases prime_dvd_1620 hp hpd with rfl | rfl | rfl <;> decide

theorem q1621_mem_nest_1620 : (1621 : ℕ) ∈ Nest 1620 := ⟨by norm_num, hord_1621⟩
theorem q8101_mem_nest_1620 : (8101 : ℕ) ∈ Nest 1620 := ⟨by norm_num, hord_8101⟩
theorem q19441_mem_nest_1620 : (19441 : ℕ) ∈ Nest 1620 := ⟨by norm_num, hord_19441⟩
theorem q27541_mem_nest_1620 : (27541 : ℕ) ∈ Nest 1620 := ⟨by norm_num, hord_27541⟩
theorem q68041_mem_nest_1620 : (68041 : ℕ) ∈ Nest 1620 := ⟨by norm_num, hord_68041⟩
theorem q119881_mem_nest_1620 : (119881 : ℕ) ∈ Nest 1620 := ⟨by norm_num, hord_119881⟩

/-- ⭐ ВИТРИНА РЕКОРДА: все шесть элементов гнезда P = 1621 лежат в Nest 1620
(1621 — сам P; пять компаньонов m = 5,12,17,42,74). -/
theorem record_nest_subset :
    ({1621, 8101, 19441, 27541, 68041, 119881} : Set ℕ) ⊆ Nest 1620 := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact q1621_mem_nest_1620
  · exact q8101_mem_nest_1620
  · exact q19441_mem_nest_1620
  · exact q27541_mem_nest_1620
  · exact q68041_mem_nest_1620
  · exact q119881_mem_nest_1620

/-- Все пять компаньонов рекордного гнезда P = 1621 (m ≥ 2). -/
theorem record_companions :
    IsCompanion 1620 8101 ∧ IsCompanion 1620 19441 ∧ IsCompanion 1620 27541 ∧
      IsCompanion 1620 68041 ∧ IsCompanion 1620 119881 := by
  refine ⟨⟨q8101_mem_nest_1620, ?_⟩, ⟨q19441_mem_nest_1620, ?_⟩,
    ⟨q27541_mem_nest_1620, ?_⟩, ⟨q68041_mem_nest_1620, ?_⟩,
    ⟨q119881_mem_nest_1620, ?_⟩⟩ <;>
    norm_num [reptendIndex]

/-- Номера рептенда компаньонов рекорда: 5, 12, 17, 42, 74. -/
theorem record_indices :
    reptendIndex 1620 8101 = 5 ∧ reptendIndex 1620 19441 = 12 ∧
      reptendIndex 1620 27541 = 17 ∧ reptendIndex 1620 68041 = 42 ∧
        reptendIndex 1620 119881 = 74 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [reptendIndex]

/-- (10/8101) = −1 (m = 5 нечётно). -/
theorem legendre_ten_8101 : legendreSym 8101 10 = -1 := by
  rw [legendre_of_primitive (T := 1620) (t := 810) (Q := 8101) (m := 5)
    (by norm_num) (by norm_num) (by norm_num) q8101_mem_nest_1620 (by norm_num)]
  norm_num

/-- (10/19441) = +1 (m = 12 чётно). -/
theorem legendre_ten_19441 : legendreSym 19441 10 = 1 := by
  rw [legendre_of_primitive (T := 1620) (t := 810) (Q := 19441) (m := 12)
    (by norm_num) (by norm_num) (by norm_num) q19441_mem_nest_1620 (by norm_num)]
  norm_num

/-- (10/27541) = −1 (m = 17 нечётно). -/
theorem legendre_ten_27541 : legendreSym 27541 10 = -1 := by
  rw [legendre_of_primitive (T := 1620) (t := 810) (Q := 27541) (m := 17)
    (by norm_num) (by norm_num) (by norm_num) q27541_mem_nest_1620 (by norm_num)]
  norm_num

/-- (10/68041) = +1 (m = 42 чётно). -/
theorem legendre_ten_68041 : legendreSym 68041 10 = 1 := by
  rw [legendre_of_primitive (T := 1620) (t := 810) (Q := 68041) (m := 42)
    (by norm_num) (by norm_num) (by norm_num) q68041_mem_nest_1620 (by norm_num)]
  norm_num

/-- (10/119881) = +1 (m = 74 чётно). -/
theorem legendre_ten_119881 : legendreSym 119881 10 = 1 := by
  rw [legendre_of_primitive (T := 1620) (t := 810) (Q := 119881) (m := 74)
    (by norm_num) (by norm_num) (by norm_num) q119881_mem_nest_1620 (by norm_num)]
  norm_num

/-- Сводка символов рекордного гнезда: два нечётных номера (5, 17) дают −1,
три чётных (12, 42, 74) — +1. -/
theorem record_symbols :
    legendreSym 8101 10 = -1 ∧ legendreSym 19441 10 = 1 ∧
      legendreSym 27541 10 = -1 ∧ legendreSym 68041 10 = 1 ∧
        legendreSym 119881 10 = 1 :=
  ⟨legendre_ten_8101, legendre_ten_19441, legendre_ten_27541, legendre_ten_68041,
    legendre_ten_119881⟩

-- ============================================================
-- §5. ЧТО ОСТАЛОСЬ / ДАННЫЕ (НЕ Lean)
-- ============================================================
-- Всё содержательное из постановки формализовано выше. Численная
-- статистика и Пуассон-модель остаются данными (в Lean не выражаются):
--
--  * статистика P < 2000 (m ≤ 20000; nth_reptend_orbits.tex §9):
--    63/116 full P (54%) имеют компаньона; распределение r =
--    {0:53, 1:43, 2:17, 3:2, 5:1}; рекорд P = 1621: m ∈ {5,12,17,42,74}
--    (в файле — record_nest_subset/record_companions/record_indices);
--  * полная перепись P < 10^4, Q ≤ 10^8 (nest_data.md §2): 467 full P,
--    320 компаньонов, max r = 5, среднее r = 0.69, 0/320 нарушений
--    (10/Q) = (−1)^m — сверка, не теорема (теорема — §3 выше);
--  * Пуассон-модель: λ(p,M) = Σ_{m=2}^{M} 1/(m·ln(1+mT)); проверка
--    Σλ = 102.5 против Σc = 88, P(c=0) = 0.47 против 0.42 (Пуассон),
--    среднее 0.75 против 0.86. Вывод отчёта: «жёсткие структурные факты
--    только Q = 1+mT, m = k_Q, (b/Q) = (−1)^m» — они и формализованы.
--  * двусторонняя оценка минимального компаньона (m_min) и явные
--    разложения Φ_T(10) для P ≤ 61 — данные (nest_data.md §3.4);
--    для P = 47 точное равенство Φ₄₆(10) = 47·139·2531·549797184491917
--    переиспользовано из ramanujan_misc.lean (§65).
-- ============================================================

end Nest
