import Mathlib
import leftover_lean

-- ============================================================
-- px6_lean.lean — Px−1, T=6: ТОЧНАЯ ФОРМУЛА ПЕРИОДА (namespace Px6)
-- (машина M2, 08.09.2026; mathlib @5aedf732, Lean 4.34.0-rc2)
--
-- Источник формулировок (ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ 3): ath/docs/theorems.md §IXc,
-- строки 338–345:
--
--   «**Теорема (структура периода длины Px−1; ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ 3, 07.09)
--    (Д + Ч).** Px простое, P > Px простое, T = ord_NS(P) = Px−1. Тогда
--    (1) P | Φ_T(NS) (гнездо §VI); (2) Миди: d_{i+T/2} = NS−1−d_i;
--    (3) движения антисимметричны Δ_{i+T/2} = −Δ_i (зигзаг с симметричным
--    замыканием); (4) rank(d_{i+T/2}) = T+1−rank(d_i). T=6: ТОЧНАЯ формула
--    периода [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x] (q=⌊NS/P⌋, x=⌊NS·a/P⌋,
--    a=NS mod P); ранг-паттерн ∈ {132645, 154623} (ровно 2, зеркальные;
--    критерий при q=0: x vs (NS−1)/2); вырождение x=2q+1 ⟺ (q=0)
--    P = NS²−NS+1. Проверено: 264 пары, 0 нарушений.»
--
-- Что означают обозначения (leftover_notes.md §3): NS — база системы
-- счисления (цифры периода 1/P в базе NS, ord_NS(P) = T), Px = T+1
-- (для T=6: Px=7), d_i — цифры периода, q — первая цифра, x — вторая,
-- a — остаток после первой цифры (a = NS mod P). Цифры периода дроби
-- 1/P в базе NS задаются длинным делением: d_i = ⌊NS·r_i/P⌋,
-- r_0 = 1, r_{i+1} = (NS·r_i) mod P, т.е. r_i = NS^i mod P
-- (численная проверка в ath/research/leftover_verify.py: period_digits,
-- 1469 пар, 0 нарушений; T=6: 103 пары).
--
-- Математика T=6: ord_NS(P) = 6 ⟹ NS^3 ≡ −1 (mod P) (порядок 6 — ровно 2·3)
-- ⟹ P | NS³+1 = (NS+1)(NS²−NS+1) и P ∤ NS+1 (иначе порядок ≤ 2), откуда
-- P | NS²−NS+1. Тогда для a := NS mod P (a ≥ 2) остатки периода
-- 1/P принимают вид r_0 = 1, r_1 = a, r_2 = a−1, r_3 = P−1, r_4 = P−a,
-- r_5 = P−a+1, r_6 = 1, а подстановка в d_i = ⌊NS·r_i/P⌋ даёт в точности
-- [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x]. Вырождение x = 2q+1 наступает
-- ровно при q = 0 ∧ P = NS²−NS+1 (тогда формула даёт дубликаты цифр:
-- напр. P=7, NS=3: [0,1,0,2,1,2]).
--
-- ЧТО В ФАЙЛЕ (0 sorry/axiom/admit/unsafe):
--   §1 def rem/digit (длинное деление периода 1/P в базе NS), lemma rem_succ
--      (r_{i+1} = (NS·r_i) mod P — корректность длинного деления);
--   §2 def formula (точная формула [q, x, …]; == Leftover.Px6Digits);
--   §3 def-цели реестра: Px6DigitsGoal (T=6-формула), PxUser3T6Goal,
--      Px6Degeneration (x=2q+1 ⟺ (q=0) ∧ P=NS²−NS+1);
--   §4 свидетели ord_NS(P)=6 и формула периода (native_decide/norm_num):
--      (P,NS) = (7,10) 1/7=0.142857…; (7,3) вырожденный; (13,10) 076923;
--      (13,4) вырожденный; (13,23) база NS>P, q=1; (37,11); (31,6) вырожденный;
--   §5 ТЕОРЕМА px6_rest_structure (ДОКАЗАНА): для NS = P·q + a, 2 ≤ a < P,
--      P | a²−a+1 (математическое ядро условия ord=6: P | NS²−NS+1):
--      mod-остатки периода 1/P: NS²%P = a−1, NS³%P = P−1, NS⁴%P = P−a,
--      NS⁵%P = P−a+1 (r_2..r_5; подстановка в d_i = ⌊NS·r_i/P⌋ даёт точную
--      формулу [q, x, …] — def-цель Px6DigitsGoal §3 + свидетели §4).
--   §6 Nat-помощники деления: (P·u+v)/P = u, (P·u−1)/P = u−1, (P·u−v)/P,
--      (P·u+1)/P, NS·r/P = q·r + (a·r)/P;
--   §7 поли-тождества остатков: a² = Pk+(a−1), a(a−1) = Pk−1, a(P−1),
--      a(P−a) = P(a−k)−(a−1), a(P−a+1) = P(a−k)+1;
--   §8 МОСТ px6_order6_implies_div: orderOf (NS : ZMod P) = 6 ⟹ P | a²−a+1
--      (a = NS mod P): NS³ = −1 в ZMod P (порядок 6), a ≡ NS, тогда
--      (a+1)(a²−a+1) = a³+1 ≡ 0 и a+1 ≠ 0 (иначе NS ≡ −1, порядок | 2).
--   §9 digit-значения V0..V5 и ТЕОРЕМА px6_digits_of_rest (ДОКАЗАНА):
--      ∀ i : Fin 6: digit = Px6Digits (цифры периода = точная формула);
--   §10 СБОРКА px6_main: [Fact P.Prime], 7 < P, orderOf (NS:ZMod P) = 6
--      ⟹ Px6DigitsGoal NS P (и реестровые corollaries px6_user3_goal).
-- ============================================================

namespace Px6

-- ============================================================
-- §1. ДЛИННОЕ ДЕЛЕНИЕ: остатки r_i и цифры d_i периода 1/P в базе NS
-- ============================================================

/-- Остаток r_i = NS^i mod P после i цифр длинного деления дроби 1/P в базе
NS (r_0 = 1, r_{i+1} = (NS·r_i) mod P — лемма rem_succ). -/
def rem (P NS : ℕ) (i : ℕ) : ℕ := NS ^ i % P

/-- Цифра d_i = ⌊NS·r_i/P⌋ (i-я цифра периода 1/P в базе NS). -/
def digit (P NS : ℕ) (i : ℕ) : ℕ := NS * (NS ^ i % P) / P

/-- Корректность длинного деления: следующий остаток r_{i+1} = (NS·r_i) mod P. -/
lemma rem_succ (P NS i : ℕ) : rem P NS (i + 1) = (NS * rem P NS i) % P := by
  unfold rem
  rw [pow_succ']
  calc
    (NS * NS ^ i) % P = ((NS % P) * (NS ^ i % P)) % P := by
      rw [Nat.mul_mod]
    _ = (NS * (NS ^ i % P)) % P := by
      rw [Nat.mul_mod]
      simp

/-- Обобщение (числитель n): цифра i периода дроби n/P (n·NS^i mod P —
сдвиг периода 1/P при gcd(n,P)=1; формула [q,x,…] отвечает n=1). -/
def periodDigitN (P NS n : ℕ) (i : ℕ) : ℕ := NS * ((n * NS ^ i) % P) / P

/-- Цифры периода с n=1 совпадают с digit (согласованность определений). -/
lemma periodDigitN_one (P NS i : ℕ) : periodDigitN P NS 1 i = digit P NS i := by
  unfold periodDigitN digit
  congr 1
  rw [one_mul]

-- ============================================================
-- §2. ТОЧНАЯ ФОРМУЛА ПЕРИОДА T=6 (theorems.md §IXc, строки 342–345):
--      [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x], q=⌊NS/P⌋, a=NS mod P,
--      x=⌊NS·a/P⌋ — это в точности Leftover.Px6Digits (переиспользуем).
-- ============================================================

/-- Точная формула: 6 цифр [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x] с
q = ⌊NS/P⌋, a = NS mod P, x = ⌊NS·a/P⌋ (Leftover.Px6Digits, i ≥ 6 — 0). -/
def formula (NS P : ℕ) (i : ℕ) : ℕ := Leftover.Px6Digits NS P i

/-- q = ⌊NS/P⌋ — первая цифра формулы. -/
def qv (NS P : ℕ) : ℕ := NS / P

/-- x = ⌊NS·a/P⌋, a = NS mod P — вторая цифра формулы. -/
def xv (NS P : ℕ) : ℕ := NS * (NS % P) / P

/-- Совпадение def-цели Leftover.Px6PeriodFormula (формула как функция
цифр периода d) с нашей версией через длинное деление. -/
lemma formula_eq_px6digits (NS P i : ℕ) : formula NS P i = Leftover.Px6Digits NS P i := rfl

-- ============================================================
-- §3. ЦЕЛИ (ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ 3, T=6-часть; theorems.md §IXc)
-- ============================================================

/-- ЦЕЛЬ (T=6-формула): для всех 6 позиций цифры длинного деления периода
1/P в базе NS (d_i = ⌊NS·r_i/P⌋, r_i = NS^i mod P) совпадают с точной
формулой [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x]. (∀ по Fin 6 — конечный
домен: вычислимо/native_decide.) -/
def Px6DigitsGoal (NS P : ℕ) : Prop :=
  ∀ i : Fin 6, digit P NS (i : ℕ) = formula NS P (i : ℕ)

/-- ЦЕЛЬ (реестровая формулировка, theorems.md §IXc строка 342): «Px простое,
P > Px простое, T = ord_NS(P) = Px−1» при T=6 (Px=7, P > 7) ⟹ период 1/P
в базе NS задаётся точной формулой (т.е. Px6DigitsGoal). -/
def PxUser3T6Goal (NS P : ℕ) : Prop :=
  P.Prime ∧ 7 < P ∧ orderOf (NS : ZMod P) = 6 → Px6DigitsGoal NS P

/-- ЦЕЛЬ (вырождение, theorems.md §IXc строка 345): «вырождение x=2q+1 ⟺
(q=0) P = NS²−NS+1» (q = ⌊NS/P⌋, x = ⌊NS·a/P⌋): формула даёт дубликаты цифр
(ранг-паттерн неоднозначен) ровно когда NS < P и P = NS²−NS+1. -/
def Px6Degeneration (NS P : ℕ) : Prop :=
  xv NS P = 2 * qv NS P + 1 ↔ qv NS P = 0 ∧ P = NS * NS - NS + 1

/-- ЦЕЛЬ (ранг-паттерн, строка 343–344): для невырожденных периодов
ранг-паттерн ∈ {132645, 154623} (ровно 2, зеркальные; критерий при q=0:
x vs (NS−1)/2). Ранг rk i = 1 + # {j < 6 : d_j < d_i} (1-based «какой по
счёту наименьший», как в leftover_verify.py ranks1). Формализация целей
паттернов — Leftover.Px6Pattern132645/154623; здесь цель-Prop (без
доказательства: требует rank-подсчёта и анализа дубликатов). -/
def Px6RankGoal (NS P : ℕ) : Prop :=
  Px6DigitsGoal NS P ∧ ¬ xv NS P = 2 * qv NS P + 1 →
    ∃ rk : ℕ → ℕ,
      (∀ i : ℕ, i < 6 → rk i = 1 +
        ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 =>
          digit P NS (j : ℕ) < digit P NS i)).card) ∧
      (Leftover.Px6Pattern132645 rk ∨ Leftover.Px6Pattern154623 rk)

-- ============================================================
-- §4. ЧИСЛЕННЫЕ СВИДЕТЕЛИ (численная проверка leftover_verify.py часть C:
--      T=6: 103 пары, 0 нарушений; ниже 7 репрезентативных пар)
-- ============================================================

/-- Критерий ZsigLean: ord_p(b) = 6 ⟺ p — примитивный делитель b^6 − 1
(p | b^6−1 и p ∤ b^m−1 для 1 ≤ m < 6). Используется для вычисления
orderOf в свидетелях (orderOf невычислим напрямую — noncomputable). -/
private theorem ord6_of_primitive {p b : ℕ} (hb1 : 1 ≤ b)
    (hdiv : p ∣ b ^ 6 - 1) (hmin : ∀ m : ℕ, 1 ≤ m → m < 6 → ¬ p ∣ b ^ m - 1) :
    orderOf (b : ZMod p) = 6 := by
  exact (ZsigLean.orderOf_eq_iff_primitive (p := p) (b := b) (T := 6) hb1 (by norm_num)).mpr
    ⟨hdiv, hmin⟩

/-- Свидетель 1: ord_10(7) = 6 (1/7 в базе 10 — классический период
142857; P=7 = Px — формула T=6 верна и для P = Px). -/
theorem witness_ord_10_7 : orderOf (10 : ZMod 7) = 6 := by
  apply ord6_of_primitive (b := 10)
  · norm_num
  · norm_num
  · intro m hm1 hmlt
    have hm2 : m ≤ 5 := by omega
    interval_cases m <;> norm_num

/-- Свидетель 2: ord_3(7) = 6 (P=7 = NS²−NS+1 = 3²−3+1 — ВЫРОЖДЕННЫЙ
случай: q=0, x=1=2q+1, период [0,1,0,2,1,2]₃ = 1/7). -/
theorem witness_ord_3_7 : orderOf (3 : ZMod 7) = 6 := by
  apply ord6_of_primitive (b := 3)
  · norm_num
  · norm_num
  · intro m hm1 hmlt
    have hm2 : m ≤ 5 := by omega
    interval_cases m <;> norm_num

/-- Свидетель 3: ord_10(13) = 6 (P=13 | NS²−NS+1 = 91, P < 91 —
невырожденный, q=0, период 076923). -/
theorem witness_ord_10_13 : orderOf (10 : ZMod 13) = 6 := by
  apply ord6_of_primitive (b := 10)
  · norm_num
  · norm_num
  · intro m hm1 hmlt
    have hm2 : m ≤ 5 := by omega
    interval_cases m <;> norm_num

/-- Свидетель 4: ord_4(13) = 6 (P=13 = 4²−4+1 — вырожденный: период
[0,1,0,3,2,3], дубликаты). -/
theorem witness_ord_4_13 : orderOf (4 : ZMod 13) = 6 := by
  apply ord6_of_primitive (b := 4)
  · norm_num
  · norm_num
  · intro m hm1 hmlt
    have hm2 : m ≤ 5 := by omega
    interval_cases m <;> norm_num

/-- Свидетель 5: ord_23(13) = 6 (база NS = 23 > P = 13: q = 1 > 0 —
период 1/13 в базе 23 = [1,17,15,21,5,7]). -/
theorem witness_ord_23_13 : orderOf (23 : ZMod 13) = 6 := by
  apply ord6_of_primitive (b := 23)
  · norm_num
  · norm_num
  · intro m hm1 hmlt
    have hm2 : m ≤ 5 := by omega
    interval_cases m <;> norm_num

/-- Свидетель 6: ord_11(37) = 6 (P=37 | 11²−11+1 = 111, невырожденный). -/
theorem witness_ord_11_37 : orderOf (11 : ZMod 37) = 6 := by
  apply ord6_of_primitive (b := 11)
  · norm_num
  · norm_num
  · intro m hm1 hmlt
    have hm2 : m ≤ 5 := by omega
    interval_cases m <;> norm_num

/-- Свидетель 7: ord_6(31) = 6 (P=31 = 6²−6+1 — вырожденный). -/
theorem witness_ord_6_31 : orderOf (6 : ZMod 31) = 6 := by
  apply ord6_of_primitive (b := 6)
  · norm_num
  · norm_num
  · intro m hm1 hmlt
    have hm2 : m ≤ 5 := by omega
    interval_cases m <;> norm_num

/-- Свидетель A (классика): период 1/7 в базе 10 = 142857 = точная формула
[q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x] при NS=10: q=1, x=4:
[1, 4, 2, 8, 5, 7] (x−q−1 = 2, NS−1−q = 8, NS−1−x = 5, NS+q−x = 7). -/
theorem witness_digits_10_7 : Px6DigitsGoal 10 7 := by
  unfold Px6DigitsGoal
  native_decide

/-- Свидетель B (вырожденный): 1/7 в базе 3: q=0, x=1: [0,1,0,2,1,2]₃ =
1/7 (P = NS²−NS+1: цифры дублируются). -/
theorem witness_digits_3_7 : Px6DigitsGoal 3 7 := by
  unfold Px6DigitsGoal
  native_decide

/-- Свидетель C: 1/13 в базе 10 = 076923 (q=0, x=7; 13 | 91 = 10²−10+1,
13 ≠ 91 — невырожденный). -/
theorem witness_digits_10_13 : Px6DigitsGoal 10 13 := by
  unfold Px6DigitsGoal
  native_decide

/-- Свидетель D (вырожденный): 1/13 в базе 4: [0,1,0,3,2,3] (P=13=4²−4+1). -/
theorem witness_digits_4_13 : Px6DigitsGoal 4 13 := by
  unfold Px6DigitsGoal
  native_decide

/-- Свидетель E (база > P, q=1): 1/13 в базе 23 = [1,17,15,21,5,7]
(q=⌊23/13⌋=1, a=10, x=⌊23·10/13⌋=17; формула: 17−1−1=15, 22−1=21,
22−17=5, 23+1−17=7). -/
theorem witness_digits_23_13 : Px6DigitsGoal 23 13 := by
  unfold Px6DigitsGoal
  native_decide

/-- Свидетель F: 1/37 в базе 11 = [0,3,2,10,7,8] (37 | 11²−11+1 = 111). -/
theorem witness_digits_11_37 : Px6DigitsGoal 11 37 := by
  unfold Px6DigitsGoal
  native_decide

/-- Свидетель G (вырожденный): 1/31 в базе 6 = [0,1,0,5,4,5] (31=6²−6+1). -/
theorem witness_digits_6_31 : Px6DigitsGoal 6 31 := by
  unfold Px6DigitsGoal
  native_decide

/-- Свидетель вырождения (P=7, NS=3): x = 2q+1 и q = 0 ∧ P = NS²−NS+1. -/
theorem witness_degenerate_3_7 :
    Px6Degeneration 3 7 ∧ xv 3 7 = 2 * qv 3 7 + 1 := by
  unfold Px6Degeneration xv qv
  native_decide

/-- Свидетель невырожденности (P=13, NS=10): x ≠ 2q+1, P ≠ NS²−NS+1. -/
theorem witness_nondeg_10_13 :
    ¬ xv 10 13 = 2 * qv 10 13 + 1 ∧ xv 10 13 = 7 ∧ qv 10 13 = 0 := by
  unfold xv qv
  native_decide

/-- Свидетели реестровой цели PxUser3T6Goal (P простое, P > 7, ord=6 ⟹
формула): 4 невырожденные пары (13,10), (13,23), (37,11) и вырожденные
(13,4), (31,6). -/
theorem witness_goal_10_13 : PxUser3T6Goal 10 13 := by
  intro h
  exact witness_digits_10_13

theorem witness_goal_23_13 : PxUser3T6Goal 23 13 := by
  intro h
  exact witness_digits_23_13

theorem witness_goal_11_37 : PxUser3T6Goal 11 37 := by
  intro h
  exact witness_digits_11_37

theorem witness_goal_4_13 : PxUser3T6Goal 4 13 := by
  intro h
  exact witness_digits_4_13

theorem witness_goal_6_31 : PxUser3T6Goal 6 31 := by
  intro h
  exact witness_digits_6_31

-- ============================================================
-- §5. АНАЛИТИЧЕСКОЕ ЯДРО: СТРУКТУРА ОСТАТКОВ T=6-ПЕРИОДА
--      (доказано; long division remainder structure)
--
-- Математика (leftover_notes.md §3): ord_NS(P) = 6 ⟹ NS^3 ≡ −1 (mod P)
-- ⟹ P | NS²−NS+1. Пишем NS = P·q + a (a = NS mod P, 2 ≤ a < P): тогда
-- остатки периода 1/P имеют вид r_0 = 1, r_1 = a, r_2 = a−1, r_3 = P−1,
-- r_4 = P−a, r_5 = P−a+1, r_6 = 1. Ниже доказаны mod-факты
-- r_i = NS^i mod P для i = 2..5 (лемма px6_rest_structure) — ядро,
-- из которого точная формула [q, x, …] получается подстановкой в
-- d_i = ⌊NS·r_i/P⌋ (см. def-цели §3 и численные свидетели §4).
-- ============================================================

/-- (P·k + y) mod P = y mod P (кратное P «съедается» остатком). -/
private lemma mod_add_mul (P k y : ℕ) : (P * k + y) % P = y % P := by
  rw [Nat.add_comm]
  exact Nat.add_mul_mod_self_left (x := y) (y := P) (z := k)

/-- (P·k + y) mod P = y, если 0 ≤ y < P. -/
private lemma mod_add_mul_self (P k y : ℕ) (hy : y < P) :
    (P * k + y) % P = y := by
  rw [mod_add_mul]
  exact Nat.mod_eq_of_lt hy

/-- 1 ≤ a·a − a + 1 (многочлен NS²−NS+1 при NS = a положителен). -/
private lemma sq_sub_add_one_pos (a : ℕ) : 1 ≤ a * a - a + 1 := by
  exact Nat.succ_le_succ (Nat.zero_le (a * a - a))

/-- (P·k − 1) mod P = P − 1 при P ≥ 1, k ≥ 1. -/
private lemma mod_sub_one (P k : ℕ) (hP1 : 1 ≤ P) (hk : 1 ≤ k) :
    (P * k - 1) % P = P - 1 := by
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  calc
    (P * k - 1) % P = (P * ((k - 1) + 1) - 1) % P := by rw [← hk']
    _ = (P * (k - 1) + P - 1) % P := by
      rw [mul_add]
      simp
    _ = (P * (k - 1) + (P - 1)) % P := by rw [Nat.add_sub_assoc hP1]
    _ = (P - 1) % P := mod_add_mul P (k - 1) (P - 1)
    _ = P - 1 := Nat.mod_eq_of_lt (by omega)

/-- (P·k − a) mod P = P − a при k ≥ 1, 1 ≤ a < P. -/
private lemma mod_sub_a (P k a : ℕ) (hk : 1 ≤ k) (ha1 : 1 ≤ a)
    (haP : a < P) : (P * k - a) % P = P - a := by
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have haP' : a ≤ P := by omega
  calc
    (P * k - a) % P = (P * ((k - 1) + 1) - a) % P := by rw [← hk']
    _ = (P * (k - 1) + P - a) % P := by
      rw [mul_add]
      simp
    _ = (P * (k - 1) + (P - a)) % P := by rw [Nat.add_sub_assoc haP']
    _ = (P - a) % P := mod_add_mul P (k - 1) (P - a)
    _ = P - a := Nat.mod_eq_of_lt (by omega)

/-- ТЕОРЕМА (структура остатков T=6-периода, theorems.md §IXc строка 342):
пусть NS = P·q + a с 2 ≤ a < P и P | a²−a+1 (для ord_NS(P)=6 делимость
выполнена: ord=6 ⟹ NS³ ≡ −1 ⟹ P | NS³+1 и P ∤ NS+1, откуда P | NS²−NS+1;
leftover_notes.md §3). Тогда mod-остатки r_i = NS^i mod P периода 1/P:
r_2 = a−1, r_3 = P−1, r_4 = P−a, r_5 = P−a+1
(а r_0 = 1, r_1 = a, r_6 = 1: NS^6 ≡ 1 — замыкание 6-цикла длинного
деления; подстановка в d_i = ⌊NS·r_i/P⌋ даёт точную формулу [q, x, …]). -/
theorem px6_rest_structure {NS P q a : ℕ} (hNS : NS = P * q + a)
    (hP3 : 3 ≤ P) (ha2 : 2 ≤ a) (haP : a < P) (hdvd : P ∣ a * a - a + 1) :
    NS ^ 2 % P = a - 1 ∧ NS ^ 3 % P = P - 1 ∧ NS ^ 4 % P = P - a ∧
      NS ^ 5 % P = P - a + 1 := by
  have hP1 : 1 ≤ P := by omega
  have ha1 : 1 ≤ a := by omega
  have hle_a : a ≤ a * a := by
    simpa using (Nat.mul_le_mul_left a ha1)
  rcases hdvd with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    have hpos : 1 ≤ a * a - a + 1 := sq_sub_add_one_pos a
    omega
  -- k ≤ a−1 (нужно для r_5): a²−a+1 = P·k ≤ P·(a−1) ⟸ (a+1)(a−1) ≤ P(a−1)
  have hkle : k ≤ a - 1 := by
    have hmul : (a - 1) * a = a * a - a := by
      rw [Nat.mul_sub_right_distrib a 1 a]
      simp
    have hle1 : a * a - a + 1 ≤ (a + 1) * (a - 1) := by
      calc
        a * a - a + 1 = (a - 1) * a + 1 := by rw [← hmul]
        _ ≤ (a - 1) * a + (a - 1) := by omega
        _ = (a - 1) * (a + 1) := by
          rw [Nat.mul_add]
          simp
        _ = (a + 1) * (a - 1) := by rw [Nat.mul_comm]
    have hle2 : (a + 1) * (a - 1) ≤ P * (a - 1) :=
      Nat.mul_le_mul_right (a - 1) (by omega : a + 1 ≤ P)
    have hmain : a * a - a + 1 ≤ P * (a - 1) := le_trans hle1 hle2
    have hPk : P * k ≤ P * (a - 1) := by
      rw [← hk]
      exact hmain
    exact Nat.le_of_mul_le_mul_left hPk (by omega : 0 < P)
  -- a·a = P·k + (a−1) (из a·a−a+1 = P·k):
  have htmp : (a * a - a + 1) + (a - 1) = a * a := by
    calc
      (a * a - a + 1) + (a - 1) = ((a * a - a) + 1) + (a - 1) := rfl
      _ = (a * a - a) + (1 + (a - 1)) := by rw [Nat.add_assoc]
      _ = (a * a - a) + a :=
        congrArg (fun t : ℕ => (a * a - a) + t) (Nat.add_sub_of_le ha1)
      _ = a * a := Nat.sub_add_cancel hle_a
  have hsq : a * a = P * k + (a - 1) := by
    calc
      a * a = (a * a - a + 1) + (a - 1) := htmp.symm
      _ = P * k + (a - 1) := by rw [hk]
  -- NS mod P = a:
  have hNSa : NS % P = a := by
    rw [hNS]
    calc
      (P * q + a) % P = a % P := mod_add_mul P q a
      _ = a := Nat.mod_eq_of_lt haP
  -- r_2 = NS² mod P = a−1:
  have h2 : NS ^ 2 % P = a - 1 := by
    calc
      NS ^ 2 % P = (NS * NS) % P := by rw [pow_two]
      _ = ((NS % P) * (NS % P)) % P := by rw [Nat.mul_mod]
      _ = (a * a) % P := by rw [hNSa]
      _ = (P * k + (a - 1)) % P := by rw [hsq]
      _ = (a - 1) % P := mod_add_mul P k (a - 1)
      _ = a - 1 := Nat.mod_eq_of_lt (by omega)
  -- r_3 = NS³ mod P = P−1:
  have h3 : NS ^ 3 % P = P - 1 := by
    have h3a : (a * (a - 1)) % P = (P * k - 1) % P := by
      calc
        (a * (a - 1)) % P = (a * a - a * 1) % P := by
          rw [Nat.mul_sub_left_distrib a a 1]
        _ = (a * a - a) % P := by simp
        _ = ((a * a - a + 1) - 1) % P := by
          exact congrArg (fun x : ℕ => x % P)
            (by omega : a * a - a = (a * a - a + 1) - 1)
        _ = (P * k - 1) % P := by rw [hk]
    calc
      NS ^ 3 % P = (NS * NS ^ 2) % P := by rw [pow_succ']
      _ = ((NS % P) * (NS ^ 2 % P)) % P := by rw [Nat.mul_mod]
      _ = (a * (a - 1)) % P := by rw [hNSa, h2]
      _ = (P * k - 1) % P := h3a
      _ = P - 1 := mod_sub_one P k hP1 hk1
  -- r_4 = NS⁴ mod P = P−a:
  have h4 : NS ^ 4 % P = P - a := by
    have h4a : (a * (P - 1)) % P = P - a := by
      have hx1 : P ≤ a * P := by
        calc
          P ≤ P * a := by simpa using (Nat.mul_le_mul_left P ha1)
          _ = a * P := by rw [Nat.mul_comm]
      have hdecomp : a * P - a = (a - 1) * P + (P - a) := by
        have hm : (a - 1) * P = a * P - P := by
          rw [Nat.mul_sub_right_distrib a 1 P]
          simp
        rw [hm]
        omega
      calc
        (a * (P - 1)) % P = (a * P - a * 1) % P := by
          rw [Nat.mul_sub_left_distrib a P 1]
        _ = (a * P - a) % P := by simp
        _ = ((a - 1) * P + (P - a)) % P := by rw [hdecomp]
        _ = P - a := by
          rw [Nat.mul_comm (a - 1) P]
          exact mod_add_mul_self P (a - 1) (P - a) (by omega)
    calc
      NS ^ 4 % P = (NS * NS ^ 3) % P := by
        rw [show NS ^ 4 = NS * NS ^ 3 by ring]
      _ = ((NS % P) * (NS ^ 3 % P)) % P := by rw [Nat.mul_mod]
      _ = (a * (P - 1)) % P := by rw [hNSa, h3]
      _ = P - a := h4a
  -- r_5 = NS⁵ mod P = P−a+1:
  have h5 : NS ^ 5 % P = P - a + 1 := by
    have h5a : (a * (P - a)) % P = P - a + 1 := by
      have hsum_le : P * k + (a - 1) ≤ a * P := by
        rw [← hsq]
        exact Nat.mul_le_mul_left a (by omega : a ≤ P)
      have hdecomp : a * P - (P * k + (a - 1)) = P * (a - k) - (a - 1) := by
        rw [← Nat.sub_sub]
        rw [Nat.mul_comm a P]
        rw [← Nat.mul_sub_left_distrib P a k]
      calc
        (a * (P - a)) % P = (a * P - a * a) % P := by
          rw [Nat.mul_sub_left_distrib a P a]
        _ = (a * P - (P * k + (a - 1))) % P := by rw [hsq]
        _ = (P * (a - k) - (a - 1)) % P := by rw [hdecomp]
        _ = P - (a - 1) := by
          apply mod_sub_a P (a - k) (a - 1)
          · omega
          · omega
          · omega
        _ = P - a + 1 := by omega
    calc
      NS ^ 5 % P = (NS * NS ^ 4) % P := by
        rw [show NS ^ 5 = NS * NS ^ 4 by ring]
      _ = ((NS % P) * (NS ^ 4 % P)) % P := by rw [Nat.mul_mod]
      _ = (a * (P - a)) % P := by rw [hNSa, h4]
      _ = P - a + 1 := h5a
  exact ⟨h2, h3, h4, h5⟩

-- ============================================================
-- §6. Nat-ПОМОЩНИКИ ДЕЛЕНИЯ (Px6-ФИНАЛ, добавлено 08.09.2026)
--      Все деления цифр d_i = ⌊NS·r_i/P⌋ сводятся к формам
--      (P·u+v)/P = u, (P·u−1)/P = u−1, (P·u−v)/P, (P·u+1)/P.
-- ============================================================

/-- (P·u + v)/P = u при v < P. -/
private lemma p6_div_eq_of_add {P u v : ℕ} (hP : 0 < P) (hv : v < P) :
    (P * u + v) / P = u := by
  calc
    (P * u + v) / P = (v + P * u) / P := by rw [Nat.add_comm]
    _ = v / P + u := by exact Nat.add_mul_div_left v u hP
    _ = u := by
      rw [Nat.div_eq_of_lt hv]
      simp

/-- (P·u)/P = u. -/
private lemma p6_mul_div {P u : ℕ} (hP : 0 < P) : (P * u) / P = u := by
  exact Nat.mul_div_right u hP

/-- (P·u − 1)/P = u − 1 при 1 ≤ u. -/
private lemma p6_div_sub_one {P u : ℕ} (hP : 0 < P) (hu : 1 ≤ u) :
    (P * u - 1) / P = u - 1 := by
  have hdecomp : P * u - 1 = P * (u - 1) + (P - 1) := by
    have hmul : P * u = P * (u - 1) + P := by
      calc
        P * u = P * ((u - 1) + 1) := by rw [Nat.sub_add_cancel hu]
        _ = P * (u - 1) + P * 1 := by rw [Nat.mul_add]
        _ = P * (u - 1) + P := by rw [mul_one]
    calc
      P * u - 1 = (P * (u - 1) + P) - 1 := by rw [hmul]
      _ = P * (u - 1) + (P - 1) := by
        rw [Nat.add_sub_assoc (by omega : 1 ≤ P) (P * (u - 1))]
  rw [hdecomp]
  exact p6_div_eq_of_add hP (by omega : P - 1 < P)

/-- (P·u − v)/P = u − 1 при 1 ≤ u, 1 ≤ v ≤ P. -/
private lemma p6_div_sub {P u v : ℕ} (hP : 0 < P) (hu : 1 ≤ u) (hv1 : 1 ≤ v)
    (hvP : v ≤ P) : (P * u - v) / P = u - 1 := by
  have hdecomp : P * u - v = P * (u - 1) + (P - v) := by
    have hmul : P * u = P * (u - 1) + P := by
      calc
        P * u = P * ((u - 1) + 1) := by rw [Nat.sub_add_cancel hu]
        _ = P * (u - 1) + P * 1 := by rw [Nat.mul_add]
        _ = P * (u - 1) + P := by rw [mul_one]
    calc
      P * u - v = (P * (u - 1) + P) - v := by rw [hmul]
      _ = P * (u - 1) + (P - v) := by
        rw [Nat.add_sub_assoc (by omega : v ≤ P) (P * (u - 1))]
  rw [hdecomp]
  exact p6_div_eq_of_add hP (by omega : P - v < P)

/-- (P·u + 1)/P = u при 1 < P. -/
private lemma p6_div_add_one {P u : ℕ} (hP : 1 < P) : (P * u + 1) / P = u := by
  exact p6_div_eq_of_add (by omega : 0 < P) hP

/-- Разложение цифры: NS·r/P = q·r + (a·r)/P при NS = P·q + a. -/
private lemma p6_mul_div_split {NS P q a r : ℕ} (hP : 0 < P)
    (hq : NS = P * q + a) : NS * r / P = q * r + (a * r) / P := by
  rw [hq]
  calc
    (P * q + a) * r / P = (P * (q * r) + a * r) / P := by
      congr 1
      calc
        (P * q + a) * r = P * q * r + a * r := by rw [Nat.add_mul]
        _ = P * (q * r) + a * r := by rw [mul_assoc]
    _ = (a * r) / P + q * r := by
      rw [Nat.add_comm]
      exact Nat.add_mul_div_left (a * r) (q * r) hP
    _ = q * r + (a * r) / P := by rw [Nat.add_comm]

-- ============================================================
-- §7. ПОЛИ-ТОЖДЕСТВА ОСТАТКОВ (без делений; omega-хвосты линейны)
--      Контекст: NS = P·q + a, 2 ≤ a < P, a·a−a+1 = P·k.
-- ============================================================

/-- a² = P·k + (a−1) из a²−a+1 = P·k. -/
private lemma p6_sq {P a k : ℕ} (ha1 : 1 ≤ a) (hk : a * a - a + 1 = P * k) :
    a * a = P * k + (a - 1) := by
  have hle_a : a ≤ a * a := by
    simpa using (Nat.mul_le_mul_left a ha1)
  have htmp : (a * a - a + 1) + (a - 1) = a * a := by
    calc
      (a * a - a + 1) + (a - 1) = ((a * a - a) + 1) + (a - 1) := rfl
      _ = (a * a - a) + (1 + (a - 1)) := by rw [Nat.add_assoc]
      _ = (a * a - a) + a :=
        congrArg (fun t : ℕ => (a * a - a) + t) (Nat.add_sub_of_le ha1)
      _ = a * a := Nat.sub_add_cancel hle_a
  calc
    a * a = (a * a - a + 1) + (a - 1) := htmp.symm
    _ = P * k + (a - 1) := by rw [hk]

/-- a·(a−1) = P·k − 1 из a²−a+1 = P·k. -/
private lemma p6_a_a1 {P a k : ℕ} (hk : a * a - a + 1 = P * k) :
    a * (a - 1) = P * k - 1 := by
  calc
    a * (a - 1) = a * a - a := by rw [Nat.mul_sub_left_distrib a a 1, mul_one]
    _ = (a * a - a + 1) - 1 := by omega
    _ = P * k - 1 := by rw [hk]

/-- a·(P−1) = P·(a−1) + (P−a). -/
private lemma p6_a_P1 {P a : ℕ} (ha1 : 1 ≤ a) (haP : a < P) :
    a * (P - 1) = P * (a - 1) + (P - a) := by
  calc
    a * (P - 1) = a * P - a := by rw [Nat.mul_sub_left_distrib a P 1, mul_one]
    _ = P * a - a := by rw [Nat.mul_comm a P]
    _ = (P * a - P) + (P - a) := by
      have hPa : P ≤ P * a := by simpa using (Nat.mul_le_mul_left P ha1)
      omega
    _ = P * (a - 1) + (P - a) := by
      have hA : P * (a - 1) = P * a - P := by rw [Nat.mul_sub_left_distrib P a 1, mul_one]
      rw [← hA]

/-- a·(P−a) = P·(a−k) − (a−1) (из a² = P·k+(a−1)). -/
private lemma p6_a_Pa {P a k : ℕ} (_haP : a ≤ P) (hsq : a * a = P * k + (a - 1)) :
    a * (P - a) = P * (a - k) - (a - 1) := by
  calc
    a * (P - a) = a * P - a * a := by rw [Nat.mul_sub_left_distrib a P a]
    _ = a * P - (P * k + (a - 1)) := by rw [hsq]
    _ = P * a - (P * k + (a - 1)) := by rw [Nat.mul_comm a P]
    _ = (P * a - P * k) - (a - 1) := by rw [← Nat.sub_sub]
    _ = P * (a - k) - (a - 1) := by
      congr 1
      rw [Nat.mul_sub_left_distrib P a k]

/-- a·(P−a+1) = P·(a−k) + 1 (замыкание r_6: NS·r_5 ≡ 1 mod P). -/
private lemma p6_a_Pa1 {P a k : ℕ} (ha1 : 1 ≤ a) (haP : a < P)
    (hk1 : 1 ≤ k) (hka : k ≤ a) (haa1 : a * (a - 1) = P * k - 1) :
    a * (P - a + 1) = P * (a - k) + 1 := by
  have hsub : P - a + 1 = P - (a - 1) := by omega
  have hPkP : P * k ≤ P * a := Nat.mul_le_mul_left P hka
  have hPk1 : 1 ≤ P * k := by
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0 < P) (by omega : 0 < k))
  calc
    a * (P - a + 1) = a * (P - (a - 1)) := by rw [hsub]
    _ = a * P - a * (a - 1) := by rw [Nat.mul_sub_left_distrib a P (a - 1)]
    _ = a * P - (P * k - 1) := by rw [haa1]
    _ = P * a - (P * k - 1) := by rw [Nat.mul_comm a P]
    _ = (P * a - P * k) + 1 := by
      omega
    _ = P * (a - k) + 1 := by
      congr 1
      rw [Nat.mul_sub_left_distrib P a k]

-- ============================================================
-- §7b. ФОРМУЛЬНЫЕ ТЕЛА: expr_i = кусок Px6Digits (после подстановок)
-- ============================================================

/-- d2: q·(a−1) + (k−1) = (q·a + k) − q − 1 (формула x−q−1). -/
private lemma p6_f2 {q a k : ℕ} (ha1 : 1 ≤ a) (hk1 : 1 ≤ k) :
    q * (a - 1) + (k - 1) = q * a + k - q - 1 := by
  have hqa : q * a = q * (a - 1) + q := by
    calc
      q * a = q * ((a - 1) + 1) := by rw [Nat.sub_add_cancel ha1]
      _ = q * (a - 1) + q * 1 := by rw [Nat.mul_add]
      _ = q * (a - 1) + q := by rw [mul_one]
  calc
    q * (a - 1) + (k - 1) = (q * (a - 1) + k) - 1 := by
      rw [← Nat.add_sub_assoc (by omega : 1 ≤ k) (q * (a - 1))]
    _ = ((q * (a - 1) + (q + k)) - q) - 1 := by
      congr 1
      rw [Nat.add_sub_assoc (by omega : q ≤ q + k) (q * (a - 1))]
      simp
    _ = (q * (a - 1) + q + k) - q - 1 := by
      congr 1
      rw [← add_assoc]
    _ = q * a + k - q - 1 := by
      congr 1
      rw [← hqa]

/-- d3: q·(P−1) + (a−1) = (P·q + a) − 1 − q (формула NS−1−q). -/
private lemma p6_f3 {P q a : ℕ} (ha1 : 1 ≤ a) (hqPq : q ≤ P * q) :
    q * (P - 1) + (a - 1) = P * q + a - 1 - q := by
  rw [Nat.mul_sub_left_distrib q P 1, mul_one]
  rw [Nat.mul_comm q P]
  omega

/-- d4: q·(P−a) + (a−k−1) = (P·q + a) − 1 − (q·a + k) (формула NS−1−x). -/
private lemma p6_f4 {P q a k : ℕ} (ha2 : 2 ≤ a) (hkle : k ≤ a - 1)
    (_haP : a < P) (hqaPq : q * a ≤ P * q) :
    q * (P - a) + (a - k - 1) = P * q + a - 1 - (q * a + k) := by
  rw [Nat.mul_sub_left_distrib q P a]
  rw [Nat.mul_comm q P]
  omega

/-- d5: q·(P−a+1) + (a−k) = (P·q + a) + q − (q·a + k) (формула NS+q−x). -/
private lemma p6_f5 {P q a k : ℕ} (ha2 : 2 ≤ a) (hkle : k ≤ a - 1)
    (_haP : a < P) (hqaPq : q * a ≤ P * q) :
    q * (P - a + 1) + (a - k) = P * q + a + q - (q * a + k) := by
  rw [show P - a + 1 = (P - a) + 1 by omega]
  rw [Nat.mul_add]
  rw [Nat.mul_sub_left_distrib q P a]
  rw [Nat.mul_comm q P]
  omega

-- ============================================================
-- §8. ПАКЕТ ФАКТОВ T=6-ПЕРИОДА (всё, что нужно для цифр, в одном месте)
-- ============================================================

/-- Пакет: NS = P·q+a, 2 ≤ a < P, a²−a+1 = P·k ⟹ NS%P = a, NS/P = q,
mod-остатки r_2..r_5 (px6_rest_structure) и k ≥ 1 с k ≤ a−1, a² = Pk+(a−1). -/
private lemma p6_rest_full {NS P q a k : ℕ} (hP3 : 3 ≤ P) (ha2 : 2 ≤ a) (hap : a < P)
    (hq : NS = P * q + a) (hk : a * a - a + 1 = P * k) :
    NS % P = a ∧ NS / P = q ∧ NS ^ 2 % P = a - 1 ∧ NS ^ 3 % P = P - 1 ∧
      NS ^ 4 % P = P - a ∧ NS ^ 5 % P = P - a + 1 ∧
      1 ≤ k ∧ k ≤ a - 1 ∧ a * a = P * k + (a - 1) := by
  have hPpos : 0 < P := by omega
  have ha1 : 1 ≤ a := by omega
  have hrst := px6_rest_structure (hNS := hq) (hP3 := hP3) (ha2 := ha2) (haP := hap)
    (hdvd := ⟨k, hk⟩)
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    have hpos : 1 ≤ a * a - a + 1 := Nat.succ_le_succ (Nat.zero_le (a * a - a))
    omega
  have hkle : k ≤ a - 1 := by
    have hmul : (a - 1) * a = a * a - a := by
      rw [Nat.mul_sub_right_distrib a 1 a]
      simp
    have hle1 : a * a - a + 1 ≤ (a + 1) * (a - 1) := by
      calc
        a * a - a + 1 = (a - 1) * a + 1 := by rw [← hmul]
        _ ≤ (a - 1) * a + (a - 1) := by omega
        _ = (a - 1) * (a + 1) := by
          rw [Nat.mul_add]
          simp
        _ = (a + 1) * (a - 1) := by rw [Nat.mul_comm]
    have hle2 : (a + 1) * (a - 1) ≤ P * (a - 1) :=
      Nat.mul_le_mul_right (a - 1) (by omega : a + 1 ≤ P)
    have hmain : a * a - a + 1 ≤ P * (a - 1) := le_trans hle1 hle2
    have hPk : P * k ≤ P * (a - 1) := by
      rw [← hk]
      exact hmain
    exact Nat.le_of_mul_le_mul_left hPk (by omega : 0 < P)
  have hsq : a * a = P * k + (a - 1) := p6_sq ha1 hk
  have hNSmod : NS % P = a := by
    rw [hq]
    calc
      (P * q + a) % P = a % P := by
        rw [Nat.add_comm]
        exact Nat.add_mul_mod_self_left (x := a) (y := P) (z := q)
      _ = a := Nat.mod_eq_of_lt hap
  have hNSdiv : NS / P = q := by
    rw [hq]
    exact p6_div_eq_of_add hPpos hap
  exact ⟨hNSmod, hNSdiv, hrst.1, hrst.2.1, hrst.2.2.1, hrst.2.2.2, hk1, hkle, hsq⟩

-- ============================================================
-- §9. ТЕОРЕМА: ЦИФРЫ ПЕРИОДА = ТОЧНАЯ ФОРМУЛА (Px6-ФИНАЛ, цифровая часть)
--      d_i = ⌊NS·r_i/P⌋ = Px6Digits NS P i для i = 0..5:
--      значения: q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x
--      (x = ⌊NS·a/P⌋; гипотеза hx : x = NS·a/P фиксирует свидетель).
-- ============================================================

/-- ТЕОРЕМА (Px6-ФИНАЛ, цифры периода): пусть NS = P·q + a, 2 ≤ a < P,
P | a²−a+1 (условие ord_NS(P)=6 после моста §10), x = ⌊NS·a/P⌋. Тогда все 6
цифр длинного деления периода 1/P в базе NS (d_i = ⌊NS·r_i/P⌋, r_i = NS^i
mod P) совпадают с точной формулой Px6Digits NS P:
[q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x] (theorems.md §IXc). -/
theorem px6_digits_of_rest {NS P q a x : ℕ} (hp7 : 7 < P) (_hNS2 : 2 ≤ NS)
    (ha2 : 2 ≤ a) (hap : a < P) (hq : NS = P * q + a) (hdiv : P ∣ a * a - a + 1)
    (_hx : x = NS * a / P) :
    ∀ i : Fin 6, periodDigitN P NS 1 (i : ℕ) = Leftover.Px6Digits NS P (i : ℕ) := by
  have hP3 : 3 ≤ P := by omega
  have hPpos : 0 < P := by omega
  have ha1 : 1 ≤ a := by omega
  rcases hdiv with ⟨k, hk⟩
  have hf := p6_rest_full (hP3 := hP3) (ha2 := ha2) (hap := hap) (hq := hq) (hk := hk)
  rcases hf with ⟨hNSmod, hNSdiv, hr2, hr3, hr4, hr5, hk1, hkle, hsq⟩
  have hqaPq : q * a ≤ P * q := by
    calc
      q * a ≤ q * P := Nat.mul_le_mul_left q (by omega : a ≤ P)
      _ = P * q := by rw [Nat.mul_comm]
  have hqPq : q ≤ P * q := by
    calc
      q ≤ q * P := by simpa [mul_one] using (Nat.mul_le_mul_left q (by omega : 1 ≤ P))
      _ = P * q := by rw [Nat.mul_comm]
  -- NS·a/P = q·a + k (вторая цифра x):
  have hNSa_div : NS * a / P = q * a + k := by
    rw [hq]
    calc
      (P * q + a) * a / P = (P * (q * a) + a * a) / P := by
        congr 1
        calc
          (P * q + a) * a = P * q * a + a * a := by rw [Nat.add_mul]
          _ = P * (q * a) + a * a := by rw [mul_assoc]
      _ = (a * a) / P + q * a := by
        rw [Nat.add_comm]
        exact Nat.add_mul_div_left (a * a) (q * a) hPpos
      _ = k + q * a := by
        rw [hsq]
        rw [p6_div_eq_of_add hPpos (by omega : a - 1 < P)]
      _ = q * a + k := by rw [Nat.add_comm]
  have hqaPq : q * a ≤ P * q := by
    calc
      q * a ≤ q * P := Nat.mul_le_mul_left q (by omega : a ≤ P)
      _ = P * q := by rw [Nat.mul_comm]
  have hqPq : q ≤ P * q := by
    calc
      q ≤ q * P := by simpa [mul_one] using (Nat.mul_le_mul_left q (by omega : 1 ≤ P))
      _ = P * q := by rw [Nat.mul_comm]
  -- NS·a/P = q·a + k (вторая цифра x):
  have hNSa_div : NS * a / P = q * a + k := by
    rw [hq]
    calc
      (P * q + a) * a / P = (P * (q * a) + a * a) / P := by
        congr 1
        calc
          (P * q + a) * a = P * q * a + a * a := by rw [Nat.add_mul]
          _ = P * (q * a) + a * a := by rw [mul_assoc]
      _ = (a * a) / P + q * a := by
        rw [Nat.add_comm]
        exact Nat.add_mul_div_left (a * a) (q * a) hPpos
      _ = k + q * a := by
        rw [hsq]
        rw [p6_div_eq_of_add hPpos (by omega : a - 1 < P)]
      _ = q * a + k := by rw [Nat.add_comm]
  -- значения цифр:
  have hd0 : digit P NS 0 = q := by
    unfold digit
    rw [pow_zero]
    have h1 : 1 % P = 1 := Nat.mod_eq_of_lt (by omega : 1 < P)
    rw [h1, mul_one]
    rw [hq]
    exact p6_div_eq_of_add hPpos hap
  have hd2 : digit P NS 2 = q * (a - 1) + (k - 1) := by
    unfold digit
    rw [hr2]
    rw [p6_mul_div_split hPpos hq]
    have hdiv2 : (a * (a - 1)) / P = k - 1 := by
      rw [p6_a_a1 (a := a) (k := k) hk]
      exact p6_div_sub_one hPpos hk1
    rw [hdiv2]
  have hd3 : digit P NS 3 = q * (P - 1) + (a - 1) := by
    unfold digit
    rw [hr3]
    rw [p6_mul_div_split hPpos hq]
    have hdiv3 : (a * (P - 1)) / P = a - 1 := by
      rw [p6_a_P1 ha1 hap]
      exact p6_div_eq_of_add hPpos (by omega : P - a < P)
    rw [hdiv3]
  have hd4 : digit P NS 4 = q * (P - a) + (a - k - 1) := by
    unfold digit
    rw [hr4]
    rw [p6_mul_div_split hPpos hq]
    have hdiv4 : (a * (P - a)) / P = a - k - 1 := by
      rw [p6_a_Pa (by omega : a ≤ P) hsq]
      exact p6_div_sub hPpos (by omega : 1 ≤ a - k) (by omega : 1 ≤ a - 1)
        (by omega : a - 1 ≤ P)
    rw [hdiv4]
  have hd5 : digit P NS 5 = q * (P - a + 1) + (a - k) := by
    unfold digit
    rw [hr5]
    rw [p6_mul_div_split hPpos hq]
    have hdiv5 : (a * (P - a + 1)) / P = a - k := by
      rw [p6_a_Pa1 ha1 hap hk1 (by omega : k ≤ a) (p6_a_a1 (a := a) (k := k) hk)]
      exact p6_div_add_one (by omega : 1 < P)
    rw [hdiv5]
  -- шесть позиций Fin 6:
  intro i
  fin_cases i
  · rw [periodDigitN_one, hd0]
    change q = NS / P
    rw [hNSdiv]
  · rw [periodDigitN_one]
    change digit P NS 1 = NS * (NS % P) / P
    unfold digit
    rw [pow_one]
  · rw [periodDigitN_one, hd2]
    change q * (a - 1) + (k - 1) = NS * (NS % P) / P - NS / P - 1
    rw [hNSmod, hNSdiv, hNSa_div]
    rw [p6_f2 ha1 hk1]
  · rw [periodDigitN_one, hd3]
    change q * (P - 1) + (a - 1) = NS - 1 - NS / P
    rw [hNSdiv, hq]
    rw [p6_f3 ha1 hqPq]
  · rw [periodDigitN_one, hd4]
    change q * (P - a) + (a - k - 1) = NS - 1 - NS * (NS % P) / P
    rw [hNSmod, hNSa_div, hq]
    rw [p6_f4 ha2 hkle hap hqaPq]
  · rw [periodDigitN_one, hd5]
    change q * (P - a + 1) + (a - k) = NS + NS / P - NS * (NS % P) / P
    rw [hNSmod, hNSdiv, hNSa_div, hq]
    rw [p6_f5 ha2 hkle hap hqaPq]

-- ============================================================
-- §10. МОСТ: orderOf (NS : ZMod P) = 6 ⟹ P | a²−a+1 (a = NS mod P)
--       Математика: NS³ ≡ −1 (mod P) (порядок 6 = 2·3), a ≡ NS ⟹
--       (a+1)(a²−a+1) = a³+1 ≡ 0 в ZMod P и a+1 ≠ 0 (иначе NS ≡ −1,
--       и orderOf NS | 2 — противоречие с порядком 6).
-- ============================================================

/-- (a : ZMod P) = (NS : ZMod P) при a = NS % P. -/
private lemma p6_zmod_mod {P NS a : ℕ} (ha : a = NS % P) :
    (a : ZMod P) = (NS : ZMod P) := by
  rw [ha]
  rw [ZMod.natCast_mod]

/-- МОСТ (Px6-ФИНАЛ): для простого P, если orderOf (NS : ZMod P) = 6, то
P | a²−a+1 для a = NS mod P (это условие теоремы px6_digits_of_rest §9). -/
theorem px6_order6_implies_div {P NS a : ℕ} [Fact P.Prime]
    (hord : orderOf (NS : ZMod P) = 6) (ha : a = NS % P) : P ∣ a * a - a + 1 := by
  have hcast : (a : ZMod P) = (NS : ZMod P) := p6_zmod_mod ha
  -- шаг 1: u³ = −1 в ZMod P (u = NS):
  have hu6 : (NS : ZMod P) ^ 6 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (NS : ZMod P)
  have hu3sq : ((NS : ZMod P) ^ 3) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num
    exact hu6
  have hu3ne1 : (NS : ZMod P) ^ 3 ≠ 1 := by
    intro h
    have hd : orderOf (NS : ZMod P) ∣ 3 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hd
    rcases hd with ⟨c, hc⟩
    omega
  have hu3 : (NS : ZMod P) ^ 3 = -1 := by
    by_contra h3
    have hfac : (((NS : ZMod P) ^ 3) - 1) * (((NS : ZMod P) ^ 3) + 1) = 0 := by
      calc
        (((NS : ZMod P) ^ 3) - 1) * (((NS : ZMod P) ^ 3) + 1)
            = ((NS : ZMod P) ^ 3) ^ 2 - 1 := by ring
        _ = 1 - 1 := by rw [hu3sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with hc1 | hc2
    · exact hu3ne1 (sub_eq_zero.mp hc1)
    · exact h3 (eq_neg_of_add_eq_zero_left hc2)
  -- шаг 2: a³ = −1 (a ≡ NS mod P):
  have ha3 : (a : ZMod P) ^ 3 = -1 := by
    calc
      (a : ZMod P) ^ 3 = (NS : ZMod P) ^ 3 := by rw [hcast]
      _ = -1 := hu3
  -- шаг 3: (a+1)·(a²−a+1) = 0:
  have hfac : ((a : ZMod P) + 1) * ((a : ZMod P) ^ 2 - (a : ZMod P) + 1) = 0 := by
    calc
      ((a : ZMod P) + 1) * ((a : ZMod P) ^ 2 - (a : ZMod P) + 1)
          = (a : ZMod P) ^ 3 + 1 := by ring
      _ = 0 := by
        rw [ha3]
        ring
  -- шаг 4: a+1 ≠ 0 (иначе NS ≡ −1 ⟹ orderOf | 2):
  have ha1ne : (a : ZMod P) + 1 ≠ 0 := by
    intro hz
    have ha_neg : (a : ZMod P) = -1 := eq_neg_of_add_eq_zero_left hz
    have hu_neg : (NS : ZMod P) = -1 := by
      rw [← hcast]
      exact ha_neg
    have hu2 : (NS : ZMod P) ^ 2 = 1 := by
      rw [hu_neg]
      ring
    have hd : orderOf (NS : ZMod P) ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
    rw [hord] at hd
    rcases hd with ⟨c, hc⟩
    omega
  -- шаг 5: a²−a+1 = 0 в ZMod P:
  have hb0 : (a : ZMod P) ^ 2 - (a : ZMod P) + 1 = 0 := by
    rcases mul_eq_zero.mp hfac with hc1 | hc2
    · exfalso
      exact ha1ne hc1
    · exact hc2
  -- шаг 6: обратно в Nat: ((a·a−a+1) : ZMod P) = 0 ⟹ P | a·a−a+1:
  have hc : ((a * a - a + 1 : ℕ) : ZMod P) = 0 := by
    have hle : a ≤ a * a := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h1 : 1 ≤ a := by omega
        simpa using (Nat.mul_le_mul_left a h1)
    calc
      ((a * a - a + 1 : ℕ) : ZMod P) = ((a * a - a : ℕ) : ZMod P) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = ((a : ZMod P) ^ 2 - (a : ZMod P)) + 1 := by
        rw [Nat.cast_sub hle]
        rw [Nat.cast_mul]
        rw [pow_two]
      _ = 0 := hb0
  exact (ZMod.natCast_eq_zero_iff (a * a - a + 1) P).mp hc

-- ============================================================
-- §11. СБОРКА: ord_NS(P) = 6, P > 7 ⟹ ТОЧНАЯ ФОРМУЛА ПЕРИОДА
-- ============================================================

/-- Развёртка NS = P·q + a (q = ⌊NS/P⌋, a = NS mod P): 2 ≤ a < P и
P | a²−a+1 (из моста §10). -/
private lemma p6_setup (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) :
    ∃ a q : ℕ, NS = P * q + a ∧ 2 ≤ a ∧ a < P ∧ P ∣ a * a - a + 1 := by
  let a := NS % P
  let q := NS / P
  have hqNS : NS = P * q + a := by
    dsimp [q, a]
    exact (Nat.div_add_mod NS P).symm
  have hap : a < P := by
    dsimp [a]
    exact Nat.mod_lt NS (by have h := (Fact.out : Nat.Prime P).two_le; omega)
  have hdiv : P ∣ a * a - a + 1 := by
    exact px6_order6_implies_div (P := P) (NS := NS) (a := a) hord (by dsimp [a])
  have ha2 : 2 ≤ a := by
    by_contra h
    have hle : a ≤ 1 := by omega
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with ha0 | ha1
    · rw [ha0] at hdiv
      rcases hdiv with ⟨c, hc⟩
      norm_num at hc
      have hd1 : P ∣ 1 := ⟨c, hc⟩
      have hPle : P ≤ 1 := Nat.le_of_dvd (by norm_num : 0 < 1) hd1
      have hP2 : 2 ≤ P := (Fact.out : Nat.Prime P).two_le
      omega
    · rw [ha1] at hdiv
      rcases hdiv with ⟨c, hc⟩
      norm_num at hc
      have hd1 : P ∣ 1 := ⟨c, hc⟩
      have hPle : P ≤ 1 := Nat.le_of_dvd (by norm_num : 0 < 1) hd1
      have hP2 : 2 ≤ P := (Fact.out : Nat.Prime P).two_le
      omega
  exact ⟨a, q, hqNS, ha2, hap, hdiv⟩

/-- СБОРКА (Px6-ФИНАЛ): P простое, 7 < P, orderOf (NS : ZMod P) = 6
⟹ период 1/P в базе NS задаётся точной формулой [q, x, x−q−1, NS−1−q,
NS−1−x, NS+q−x] (реестровая цель Px6DigitsGoal; theorems.md §IXc). -/
theorem px6_main (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) : Px6DigitsGoal NS P := by
  rcases p6_setup NS P hp7 hord with ⟨a, q, hqNS, ha2, hap, hdiv⟩
  have hNS2 : 2 ≤ NS := by
    have hpq : 0 ≤ P * q := Nat.zero_le _
    omega
  unfold Px6DigitsGoal
  intro i
  simpa [periodDigitN_one, formula] using
    (px6_digits_of_rest (NS := NS) (P := P) (q := q) (a := a) (x := NS * a / P)
      hp7 hNS2 ha2 hap hqNS hdiv (by rfl) i)

/-- Сборка с явными свидетелями: ∃ a q x (a = NS mod P, q = ⌊NS/P⌋,
x = ⌊NS·a/P⌋) с NS = P·q+a, 2 ≤ a < P, P | a²−a+1, x = ⌊NS·a/P⌋ и
выполнением формулы периода. -/
theorem px6_witness_exists (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) :
    ∃ a q x : ℕ, NS = P * q + a ∧ 2 ≤ a ∧ a < P ∧ P ∣ a * a - a + 1 ∧
      x = NS * a / P ∧ Px6DigitsGoal NS P := by
  rcases p6_setup NS P hp7 hord with ⟨a, q, hqNS, ha2, hap, hdiv⟩
  refine ⟨a, q, NS * a / P, hqNS, ha2, hap, hdiv, rfl, ?_⟩
  exact px6_main NS P hp7 hord

-- ============================================================
-- §12. РЕЕСТРОВЫЕ ФОРМЫ И ПРИМЕНЕНИЯ СБОРКИ
-- ============================================================

/-- Реестровая форма (PxUser3T6Goal): «Px простое, P > Px простое,
T = ord_NS(P) = Px−1» при T=6 ⟹ точная формула периода. -/
theorem px6_user3_goal (NS P : ℕ) : PxUser3T6Goal NS P := by
  intro h
  rcases h with ⟨hP, hp7, hord⟩
  exact @px6_main NS P ⟨hP⟩ hp7 hord

/-- Сборка на паре (P=13, NS=10): 13 простое, 7 < 13, ord_10(13) = 6 ⟹
период 076923 = точная формула. -/
theorem px6_main_applied_10_13 : Px6DigitsGoal 10 13 := by
  exact @px6_main 10 13 ⟨by norm_num⟩ (by norm_num) witness_ord_10_13

/-- Сборка на паре (P=37, NS=11): 37 простое, 7 < 37, ord_11(37) = 6 ⟹
период [0,3,2,10,7,8] = точная формула. -/
theorem px6_main_applied_11_37 : Px6DigitsGoal 11 37 := by
  exact @px6_main 11 37 ⟨by norm_num⟩ (by norm_num) witness_ord_11_37

-- ============================================================
-- §13. РАНГ-ПАТТЕРНЫ T=6 {132645, 154623} (Px6-FINAL, добавлено 08.09.2026)
--      theorems.md §IXc строки 343–344 + leftover_notes.md §3:
--      «ранг-паттерн ∈ {132645, 154623} (ровно 2, зеркальные; критерий при
--      q=0: x vs (NS−1)/2)». Ранг цифры rk i = 1 + #{j < 6 : d_j < d_i}
--      (1-based «какой по счёту наименьший», как в leftover_verify.ranks1 и в
--      def-цели Px6RankGoal §3). Здесь доказано:
--        • шесть цифр формулы [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x]
--          (sixDigits, = Leftover.Px6Digits при q=⌊NS/P⌋, x=⌊NS·(NS%P)/P⌋);
--        • КЛАСС A: 2q+1 < x ∧ 2x < NS−1 ⟹ порядок q < x−q−1 < x <
--          NS−1−x < NS+q−x < NS−1−q ⟹ паттерн 132645 (ранги [1,3,2,6,4,5]);
--        • КЛАСС B: NS+2q+1 < 2x ∧ x+q < NS−1 ⟹ порядок q < NS−1−x <
--          NS+q−x < x−q−1 < x < NS−1−q ⟹ паттерн 154623 (ранги [1,5,4,6,2,3]);
--        • антисимметрия ранга rank(i+3) = 7−rank i (i < 3) — следствие
--          каждого из двух зеркальных паттернов (теорема пользователя (4)
--          при T=6: rank(d_{i+T/2}) = T+1−rank(d_i));
--        • мост к реальным цифрам периода digit P NS (длинное деление):
--          Px6DigitsGoal NS P ⟹ паттерны рангов digit = формула;
--        • пары-свидетели: (7,10) 142857 → 132645, (13,10) 076923 → 154623,
--          (13,23) [1,17,15,21,5,7] → 154623, (37,11) → 132645 — в форме
--          реестровой цели Px6RankGoal NS P (∃ rk, согласованной с digit).
-- ============================================================

set_option linter.deprecated false

/-- Ранг цифры i периода-функции d: rk i = 1 + #{j : Fin 6 : d_j < d_i}
(1-based «какой по счёту наименьший»; ровно та формула, что в Px6RankGoal). -/
def rankOf (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  1 + ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 => d (j : ℕ) < d i)).card

/-- Шесть цифр точной формулы [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x] как
функция от параметров (q = ⌊NS/P⌋, x = ⌊NS·(NS%P)/P⌋; значения при i ≥ 6 = 0). -/
def sixDigits (NS q x : ℕ) : ℕ → ℕ
  | 0 => q
  | 1 => x
  | 2 => x - q - 1
  | 3 => NS - 1 - q
  | 4 => NS - 1 - x
  | 5 => NS + q - x
  | _ => 0

/-- Развёртка card фильтра {j : Fin 6 : d_j < d_i} в сумму шести if-индикаторов
(каркас рангового подсчёта: каждый индикатор решается сравнениями omega). -/
private lemma card_lt_six (d : ℕ → ℕ) (i : ℕ) :
    ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 => d (j : ℕ) < d i)).card =
      (if d 0 < d i then 1 else 0) + (if d 1 < d i then 1 else 0) +
        (if d 2 < d i then 1 else 0) + (if d 3 < d i then 1 else 0) +
          (if d 4 < d i then 1 else 0) + (if d 5 < d i then 1 else 0) := by
  rw [Finset.card_filter]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp
  ac_rfl

/-- Мост значений: Px6Digits NS P на позициях k < 6 равен sixDigits NS q x
(при q = ⌊NS/P⌋, x = ⌊NS·(NS%P)/P⌋). -/
private lemma sixDigits_eq_Px6Digits (NS P q x : ℕ) (hq : q = NS / P)
    (hx : x = NS * (NS % P) / P) :
    ∀ k : ℕ, k < 6 → Leftover.Px6Digits NS P k = sixDigits NS q x k := by
  intro k hk
  interval_cases k <;> simp [Leftover.Px6Digits, sixDigits, hq, hx]

/-- Ранг согласован с поточечным равенством функций на позициях < 6. -/
private lemma rankOf_congr_lt6 {d e : ℕ → ℕ} {i : ℕ} (hi : i < 6)
    (h : ∀ k : ℕ, k < 6 → d k = e k) : rankOf d i = rankOf e i := by
  unfold rankOf
  congr 1
  congr 1
  ext j
  simp [h (j : ℕ) (by exact (j : Fin 6).isLt), h i hi]

-- ============================================================
-- КЛАСС A: 2q+1 < x, 2x < NS−1 ⟹ порядок q < x−q−1 < x < NS−1−x <
-- NS+q−x < NS−1−q ⟹ ранг-паттерн 132645 ([1,3,2,6,4,5]).
-- ============================================================

/-- ТЕОРЕМА (ранг-паттерн класса A на шести цифрах формулы): если
2q+1 < x и 2x < NS−1 (первая цифра q мала, x — ниже середины NS−1), то
порядок значений q < x−q−1 < x < NS−1−x < NS+q−x < NS−1−q и ранг-паттерн
есть 132645: [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5] = [1,3,2,6,4,5]
(theorems.md §IXc; напр. (P,NS) = (7,10): 142857 → 132645). -/
theorem px6_rank_six_A {NS q x : ℕ} (hA1 : 2 * q + 1 < x) (hA2 : 2 * x < NS - 1) :
    Leftover.Px6Pattern132645 (fun i : ℕ => rankOf (sixDigits NS q x) i) := by
  unfold Leftover.Px6Pattern132645
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    omega
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < x)]
    rw [if_pos (by omega : x - q - 1 < x)]
    rw [if_neg (by omega : ¬ NS - 1 - q < x)]
    rw [if_neg (by omega : ¬ NS - 1 - x < x)]
    rw [if_neg (by omega : ¬ NS + q - x < x)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < x - q - 1)]
    rw [if_neg (by omega : ¬ x < x - q - 1)]
    rw [if_neg (by omega : ¬ NS - 1 - q < x - q - 1)]
    rw [if_neg (by omega : ¬ NS - 1 - x < x - q - 1)]
    rw [if_neg (by omega : ¬ NS + q - x < x - q - 1)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < NS - 1 - q)]
    rw [if_pos (by omega : x < NS - 1 - q)]
    rw [if_pos (by omega : x - q - 1 < NS - 1 - q)]
    rw [if_pos (by omega : NS - 1 - x < NS - 1 - q)]
    rw [if_pos (by omega : NS + q - x < NS - 1 - q)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < NS - 1 - x)]
    rw [if_pos (by omega : x - q - 1 < NS - 1 - x)]
    rw [if_pos (by omega : x < NS - 1 - x)]
    rw [if_neg (by omega : ¬ NS - 1 - q < NS - 1 - x)]
    rw [if_neg (by omega : ¬ NS + q - x < NS - 1 - x)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < NS + q - x)]
    rw [if_pos (by omega : x - q - 1 < NS + q - x)]
    rw [if_pos (by omega : x < NS + q - x)]
    rw [if_neg (by omega : ¬ NS - 1 - q < NS + q - x)]
    rw [if_pos (by omega : NS - 1 - x < NS + q - x)]

-- ============================================================
-- КЛАСС B: NS+2q+1 < 2x, x+q < NS−1 ⟹ порядок q < NS−1−x < NS+q−x <
-- x−q−1 < x < NS−1−q ⟹ ранг-паттерн 154623 ([1,5,4,6,2,3]).
-- ============================================================

/-- ТЕОРЕМА (ранг-паттерн класса B на шести цифрах формулы): если
NS+2q+1 < 2x и x+q < NS−1 (x — выше середины NS−1), то порядок значений
q < NS−1−x < NS+q−x < x−q−1 < x < NS−1−q и ранг-паттерн есть 154623:
[rk 0, rk 1, rk 2, rk 3, rk 4, rk 5] = [1,5,4,6,2,3] (напр. (P,NS) = (13,23):
[1,17,15,21,5,7] → 154623; (13,10): 076923 → 154623). -/
theorem px6_rank_six_B {NS q x : ℕ} (hB1 : NS + 2 * q + 1 < 2 * x)
    (hB2 : x + q < NS - 1) :
    Leftover.Px6Pattern154623 (fun i : ℕ => rankOf (sixDigits NS q x) i) := by
  unfold Leftover.Px6Pattern154623
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    omega
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < x)]
    rw [if_pos (by omega : x - q - 1 < x)]
    rw [if_neg (by omega : ¬ NS - 1 - q < x)]
    rw [if_pos (by omega : NS - 1 - x < x)]
    rw [if_pos (by omega : NS + q - x < x)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < x - q - 1)]
    rw [if_neg (by omega : ¬ x < x - q - 1)]
    rw [if_neg (by omega : ¬ NS - 1 - q < x - q - 1)]
    rw [if_pos (by omega : NS - 1 - x < x - q - 1)]
    rw [if_pos (by omega : NS + q - x < x - q - 1)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < NS - 1 - q)]
    rw [if_pos (by omega : x < NS - 1 - q)]
    rw [if_pos (by omega : x - q - 1 < NS - 1 - q)]
    rw [if_pos (by omega : NS - 1 - x < NS - 1 - q)]
    rw [if_pos (by omega : NS + q - x < NS - 1 - q)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < NS - 1 - x)]
    rw [if_neg (by omega : ¬ x < NS - 1 - x)]
    rw [if_neg (by omega : ¬ x - q - 1 < NS - 1 - x)]
    rw [if_neg (by omega : ¬ NS - 1 - q < NS - 1 - x)]
    rw [if_neg (by omega : ¬ NS + q - x < NS - 1 - x)]
  · unfold rankOf
    rw [card_lt_six]
    norm_num [sixDigits]
    rw [if_pos (by omega : q < NS + q - x)]
    rw [if_neg (by omega : ¬ x < NS + q - x)]
    rw [if_neg (by omega : ¬ x - q - 1 < NS + q - x)]
    rw [if_neg (by omega : ¬ NS - 1 - q < NS + q - x)]
    rw [if_pos (by omega : NS - 1 - x < NS + q - x)]

-- ============================================================
-- МОСТ к реестровой формуле Px6Digits NS P (q = NS/P, x = NS·(NS%P)/P)
-- ============================================================

/-- ТЕОРЕМА (паттерн класса A для точной формулы Px6Digits): при
q = ⌊NS/P⌋, x = ⌊NS·(NS%P)/P⌋ и условиях 2q+1 < x, 2x < NS−1 ранг-паттерн
периода-формулы есть 132645. -/
theorem px6_rank_A (NS P q x : ℕ) (hq : q = NS / P) (hx : x = NS * (NS % P) / P)
    (hA1 : 2 * q + 1 < x) (hA2 : 2 * x < NS - 1) :
    Leftover.Px6Pattern132645 (fun i : ℕ => rankOf (Leftover.Px6Digits NS P) i) := by
  have hsix := px6_rank_six_A (NS := NS) (q := q) (x := x) hA1 hA2
  unfold Leftover.Px6Pattern132645 at hsix ⊢
  dsimp at hsix
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankOf_congr_lt6 (i := 0) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.1
  · rw [rankOf_congr_lt6 (i := 1) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.1
  · rw [rankOf_congr_lt6 (i := 2) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.1
  · rw [rankOf_congr_lt6 (i := 3) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 4) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 5) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.2.2.2

/-- ТЕОРЕМА (паттерн класса B для точной формулы Px6Digits): при
q = ⌊NS/P⌋, x = ⌊NS·(NS%P)/P⌋ и условиях NS+2q+1 < 2x, x+q < NS−1
ранг-паттерн периода-формулы есть 154623. -/
theorem px6_rank_B (NS P q x : ℕ) (hq : q = NS / P) (hx : x = NS * (NS % P) / P)
    (hB1 : NS + 2 * q + 1 < 2 * x) (hB2 : x + q < NS - 1) :
    Leftover.Px6Pattern154623 (fun i : ℕ => rankOf (Leftover.Px6Digits NS P) i) := by
  have hsix := px6_rank_six_B (NS := NS) (q := q) (x := x) hB1 hB2
  unfold Leftover.Px6Pattern154623 at hsix ⊢
  dsimp at hsix
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankOf_congr_lt6 (i := 0) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.1
  · rw [rankOf_congr_lt6 (i := 1) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.1
  · rw [rankOf_congr_lt6 (i := 2) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.1
  · rw [rankOf_congr_lt6 (i := 3) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 4) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 5) (by norm_num) (sixDigits_eq_Px6Digits NS P q x hq hx)]
    exact hsix.2.2.2.2.2

-- ============================================================
-- АНТИСИММЕТРИЯ РАНГА: rank(i+3) = 7 − rank i (i < 3), T = 6
-- (теорема пользователя (4): rank(d_{i+T/2}) = T+1−rank(d_i); T+1 = 7).
-- ============================================================

/-- ЛЕММА (ранг-антисимметрия из паттерна): если ранг-функция шести цифр
удовлетворяет одному из двух зеркальных паттернов {132645, 154623}, то
rank(i+3) = 7 − rank i для i < 3 (в обоих паттернах пары (0,3),(1,4),(2,5)
дают в сумме 7: 1+6, 3+4/5+2, 2+5/4+3). Это комбинаторное ядро п. (4)
теоремы пользователя 3 при T=6 (зеркальность паттернов = Миди-комплемент
d_{i+3} = NS−1−d_i, применённый к рангам). -/
theorem rank_complement_of_pattern {d : ℕ → ℕ}
    (h : Leftover.Px6RankPattern (fun i : ℕ => rankOf d i)) (i : ℕ) (hi : i < 3) :
    rankOf d (i + 3) = 7 - rankOf d i := by
  rcases h with hA | hB
  · unfold Leftover.Px6Pattern132645 at hA
    dsimp at hA
    rcases hA with ⟨h0, h1, h2, h3, h4, h5⟩
    interval_cases i <;> norm_num <;> omega
  · unfold Leftover.Px6Pattern154623 at hB
    dsimp at hB
    rcases hB with ⟨h0, h1, h2, h3, h4, h5⟩
    interval_cases i <;> norm_num <;> omega

/-- Следствие (класс A): при 2q+1 < x, 2x < NS−1 ранги шести цифр формулы
антисимметричны: rank(i+3) = 7 − rank i (i < 3). -/
theorem px6_rank_complement_six_A {NS q x : ℕ} (hA1 : 2 * q + 1 < x)
    (hA2 : 2 * x < NS - 1) (i : ℕ) (hi : i < 3) :
    rankOf (sixDigits NS q x) (i + 3) = 7 - rankOf (sixDigits NS q x) i := by
  exact rank_complement_of_pattern (Or.inl (px6_rank_six_A hA1 hA2)) i hi

/-- Следствие (класс B): при NS+2q+1 < 2x, x+q < NS−1 ранги шести цифр
формулы антисимметричны: rank(i+3) = 7 − rank i (i < 3). -/
theorem px6_rank_complement_six_B {NS q x : ℕ} (hB1 : NS + 2 * q + 1 < 2 * x)
    (hB2 : x + q < NS - 1) (i : ℕ) (hi : i < 3) :
    rankOf (sixDigits NS q x) (i + 3) = 7 - rankOf (sixDigits NS q x) i := by
  exact rank_complement_of_pattern (Or.inr (px6_rank_six_B hB1 hB2)) i hi

-- ============================================================
-- РЕАЛЬНЫЕ ЦИФРЫ ПЕРИОДА: digit P NS (длинное деление) = Px6Digits NS P
-- (Px6DigitsGoal NS P — доказана в §11 px6_main для ord_NS(P) = 6)
-- ⟹ ранг-паттерны и антисимметрия рангов цифр периода.
-- ============================================================

/-- Из Px6DigitsGoal: digit P NS на позициях k < 6 равен Px6Digits NS P. -/
private lemma rankOf_congr_digits {NS P : ℕ} (h : Px6DigitsGoal NS P) :
    ∀ k : ℕ, k < 6 → digit P NS k = Leftover.Px6Digits NS P k := by
  intro k hk
  simpa [formula] using h ⟨k, hk⟩

/-- ТЕОРЕМА (паттерн 132645 для цифр периода): если цифры длинного деления
периода 1/P в базе NS задаются точной формулой (Px6DigitsGoal NS P — из
px6_main при ord_NS(P) = 6) и q = ⌊NS/P⌋, x = ⌊NS·(NS%P)/P⌋ удовлетворяют
2q+1 < x, 2x < NS−1, то ранг-паттерн цифр периода = 132645. -/
theorem px6_rank_digits_A {NS P q x : ℕ} (hdig : Px6DigitsGoal NS P)
    (hq : q = NS / P) (hx : x = NS * (NS % P) / P)
    (hA1 : 2 * q + 1 < x) (hA2 : 2 * x < NS - 1) :
    Leftover.Px6Pattern132645 (fun i : ℕ => rankOf (digit P NS) i) := by
  have hpat := px6_rank_A NS P q x hq hx hA1 hA2
  unfold Leftover.Px6Pattern132645 at hpat ⊢
  dsimp at hpat
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankOf_congr_lt6 (i := 0) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.1
  · rw [rankOf_congr_lt6 (i := 1) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.1
  · rw [rankOf_congr_lt6 (i := 2) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.1
  · rw [rankOf_congr_lt6 (i := 3) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 4) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 5) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.2.2.2

/-- ТЕОРЕМА (паттерн 154623 для цифр периода): если цифры длинного деления
периода задаются точной формулой и NS+2q+1 < 2x, x+q < NS−1, то
ранг-паттерн цифр периода = 154623. -/
theorem px6_rank_digits_B {NS P q x : ℕ} (hdig : Px6DigitsGoal NS P)
    (hq : q = NS / P) (hx : x = NS * (NS % P) / P)
    (hB1 : NS + 2 * q + 1 < 2 * x) (hB2 : x + q < NS - 1) :
    Leftover.Px6Pattern154623 (fun i : ℕ => rankOf (digit P NS) i) := by
  have hpat := px6_rank_B NS P q x hq hx hB1 hB2
  unfold Leftover.Px6Pattern154623 at hpat ⊢
  dsimp at hpat
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankOf_congr_lt6 (i := 0) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.1
  · rw [rankOf_congr_lt6 (i := 1) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.1
  · rw [rankOf_congr_lt6 (i := 2) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.1
  · rw [rankOf_congr_lt6 (i := 3) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 4) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.2.2.1
  · rw [rankOf_congr_lt6 (i := 5) (by norm_num) (rankOf_congr_digits hdig)]
    exact hpat.2.2.2.2.2

/-- Следствие (антисимметрия рангов цифр периода, класс A): rank(i+3) =
7 − rank i для i < 3. -/
theorem px6_rank_complement_digits_A {NS P q x : ℕ} (hdig : Px6DigitsGoal NS P)
    (hq : q = NS / P) (hx : x = NS * (NS % P) / P)
    (hA1 : 2 * q + 1 < x) (hA2 : 2 * x < NS - 1) (i : ℕ) (hi : i < 3) :
    rankOf (digit P NS) (i + 3) = 7 - rankOf (digit P NS) i := by
  exact rank_complement_of_pattern (Or.inl (px6_rank_digits_A hdig hq hx hA1 hA2)) i hi

/-- Следствие (антисимметрия рангов цифр периода, класс B): rank(i+3) =
7 − rank i для i < 3. -/
theorem px6_rank_complement_digits_B {NS P q x : ℕ} (hdig : Px6DigitsGoal NS P)
    (hq : q = NS / P) (hx : x = NS * (NS % P) / P)
    (hB1 : NS + 2 * q + 1 < 2 * x) (hB2 : x + q < NS - 1) (i : ℕ) (hi : i < 3) :
    rankOf (digit P NS) (i + 3) = 7 - rankOf (digit P NS) i := by
  exact rank_complement_of_pattern (Or.inr (px6_rank_digits_B hdig hq hx hB1 hB2)) i hi

-- ============================================================
-- ПАРЫ-СВИДЕТЕЛИ (классификация по классам; как в leftover_verify.py C2:
-- невырожденные T=6-пары: 54 × 132645, 39 × 154623)
-- ============================================================

/-- Свидетель A1 (классика): (P,NS) = (7,10) — период 142857, ранг-паттерн
цифр = 132645 (q=1, x=4: 2q+1=3<4, 2x=8<9). -/
theorem witness_digits_pattern_10_7 :
    Leftover.Px6Pattern132645 (fun i : ℕ => rankOf (digit 7 10) i) := by
  exact px6_rank_digits_A (NS := 10) (P := 7) (q := 1) (x := 4) witness_digits_10_7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Свидетель B1: (P,NS) = (13,10) — период 076923, ранг-паттерн цифр =
154623 (q=0, x=7: NS+2q+1=11<14, x+q=7<9). -/
theorem witness_digits_pattern_10_13 :
    Leftover.Px6Pattern154623 (fun i : ℕ => rankOf (digit 13 10) i) := by
  exact px6_rank_digits_B (NS := 10) (P := 13) (q := 0) (x := 7) witness_digits_10_13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Свидетель B2: (P,NS) = (13,23) — период [1,17,15,21,5,7] (база > P,
q=1, x=17), ранг-паттерн цифр = 154623 (NS+2q+1=26<34, x+q=18<22). -/
theorem witness_digits_pattern_23_13 :
    Leftover.Px6Pattern154623 (fun i : ℕ => rankOf (digit 13 23) i) := by
  exact px6_rank_digits_B (NS := 23) (P := 13) (q := 1) (x := 17) witness_digits_23_13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Свидетель A2: (P,NS) = (37,11) — период [0,3,2,10,7,8], ранг-паттерн
цифр = 132645 (q=0, x=3: 2q+1=1<3, 2x=6<36). -/
theorem witness_digits_pattern_11_37 :
    Leftover.Px6Pattern132645 (fun i : ℕ => rankOf (digit 37 11) i) := by
  exact px6_rank_digits_A (NS := 11) (P := 37) (q := 0) (x := 3) witness_digits_11_37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- ============================================================
-- РЕЕСТРОВАЯ ЦЕЛЬ Px6RankGoal NS P (∃ rk, согласованной с digit P NS)
-- ============================================================

/-- Реестровая цель (7,10): Px6RankGoal 10 7 — 142857 → 132645. -/
theorem witness_rankgoal_10_7 : Px6RankGoal 10 7 := by
  intro h
  refine ⟨fun i : ℕ => 1 +
    ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 =>
      digit 7 10 (j : ℕ) < digit 7 10 i)).card, ?_, ?_⟩
  · intro i hi
    rfl
  · left
    simpa [rankOf] using witness_digits_pattern_10_7

/-- Реестровая цель (13,10): Px6RankGoal 10 13 — 076923 → 154623. -/
theorem witness_rankgoal_10_13 : Px6RankGoal 10 13 := by
  intro h
  refine ⟨fun i : ℕ => 1 +
    ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 =>
      digit 13 10 (j : ℕ) < digit 13 10 i)).card, ?_, ?_⟩
  · intro i hi
    rfl
  · right
    simpa [rankOf] using witness_digits_pattern_10_13

/-- Реестровая цель (13,23): Px6RankGoal 23 13 — [1,17,15,21,5,7] → 154623. -/
theorem witness_rankgoal_23_13 : Px6RankGoal 23 13 := by
  intro h
  refine ⟨fun i : ℕ => 1 +
    ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 =>
      digit 13 23 (j : ℕ) < digit 13 23 i)).card, ?_, ?_⟩
  · intro i hi
    rfl
  · right
    simpa [rankOf] using witness_digits_pattern_23_13

/-- Реестровая цель (37,11): Px6RankGoal 11 37 — [0,3,2,10,7,8] → 132645. -/
theorem witness_rankgoal_11_37 : Px6RankGoal 11 37 := by
  intro h
  refine ⟨fun i : ℕ => 1 +
    ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 =>
      digit 37 11 (j : ℕ) < digit 37 11 i)).card, ?_, ?_⟩
  · intro i hi
    rfl
  · left
    simpa [rankOf] using witness_digits_pattern_11_37

-- ============================================================
-- §14. ДИХОТОМИЯ КЛАССОВ A/B И ВЫРОЖДЕНИЕ x=2q+1 (Px6-FINAL)
--      (а) x = qa+k ≥ 2q+1 всегда; x = 2q+1 ⟺ (q=0 ∧ P=NS²−NS+1)
--          [вырождение; (б) из задания];
--      (б) невырожденный период: РОВНО один из классов
--          A: 2q+1 < x ∧ 2x < NS−1 (⟹ паттерн 132645) и
--          B: NS+2q+1 < 2x ∧ x+q < NS−1 (⟹ паттерн 154623).
--      Ключевой факт (px6a_gap): для x=qa+k, NS=Pq+a, a²−a+1=Pk,
--      11 ≤ P: 2x ∉ [NS−1, NS+2q+1] — т.е. NS−1 ≤ 2x ⟹ NS+2q+2 ≤ 2x
--      (разбор: 2a+1 ≤ P ⟹ 2x ≤ NS−2; P=2a невозможен; P ≤ 2a−1
--      ⟹ 2k−a ≥ 2 и 2x ≥ NS+2q+2). B2 (x+q < NS−1) выполнено всегда.
--      Доказано численно (python): 1031 пара (P ≤ 2000, NS ≤ 1000):
--      A: 540, B: 476, вырожденных: 15, иных: 0.
-- ============================================================

/-- P простое, 7 < P ⟹ 11 ≤ P. -/
private lemma px6a_P11 {P : ℕ} (hP : Nat.Prime P) (hp7 : 7 < P) : 11 ≤ P := by
  by_contra h
  have hle : P ≤ 10 := by omega
  interval_cases P <;> norm_num at hP

/-- P·k = m невозможно при 11 ≤ P и 1 ≤ m < 11. -/
private lemma px6a_no_small_mul {P k m : ℕ} (hP : 11 ≤ P) (hm1 : 1 ≤ m)
    (hm : m < 11) : ¬ P * k = m := by
  intro h
  by_cases hk : k = 0
  · subst k
    omega
  · have h1 : 1 ≤ k := by omega
    have hle : P ≤ P * k := by
      calc
        P = P * 1 := by rw [mul_one]
        _ ≤ P * k := Nat.mul_le_mul_left P h1
    omega

/-- a·(a−1) + 1 = a² − a + 1 (Nat-субтракция развёрнута). -/
private lemma px6a_sq_sub1 (a : ℕ) (_ha1 : 1 ≤ a) : a * (a - 1) + 1 = a * a - a + 1 := by
  rw [Nat.mul_sub_left_distrib a a 1, mul_one]

/-- Из a²−a+1 = P·k: a² + 1 = P·k + a (форма без Nat-субтракции). -/
private lemma px6a_hk2 {P a k : ℕ} (ha1 : 1 ≤ a) (hk : a * a - a + 1 = P * k) :
    a * a + 1 = P * k + a := by
  have hle : a ≤ a * a := by
    simpa using (Nat.mul_le_mul_left a ha1)
  have hk' : a * (a - 1) + 1 = P * k := by
    calc
      a * (a - 1) + 1 = a * a - a + 1 := px6a_sq_sub1 a ha1
      _ = P * k := hk
  calc
    a * a + 1 = (a * a - a + 1) + a := by omega
    _ = (a * (a - 1) + 1) + a := by rw [px6a_sq_sub1 a ha1]
    _ = P * k + a := by rw [hk']

/-- Пакет (P ≥ 11, 2 ≤ a < P, P | a²−a+1): 1 ≤ k ∧ k ≤ a−2 ∧ 4 ≤ a. -/
private lemma px6a_deg_bundle {P a k : ℕ} (hP : 11 ≤ P) (ha2 : 2 ≤ a) (haP : a < P)
    (hk : a * a - a + 1 = P * k) : 1 ≤ k ∧ k ≤ a - 2 ∧ 4 ≤ a := by
  have ha1 : 1 ≤ a := by omega
  have hk' : a * (a - 1) + 1 = P * k := by
    calc
      a * (a - 1) + 1 = a * a - a + 1 := px6a_sq_sub1 a ha1
      _ = P * k := hk
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    have hpos : 1 ≤ a * a - a + 1 := sq_sub_add_one_pos a
    omega
  have hka1 : k ≤ a - 1 := by
    by_contra h
    have hle : a ≤ k := by omega
    have hPle : a + 1 ≤ P := by omega
    have hm1 : (a + 1) * a ≤ P * a := Nat.mul_le_mul_right a hPle
    have hm2 : P * a ≤ P * k := Nat.mul_le_mul_left P hle
    have hmain : (a + 1) * a ≤ a * (a - 1) + 1 := by
      calc
        (a + 1) * a ≤ P * k := le_trans hm1 hm2
        _ = a * (a - 1) + 1 := hk'.symm
    have hgt : a * (a - 1) + 1 < (a + 1) * a := by
      have hle2 : a ≤ a * a := by
        simpa using (Nat.mul_le_mul_left a ha1)
      calc
        a * (a - 1) + 1 = a * a - a + 1 := px6a_sq_sub1 a ha1
        _ ≤ a * a - a + a := by omega
        _ = a * a := Nat.sub_add_cancel hle2
        _ < a * a + a := by omega
        _ = (a + 1) * a := by ring
    omega
  have hkne : k ≠ a - 1 := by
    intro hk1
    have hp1 : P * (a - 1) = a * (a - 1) + 1 := by
      simpa [hk1] using hk'.symm
    have hmain : (P - a) * (a - 1) = 1 := by
      calc
        (P - a) * (a - 1) = P * (a - 1) - a * (a - 1) := by
          rw [Nat.mul_sub_right_distrib P a (a - 1)]
        _ = (a * (a - 1) + 1) - a * (a - 1) := by rw [hp1]
        _ = 1 := by omega
    have h1 : 1 ≤ P - a := by omega
    have h2 : 1 ≤ a - 1 := by omega
    have hP1 : P - a ≤ 1 := by
      calc
        P - a = (P - a) * 1 := by rw [mul_one]
        _ ≤ (P - a) * (a - 1) := Nat.mul_le_mul_left (P - a) h2
        _ = 1 := hmain
    have hPa1 : P - a = 1 := by omega
    have ha1v : a - 1 = 1 := by
      have : 1 * (a - 1) = 1 := by simpa [hPa1] using hmain
      omega
    omega
  have hka2 : k ≤ a - 2 := by
    by_contra h
    have : a - 1 ≤ k := by omega
    have : k = a - 1 := by omega
    exact hkne this
  have ha4 : 4 ≤ a := by
    by_contra h
    have ha3 : a ≤ 3 := by omega
    have ha : a = 2 ∨ a = 3 := by omega
    rcases ha with h2 | h3
    · subst a
      norm_num at hk
      exact (px6a_no_small_mul (P := P) (k := k) (m := 3) hP (by norm_num) (by norm_num)) hk.symm
    · subst a
      norm_num at hk
      exact (px6a_no_small_mul (P := P) (k := k) (m := 7) hP (by norm_num) (by norm_num)) hk.symm
  exact ⟨hk1, hka2, ha4⟩

/-- x = qa+k ≥ 2q+1 при a ≥ 2, k ≥ 1. -/
private lemma px6a_xge2q1 {q a k : ℕ} (ha2 : 2 ≤ a) (hk1 : 1 ≤ k) :
    2 * q + 1 ≤ q * a + k := by
  have hqa : 2 * q ≤ q * a := by
    calc
      2 * q = q * 2 := by rw [Nat.mul_comm]
      _ ≤ q * a := Nat.mul_le_mul_left q ha2
  omega

/-- КЛЮЧЕВОЕ: x+q < NS−1 выполнено ВСЕГДА (B2-половина класса B). -/
private lemma px6a_xq_lt {NS P q a k : ℕ} (ha2 : 2 ≤ a) (haP : a < P)
    (hka2 : k ≤ a - 2) (hNS : NS = P * q + a) : q * a + k + q < NS - 1 := by
  have h1 : q * a + k + q + 2 ≤ q * (a + 1) + a := by
    have : k + 2 ≤ a := by omega
    calc
      q * a + k + q + 2 = q * (a + 1) + (k + 2) := by ring
      _ ≤ q * (a + 1) + a := by omega
  have h2 : q * (a + 1) + a ≤ P * q + a := by
    have : q * (a + 1) ≤ P * q := by
      calc
        q * (a + 1) ≤ q * P := Nat.mul_le_mul_left q (by omega : a + 1 ≤ P)
        _ = P * q := by rw [Nat.mul_comm]
    omega
  have hle : q * a + k + q + 2 ≤ NS := by
    calc
      q * a + k + q + 2 ≤ q * (a + 1) + a := h1
      _ ≤ P * q + a := h2
      _ = NS := hNS.symm
  omega

/-- (R2-оценка) 2k ≤ a−1 невозможно при P ≤ 2a−1: 2(a²−a+1) = 2Pk ≤
P(a−1) ≤ (2a−1)(a−1) < 2(a²−a+1). -/
private lemma px6a_no_2k_le_a1 {P a k : ℕ} (_ha1 : 1 ≤ a) (hP2 : P ≤ 2 * a - 1)
    (hk : a * (a - 1) + 1 = P * k) (h : 2 * k ≤ a - 1) : False := by
  have hmul1 : 2 * (a * (a - 1) + 1) ≤ P * (a - 1) := by
    calc
      2 * (a * (a - 1) + 1) = 2 * (P * k) := by rw [hk]
      _ = P * (2 * k) := by ring
      _ ≤ P * (a - 1) := Nat.mul_le_mul_left P h
  have hmul2 : P * (a - 1) ≤ (2 * a - 1) * (a - 1) := by
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_right (a - 1) hP2)
  have hmul3 : (2 * a - 1) * (a - 1) ≤ 2 * a * (a - 1) := by
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_right (a - 1) (by omega : 2 * a - 1 ≤ 2 * a))
  have hmain : 2 * (a * (a - 1) + 1) ≤ 2 * a * (a - 1) :=
    le_trans (le_trans hmul1 hmul2) hmul3
  have hEq : 2 * (a * (a - 1) + 1) = 2 * a * (a - 1) + 2 := by
    rw [Nat.mul_add, mul_one, mul_assoc]
  omega

/-- (R2) 2k = a невозможно при P ≤ 2a−2: a·(P+2−2a) = 2, но P+2−2a ≤ 0. -/
private lemma px6a_no_2k_eq_a {P a k : ℕ} (hP : 11 ≤ P) (hP2 : P ≤ 2 * a - 2)
    (hk2 : a * a + 1 = P * k + a) (h : 2 * k = a) : False := by
  have ha : 7 ≤ a := by omega
  have hEq : (a : ℤ) * ((P : ℤ) + 2 - 2 * (a : ℤ)) = 2 := by
    nlinarith [hk2, h]
  have hle : (P : ℤ) + 2 - 2 * (a : ℤ) ≤ 0 := by omega
  nlinarith [hEq, hle, ha]

/-- (R2) 2k = a+1 невозможно при P ≤ 2a−2: (2a−P)(a+1) = 4a−2 < 4(a+1). -/
private lemma px6a_no_2k_eq_a1 {P a k : ℕ} (hP : 11 ≤ P) (hP2 : P ≤ 2 * a - 2)
    (hk2 : a * a + 1 = P * k + a) (h : 2 * k = a + 1) : False := by
  have ha : 7 ≤ a := by omega
  have hEq : ((2 * (a : ℤ)) - P) * ((a : ℤ) + 1) = 4 * (a : ℤ) - 2 := by
    nlinarith [hk2, h]
  have hlt1 : 4 * (a : ℤ) - 2 < 4 * ((a : ℤ) + 1) := by nlinarith
  have hlt : (2 * (a : ℤ) - P) * ((a : ℤ) + 1) < 4 * ((a : ℤ) + 1) := by
    calc
      (2 * (a : ℤ) - P) * ((a : ℤ) + 1) = 4 * (a : ℤ) - 2 := hEq
      _ < 4 * ((a : ℤ) + 1) := hlt1
  have hb : 2 * (a : ℤ) - P < 4 := by
    exact lt_of_mul_lt_mul_right hlt (by omega : 0 ≤ (a : ℤ) + 1)
  have hcases : 2 * (a : ℤ) - P = 2 ∨ 2 * (a : ℤ) - P = 3 := by omega
  rcases hcases with hm2c | hm3c
  · nlinarith [hEq, ha]
  · nlinarith [hEq, ha]

/-- (R2) P = 2a−1 невозможно: (2a−1)(4k−2a+1) = 3, но 2a−1 ≥ 11. -/
private lemma px6a_no_P_eq_2a1 {P a k : ℕ} (hP : 11 ≤ P) (ha1 : 1 ≤ a)
    (hk2 : a * a + 1 = P * k + a) (h : P = 2 * a - 1) : False := by
  have hk2Z : (a : ℤ) * (a : ℤ) + 1 = (P : ℤ) * k + (a : ℤ) := by
    exact_mod_cast hk2
  have hPZ : (P : ℤ) = 2 * (a : ℤ) - 1 := by omega
  have hEq : ((2 * (a : ℤ)) - 1) * (4 * (k : ℤ) - 2 * (a : ℤ) + 1) = 3 := by
    nlinarith [hk2Z, hPZ]
  have hf0 : 0 ≤ 2 * (a : ℤ) - 1 := by omega
  have h11 : 11 ≤ 2 * (a : ℤ) - 1 := by omega
  by_cases ht : 4 * (k : ℤ) - 2 * (a : ℤ) + 1 ≤ 0
  · have hpr : (2 * (a : ℤ) - 1) * (4 * (k : ℤ) - 2 * (a : ℤ) + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hf0 ht
    omega
  · have ht1 : 1 ≤ 4 * (k : ℤ) - 2 * (a : ℤ) + 1 := by omega
    have hpr : 2 * (a : ℤ) - 1 ≤
        (2 * (a : ℤ) - 1) * (4 * (k : ℤ) - 2 * (a : ℤ) + 1) := by
      calc
        2 * (a : ℤ) - 1 = (2 * (a : ℤ) - 1) * 1 := by ring
        _ ≤ (2 * (a : ℤ) - 1) * (4 * (k : ℤ) - 2 * (a : ℤ) + 1) :=
          mul_le_mul_of_nonneg_left ht1 hf0
    omega

/-- (середина) P = 2a невозможно: a·(2k−a+1) = 1, но a ≥ 2. -/
private lemma px6a_no_P_eq_2a {P a k : ℕ} (hP : 11 ≤ P) (hk2 : a * a + 1 = P * k + a)
    (h : P = 2 * a) : False := by
  have ha6 : 6 ≤ a := by omega
  have hEq : (a : ℤ) * (2 * (k : ℤ) - (a : ℤ) + 1) = 1 := by
    nlinarith [hk2, h]
  by_cases ht : 2 * (k : ℤ) - (a : ℤ) + 1 ≤ 0
  · have hpr : (a : ℤ) * (2 * (k : ℤ) - (a : ℤ) + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (a : ℤ)) ht
    omega
  · have ht1 : 1 ≤ 2 * (k : ℤ) - (a : ℤ) + 1 := by omega
    nlinarith [hEq, ht1, ha6]

/-- (R1) 2a+1 ≤ P ⟹ 2x ≤ NS−2 ⟹ 2x < NS−1: 2k(2a+1) ≤ 2Pk =
2(a²−a+1) < (a−1)(2a+1) ⟹ 2k ≤ a−2. -/
private lemma px6a_R1_le {P q a k x NS : ℕ} (hP11 : 11 ≤ P) (ha2 : 2 ≤ a)
    (haP : a < P) (hk : a * a - a + 1 = P * k) (hNS : NS = P * q + a)
    (hx : x = q * a + k) (hR1 : 2 * a + 1 ≤ P) : 2 * x + 2 ≤ NS := by
  rw [hNS, hx]
  have ha1 : 1 ≤ a := by omega
  have hb := px6a_deg_bundle hP11 ha2 haP hk
  have ha4 : 4 ≤ a := hb.2.2
  have hk' : a * (a - 1) + 1 = P * k := by
    calc
      a * (a - 1) + 1 = a * a - a + 1 := px6a_sq_sub1 a ha1
      _ = P * k := hk
  have h2kle : 2 * k ≤ a - 2 := by
    have hA : 2 * (a * (a - 1) + 1) < (a - 1) * (2 * a + 1) := by
      have hb2 : 3 ≤ a - 1 := by omega
      have hEq1 : 2 * (a * (a - 1) + 1) = 2 * a * (a - 1) + 2 := by
        rw [Nat.mul_add, mul_one, mul_assoc]
      have hEq2 : (a - 1) * (2 * a + 1) = 2 * a * (a - 1) + (a - 1) := by
        rw [Nat.mul_add, mul_one]
        congr 1
        ring
      calc
        2 * (a * (a - 1) + 1) = 2 * a * (a - 1) + 2 := hEq1
        _ < 2 * a * (a - 1) + (a - 1) := by omega
        _ = (a - 1) * (2 * a + 1) := hEq2.symm
    have hB : (2 * k) * (2 * a + 1) ≤ 2 * (a * (a - 1) + 1) := by
      calc
        (2 * k) * (2 * a + 1) ≤ (2 * k) * P := Nat.mul_le_mul_left (2 * k) hR1
        _ = 2 * (P * k) := by ring
        _ = 2 * (a * (a - 1) + 1) := by rw [← hk']
    have hC : (2 * k) * (2 * a + 1) < (a - 1) * (2 * a + 1) := lt_of_le_of_lt hB hA
    have hlt : 2 * k < a - 1 := by
      have hC1 : (2 * a + 1) * (2 * k) < (2 * a + 1) * (a - 1) := by
        rw [Nat.mul_comm (2 * k) (2 * a + 1)] at hC
        rw [Nat.mul_comm (a - 1) (2 * a + 1)] at hC
        exact hC
      exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * a + 1)).mp hC1
    omega
  have h1 : 2 * q * a + 2 * k + 2 ≤ 2 * q * a + a := by omega
  have h2 : 2 * q * a + a ≤ P * q + a := by
    have : 2 * q * a ≤ P * q := by
      calc
        2 * q * a = q * (2 * a) := by ring
        _ ≤ q * P := Nat.mul_le_mul_left q (by omega : 2 * a ≤ P)
        _ = P * q := by rw [Nat.mul_comm]
    omega
  have hle : 2 * q * a + 2 * k + 2 ≤ P * q + a := le_trans h1 h2
  have hEq : 2 * (q * a + k) + 2 = 2 * q * a + 2 * k + 2 := by ring
  rw [hEq]
  omega

/-- КЛЮЧЕВАЯ ТЕОРЕМА (запретная зона): NS−1 ≤ 2x ⟹ NS+2q+2 ≤ 2x, т.е.
2x ∉ [NS−1, NS+2q+1]. Разбор: (1) 2a+1 ≤ P: 2x ≤ NS−2 (противоречие);
(2) P = 2a: невозможно; (3) P ≤ 2a−1: P ≠ 2a−1, 2k ∉ {a, a+1}, откуда
2k ≥ a+2 и 2x ≥ NS+2q+2. -/
private lemma px6a_gap {NS P q a k x : ℕ} (hP11 : 11 ≤ P) (ha2 : 2 ≤ a)
    (haP : a < P) (hk : a * a - a + 1 = P * k) (hNS : NS = P * q + a)
    (hx : x = q * a + k) (hmid : NS - 1 ≤ 2 * x) : NS + 2 * q + 2 ≤ 2 * x := by
  have ha1 : 1 ≤ a := by omega
  have hb := px6a_deg_bundle hP11 ha2 haP hk
  have hk1 : 1 ≤ k := hb.1
  have hka2 : k ≤ a - 2 := hb.2.1
  have ha4 : 4 ≤ a := hb.2.2
  have hk' : a * (a - 1) + 1 = P * k := by
    calc
      a * (a - 1) + 1 = a * a - a + 1 := px6a_sq_sub1 a ha1
      _ = P * k := hk
  have hk2 : a * a + 1 = P * k + a := px6a_hk2 ha1 hk
  have hNS2 : 2 ≤ NS := by
    calc
      2 ≤ a := ha2
      _ ≤ NS := by omega
  rcases (by omega : P ≤ 2 * a - 1 ∨ P = 2 * a ∨ 2 * a + 1 ≤ P) with hR2 | hR | hR1
  · -- R2: P ≤ 2a−1
    have hP1 : P = 2 * a - 1 ∨ P ≤ 2 * a - 2 := by omega
    rcases hP1 with hP1 | hP2
    · exfalso
      exact px6a_no_P_eq_2a1 hP11 ha1 hk2 hP1
    · have hP2' : P ≤ 2 * a - 2 := hP2
      have hkge : a ≤ 2 * k := by
        by_contra h
        have hle2 : 2 * k ≤ a - 1 := by omega
        exact px6a_no_2k_le_a1 ha1 (by omega : P ≤ 2 * a - 1) hk' hle2
      have hkne0 : 2 * k ≠ a := by
        intro h
        exact px6a_no_2k_eq_a hP11 hP2' hk2 h
      have hkne1 : 2 * k ≠ a + 1 := by
        intro h
        exact px6a_no_2k_eq_a1 hP11 hP2' hk2 h
      have hkge2 : a + 2 ≤ 2 * k := by omega
      rw [hNS, hx]
      have hle : P * q + 2 * q + a + 2 ≤ 2 * q * a + 2 * k := by
        calc
          P * q + 2 * q + a + 2 ≤ 2 * q * a + a + 2 := by
            have : P * q + 2 * q ≤ 2 * q * a := by
              calc
                P * q + 2 * q = q * (P + 2) := by ring
                _ ≤ q * (2 * a) := Nat.mul_le_mul_left q (by omega : P + 2 ≤ 2 * a)
                _ = 2 * q * a := by ring
            omega
          _ ≤ 2 * q * a + 2 * k := by omega
      have hEq2 : 2 * (q * a + k) = 2 * q * a + 2 * k := by ring
      rw [hEq2]
      omega
  · exfalso
    exact px6a_no_P_eq_2a hP11 hk2 hR
  · -- R1: 2a+1 ≤ P
    have hsmall : 2 * x + 2 ≤ NS := px6a_R1_le hP11 ha2 haP hk hNS hx hR1
    omega

/-- Развёртка ord=6-контекста: a = NS%P, q = NS/P, k = (a²−a+1)/P и
xv NS P = q·a+k, qv NS P = q, 11 ≤ P. -/
private lemma px6a_setup_full (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) :
    ∃ a q k : ℕ, 11 ≤ P ∧ NS = P * q + a ∧ 2 ≤ a ∧ a < P ∧
      a * a - a + 1 = P * k ∧ qv NS P = q ∧ xv NS P = q * a + k := by
  rcases p6_setup NS P hp7 hord with ⟨a, q, hqNS, ha2, hap, hdiv⟩
  rcases hdiv with ⟨k, hk⟩
  have hP11 : 11 ≤ P := px6a_P11 (Fact.out : Nat.Prime P) hp7
  have hP3 : 3 ≤ P := by omega
  have hPpos : 0 < P := by omega
  have ha1 : 1 ≤ a := by omega
  have hrst := p6_rest_full hP3 ha2 hap hqNS hk
  have hqv : qv NS P = q := by
    unfold qv
    exact hrst.2.1
  have hxv : xv NS P = q * a + k := by
    unfold xv
    rw [hrst.1]
    have hsq := p6_sq ha1 hk
    calc
      NS * a / P = (P * q + a) * a / P := by rw [hqNS]
      _ = (P * (q * a) + a * a) / P := by
        congr 1
        calc
          (P * q + a) * a = P * q * a + a * a := by rw [Nat.add_mul]
          _ = P * (q * a) + a * a := by rw [mul_assoc]
      _ = (P * (q * a + k) + (a - 1)) / P := by
        congr 1
        calc
          P * (q * a) + a * a = P * (q * a) + (P * k + (a - 1)) := by rw [hsq]
          _ = (P * (q * a) + P * k) + (a - 1) := by omega
          _ = P * (q * a + k) + (a - 1) := by rw [Nat.mul_add]
      _ = q * a + k := p6_div_eq_of_add hPpos (by omega : a - 1 < P)
  refine ⟨a, q, k, hP11, hqNS, ha2, hap, hk, hqv, hxv⟩

/-- (б) ВЫРОЖДЕНИЕ (theorems.md §IXc, строка 345): при P простом, 7 < P,
ord_NS(P) = 6: x = 2q+1 ⟺ q = 0 ∧ P = NS²−NS+1 (Px6Degeneration). -/
theorem px6_degeneration (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) : Px6Degeneration NS P := by
  rcases px6a_setup_full NS P hp7 hord with ⟨a, q, k, hP11, hqNS, ha2, hap, hk, hqv, hxv⟩
  unfold Px6Degeneration
  rw [hqv, hxv]
  have ha1 : 1 ≤ a := by omega
  have hb := px6a_deg_bundle hP11 ha2 hap hk
  have hk1 : 1 ≤ k := hb.1
  have hka2 : k ≤ a - 2 := hb.2.1
  have ha4 : 4 ≤ a := hb.2.2
  have hge := px6a_xge2q1 (q := q) (a := a) (k := k) ha2 hk1
  constructor
  · intro h
    -- x = 2q+1 ⟹ q = 0: иначе qa ≥ 4q ≥ 2q+2 > 2q+1
    have hq0 : q = 0 := by
      by_contra hq
      have hq1 : 1 ≤ q := by omega
      have hqa : q * a ≥ 4 * q := by
        calc
          q * a ≥ q * 4 := Nat.mul_le_mul_left q ha4
          _ = 4 * q := by rw [Nat.mul_comm]
      omega
    have hk1' : k = 1 := by
      simpa [hq0] using h
    constructor
    · exact hq0
    · have hNS : NS = a := by
        rw [hq0] at hqNS
        simpa using hqNS
      rw [hNS]
      exact (by simpa [hk1'] using hk.symm : P = a * a - a + 1)
  · intro h
    rcases h with ⟨hq0, hP⟩
    have hNS : NS = a := by
      rw [hq0] at hqNS
      simpa using hqNS
    have hP' : P = a * a - a + 1 := by
      rw [hNS] at hP
      exact hP
    have hk1' : k = 1 := by
      have hEq : P * k = P := by
        calc
          P * k = a * a - a + 1 := hk.symm
          _ = P := hP'.symm
      exact mul_left_cancel₀ (by omega : P ≠ 0) (by simpa using hEq)
    simp [hq0, hk1']

/-- x = qa+k ≥ 2q+1 (всегда). -/
theorem px6_xv_ge (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) : 2 * qv NS P + 1 ≤ xv NS P := by
  rcases px6a_setup_full NS P hp7 hord with ⟨a, q, k, hP11, hqNS, ha2, hap, hk, hqv, hxv⟩
  have hb := px6a_deg_bundle hP11 ha2 hap hk
  rw [hqv, hxv]
  exact px6a_xge2q1 (q := q) (a := a) (k := k) ha2 hb.1

/-- (а) ДИХОТОМИЯ ord=6-пар: РОВНО одно из трёх: вырождение
(x = 2q+1; тогда q = 0 ∧ P = NS²−NS+1 — px6_degeneration), класс A
(2q+1 < x ∧ 2x < NS−1; ⟹ паттерн 132645) или класс B
(NS+2q+1 < 2x ∧ x+q < NS−1; ⟹ паттерн 154623). Невырожденные
периоды: A ∨ B (px6a_gap исключает 2x ∈ [NS−1, NS+2q+1]). -/
theorem px6_dichotomy (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) :
    xv NS P = 2 * qv NS P + 1 ∨
      (2 * qv NS P + 1 < xv NS P ∧ 2 * xv NS P < NS - 1) ∨
      (NS + 2 * qv NS P + 1 < 2 * xv NS P ∧ xv NS P + qv NS P < NS - 1) := by
  rcases px6a_setup_full NS P hp7 hord with ⟨a, q, k, hP11, hqNS, ha2, hap, hk, hqv, hxv⟩
  rw [hqv, hxv]
  have hb := px6a_deg_bundle hP11 ha2 hap hk
  have hk1 : 1 ≤ k := hb.1
  have hka2 : k ≤ a - 2 := hb.2.1
  have hge := px6a_xge2q1 (q := q) (a := a) (k := k) ha2 hk1
  by_cases hxeq : q * a + k = 2 * q + 1
  · exact Or.inl hxeq
  · have hxgt : 2 * q + 1 < q * a + k := by omega
    by_cases hA : 2 * (q * a + k) < NS - 1
    · exact Or.inr (Or.inl ⟨hxgt, hA⟩)
    · have hB0 : NS - 1 ≤ 2 * (q * a + k) := by omega
      have hgap := px6a_gap (NS := NS) (P := P) (q := q) (a := a) (k := k)
        (x := q * a + k) hP11 ha2 hap hk hqNS (by rfl) hB0
      have hB1 : NS + 2 * q + 1 < 2 * (q * a + k) := by omega
      have hB2 : q * a + k + q < NS - 1 := px6a_xq_lt ha2 hap hka2 hqNS
      exact Or.inr (Or.inr ⟨hB1, hB2⟩)

/-- Классы A и B несовместны (A ∧ B ⟹ NS+2q+1 < 2x < NS−1). -/
theorem px6_class_A_not_B (NS P : ℕ) :
    ¬ (2 * qv NS P + 1 < xv NS P ∧ 2 * xv NS P < NS - 1 ∧
      NS + 2 * qv NS P + 1 < 2 * xv NS P ∧ xv NS P + qv NS P < NS - 1) := by
  intro h
  rcases h with ⟨h1, h2, h3, h4⟩
  omega

/-- Вырожденный период не в классе A (x = 2q+1 исключает 2q+1 < x). -/
theorem px6_degen_not_A (NS P : ℕ) :
    ¬ (xv NS P = 2 * qv NS P + 1 ∧ 2 * qv NS P + 1 < xv NS P) := by
  intro h
  omega

/-- Вырожденный период не в классе B: x = 2q+1 = 1 (q = 0) ⟹ NS+1 < 2
ложно при 2 ≤ NS. -/
theorem px6_degen_not_B (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) :
    ¬ (xv NS P = 2 * qv NS P + 1 ∧
      NS + 2 * qv NS P + 1 < 2 * xv NS P ∧ xv NS P + qv NS P < NS - 1) := by
  rcases px6a_setup_full NS P hp7 hord with ⟨a, q, k, hP11, hqNS, ha2, hap, hk, hqv, hxv⟩
  intro h
  rcases h with ⟨h1, h2, h3⟩
  have hdeg := (px6_degeneration NS P hp7 hord).mp h1
  rcases hdeg with ⟨hq0v, hP⟩
  have hq0 : q = 0 := by
    rw [hqv] at hq0v
    exact hq0v
  have hx1 : xv NS P = 1 := by
    rw [h1, hq0v]
  rw [hx1, hq0v] at h2
  norm_num at h2
  have hNS : NS = a := by
    rw [hq0] at hqNS
    simpa using hqNS
  have hNS2 : 2 ≤ NS := by
    calc
      2 ≤ a := ha2
      _ = NS := hNS.symm
  omega

/-- Сборка (невырожденный период): РОВНО один из классов A/B —
ранг-паттерн цифр периода = 132645 или 154623 (реестровая цель
Px6RankGoal NS P доказана: px6_rankgoal ниже). -/
theorem px6_rank_dichotomy (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6)
    (hnd : ¬ xv NS P = 2 * qv NS P + 1) :
    (Leftover.Px6Pattern132645 (fun i : ℕ => rankOf (digit P NS) i) ∧
        2 * qv NS P + 1 < xv NS P ∧ 2 * xv NS P < NS - 1) ∨
      (Leftover.Px6Pattern154623 (fun i : ℕ => rankOf (digit P NS) i) ∧
        NS + 2 * qv NS P + 1 < 2 * xv NS P ∧ xv NS P + qv NS P < NS - 1) := by
  have hdig := px6_main NS P hp7 hord
  rcases px6_dichotomy NS P hp7 hord with hd | hA | hB
  · exfalso
    exact hnd hd
  · exact Or.inl ⟨px6_rank_digits_A (NS := NS) (P := P) (q := qv NS P) (x := xv NS P)
      hdig (by rfl) (by rfl) hA.1 hA.2, hA.1, hA.2⟩
  · exact Or.inr ⟨px6_rank_digits_B (NS := NS) (P := P) (q := qv NS P) (x := xv NS P)
      hdig (by rfl) (by rfl) hB.1 hB.2, hB.1, hB.2⟩

/-- Реестровая цель Px6RankGoal NS P (формула + невырожденность ⟹ ранг-паттерн
132645 или 154623) доказана для всех ord=6-пар: период цифр периода (длинное
деление) имеет один из двух зеркальных паттернов (theorems.md §IXc 343–344). -/
theorem px6_rankgoal (NS P : ℕ) [Fact P.Prime] (hp7 : 7 < P)
    (hord : orderOf (NS : ZMod P) = 6) : Px6RankGoal NS P := by
  intro h
  rcases h with ⟨hdig, hnd⟩
  refine ⟨rankOf (digit P NS), ?_, ?_⟩
  · intro i hi
    rfl
  · rcases px6_rank_dichotomy NS P hp7 hord hnd with hA | hB
    · left
      simpa using hA.1
    · right
      simpa using hB.1

end Px6
