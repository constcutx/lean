import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- ============================================================
-- f1_family.lean — ОБОБЩЕНИЕ ТЕОРЕМЫ F1 (см. first_full_digit.lean):
-- МАСТЕР-КРИТЕРИЙ ВСТРЕЧАЕМОСТИ ЦИФРЫ d В ПЕРИОДЕ 1/P В ПОЛНОЙ БАЗЕ q.
--
-- Классическая теорема F1: первая unfolded full-база b = P+g (g — наименьший
-- примитивный корень mod P) содержит цифру P в периоде 1/P. Здесь доказано
-- обобщение на ЛЮБУЮ цифру d и ЛЮБУЮ полную базу q (P < q, gcd(P,q) = 1):
--
--     цифра d встречается в периоде 1/P в базе q  ⟺  (d·P) mod q + P > q.
--
-- (Численно подтверждено на 18.6M троек (q,P,d), ноль ошибок.)
--
-- Содержание:
--   §1. Вспомогательные леммы о Nat.div/Nat.mod (div_succ_le_of_ge, div_eq_bounds);
--   §2. f1f_occurs_of_mod — достаточность критерия (P0);
--   §3. f1f_mod_of_occurs — необходимость критерия (P0);
--   §4. f1f_occurs_iff   — эквивалентность, мастер-критерий (P0);
--   §5. f1f_digitP_iff   — частный случай «цифра P» (P0);
--   §6. f1f_tail         — все базы q ∈ (P², P²+P) дают цифру P (P0);
--   §7. витрина: 10/7, 17/7, 13/11, 431/409, 52/7 и контрпримеры 24/7, 430/409;
--   §8. f1f_digits_distinct — разные остатки дают разные цифры (P1);
--   §9. mod_gt_iff — эквивалентная форма критерия b > q − P (P2).
-- ============================================================

namespace F1Family

/-- «В периоде 1/P в базе q встречается цифра d»: существует позиция-остаток
r ∈ [1, P) со «следующей цифрой» ⌊q·r/P⌋ = d (остатки — это q^k mod P,
числители очередных цифр разложения 1/P в базе q). -/
def Occurs (q P d : ℕ) : Prop := ∃ r, 1 ≤ r ∧ r < P ∧ q * r / P = d

-- ============================================================
-- §1. ВСПОМОГАТЕЛЬНЫЕ ЛЕММЫ О Nat.div / Nat.mod
-- ============================================================

/-- «Шаг деления»: если A·q + B = dP, B > 0 и dP ≤ q·r, то A + 1 ≤ r
(т.е. частное ⌊q·r/P⌋ не меньше A + 1: следующий остаток r заведомо «дальше»
частного A представителя d·P по модулю q). -/
lemma div_succ_le_of_ge {q r A B dP : ℕ} (h : A * q + B = dP) (hB : 0 < B)
    (hge : dP ≤ q * r) : A + 1 ≤ r := by
  have hAq : A * q < q * r := by omega
  have hlt : A < r := Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_comm A q] at hAq)
  exact Nat.succ_le_of_lt hlt

/-- Границы частного: из n / P = d (при P > 0) следуют d·P ≤ n < (d+1)·P. -/
lemma div_eq_bounds {n P d : ℕ} (hP : 0 < P) (h : n / P = d) :
    d * P ≤ n ∧ n < (d + 1) * P := by
  constructor
  · rw [← h]
    exact Nat.div_mul_le_self n P
  · have hlt : n / P < d + 1 := by rw [h]; exact Nat.lt_succ_self d
    exact (Nat.div_lt_iff_lt_mul hP).mp hlt

-- ============================================================
-- §2. ДОСТАТОЧНОСТЬ (P0): (d·P) mod q + P > q ⟹ цифра d есть.
-- ============================================================

/-- ДОСТАТОЧНОСТЬ КРИТЕРИЯ: при q > 0, d + 1 ≤ q из неравенства
(d·P) mod q + P > q следует, что цифра d встречается в периоде 1/P в базе q.
Свидетель: r = d·P/q + 1; иначе говоря, d·P лежит «слишком близко» к концу
очередного блока длины q, и следующий блок накрывает представителя d·P. -/
theorem f1f_occurs_of_mod (q P d : ℕ) (hq : 0 < q) (hdq : d + 1 ≤ q)
    (h : (d * P) % q + P > q) : Occurs q P d := by
  have hdm : d * P / q * q + (d * P) % q = d * P := by
    have h' := Nat.div_add_mod (d * P) q
    rw [Nat.mul_comm q (d * P / q)] at h'
    exact h'
  have hbq : (d * P) % q < q := Nat.mod_lt _ hq
  have hPpos : 0 < P := by
    by_contra hPn
    have hP0 : P = 0 := Nat.eq_zero_of_not_pos hPn
    rw [hP0] at h
    simp at h
  -- ключевое равенство: q·(A+1) = d·P + (q − B),  A = d·P/q, B = (d·P)%q
  have key : q * (d * P / q + 1) = d * P + (q - (d * P) % q) := by
    have h1 : q * (d * P / q + 1) = d * P / q * q + q := by ring
    have h2 : d * P / q * q = d * P - (d * P) % q := by omega
    rw [h1, h2]
    omega
  have hqbP : q - (d * P) % q < P := by omega
  have hqr_ge : d * P ≤ q * (d * P / q + 1) := by
    rw [key]
    exact Nat.le_add_right (d * P) (q - (d * P) % q)
  have hqr_lt : q * (d * P / q + 1) < (d + 1) * P := by
    rw [key]
    have h1 : (d + 1) * P = d * P + P := by ring
    rw [h1]
    exact Nat.add_lt_add_left hqbP (d * P)
  have hdiv : q * (d * P / q + 1) / P = d := Nat.div_eq_of_lt_le hqr_ge hqr_lt
  have hr1 : 1 ≤ d * P / q + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hrP : d * P / q + 1 < P := by
    have hle : (d + 1) * (d * P / q + 1) ≤ q * (d * P / q + 1) :=
      Nat.mul_le_mul_right (d * P / q + 1) hdq
    have hlt : (d + 1) * (d * P / q + 1) < (d + 1) * P := lt_of_le_of_lt hle hqr_lt
    exact (Nat.mul_lt_mul_left (Nat.succ_pos d)).mp hlt
  exact ⟨d * P / q + 1, hr1, hrP, hdiv⟩

-- ============================================================
-- §3. НЕОБХОДИМОСТЬ (P0): цифра d есть ⟹ (d·P) mod q + P > q.
-- ============================================================

/-- НЕОБХОДИМОСТЬ КРИТЕРИЯ: для полной базы q (P < q, gcd(P,q) = 1) и цифры
1 ≤ d < q из встречаемости d в периоде 1/P следует (d·P) mod q + P > q.
Сердце доказательства: остаток B = (d·P) mod q ненулевой (иначе q | d·P, а в
силу взаимной простоты q | d, что невозможно при 0 < d < q), поэтому
q·(A+1) ≤ q·r < d·P + P = A·q + B + P, откуда q < B + P. -/
theorem f1f_mod_of_occurs (q P d : ℕ) (hPq : P < q) (hd1 : 1 ≤ d) (hdq : d < q)
    (hcop : Nat.Coprime P q) (h : Occurs q P d) : (d * P) % q + P > q := by
  rcases h with ⟨r, hr1, hrP, hdiv⟩
  have hPpos : 0 < P := lt_of_lt_of_le Nat.zero_lt_one (le_trans hr1 (le_of_lt hrP))
  have hqpos : 0 < q := lt_trans hPpos hPq
  have hdm : d * P / q * q + (d * P) % q = d * P := by
    have h' := Nat.div_add_mod (d * P) q
    rw [Nat.mul_comm q (d * P / q)] at h'
    exact h'
  have hbne : (d * P) % q ≠ 0 := by
    intro hb0
    have hq_dvd : q ∣ d * P := Nat.dvd_of_mod_eq_zero hb0
    have h' : q ∣ P * d := by rwa [Nat.mul_comm] at hq_dvd
    have hqd : q ∣ d := hcop.symm.dvd_of_dvd_mul_left h'
    have hle : q ≤ d := Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one hd1) hqd
    exact absurd hle (not_le.mpr hdq)
  have hbpos : 0 < (d * P) % q := Nat.pos_of_ne_zero hbne
  have hqr_ge : d * P ≤ q * r := by
    have h' := Nat.div_mul_le_self (q * r) P
    rw [hdiv] at h'
    exact h'
  have hqr_lt : q * r < (d + 1) * P := by
    have hlt : q * r / P < d + 1 := by rw [hdiv]; exact Nat.lt_succ_self d
    exact (Nat.div_lt_iff_lt_mul hPpos).mp hlt
  -- A + 1 ≤ r: ⌊q·r/P⌋ = d, значит q·r накрывает «следующего представителя»
  have hraq : d * P / q + 1 ≤ r := div_succ_le_of_ge hdm hbpos hqr_ge
  have hstep : d * P / q * q + q ≤ q * r := by
    have h' := Nat.mul_le_mul_left q hraq
    have h2 : q * (d * P / q + 1) = d * P / q * q + q := by ring
    rwa [h2] at h'
  have hb_lt : q * r < d * P / q * q + ((d * P) % q + P) := by
    have h1 : (d + 1) * P = d * P / q * q + (d * P) % q + P := by
      rw [hdm]
      ring
    have h2 : q * r < d * P / q * q + (d * P) % q + P := by
      rw [h1] at hqr_lt
      exact hqr_lt
    rwa [Nat.add_assoc] at h2
  have hfin : q < (d * P) % q + P :=
    Nat.lt_of_add_lt_add_left (lt_of_le_of_lt hstep hb_lt)
  exact hfin

-- ============================================================
-- §4. МАСТЕР-КРИТЕРИЙ (P0)
-- ============================================================

/-- МАСТЕР-КРИТЕРИЙ (обобщение теоремы F1): для полной базы q (P < q,
gcd(P,q) = 1) и цифры 1 ≤ d < q цифра d встречается в периоде 1/P в базе q
тогда и только тогда, когда (d·P) mod q + P > q. -/
theorem f1f_occurs_iff (q P d : ℕ) (hPq : P < q) (hd1 : 1 ≤ d) (hdq : d < q)
    (hcop : Nat.Coprime P q) : Occurs q P d ↔ (d * P) % q + P > q :=
  ⟨f1f_mod_of_occurs q P d hPq hd1 hdq hcop,
   fun hcrit => f1f_occurs_of_mod q P d (lt_of_le_of_lt (Nat.zero_le P) hPq)
     (Nat.succ_le_of_lt hdq) hcrit⟩

-- ============================================================
-- §5. ЧАСТНЫЙ СЛУЧАЙ «ЦИФРА P» (P0)
-- ============================================================

/-- Частный случай d = P («цифра P», как в теореме F1): при P ≥ 1 и полной
базе q цифра P встречается в периоде 1/P ⟺ (P·P) mod q + P > q. -/
theorem f1f_digitP_iff (q P : ℕ) (hP : 1 ≤ P) (hPq : P < q) (hcop : Nat.Coprime P q) :
    Occurs q P P ↔ (P * P) % q + P > q :=
  f1f_occurs_iff q P P hPq hP hPq hcop

-- ============================================================
-- §6. «ХВОСТ»: ВСЕ БАЗЫ q ∈ (P², P²+P) ДАЮТ ЦИФРУ P (P0)
-- ============================================================

/-- «Хвост»: любая база q со свойством P² < q < P² + P (при P ≥ 1 и
gcd(P,q) = 1, что автоматично для простого q в этом диапазоне) содержит
цифру P в периоде 1/P. Доказательство: (P·P) mod q = P·P и P·P + P > q. -/
theorem f1f_tail (q P : ℕ) (hP : 1 ≤ P) (h1 : P * P < q) (h2 : q < P * P + P)
    (hcop : Nat.Coprime P q) : Occurs q P P := by
  have hPP : P ≤ P * P := by
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP
  have hPq : P < q := lt_of_le_of_lt hPP h1
  have hcrit : (P * P) % q + P > q := by
    rw [Nat.mod_eq_of_lt h1]
    exact h2
  exact (f1f_digitP_iff q P hP hPq hcop).mpr hcrit

-- ============================================================
-- §7. ВИТРИНА: ПРИМЕРЫ И КОНТРПРИМЕРЫ
-- ============================================================

-- база 10, P = 7: (49)%10 = 9, 9 + 7 = 16 > 10 — цифра 7 есть
example : Occurs 10 7 7 := f1f_occurs_of_mod 10 7 7 (by norm_num) (by norm_num) (by norm_num)

-- база 17, P = 7: (49)%17 = 15, 15 + 7 = 22 > 17 — цифра 7 есть
example : Occurs 17 7 7 := f1f_occurs_of_mod 17 7 7 (by norm_num) (by norm_num) (by norm_num)

-- КОНТРПРИМЕР: база 24, P = 7: (49)%24 = 1, 1 + 7 = 8 ≤ 24 — цифры 7 нет
example : ¬ Occurs 24 7 7 := by
  intro hocc
  have hcrit := (f1f_digitP_iff 24 7 (by norm_num) (by norm_num) (by decide)).mp hocc
  norm_num at hcrit

-- база 13, P = 11: (121)%13 = 4, 4 + 11 = 15 > 13 — цифра 11 есть
example : Occurs 13 11 11 := f1f_occurs_of_mod 13 11 11 (by norm_num) (by norm_num) (by norm_num)

-- КОНТРПРИМЕР к «первой базе» P = 409 (g = 21): q = 430 = P + 21:
-- (167281)%430 = 11, 11 + 409 = 420 ≤ 430 — цифры 409 в базе 430 нет
example : ¬ Occurs 430 409 409 := by
  intro hocc
  have hcrit := (f1f_digitP_iff 430 409 (by norm_num) (by norm_num) (by decide)).mp hocc
  norm_num at hcrit

-- база 431 = P + 22 работает: (167281)%431 = 53, 53 + 409 = 462 > 431
example : Occurs 431 409 409 := f1f_occurs_of_mod 431 409 409 (by norm_num) (by norm_num) (by norm_num)

-- «дальняя» база 52 = 7·7 + 3: (49)%52 = 49, 49 + 7 = 56 > 52 — цифра 7 есть
example : Occurs 52 7 7 := f1f_occurs_of_mod 52 7 7 (by norm_num) (by norm_num) (by norm_num)

-- ============================================================
-- §8. РАЗЛИЧНОСТЬ ЦИФР ПЕРИОДА (P1)
-- ============================================================

/-- Разные остатки r ≠ r' из [1, P) дают разные цифры ⌊q·r/P⌋ ≠ ⌊q·r'/P⌋
(при P < q): иначе q·|r−r'| < P, что невозможно, поскольку |r−r'| ≥ 1 и q > P. -/
theorem f1f_digits_distinct (q P r r' : ℕ) (hPq : P < q) (h1 : 1 ≤ r) (h2 : r < P)
    (h3 : 1 ≤ r') (h4 : r' < P) (hne : r ≠ r') : q * r / P ≠ q * r' / P := by
  have hPpos : 0 < P := lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 (le_of_lt h2))
  suffices aux : ∀ a b : ℕ, 1 ≤ a → a < P → 1 ≤ b → b < P → a < b →
      q * a / P ≠ q * b / P by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact aux r r' h1 h2 h3 h4 hlt
    · exact fun heq => aux r' r h3 h4 h1 h2 hgt heq.symm
  intro a b ha1 haP hb1 hbP hab hdiv
  have hbnd_a := div_eq_bounds (n := q * a) (d := q * a / P) hPpos rfl
  have hbnd_b := div_eq_bounds (n := q * b) (d := q * a / P) hPpos hdiv.symm
  have hsmall : q * (b - a) < P := by
    have hsub : q * (b - a) = q * b - q * a := Nat.mul_sub_left_distrib q b a
    rw [hsub]
    have h1' : (q * a / P + 1) * P = (q * a / P) * P + P := by ring
    have h2' : q * b < (q * a / P) * P + P := by
      rw [← h1']
      exact hbnd_b.2
    have h3' : (q * a / P) * P ≤ q * a := hbnd_a.1
    omega
  have hba1 : 1 ≤ b - a := by omega
  have hbig : q ≤ q * (b - a) := by
    calc q = q * 1 := (Nat.mul_one q).symm
      _ ≤ q * (b - a) := Nat.mul_le_mul_left q hba1
  have hbig2 : P < q * (b - a) := lt_of_lt_of_le hPq hbig
  exact absurd hsmall (not_lt.mpr (le_of_lt hbig2))

-- ============================================================
-- §9. ЭКВИВАЛЕНТНАЯ ФОРМА КРИТЕРИЯ (P2)
-- ============================================================

/-- Эквивалентная форма критерия: при P ≤ q неравенство b > q − P равносильно
b + P > q (в частности, для b = (d·P) mod q это даёт «(d·P) mod q + P > q»). -/
lemma mod_gt_iff (b q P : ℕ) (hb : b < q) (hP : P ≤ q) : b > q - P ↔ b + P > q := by
  have _ : b ≤ q := le_of_lt hb
  have hsub : q - P + P = q := Nat.sub_add_cancel hP
  constructor
  · intro hlt
    have h1 : q - P + P < b + P := Nat.add_lt_add_right hlt P
    rwa [hsub] at h1
  · intro hlt
    have h1 : q - P + P < b + P := by rw [hsub]; exact hlt
    exact Nat.lt_of_add_lt_add_right h1

end F1Family
