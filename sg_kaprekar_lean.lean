import Mathlib

-- ============================================================
-- sg_kaprekar_lean.lean — Софи-Жермен-пары для примитивных корней
-- (theorems.md §VII) и Kaprekar-характеризация (theorems.md разд. II, Теорема 5).
--
-- Статус в реестре theorems.md §XI (08.09.2026): «НЕ формализованы (пока): ...
-- пары Софи-Жермен, ... , Kaprekar (Т.5)».
-- Этот файл: кирпичи + формулировки-цели (def Prop) + численные свидетели.
-- namespace SGKaprekar; rc = 0; 0 sorry / axiom / admit / unsafe.
--
-- ЦИТАТЫ ФОРМУЛИРОВОК (theorems.md):
-- ── Раздел VII «ПАРЫ "СОФИ-ЖЕРМЕН ДЛЯ ПРИМИТИВНЫХ КОРНЕЙ"»:
--   «Определение. Пара (P, Q=2P−1): оба простые, ord_P(b)=P−1 (P full),
--    ord_Q(b)=P−1 (Q 2-й рептенд с периодом P−1).»
--   «Критерий (Ч, все найденные пары). PQ | b^{(P−1)/2} + 1
--    (b^{(P−1)/2}≡−1 mod P и Q). Из него: (b/P) = −1, (b/Q) = +1.»
--   «2-адическая характеризация b=2 (Д). Для пар b=2: 2^{(Q−1)/4} ≡ −1 (mod Q)
--    (ибо (Q−1)/4 = (P−1)/2) ⟹ 2 — НЕ биквадратичный вычет mod Q ⟹ Q НЕ
--    представим как a²+64b′² (критерий Гаусса: 2 биквадрат ⟺ Q=a²+64b′²);
--    при этом Q = a²+16b′² (Q ≡ 9 mod 16), P = a²+4b′².»
-- ── Раздел II, Теорема 5 (Kaprekar-характеризация) (Ч):
--   «C — число Капрекара (половинный сплит C² = A|B, A+B=C) ⟺ P | C−1 ⟺
--    b^{P−1} ≡ 1+P (mod P²) ⟺ частное Ферма q_P(b) ≡ 1 (mod P) (слабое Вифериха).
--    Base 10, P≤233: только P=7. (Общая теория: Iannucci JIS 3 (2000).)»
-- ── prime_classes.md: «Sophie Germain | 2p+1 | safe primes; ord∈{1,2,q,2q}».
--
-- ЧТО ДОКАЗАНО (кирпичи, rc=0):
--   SG-часть (ZMod p, p простое; все «−1»-утверждения выводятся из порядка):
--   • sg_pow_half_neg_one: ord(x) = n чётно ⟹ x^(n/2) = −1  (2-адическая лемма);
--   • sg_full_pow_half_neg_one: полный порядок ⟹ b^((p−1)/2) ≡ −1 (mod p);
--   • sg_ls_neg_one_of_full: full ⟹ (b/p) = −1  (символ Лежандра);
--   • sg_ls_one_of_half:  порядок (p−1)/2 ⟹ (b/p) = +1;
--   • sg_pair_two_quarter: пара b=2 (Q = 2P−1, ord_Q(2) = P−1) ⟹ 2^((Q−1)/4) = −1
--     в ZMod Q — ядро «2-адической характеризации» §VII;
--   • sg_no_fourth_pow:  x^e = −1 при p−1 = 4e ⟹ x не биквадратичный вычет;
--   • sg_classical_order_dvd: классика 2p+1: ord_q(b) | q−1 = 2p (Ферма);
--   Kaprekar (чистая ℕ-арифметика, C·P + 1 = b^T):
--   • kp_dvd_of_split / kp_split_of_dvd / kp_iff_dvd: сплит A|B (A+B=C)
--     ⟺ P | C−1;
--   • kp_dvd_iff_modEq: P | C−1 ⟺ b^{P−1} ≡ P+1 (mod P²)  (пункт (iii) Т.5);
--   Свидетели: пара (7,13) base 10 (ord_7(10)=ord_13(10)=6, 91 | 10³+1,
--   (10/7)=−1, (10/13)=+1); Kaprekar 142857 (7·142857+1 = 10⁶, сплит 20408|122449).
--
-- ЦЕЛИ (def Prop, без доказательств — комментарий с планом):
--   • sg_criterion_target: PQ | b^((P−1)/2) + 1 для пар (в реестре (Ч));
--   • sg_legendre_target:  (b/P) = −1 и (b/Q) = +1 (выводимо из порядков
--     кирпичами sg_ls_neg_one_of_full / sg_ls_one_of_half + Q−1 = 2(P−1));
--   • sg_biquad_target: b=2-пары ⟹ 2 не биквадрат mod Q (доказуемо:
--     sg_pair_two_quarter + sg_no_fourth_pow);
--   • sg_rep_target:  формы Q = a²+16b′², P = a²+4b′² и НЕ-Q = a²+64b′²
--     (теория Гаусса о биквадратичных вычетах и суммы двух квадратов;
--     mathlib: SumTwoSquares — большой отдельный проект);
--   • kp_theorem5_target: полная Т.5 (включая частное Ферма q_P(b) ≡ 1 mod P);
--   • kp_142857_unique_target: base 10, P ≤ 233 ⟹ Kaprekar-циклическое ТОЛЬКО
--     при P = 7 (нужны: критерий Т.5 + перебор простых ≤ 233 в Lean).
-- ============================================================

noncomputable section

namespace SGKaprekar

-- Инстансы простоты для числовых свидетелей (используются в формулировках теорем ниже).
instance sg_fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance sg_fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

-- ============================================================
-- 0. ОПРЕДЕЛЕНИЯ (формулировки теорем реестра)
-- ============================================================

/-- Классическое простое Софи-Жермен: p простое и 2p+1 простое (prime_classes.md). -/
def IsSophieGermain (p : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime (2 * p + 1)

/-- «Пара Софи-Жермен для примитивных корней» (theorems.md §VII):
P и Q = 2P−1 простые (здесь Q+1 = 2P), ord_P(b) = P−1 (P full),
ord_Q(b) = P−1 = (Q−1)/2 (Q — 2-й рептенд). -/
def IsSGPair (b P Q : ℕ) : Prop :=
  Nat.Prime P ∧ Nat.Prime Q ∧ 3 ≤ P ∧ Q + 1 = 2 * P ∧ Nat.Coprime b P ∧ Nat.Coprime b Q ∧
    orderOf (b : ZMod P) = P - 1 ∧ orderOf (b : ZMod Q) = P - 1

/-- Циклическое число: P·C + 1 = b^T  (C = (b^T − 1)/P; cyclic_basic.lean: p·C+1 = 10^T). -/
def CyclicNumber (P b T C : ℕ) : Prop := P * C + 1 = b ^ T

/-- Число Капрекара с половинным сплитом C² = A|B при позиции T: C² = A·b^T + B,
0 ≤ B < b^T и A + B = C (theorems.md §II Т.5: «половинный сплит C² = A|B, A+B=C»). -/
def KaprekarSplit (b T C : ℕ) : Prop :=
  ∃ A B : ℕ, C ^ 2 = A * b ^ T + B ∧ B < b ^ T ∧ A + B = C

-- ============================================================
-- 1. SG-КИРПИЧИ (доказано)
-- ============================================================

/-- В ZMod p (p ≠ 2 простое): 1 ≠ −1. -/
lemma sg_one_ne_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (1 : ZMod p) ≠ -1 := by
  intro h
  have hz1 : (1 : ZMod p) + (1 : ZMod p) = 0 := by
    have hc := congrArg (fun z : ZMod p => z + (1 : ZMod p)) h
    calc
      (1 : ZMod p) + (1 : ZMod p) = (-1 : ZMod p) + (1 : ZMod p) := hc
      _ = 0 := by ring
  have h2z : (2 : ZMod p) = 0 := by
    have hnum : (2 : ZMod p) = (1 : ZMod p) + (1 : ZMod p) := by norm_num
    rw [hnum, hz1]
  have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  rcases ((Nat.dvd_prime (p := 2) (m := p) (by decide : Nat.Prime 2)).mp hpd) with hp1 | hp2
  · exact (Nat.Prime.ne_one (Fact.out)) hp1
  · exact hp hp2

/-- (1 : ZMod p) ≠ 0 для простого p (мост: OfNat-цифра = Nat.cast-цифра). -/
lemma sg_one_zmod_ne_zero {p : ℕ} [Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  intro h
  have hz : ((1 : ℕ) : ZMod p) = 0 := by simpa using h
  have hpd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp hz
  exact (Nat.Prime.ne_one (Fact.out)) (Nat.dvd_one.mp hpd)

/-- (2 : ZMod p) ≠ 0 для p ≠ 2 (нужно как гипотеза x ≠ 0 для x = 2). -/
lemma sg_two_zmod_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hpd
  have hge : 2 ≤ p := Nat.Prime.two_le (Fact.out)
  exact hp (le_antisymm hle hge)

/-- Из взаимной простоты: (b : ZMod p) ≠ 0 при p ≥ 2. -/
lemma sg_zmod_natCast_ne_zero {p b : ℕ} [Fact p.Prime] (hp2 : 2 ≤ p)
    (hcop : Nat.Coprime b p) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hpd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hz
  have hpdg : p ∣ Nat.gcd b p := Nat.dvd_gcd hpd (dvd_refl p)
  have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hcop] using hpdg)
  omega

/-- Для нечётного p: p/2 = (p−1)/2 (пол целого деления). -/
lemma sg_odd_div_two (p : ℕ) (hp : Odd p) : p / 2 = (p - 1) / 2 := by
  rcases hp with ⟨k, hk⟩
  rw [hk]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub]
  have h1 : (2 * k + 1) / 2 = k := by
    calc
      (2 * k + 1) / 2 = (1 + 2 * k) / 2 := by rw [Nat.add_comm]
      _ = 1 / 2 + k := Nat.add_mul_div_left 1 k (y := 2) (by decide : 0 < 2)
      _ = k := by norm_num
  have h2 : (2 * k) / 2 = k := Nat.mul_div_right k (m := 2) (by decide : 0 < 2)
  exact h1.trans h2.symm

/-- 2-АДИЧЕСКАЯ ЛЕММА (ядро §VII (Д)): если ord(x) = n и n чётно, то
x^(n/2) = −1 в ZMod p. Доказательство: (x^(n/2))² = x^n = 1 ⟹ x^(n/2) = ±1
(поле); ≠ 1, т.к. иначе порядок делил бы n/2 < n. -/
theorem sg_pow_half_neg_one {p n : ℕ} [Fact p.Prime] {x : ZMod p} (hx0 : x ≠ 0)
    (hn2 : 2 ∣ n) (hord : orderOf x = n) : x ^ (n / 2) = -1 := by
  have hxn : x ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one x
  let y : ZMod p := x ^ (n / 2)
  have hy2 : y ^ 2 = 1 := by
    dsimp [y]
    calc
      (x ^ (n / 2)) ^ 2 = x ^ ((n / 2) * 2) := by exact (pow_mul x (n / 2) 2).symm
      _ = x ^ n := by rw [Nat.div_mul_cancel hn2]
      _ = 1 := hxn
  have hy_cases : y = 1 ∨ y = -1 := by
    have hfac : (y - 1) * (y + 1) = 0 := by
      calc
        (y - 1) * (y + 1) = y ^ 2 - 1 := by ring
        _ = 0 := by rw [hy2]; norm_num
    rcases (mul_eq_zero.mp hfac) with h1 | h2
    · left
      exact sub_eq_zero.mp h1
    · right
      simpa using (add_eq_zero_iff_eq_neg.mp h2)
  have hy_ne1 : y ≠ 1 := by
    intro hy1
    have hdvd1 : orderOf x ∣ n / 2 :=
      (orderOf_dvd_iff_pow_eq_one (x := x)).mpr (by simpa [y] using hy1)
    rw [hord] at hdvd1
    have hnpos : 0 < n := by
      have hfin : IsOfFinOrder x := by
        rw [isOfFinOrder_iff_pow_eq_one]
        refine ⟨p - 1, ?_, ZMod.pow_card_sub_one_eq_one hx0⟩
        have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out)
        omega
      have hpos : 0 < orderOf x := hfin.orderOf_pos
      rwa [hord] at hpos
    have hqpos : 0 < n / 2 := by
      have hdecomp : n = 2 * (n / 2) := by
        rw [Nat.mul_comm]
        exact (Nat.div_mul_cancel hn2).symm
      have hgt : 0 < 2 * (n / 2) := by simpa [← hdecomp] using hnpos
      omega
    have hle : n ≤ n / 2 := Nat.le_of_dvd hqpos hdvd1
    exact (not_lt_of_ge hle) (Nat.div_lt_self hnpos (by decide : 1 < 2))
  rcases hy_cases with hy1 | hyneg
  · exact False.elim (hy_ne1 hy1)
  · exact hyneg

/-- Полный рептенд (ord = p−1, p ≠ 2): b^((p−1)/2) = −1 в ZMod p. -/
theorem sg_full_pow_half_neg_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hp : p ≠ 2)
    (hx0 : x ≠ 0) (hord : orderOf x = p - 1) : x ^ ((p - 1) / 2) = -1 := by
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out) hp
  rcases hpodd with ⟨k, hk⟩
  have h2 : 2 ∣ p - 1 := by
    refine ⟨k, ?_⟩
    rw [hk]
    omega
  exact sg_pow_half_neg_one (p := p) (n := p - 1) hx0 h2 hord

/-- Полный рептенд ⟹ символ Лежандра (b/p) = −1 (критерий §VII, часть (b/P); ср.
12jj: full ⟹ 10 не квадрат; здесь прямо через критерий Эйлера legendreSym.eq_pow). -/
theorem sg_ls_neg_one_of_full {p b : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hb0 : (b : ZMod p) ≠ 0)
    (hord : orderOf (b : ZMod p) = p - 1) : legendreSym p (b : ℤ) = -1 := by
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out) hp
  have hpow : (b : ZMod p) ^ ((p - 1) / 2) = -1 :=
    sg_full_pow_half_neg_one (p := p) (x := (b : ZMod p)) hp hb0 hord
  have hpar : p / 2 = (p - 1) / 2 := sg_odd_div_two p hpodd
  have hcast : ((b : ℤ) : ZMod p) = (b : ZMod p) := by simp
  have hc := legendreSym.eq_pow p (b : ℤ)
  have hcz : ((legendreSym p (b : ℤ)) : ZMod p) = -1 := by
    calc
      ((legendreSym p (b : ℤ)) : ZMod p) = ((b : ℤ) : ZMod p) ^ (p / 2) := hc
      _ = (b : ZMod p) ^ (p / 2) := by rw [hcast]
      _ = (b : ZMod p) ^ ((p - 1) / 2) := by rw [hpar]
      _ = -1 := hpow
  have hb0z : ((b : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    apply hb0
    exact_mod_cast hz
  rcases (legendreSym.eq_one_or_neg_one p hb0z) with hl1 | hlneg
  · have h1m : (1 : ZMod p) = -1 := by simpa [hl1] using hcz
    exact False.elim ((sg_one_ne_neg_one hp) h1m)
  · exact hlneg

/-- 2-й рептенд (ord = (p−1)/2, p ≠ 2): символ Лежандра (b/p) = +1
(критерий §VII, часть (b/Q) = +1: b^((Q−1)/2) = b^{ord} = 1 ⟹ Эйлер). -/
theorem sg_ls_one_of_half {p b : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hb0 : (b : ZMod p) ≠ 0)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : legendreSym p (b : ℤ) = 1 := by
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out) hp
  have hpar : p / 2 = (p - 1) / 2 := sg_odd_div_two p hpodd
  have hpow : (b : ZMod p) ^ (p / 2) = 1 := by
    rw [hpar]
    rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod p)
  have hcast : ((b : ℤ) : ZMod p) = (b : ZMod p) := by simp
  have hc := legendreSym.eq_pow p (b : ℤ)
  have hcz : ((legendreSym p (b : ℤ)) : ZMod p) = 1 := by
    calc
      ((legendreSym p (b : ℤ)) : ZMod p) = ((b : ℤ) : ZMod p) ^ (p / 2) := hc
      _ = (b : ZMod p) ^ (p / 2) := by rw [hcast]
      _ = 1 := hpow
  have hb0z : ((b : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    apply hb0
    exact_mod_cast hz
  rcases (legendreSym.eq_one_or_neg_one p hb0z) with hl1 | hlneg
  · exact hl1
  · have h1m : (-1 : ZMod p) = 1 := by simpa [hlneg] using hcz
    exact False.elim ((sg_one_ne_neg_one hp) h1m.symm)

/-- P ≠ 2 для пары: ord_Q(2) = P−1 = 1 дало бы 2 ≡ 1 (mod Q), т.е. Q | 1 —
противоречие с простотой Q. -/
lemma sg_pair_P_ne_two {P Q : ℕ} [Fact Q.Prime] (hord : orderOf (2 : ZMod Q) = P - 1) :
    P ≠ 2 := by
  intro hP2
  have h1 : orderOf (2 : ZMod Q) = 1 := by
    simpa [hP2] using hord
  have he1 : (2 : ZMod Q) = 1 := orderOf_eq_one_iff.mp h1
  have h10 : (1 : ZMod Q) = 0 := by
    have hsub := congrArg (fun z : ZMod Q => z - (1 : ZMod Q)) he1
    norm_num at hsub
  have hz : ((1 : ℕ) : ZMod Q) = 0 := by simpa using h10
  have hpd : Q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 Q).mp hz
  exact (Nat.Prime.ne_one (Fact.out)) (Nat.dvd_one.mp hpd)

/-- (Q−1)/4 = (P−1)/2 при Q = 2P−1, P = 2k+1: тождество показателей §VII
(«ибо (Q−1)/4 = (P−1)/2»). -/
lemma sg_quarter_half (P Q k : ℕ) (hP : P = 2 * k + 1) (hQ : Q + 1 = 2 * P) :
    (Q - 1) / 4 = (P - 1) / 2 := by
  have hQk : Q = 4 * k + 1 := by omega
  have hQm : Q - 1 = 4 * k := by rw [hQk]; omega
  have hPm : P - 1 = 2 * k := by omega
  rw [hQm, hPm]
  calc
    (4 * k) / 4 = k := Nat.mul_div_right k (m := 4) (by decide : 0 < 4)
    _ = (2 * k) / 2 := (Nat.mul_div_right k (m := 2) (by decide : 0 < 2)).symm

/-- §VII, b=2 «2-адическая характеризация (Д)»: для пары b=2 (Q = 2P−1,
ord_Q(2) = P−1) выполнено 2^((Q−1)/4) = −1 в ZMod Q. -/
theorem sg_pair_two_quarter {P Q : ℕ} [Fact P.Prime] [Fact Q.Prime]
    (hQ : Q + 1 = 2 * P) (hord : orderOf (2 : ZMod Q) = P - 1) :
    (2 : ZMod Q) ^ ((Q - 1) / 4) = -1 := by
  have hP2 : P ≠ 2 := sg_pair_P_ne_two (P := P) (Q := Q) hord
  have hpodd : Odd P := Nat.Prime.odd_of_ne_two (Fact.out) hP2
  rcases hpodd with ⟨k, hPk⟩
  have hExp : (Q - 1) / 4 = (P - 1) / 2 := sg_quarter_half P Q k hPk hQ
  have hn2 : 2 ∣ P - 1 := by
    refine ⟨k, ?_⟩
    rw [hPk]
    omega
  have hQge3 : 3 ≤ Q := by
    have hPge2 : 2 ≤ P := Nat.Prime.two_le (Fact.out)
    omega
  have h2ne : (2 : ZMod Q) ≠ 0 := by
    intro hz
    have hpd : Q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Q).mp hz
    have hle : Q ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hpd
    omega
  have hpow : (2 : ZMod Q) ^ ((P - 1) / 2) = -1 :=
    sg_pow_half_neg_one (p := Q) (n := P - 1) h2ne hn2 hord
  rw [hExp]
  exact hpow

/-- Если x^e = −1 и p−1 = 4e, то x НЕ является биквадратичным вычетом mod p:
y⁴ = x дало бы 1 = y^{4e} = y^{p−1} (Ферма) при y ≠ 0 и 0 при y = 0 — противоречие
с −1 (ср. §VII). -/
theorem sg_no_fourth_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x : ZMod p} (e : ℕ)
    (he : p - 1 = 4 * e) (hneg : x ^ e = -1) : ¬ ∃ y : ZMod p, y ^ 4 = x := by
  have hp1 : 0 < p - 1 := by
    have hpge3 : 3 ≤ p := by
      have hpge2 : 2 ≤ p := Nat.Prime.two_le (Fact.out)
      omega
    omega
  intro h
  rcases h with ⟨y, hy⟩
  have hpow : (y ^ 4) ^ e = y ^ (4 * e) := by exact (pow_mul y 4 e).symm
  have heq : (y ^ 4) ^ e = y ^ (p - 1) := by
    rw [hpow]
    rw [← he]
  have hxeq : (y ^ 4) ^ e = x ^ e := by rw [hy]
  have h1 : y ^ (p - 1) = -1 := by
    rw [← heq]
    rw [hxeq]
    exact hneg
  by_cases hy0 : y = 0
  · rw [hy0] at h1
    rw [zero_pow (ne_of_gt hp1)] at h1
    -- 0 = −1 ⟹ 1 = 0: противоречие (поле нетривиально)
    have h01 : (1 : ZMod p) = 0 := by
      simpa using congrArg (fun z : ZMod p => z + 1) h1
    exact sg_one_zmod_ne_zero h01
  · have hfer := ZMod.pow_card_sub_one_eq_one hy0
    rw [hfer] at h1
    exact sg_one_ne_neg_one hp h1

/-- §VII, b=2: для пары (ord_Q(2) = P−1, Q+1 = 2P) число 2 — НЕ биквадратичный
вычет mod Q (из sg_pair_two_quarter + sg_no_fourth_pow; e = (P−1)/2, Q−1 = 4e). -/
theorem sg_pair_two_not_biquad {P Q : ℕ} [Fact P.Prime] [Fact Q.Prime]
    (hQ : Q + 1 = 2 * P) (hord : orderOf (2 : ZMod Q) = P - 1) :
    ¬ ∃ y : ZMod Q, y ^ 4 = (2 : ZMod Q) := by
  have hP2 : P ≠ 2 := sg_pair_P_ne_two (P := P) (Q := Q) hord
  have hpodd : Odd P := Nat.Prime.odd_of_ne_two (Fact.out) hP2
  rcases hpodd with ⟨k, hPk⟩
  have hn2 : 2 ∣ P - 1 := by
    refine ⟨k, ?_⟩
    rw [hPk]
    omega
  have hQne2 : Q ≠ 2 := by
    have hQge3 : 3 ≤ Q := by
      have hPge2 : 2 ≤ P := Nat.Prime.two_le (Fact.out)
      omega
    intro hq2
    omega
  have h2ne : (2 : ZMod Q) ≠ 0 := sg_two_zmod_ne_zero hQne2
  have hneg : (2 : ZMod Q) ^ ((P - 1) / 2) = -1 :=
    sg_pow_half_neg_one (p := Q) (n := P - 1) h2ne hn2 hord
  have h4e : Q - 1 = 4 * ((P - 1) / 2) := by
    have hQm : Q - 1 = 2 * (P - 1) := by omega
    have hm : 4 * ((P - 1) / 2) = 2 * (P - 1) := by
      have hdecomp : P - 1 = 2 * ((P - 1) / 2) := by
        rw [Nat.mul_comm]
        exact (Nat.div_mul_cancel hn2).symm
      calc
        4 * ((P - 1) / 2) = 2 * (2 * ((P - 1) / 2)) := by ring
        _ = 2 * (P - 1) := by rw [← hdecomp]
    rw [hQm]
    exact hm.symm
  exact sg_no_fourth_pow (p := Q) hQne2 ((P - 1) / 2) h4e hneg

/-- Классический случай (prime_classes.md: «Sophie Germain | 2p+1 | safe primes»):
q = 2p+1 простое, gcd(b,q)=1 ⟹ ord_q(b) | 2p (= q−1; делители 2p при p простом
суть {1,2,p,2p}). Здесь доказано деление на q−1 (Ферма). -/
theorem sg_classical_order_dvd (b p q : ℕ) [Fact q.Prime] (hq : q = 2 * p + 1)
    (hb0 : (b : ZMod q) ≠ 0) : orderOf (b : ZMod q) ∣ 2 * p := by
  have hfer := ZMod.pow_card_sub_one_eq_one hb0
  have hdvd : orderOf (b : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfer
  have hq1 : q - 1 = 2 * p := by rw [hq]; omega
  rwa [hq1] at hdvd

-- ============================================================
-- 2. KAPREKAR (theorems.md §II, Теорема 5) — доказано (кирпичи)
-- ============================================================

/-- Сплит ⟹ P | C−1: из C² = A·b^T+B и A+B = C (b^T = PC+1) сокращаем C > 0:
C² = A·P·C + C ⟹ C = A·P + 1 ⟹ P | C−1. -/
theorem kp_dvd_of_split {P b T C A B : ℕ} (hC1 : 1 ≤ C) (hCyc : P * C + 1 = b ^ T)
    (hsq : C ^ 2 = A * b ^ T + B) (hAB : A + B = C) : P ∣ C - 1 := by
  have hCpos : 0 < C := by omega
  have hmain : C ^ 2 = A * P * C + C := by
    calc
      C ^ 2 = A * (P * C + 1) + B := by rw [hCyc]; exact hsq
      _ = A * P * C + (A + B) := by ring
      _ = A * P * C + C := by rw [hAB]
  have hm : C * C = C * (A * P + 1) := by
    rw [pow_two] at hmain
    calc
      C * C = A * P * C + C := hmain
      _ = C * (A * P + 1) := by ring
  have hcancel : C = A * P + 1 := Nat.mul_left_cancel (n := C) (m := C) (k := A * P + 1) hCpos hm
  exact ⟨A, by rw [Nat.mul_comm]; omega⟩

/-- P | C−1 ⟹ сплит: A = (C−1)/P, B = C−A: A·P = C−1 ⟹
C² = A·(PC+1) + (C−A) (проверяется в ℤ кольцом), 0 ≤ B < b^T, A+B = C. -/
theorem kp_split_of_dvd {P b T C : ℕ} (hP : 1 ≤ P) (hCyc : P * C + 1 = b ^ T)
    (hC1 : 1 ≤ C) (hdvd : P ∣ C - 1) : KaprekarSplit b T C := by
  let A := (C - 1) / P
  let B := C - A
  have hA_le : A ≤ C := by
    dsimp [A]
    have h1 : (C - 1) / P ≤ C - 1 := Nat.div_le_self (C - 1) P
    omega
  have hAP : A * P = C - 1 := by
    dsimp [A]
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have hsq : C ^ 2 = A * b ^ T + B := by
    dsimp [B]
    have hz : ((C ^ 2 : ℕ) : ℤ) = ((A * b ^ T + (C - A) : ℕ) : ℤ) := by
      have hAPz : (A : ℤ) * (P : ℤ) = (C : ℤ) - 1 := by
        have h := congrArg (fun z : ℕ => (z : ℤ)) hAP
        rw [Nat.cast_mul, Int.ofNat_sub hC1] at h
        exact h
      have hCycZ : (P : ℤ) * (C : ℤ) + 1 = (b : ℤ) ^ T := by exact_mod_cast hCyc
      calc
        ((C ^ 2 : ℕ) : ℤ) = (C : ℤ) ^ 2 := by simp
        _ = (A : ℤ) * (b : ℤ) ^ T + ((C : ℤ) - (A : ℤ)) := by
          rw [← hCycZ]
          have hx : (A : ℤ) * ((P : ℤ) * (C : ℤ) + 1) + ((C : ℤ) - (A : ℤ))
              = ((A : ℤ) * (P : ℤ)) * (C : ℤ) + (C : ℤ) := by ring
          rw [hx, hAPz]
          ring
        _ = ((A * b ^ T + (C - A) : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.ofNat_sub hA_le]
    exact_mod_cast hz
  have hBl : B < b ^ T := by
    dsimp [B]
    have hcl : C ≤ P * C := by
      simpa [Nat.mul_comm] using (Nat.mul_le_mul_left C hP)
    have hclt : C < P * C + 1 := by omega
    have hbt : C < b ^ T := by rw [← hCyc]; exact hclt
    have hBle : C - A ≤ C := Nat.sub_le C A
    omega
  have hab : A + B = C := by
    dsimp [B]
    exact Nat.add_sub_of_le hA_le
  exact ⟨A, B, hsq, hBl, hab⟩

/-- Капрекар-характеризация (главный кирпич Т.5): сплит C² = A|B (A+B=C,
B < b^T) ⟺ P | C−1. -/
theorem kp_iff_dvd {P b T C : ℕ} (hP : 1 ≤ P) (hCyc : P * C + 1 = b ^ T)
    (hC1 : 1 ≤ C) : KaprekarSplit b T C ↔ P ∣ C - 1 := by
  constructor
  · intro h
    rcases h with ⟨A, B, hsq, hBl, hAB⟩
    exact kp_dvd_of_split (P := P) (b := b) (T := T) (C := C) (A := A) (B := B) hC1 hCyc hsq hAB
  · exact kp_split_of_dvd hP hCyc hC1

/-- (ii) ⟺ (iii) из Т.5: P | C−1 ⟺ b^{P−1} ≡ P+1 (mod P²). Модулярная алгебра:
C ≡ 1 (mod P) ⟺ P·C ≡ P (mod P²) (умножение/сокращение на P) ⟺ прибавление 1. -/
theorem kp_dvd_iff_modEq {P b C : ℕ} (hP : 2 ≤ P) (hC1 : 1 ≤ C)
    (hCyc : P * C + 1 = b ^ (P - 1)) : P ∣ C - 1 ↔ b ^ (P - 1) ≡ P + 1 [MOD P ^ 2] := by
  constructor
  · intro hdvd
    have hcm : C ≡ 1 [MOD P] := (Nat.modEq_iff_dvd' hC1).mpr hdvd |>.symm
    have h1 : P * C ≡ P * 1 [MOD P * P] := Nat.ModEq.mul_left' P hcm
    have h1' : P * C ≡ P [MOD P ^ 2] := by simpa [pow_two] using h1
    have h2 : P * C + 1 ≡ P + 1 [MOD P ^ 2] := h1'.add (Nat.ModEq.refl 1)
    simpa [hCyc.symm] using h2
  · intro hcong
    have h0 : P * C + 1 ≡ P + 1 [MOD P ^ 2] := by simpa [hCyc.symm] using hcong
    have h1 : P * C ≡ P [MOD P ^ 2] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h0
    have hP0 : P ≠ 0 := by omega
    have hc' : P * C ≡ P * 1 [MOD P * P] := by simpa [pow_two] using h1
    have hcm : C ≡ 1 [MOD P] := Nat.ModEq.mul_left_cancel' (a := C) (b := 1) (c := P) (m := P) hP0 hc'
    exact (Nat.modEq_iff_dvd' hC1).mp hcm.symm

-- ============================================================
-- 3. СВИДЕТЕЛИ (численные; норм-паттерн x_alt_master_cn.lean)
-- ============================================================

/-- orderOf (b : ZMod p) = N по проверке степеней: b^N = 1 и ни одна собственная
степень d | N, d < N не равна 1 (копия x_alt_master_cn.orderOf_zmod_eq_of_pow). -/
lemma sg_orderOf_zmod_eq_of_pow {p b N : ℕ} (hN : N ≠ 0)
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

/-- 10 mod 7 = 3 первообразный корень: 10⁶ = 1, 10¹,10²,10³ ≠ 1 (mod 7). -/
lemma sg_hord10_7 : orderOf (10 : ZMod 7) = 6 := by
  refine sg_orderOf_zmod_eq_of_pow (p := 7) (b := 10) (N := 6) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- 10 mod 13: 10⁶ = 1 (1000 ≡ −1: 10³ = −1), 10¹,10²,10³ ≠ 1 (mod 13). -/
lemma sg_hord10_13 : orderOf (10 : ZMod 13) = 6 := by
  refine sg_orderOf_zmod_eq_of_pow (p := 13) (b := 10) (N := 6) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- Пара (P, Q) = (7, 13), b = 10: 13 + 1 = 2·7 и оба порядка = 6 = P−1. -/
theorem sg_wit_pair10_13 : IsSGPair 10 7 13 := by
  unfold IsSGPair
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · simpa using sg_hord10_7
  · simpa using sg_hord10_13

/-- Критерий §VII для пары (7,13), b = 10: PQ = 91 делит 10^3 + 1 = 1001. -/
theorem sg_wit10_13_criterion : 7 * 13 ∣ 10 ^ ((7 - 1) / 2) + 1 := by
  norm_num

theorem sg_wit10_pow7 : (10 : ZMod 7) ^ ((7 - 1) / 2) = -1 := by
  have h6 : (7 - 1) / 2 = 3 := by norm_num
  rw [h6]
  decide

/-- 10³ ≡ −1 по модулю 13 — вторая половина критерия §VII: b^{(P−1)/2} ≡ −1 (mod Q),
показатель берётся с P = 7: (P−1)/2 = 3 (Q = 13 — 2-й рептенд: ord_13(10) = 6). -/
theorem sg_wit10_pow13 : (10 : ZMod 13) ^ ((7 - 1) / 2) = -1 := by
  have h3 : (7 - 1) / 2 = 3 := by norm_num
  rw [h3]
  exact sg_pow_half_neg_one (p := 13) (n := 6) (by decide) (by decide : 2 ∣ 6) sg_hord10_13

/-- (10/7) = −1 для полного рептенда 7 (критерий §VII, часть (b/P)). -/
theorem sg_wit_ls7_ten : legendreSym 7 (10 : ℤ) = -1 := by
  exact sg_ls_neg_one_of_full (p := 7) (b := 10) (by decide) (by decide) sg_hord10_7

/-- (10/13) = +1 для 2-го рептенда 13 (критерий §VII, часть (b/Q) = +1). -/
theorem sg_wit_ls13_ten : legendreSym 13 (10 : ℤ) = 1 := by
  have hord : orderOf (10 : ZMod 13) = (13 - 1) / 2 := by
    rw [show (13 - 1) / 2 = 6 by norm_num]
    exact sg_hord10_13
  exact sg_ls_one_of_half (p := 13) (b := 10) (by decide) (by decide) hord
/-- Капрекар 142857: C = (10⁶−1)/7, 7·C + 1 = 10⁶. -/
theorem kp_wit_142857_cyc : 7 * 142857 + 1 = 10 ^ 6 := by norm_num

/-- 7 | 142857 − 1 (слабое Вифериха b^{P−1} ≡ 1+P, т.е. частное Ферма q_7(10) ≡ 1). -/
theorem kp_wit_142857_dvd : 7 ∣ 142857 - 1 := by norm_num

/-- 142857 — число Капрекара: 142857² = 20408·10⁶ + 122449, 20408+122449 = 142857. -/
theorem kp_wit_142857_split : KaprekarSplit 10 6 142857 := by
  unfold KaprekarSplit
  refine ⟨20408, 122449, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

/-- 142857 — Капрекарово ЧЕРЕЗ критерий (kp_split_of_dvd): 7 | C−1. -/
theorem kp_wit_142857_via_criterion : KaprekarSplit 10 6 142857 := by
  exact kp_split_of_dvd (P := 7) (b := 10) (T := 6) (C := 142857) (by norm_num)
    kp_wit_142857_cyc (by norm_num) kp_wit_142857_dvd

/-- Согласованность: b^{P−1} = 10⁶ ≡ 1+7 (mod 49): 10⁶ − 8 = 999992 = 49·20408. -/
theorem kp_wit_142857_modEq : 10 ^ 6 ≡ 7 + 1 [MOD 7 ^ 2] := by
  norm_num

-- ============================================================
-- 4. ЦЕЛИ-ТЕОРЕМЫ (формулировки реестра; def Prop — без доказательств)
-- ============================================================

/-- §VII «Критерий» (реестр: (Ч)): PQ | b^((P−1)/2) + 1 для пар Софи-Жермен-типа.
ПЛАН: из ord_P(b) = P−1 (full) и ord_Q(b) = P−1, Q = 2P−1 обе конгруэнции
b^((P−1)/2) ≡ −1 (mod P) и (mod Q) даются кирпичом sg_pow_half_neg_one
(в ZMod P и ZMod Q); остаётся перевести ZMod-равенства в делимости P | b^e+1,
Q | b^e+1 (через ZMod.val / mod) и сшить P·Q | · через взаимную простоту
Nat.Coprime P Q (различные простые) — лемма вида Nat.Coprime.mul_dvd_of_dvd_of_dvd. -/
def sg_criterion_target (b P Q : ℕ) : Prop :=
  IsSGPair b P Q → P * Q ∣ b ^ ((P - 1) / 2) + 1

/-- §VII «Из него: (b/P) = −1, (b/Q) = +1».
ПЛАН: (b/P) = −1 — это sg_ls_neg_one_of_full (уже доказано, кирпич);
(b/Q) = +1 — sg_ls_one_of_half: из Q+1 = 2P и P ≥ 3 (простое) имеем
(Q−1)/2 = P−1 (показатели: 2(P−1) = Q−1), т.е. ord_Q(b) = (Q−1)/2.
Осталась сборка (арифметика показателей + Nat.Coprime-факты из def). -/
def sg_legendre_target (b P Q : ℕ) [Fact P.Prime] [Fact Q.Prime] : Prop :=
  IsSGPair b P Q → legendreSym P (b : ℤ) = -1 ∧ legendreSym Q (b : ℤ) = 1

/-- §VII, b=2: «2 — НЕ биквадратичный вычет mod Q».
ПЛАН: из IsSGPair 2 P Q: ord_Q(2) = P−1, Q+1 = 2P, Q ≠ 2 (иначе ord=1⟹2=1);
P ≥ 3 ⟹ P нечётно ⟹ 2 | P−1. sg_pair_two_quarter (уже доказан) ⟹
2^((P−1)/2) = −1, и Q−1 = 2(P−1) = 4·((P−1)/2) — гипотезы sg_no_fourth_pow
(уже доказан). Сборка тривиальна; def ниже фиксирует цель. -/
def sg_biquad_target (P Q : ℕ) : Prop :=
  IsSGPair 2 P Q → ¬ ∃ y : ZMod Q, y ^ 4 = (2 : ZMod Q)

/-- §VII, b=2 (представления): «Q = a²+16b′² (Q ≡ 9 mod 16), P = a²+4b′²; при этом
Q НЕ представим как a²+64b′² (критерий Гаусса: 2 биквадрат mod Q ⟺ Q = a²+64b′²)».
ПЛАН: отдельный большой проект на теории Гаусса о биквадратичных вычетах
(биквадратичный закон взаимности) и теоремах о суммах двух квадратов
(mathlib: NumberTheory.SumTwoSquares; представление Q = a²+16b² связывается с
разложением простого Q ≡ 1 mod 4 в Z[i], вхождение 2 в Q−1 и 2-примарную часть).
Из sg_biquad_target + эквивалентности «2 биквадрат ⟺ Q = a²+64b′²» (Гаусс). -/
def sg_rep_target (P Q : ℕ) : Prop :=
  IsSGPair 2 P Q → ∃ a b : ℕ, Q = a ^ 2 + 16 * (b ^ 2) ∧ P = a ^ 2 + 4 * (b ^ 2) ∧
    ¬ ∃ c d : ℕ, Q = c ^ 2 + 64 * (d ^ 2)

/-- §II Теорема 5 (Kaprekar-характеризация), полная (реестр: (Ч)).
Доказанные кирпичи: kp_iff_dvd ((i) ⟺ (ii)) и kp_dvd_iff_modEq ((ii) ⟺ (iii)).
ПЛАН: (iv) q_P(b) ≡ 1 (mod P) — то же, что (ii): при full-reptend
C = (b^{P−1}−1)/P = q_P(b) (частное Ферма), т.е. P | C−1 ⟺ q ≡ 1; гипотеза
P·C+1 = b^{P−1} следует из малой теоремы Ферма b^{P−1} ≡ 1 (mod P)
(gcd(b,P)=1; sg_classical_order_dvd/orderOf_dvd_iff_pow_eq_one дают делимость),
C = (b^{P−1}−1)/P — целое (Nat.mul_div_cancel'). Осталась сборка. -/
def kp_theorem5_target (P b : ℕ) : Prop :=
  Nat.Prime P → Nat.Coprime b P → orderOf (b : ZMod P) = P - 1 →
    let C := (b ^ (P - 1) - 1) / P
    KaprekarSplit b (P - 1) C ↔ P ∣ C - 1

/-- Т.5, base 10: «P ≤ 233: только P = 7» (142857 — единственное Капрекарово
циклическое число base 10 с P ≤ 233).
ПЛАН: перебор простых P ≤ 233 (norm_num/native_decide-свидетели для каждого P:
ord_P(10) = P−1 проверяется helper-ом sg_orderOf_zmod_eq_of_pow, критерий
kp_iff_dvd + kp_dvd_iff_modEq сводит к q_P(10) ≡ 1 (mod P) — для P ≠ 7
вычисляется norm_num, что q ≢ 1); комбинаторный шаг — перечисление списка
простых 2..233 (Nat.primes-машинерия или interval_cases-перебор). -/
def kp_142857_unique_target : Prop :=
  ∀ P : ℕ, Nat.Prime P → P ≤ 233 → orderOf (10 : ZMod P) = P - 1 →
    let C := (10 ^ (P - 1) - 1) / P
    KaprekarSplit 10 (P - 1) C → P = 7

-- ============================================================
-- 4b. КРИТЕРИЙ (Ч) §VII — ДОКАЗАНО (sg_criterion_core / sg_criterion /
--     sg_criterion_sg); свидетели через общую теорему
-- ============================================================

/-- Вспомогательное: из x^n = 1 и n ≠ 0 следует x ≠ 0 в ZMod p (иначе
0 = 0^n = 1 — противоречие 1 ≠ 0). Позволяет вывести b ≢ 0 (mod p) из
ord_p(b) = p−1 ≥ 1 БЕЗ отдельной гипотезы взаимной простоты. -/
lemma sg_ne_zero_of_pow_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} {n : ℕ}
    (hxn : x ^ n = 1) (hn : n ≠ 0) : x ≠ 0 := by
  intro hx0
  have h : (0 : ZMod p) ^ n = 1 := by simpa [hx0] using hxn
  have h0 : (0 : ZMod p) ^ n = 0 := zero_pow hn
  have h10 : (1 : ZMod p) = 0 := by
    calc
      (1 : ZMod p) = (0 : ZMod p) ^ n := h.symm
      _ = 0 := h0
  exact sg_one_zmod_ne_zero h10

/-- Мост ZMod → ℕ-делимость: (b : ZMod p)^e = −1 ⟹ p ∣ b^e + 1
((b^e+1 : ℕ) = 0 в ZMod p ⟺ p ∣ b^e+1 — ZMod.natCast_eq_zero_iff). -/
lemma sg_zmod_neg_one_dvd {p b e : ℕ} [Fact p.Prime]
    (hpow : (b : ZMod p) ^ e = -1) : p ∣ b ^ e + 1 := by
  have hsum : (b : ZMod p) ^ e + (1 : ZMod p) = 0 := by
    rw [hpow]
    ring
  have hz : ((b ^ e + 1 : ℕ) : ZMod p) = 0 := by
    exact_mod_cast hsum
  exact (ZMod.natCast_eq_zero_iff (b ^ e + 1) p).mp hz

/-- Ядро критерия §VII (Ч): P, Q простые, Q+1 = 2P (т.е. Q = 2P−1), 3 ≤ P,
ord_P(b) = P−1, ord_Q(b) = P−1 ⟹ P·Q | b^((P−1)/2) + 1.
Шаги: (1) P ≥ 3 ⟹ P нечётно (простое) ⟹ 2 | P−1; из порядка выводим
b ≢ 0 (mod P), b ≢ 0 (mod Q) (sg_ne_zero_of_pow_eq_one: иначе 0 = 0^{P−1} = 1);
(2) sg_pow_half_neg_one даёт b^((P−1)/2) = −1 в ZMod P и в ZMod Q;
(3) мост sg_zmod_neg_one_dvd даёт P | b^e+1 и Q | b^e+1 (e = (P−1)/2);
(4) Q = 2P−1 > P ⟹ P ≠ Q ⟹ Nat.Coprime P Q (различные простые) ⟹
P·Q | b^e+1 (Nat.Coprime.mul_dvd_of_dvd_of_dvd). -/
theorem sg_criterion_core (P Q b : ℕ) (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hQeq : Q + 1 = 2 * P) (hP3 : 3 ≤ P)
    (hordP : orderOf (b : ZMod P) = P - 1)
    (hordQ : orderOf (b : ZMod Q) = P - 1) :
    P * Q ∣ b ^ ((P - 1) / 2) + 1 := by
  have hPne2 : P ≠ 2 := by
    intro hP2
    omega
  have hPfact : Fact (Nat.Prime P) := ⟨hP⟩
  have hQfact : Fact (Nat.Prime Q) := ⟨hQ⟩
  have hPodd : Odd P := Nat.Prime.odd_of_ne_two (Fact.out) hPne2
  have h2dvd : 2 ∣ P - 1 := by
    rcases hPodd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  have hxPn : (b : ZMod P) ^ (P - 1) = 1 := by
    simpa [hordP] using (pow_orderOf_eq_one (b : ZMod P))
  have hxQn : (b : ZMod Q) ^ (P - 1) = 1 := by
    simpa [hordQ] using (pow_orderOf_eq_one (b : ZMod Q))
  have hbP0 : (b : ZMod P) ≠ 0 :=
    sg_ne_zero_of_pow_eq_one (p := P) (x := (b : ZMod P)) (n := P - 1) hxPn (by omega)
  have hbQ0 : (b : ZMod Q) ≠ 0 :=
    sg_ne_zero_of_pow_eq_one (p := Q) (x := (b : ZMod Q)) (n := P - 1) hxQn (by omega)
  have hpowP : (b : ZMod P) ^ ((P - 1) / 2) = -1 :=
    sg_pow_half_neg_one (p := P) (n := P - 1) hbP0 h2dvd hordP
  have hpowQ : (b : ZMod Q) ^ ((P - 1) / 2) = -1 :=
    sg_pow_half_neg_one (p := Q) (n := P - 1) hbQ0 h2dvd hordQ
  have hdvdP : P ∣ b ^ ((P - 1) / 2) + 1 :=
    sg_zmod_neg_one_dvd (p := P) (b := b) (e := (P - 1) / 2) hpowP
  have hdvdQ : Q ∣ b ^ ((P - 1) / 2) + 1 :=
    sg_zmod_neg_one_dvd (p := Q) (b := b) (e := (P - 1) / 2) hpowQ
  have hPQne : P ≠ Q := by
    intro hPQ
    have hQge2 : 2 ≤ Q := Nat.Prime.two_le hQ
    omega
  have hcop : Nat.Coprime P Q := (Nat.coprime_primes hP hQ).mpr hPQne
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdvdP hdvdQ

/-- §VII Критерий (Ч), Nat-формулировка: P, Q = 2P−1 простые, 3 ≤ P,
ord_P(b) = P−1, ord_Q(b) = P−1 ⟹ P·Q | b^((P−1)/2) + 1. -/
theorem sg_criterion (P Q b : ℕ) (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hQeq : Q = 2 * P - 1) (hP3 : 3 ≤ P)
    (hordP : orderOf (b : ZMod P) = P - 1)
    (hordQ : orderOf (b : ZMod Q) = P - 1) :
    P * Q ∣ b ^ ((P - 1) / 2) + 1 := by
  exact sg_criterion_core P Q b hP hQ (by omega) hP3 hordP hordQ

/-- §VII Критерий (Ч), в терминах IsSGPair: каждая пара Софи-Жермен-типа
(b, P, Q) удовлетворяет критерию PQ | b^((P−1)/2) + 1. -/
theorem sg_criterion_sg (b P Q : ℕ) (hSG : IsSGPair b P Q) :
    P * Q ∣ b ^ ((P - 1) / 2) + 1 := by
  unfold IsSGPair at hSG
  rcases hSG with ⟨hP, hQ, hP3, hQeq, hbP, hbQ, hordP, hordQ⟩
  exact sg_criterion_core P Q b hP hQ hQeq hP3 hordP hordQ

/-- Свидетель (10, 7, 13) через ОБЩИЙ критерий: из sg_wit_pair10_13 получаем
7·13 = 91 | 10^3 + 1 = 1001 (ранее — только norm_num-проверкой). -/
theorem sg_wit10_13_via_criterion : 7 * 13 ∣ 10 ^ ((7 - 1) / 2) + 1 := by
  exact sg_criterion_sg 10 7 13 sg_wit_pair10_13

/-- Тот же свидетель через Nat-формулировку sg_criterion (порядки sg_hord10_7/13
подаются как ord = P−1 = 6). -/
theorem sg_wit10_13_via_nat : 7 * 13 ∣ 10 ^ ((7 - 1) / 2) + 1 := by
  exact sg_criterion 7 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sg_hord10_7 sg_hord10_13

end SGKaprekar

-- ============================================================
-- ИТОГ
-- Доказано (rc=0): sg_one_ne_neg_one, sg_two_zmod_ne_zero, sg_zmod_natCast_ne_zero,
--   sg_odd_div_two, sg_pow_half_neg_one (2-адическая −1-лемма), sg_full_pow_half_neg_one,
--   sg_ls_neg_one_of_full, sg_ls_one_of_half, sg_quarter_half, sg_pair_two_quarter,
--   sg_no_fourth_pow, sg_pair_two_not_biquad, sg_classical_order_dvd,
--   kp_dvd_of_split, kp_split_of_dvd, kp_iff_dvd, kp_dvd_iff_modEq,
--   КРИТЕРИЙ §VII (Ч): sg_ne_zero_of_pow_eq_one, sg_zmod_neg_one_dvd,
--   sg_criterion_core, sg_criterion (Nat-формулировка: Q = 2P−1),
--   sg_criterion_sg (в терминах IsSGPair) — PQ | b^((P−1)/2) + 1;
--   свидетели: sg_hord10_7/13, sg_wit_pair10_13, sg_wit10_13_criterion,
--   sg_wit10_13_via_criterion, sg_wit10_13_via_nat (91 | 1001 через общую теорему),
--   sg_wit10_pow7/13, sg_wit_ls7_ten, sg_wit_ls13_ten, kp_wit_142857_*.
-- Цели (def Prop): sg_criterion_target (РЕАЛИЗОВАН: sg_criterion_sg),
--   sg_legendre_target, sg_biquad_target, sg_rep_target, kp_theorem5_target,
--   kp_142857_unique_target.
-- mathlib-поиск: готового «SophieGermain»/«Kaprekar» в mathlib нет (grep по
--   Mathlib/*: только порядок/Лежандр-инфраструктура, используемая здесь).
-- ============================================================
