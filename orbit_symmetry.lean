import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-!
# orbit_symmetry.lean — Теоремы G и H: симметрии узора периодов n/P

Задача C4 (ROADMAP_MULTIMACHINE.md, блок C; тексты — ath/docs/theorems.md, разд. I
и IXc). P — простое, база b, gcd(b,P)=1, T = ord_P(b), k = (P−1)/T.

Остатки длинного деления дроби n/P (1 ≤ n < P) в базе b: r_i(n) = (n·b^i) % P,
цифры: d_i(n) = (b·r_i(n))/P; для n = 1: `os_r p b i = (b^i) % p`, `os_d p b i`.
(длинное деление: b·r_i = d_i·P + r_{i+1}, r_{i+1} < P).

Формализовано (namespace OrbitSymmetry):

* Теорема G (отражение n ↔ P−n), уровень символа Лежандра:
    os_ls_reflect : ( (P−n)/P символ ) = (−1/P)·(n/P)
    os_ls_neg_one : (−1/P) = (−1)^((P−1)/2)   (доп. закон: at_neg_one + χ₄)
    os_ls_reflect_pow : (P−n/P) = (−1)^((P−1)/2)·(n/P)
    os_ls_palindrome (P ≡ 1 mod 4): (P−n/P) = (n/P)  — узор-палиндром
    os_ls_antisym     (P ≡ 3 mod 4): (P−n/P) = −(n/P) — антисимметрия

* Теорема H (9-симметрия, комплемент Миди):
    os_r_shift_h : (b:ZMod P)^h = −1 ⟹ r_{i+h} = P − r_i
    os_digit_shift_h : … ⟹ d_{i+h} = b−1−d_i
    os_pow_half_eq_neg_one : orderOf b = T, T = 2h, h > 0 ⟹ b^h = −1
    os_nine_sym : T = 2h, h > 0, orderOf b = T ⟹ d_{i+h} = b−1−d_i
    (b^{T/2} ≡ −1 — это ровно os_pow_half_eq_neg_one: (b^{T/2})²=1, ≠1 ⟹ =−1)

* Теорема 12xxx (поразрядная версия, разд. IXc):
    os_rn_p_sub : r_i(P−n) = P − r_i(n)
    os_dn_comp : d_i(P−n) = b−1−d_i(n)  — цифры периода (P−n)/P суть
    (b−1)-комплемент цифр периода n/P (поразрядно, с того же места периода).

Ключевая арифметика (Nat): os_digit_comp — d' = (b·(P−r))/P = b−1−(b·r)/P для
0 < r < P с (b·r)%P ≠ 0 (т.е. P ∤ b·r; выполнено при gcd(b,P)=1, P простое).

0 sorry. Самодостаточный: import только Mathlib; все имена с префиксом os_.
-/

noncomputable section

namespace OrbitSymmetry

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ И ПРОСТЕЙШИЕ СВОЙСТВА ОСТАТКОВ
-- ============================================================

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p). -/
lemma os_mod_zmod (p a : ℕ) : (((a % p : ℕ) : ZMod p) = (a : ZMod p)) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- Остатки периода 1/P: os_r p b i = (b^i) % p. -/
def os_r (p b : ℕ) (i : ℕ) : ℕ := (b ^ i) % p

/-- Цифры периода 1/P: os_d p b i = (b·r_i)/p = ⌊b·r_i/p⌋. -/
def os_d (p b : ℕ) (i : ℕ) : ℕ := (b * os_r p b i) / p

/-- Остатки периода n/P: os_rn p b n i = (n·b^i) % p (1 ≤ n < p; r_0 = n). -/
def os_rn (p b : ℕ) (n : ℕ) (i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифры периода n/P: os_dn p b n i = (b·r_i(n))/p. -/
def os_dn (p b : ℕ) (n : ℕ) (i : ℕ) : ℕ := (b * os_rn p b n i) / p

/-- Остаток r_i(n) < p (0 < p). -/
lemma os_rn_lt (p b n i : ℕ) (hp : 0 < p) : os_rn p b n i < p := by
  unfold os_rn
  exact Nat.mod_lt (n * b ^ i) hp
/-- Остаток r_i < p (0 < p). -/
lemma os_r_lt (p b i : ℕ) (hp : 0 < p) : os_r p b i < p := by
  unfold os_r
  exact Nat.mod_lt (b ^ i) hp

/-- Каст остатка r_i(n) в ZMod p: (r_i(n) : ZMod p) = (n : ZMod p)·(b : ZMod p)^i. -/
lemma os_rn_zmod (p b n i : ℕ) :
    ((os_rn p b n i : ℕ) : ZMod p) = (n : ZMod p) * (b : ZMod p) ^ i := by
  unfold os_rn
  rw [os_mod_zmod]
  rw [Nat.cast_mul]
  rw [Nat.cast_pow]

/-- Каст остатка r_i в ZMod p: (r_i : ZMod p) = (b : ZMod p)^i. -/
lemma os_r_zmod (p b i : ℕ) : ((os_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
  unfold os_r
  rw [os_mod_zmod]
  rw [Nat.cast_pow]

/-- 1 ≤ n < p, p простое ⟹ gcd(n,p) = 1. -/
lemma os_coprime_of_lt_prime {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n) (hnp : n < p) :
    Nat.Coprime n p := by
  have hgp_dvd : Nat.gcd n p ∣ p := Nat.gcd_dvd_right n p
  have hgp_dvd_n : Nat.gcd n p ∣ n := Nat.gcd_dvd_left n p
  rcases Nat.Prime.eq_one_or_self_of_dvd (Fact.out : p.Prime) (Nat.gcd n p) hgp_dvd with h1 | hpv
  · exact h1
  · exfalso
    have hpd : p ∣ n := by simpa [hpv] using hgp_dvd_n
    have hple : p ≤ n := Nat.le_of_dvd (by omega : 0 < n) hpd
    omega

/-- gcd(a,p) = 1, p простое ⟹ p ∤ a. -/
lemma os_not_dvd_of_coprime {p a : ℕ} [Fact p.Prime] (hcop : Nat.Coprime a p) : ¬ p ∣ a := by
  intro hd
  have hpdg : p ∣ Nat.gcd a p := Nat.dvd_gcd hd (dvd_refl p)
  have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hcop] using hpdg)
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- p простое, p ∤ a, p ∤ c ⟹ p ∤ a·c. -/
lemma os_not_dvd_mul {p a c : ℕ} (hp : Nat.Prime p) (hpa : ¬ p ∣ a) (hpc : ¬ p ∣ c) :
    ¬ p ∣ a * c := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
  · exact hpa h1
  · exact hpc h2

/-- Остаток r_i(n) ≠ 0: gcd(n·b^i, p) = 1 ⟹ p ∤ n·b^i. -/
lemma os_rn_ne_zero (p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hcopn : Nat.Coprime n p) (i : ℕ) : os_rn p b n i ≠ 0 := by
  intro hz
  have hpd : p ∣ n * b ^ i := Nat.dvd_of_mod_eq_zero (by simpa [os_rn] using hz)
  have hc : Nat.Coprime (n * b ^ i) p := Nat.Coprime.mul_left hcopn (hcop.pow_left i)
  have hg : p ∣ Nat.gcd (n * b ^ i) p := Nat.dvd_gcd hpd (dvd_refl p)
  have hg1 : Nat.gcd (n * b ^ i) p = 1 := hc
  have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hg1] using hg)
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- Остаток r_i ≠ 0 (gcd(b,p)=1). -/
lemma os_r_ne_zero (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (i : ℕ) :
    os_r p b i ≠ 0 := by
  intro hz
  have hpd : p ∣ b ^ i := Nat.dvd_of_mod_eq_zero (by simpa [os_r] using hz)
  have hc : Nat.Coprime (b ^ i) p := hcop.pow_left i
  have hg : p ∣ Nat.gcd (b ^ i) p := Nat.dvd_gcd hpd (dvd_refl p)
  have hg1 : Nat.gcd (b ^ i) p = 1 := hc
  have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hg1] using hg)
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- Равенство в ZMod p + обе стороны < p ⟹ равенство в ℕ. -/
lemma os_zmod_inj_lt (p : ℕ) {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hmod : a % p = b % p := (ZMod.natCast_eq_natCast_iff a b p).mp h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

-- ============================================================
-- §2. КОМПЛЕМЕНТ ОСТАТКОВ: r_i(P−n) = P − r_i(n) (отражение n ↔ P−n)
-- ============================================================

/-- (p−n : ZMod p) = −(n : ZMod p) при n ≤ p. -/
lemma os_zmod_p_sub_eq_neg (p n : ℕ) (hn : n ≤ p) :
    (((p - n : ℕ) : ZMod p) = -((n : ℕ) : ZMod p)) := by
  have hpn : (p - n) + n = p := Nat.sub_add_cancel hn
  have hz : (((p - n : ℕ) : ZMod p) + ((n : ℕ) : ZMod p)) = 0 := by
    rw [← Nat.cast_add, hpn]
    exact ZMod.natCast_self p
  exact eq_neg_of_add_eq_zero_left hz

/-- Сдвиг-комплемент остатков (9-симметрия, остаточная форма):
если (b : ZMod p)^h = −1, то r_{i+h} = p − r_i. Доказательство: r_{i+h} ≡ b^{i+h}
≡ −b^i ≡ −r_i (mod p), обе стороны в [1, p−1]; каст в ZMod + инъективность. -/
theorem os_r_shift_h (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) {h i : ℕ}
    (hb : (b : ZMod p) ^ h = -1) : os_r p b (i + h) = p - os_r p b i := by
  let r : ℕ := os_r p b i
  have hp0 : 0 < p := by
    have h2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by simpa [r] using os_r_ne_zero p b hcop i)
  have hrp : r < p := by simpa [r] using os_r_lt p b i hp0
  have hrcast : ((r : ℕ) : ZMod p) = (b : ZMod p) ^ i := by simpa [r] using os_r_zmod p b i
  have hlhs : ((os_r p b (i + h) : ℕ) : ZMod p) = -((b : ZMod p) ^ i) := by
    calc
      ((os_r p b (i + h) : ℕ) : ZMod p) = ((b ^ (i + h) : ℕ) : ZMod p) := by
        unfold os_r
        exact os_mod_zmod (p := p) (a := b ^ (i + h))
      _ = (b : ZMod p) ^ (i + h) := by rw [Nat.cast_pow]
      _ = (b : ZMod p) ^ i * (b : ZMod p) ^ h := by rw [pow_add]
      _ = (b : ZMod p) ^ i * (-1 : ZMod p) := by rw [hb]
      _ = -((b : ZMod p) ^ i) := by rw [mul_comm, neg_one_mul]
  have hrhs : ((p - r : ℕ) : ZMod p) = -(((r : ℕ) : ZMod p)) :=
    os_zmod_p_sub_eq_neg p r (Nat.le_of_lt hrp)
  have hEq : ((os_r p b (i + h) : ℕ) : ZMod p) = ((p - r : ℕ) : ZMod p) := by
    calc
      ((os_r p b (i + h) : ℕ) : ZMod p) = -((b : ZMod p) ^ i) := hlhs
      _ = -(((r : ℕ) : ZMod p)) := by rw [← hrcast]
      _ = ((p - r : ℕ) : ZMod p) := hrhs.symm
  have ha : os_r p b (i + h) < p := os_r_lt p b (i + h) hp0
  have hb' : p - r < p := by omega
  have hinj := os_zmod_inj_lt (p := p) ha hb' hEq
  simpa [r] using hinj

/-- Отражение числителя: r_i(P−n) = P − r_i(n) для 1 ≤ n < P (gcd(b,P)=1).
((P−n)·b^i ≡ −n·b^i (mod P); r_i(n) ≠ 0 ⟹ вычет = P − r_i(n).) -/
theorem os_rn_p_sub (p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (hn1 : 1 ≤ n)
    (hnp : n < p) (i : ℕ) : os_rn p b (p - n) i = p - os_rn p b n i := by
  let r : ℕ := os_rn p b n i
  have hp0 : 0 < p := by
    have h2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  have hcopn : Nat.Coprime n p := os_coprime_of_lt_prime hn1 hnp
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by simpa [r] using os_rn_ne_zero p b n hcop hcopn i)
  have hrp : r < p := by simpa [r] using os_rn_lt p b n i hp0
  have hlhs : ((os_rn p b (p - n) i : ℕ) : ZMod p) = -(((r : ℕ) : ZMod p)) := by
    calc
      ((os_rn p b (p - n) i : ℕ) : ZMod p) = (((p - n) : ℕ) : ZMod p) * (b : ZMod p) ^ i :=
        os_rn_zmod p b (p - n) i
      _ = (-(((n : ℕ) : ZMod p))) * (b : ZMod p) ^ i := by
        rw [os_zmod_p_sub_eq_neg p n (Nat.le_of_lt hnp)]
      _ = -(((n : ℕ) : ZMod p) * (b : ZMod p) ^ i) := by rw [neg_mul]
      _ = -(((os_rn p b n i : ℕ) : ZMod p)) := by rw [← os_rn_zmod p b n i]
      _ = -(((r : ℕ) : ZMod p)) := rfl
  have hrhs : ((p - r : ℕ) : ZMod p) = -(((r : ℕ) : ZMod p)) :=
    os_zmod_p_sub_eq_neg p r (Nat.le_of_lt hrp)
  have hEq : ((os_rn p b (p - n) i : ℕ) : ZMod p) = ((p - r : ℕ) : ZMod p) := by
    calc
      ((os_rn p b (p - n) i : ℕ) : ZMod p) = -(((r : ℕ) : ZMod p)) := hlhs
      _ = ((p - r : ℕ) : ZMod p) := hrhs.symm
  have ha : os_rn p b (p - n) i < p := os_rn_lt p b (p - n) i hp0
  have hb' : p - r < p := by omega
  have hinj := os_zmod_inj_lt (p := p) ha hb' hEq
  simpa [r] using hinj

-- ============================================================
-- §3. КОМПЛЕМЕНТ ЦИФР: d(P−r) = b−1−d(r) и следствия для периодов
-- ============================================================

/-- m = q·d + s и s < d ⟹ m/d = q. -/
lemma os_nat_div_eq {m q d s : ℕ} (hs : s < d) (h : m = q * d + s) :
    m / d = q := by
  apply Nat.div_eq_of_lt_le (m := m) (n := d) (k := q)
  · rw [h]
    exact Nat.le_add_right (q * d) s
  · rw [h]
    rw [Nat.add_mul, one_mul]
    omega

/-- a < p·b (0 < p, 0 < b) ⟹ a/p < b. -/
lemma os_div_lt_of_lt_mul {a p b : ℕ} (_hp : 0 < p) (_hb : 0 < b) (h : a < p * b) :
    a / p < b := by
  by_contra hnot
  have hb' : b ≤ a / p := Nat.le_of_not_gt hnot
  have hmul : b * p ≤ (a / p) * p := Nat.mul_le_mul_right p hb'
  have hdm : (a / p) * p ≤ a := Nat.div_mul_le_self a p
  have hle : b * p ≤ a := le_trans hmul hdm
  have hlt : a < b * p := by
    simpa [Nat.mul_comm] using h
  omega

/-- Цифра-комплемент в чистой арифметике: для 0 < p, r < p, b ≥ 1
и (b·r) % p ≠ 0 (т.е. P ∤ b·r):
    (b·(p−r))/p = b − 1 − (b·r)/p.
Доказательство: d := (b·r)/p, s := (b·r)%p: b·r = d·p + s (1 ≤ s < p), откуда
в ℤ: b·(p−r) = (b−1−d)·p + (p−s) (раскрытие кастов + ring), а p−s < p ⟹
частное (b·(p−r))/p равно b−1−d (os_nat_div_eq). -/
lemma os_digit_comp (b p r : ℕ) (hp : 0 < p) (hrp : r < p) (hb1 : 0 < b)
    (hnd : (b * r) % p ≠ 0) : (b * (p - r)) / p = b - 1 - (b * r) / p := by
  let d : ℕ := (b * r) / p
  let s : ℕ := (b * r) % p
  have hdiv : b * r = d * p + s := by
    have h := Nat.div_add_mod (b * r) p
    simpa [d, s, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.symm
  have hs_lt : s < p := by simpa [s] using Nat.mod_lt (b * r) hp
  have hs1 : 1 ≤ s := by
    have hsnz : s ≠ 0 := by simpa [s] using hnd
    omega
  have hd_lt_b : d < b := by
    have hbr_lt : b * r < b * p := Nat.mul_lt_mul_of_pos_left hrp hb1
    have hbr' : b * r < p * b := by
      simpa [Nat.mul_comm] using hbr_lt
    simpa [d] using (os_div_lt_of_lt_mul (p := p) (b := b) hp hb1 hbr')
  have hrle : r ≤ p := Nat.le_of_lt hrp
  have hsle : s ≤ p := Nat.le_of_lt hs_lt
  have h1b : 1 ≤ b := by omega
  have hdvb : d ≤ b - 1 := by omega
  -- hdecomp: b·(p−r) = (b−1−d)·p + (p−s), доказательство в ℤ:
  have hdecomp : b * (p - r) = (b - 1 - d) * p + (p - s) := by
    have hdivz : ((b * r : ℕ) : ℤ) = (d : ℤ) * (p : ℤ) + (s : ℤ) := by
      exact_mod_cast hdiv
    have hbr : (b : ℤ) * (r : ℤ) = (d : ℤ) * (p : ℤ) + (s : ℤ) := by
      simpa [Nat.cast_mul] using hdivz
    have hzL : ((b * (p - r) : ℕ) : ℤ) =
        (b : ℤ) * (p : ℤ) - (d : ℤ) * (p : ℤ) - (s : ℤ) := by
      calc
        ((b * (p - r) : ℕ) : ℤ) = (b : ℤ) * (((p - r : ℕ) : ℤ)) := by rw [Nat.cast_mul]
        _ = (b : ℤ) * ((p : ℤ) - (r : ℤ)) := by rw [Nat.cast_sub hrle]
        _ = (b : ℤ) * (p : ℤ) - (b : ℤ) * (r : ℤ) := by ring
        _ = (b : ℤ) * (p : ℤ) - ((d : ℤ) * (p : ℤ) + (s : ℤ)) := by rw [hbr]
        _ = (b : ℤ) * (p : ℤ) - (d : ℤ) * (p : ℤ) - (s : ℤ) := by ring
    have hzR : ((((b - 1 - d) * p + (p - s) : ℕ) : ℤ)) =
        ((b : ℤ) - 1 - (d : ℤ)) * (p : ℤ) + ((p : ℤ) - (s : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hdvb, Nat.cast_sub h1b, Nat.cast_sub hsle]
      ring
    have hz : ((b * (p - r) : ℕ) : ℤ) = ((((b - 1 - d) * p + (p - s) : ℕ) : ℤ)) := by
      rw [hzL, hzR]
      ring
    exact_mod_cast hz
  have hpms_lt : p - s < p := by omega
  have hdiv_eq : (b * (p - r)) / p = b - 1 - d := by
    exact os_nat_div_eq (m := b * (p - r)) (q := b - 1 - d) (d := p) (s := p - s)
      hpms_lt hdecomp
  simpa [d] using hdiv_eq

/-- Теорема H (9-симметрия, сдвиговая форма): если (b : ZMod p)^h = −1
(в частности b^{T/2} ≡ −1 mod P при T = 2h), то d_{i+h} = b−1−d_i.
(Миди-комплемент: r_{i+h} = p−r_i, затем os_digit_comp.) -/
theorem os_digit_shift_h (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (hb1 : 0 < b)
    {h i : ℕ} (hb : (b : ZMod p) ^ h = -1) : os_d p b (i + h) = b - 1 - os_d p b i := by
  have hr' : os_r p b (i + h) = p - os_r p b i := os_r_shift_h p b hcop hb
  have hp0 : 0 < p := by
    have h2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  have hnd : (b * os_r p b i) % p ≠ 0 := by
    have hpb : ¬ p ∣ b := os_not_dvd_of_coprime hcop
    have hpr : ¬ p ∣ os_r p b i := by
      intro h
      have hri : os_r p b i ≠ 0 := os_r_ne_zero p b hcop i
      have hlt : os_r p b i < p := os_r_lt p b i hp0
      have hle : p ≤ os_r p b i := Nat.le_of_dvd (Nat.pos_of_ne_zero hri) h
      omega
    have hpbri : ¬ p ∣ b * os_r p b i := os_not_dvd_mul (Fact.out : p.Prime) hpb hpr
    exact fun hz => hpbri (Nat.dvd_of_mod_eq_zero hz)
  simpa [os_d, hr'] using
    (os_digit_comp (b := b) (p := p) (r := os_r p b i) hp0 (os_r_lt p b i hp0) hb1 hnd)

/-- Теорема 12xxx (поразрядная версия): цифры периода (P−n)/P — (b−1)-комплемент
цифр периода n/P: os_dn p b (p−n) i = b−1−os_dn p b n i (1 ≤ n < P). -/
theorem os_dn_comp (p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (hb1 : 0 < b)
    (hn1 : 1 ≤ n) (hnp : n < p) (i : ℕ) : os_dn p b (p - n) i = b - 1 - os_dn p b n i := by
  have hr' : os_rn p b (p - n) i = p - os_rn p b n i := os_rn_p_sub p b n hcop hn1 hnp i
  have hp0 : 0 < p := by
    have h2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  have hcopn : Nat.Coprime n p := os_coprime_of_lt_prime hn1 hnp
  have hnd : (b * os_rn p b n i) % p ≠ 0 := by
    have hpb : ¬ p ∣ b := os_not_dvd_of_coprime hcop
    have hpr : ¬ p ∣ os_rn p b n i := by
      intro h
      have hri : os_rn p b n i ≠ 0 := os_rn_ne_zero p b n hcop hcopn i
      have hlt : os_rn p b n i < p := os_rn_lt p b n i hp0
      have hle : p ≤ os_rn p b n i := Nat.le_of_dvd (Nat.pos_of_ne_zero hri) h
      omega
    have hpn : ¬ p ∣ b * os_rn p b n i := os_not_dvd_mul (Fact.out : p.Prime) hpb hpr
    exact fun hz => hpn (Nat.dvd_of_mod_eq_zero hz)
  simpa [os_dn, hr'] using
    (os_digit_comp (b := b) (p := p) (r := os_rn p b n i) hp0 (os_rn_lt p b n i hp0) hb1 hnd)

-- ============================================================
-- §4. Теорема H в терминах T и orderOf: b^{T/2} = −1 при T чётном
-- ============================================================

/-- Порядок T = orderOf b, T = 2h, h > 0 ⟹ b^h = −1 (b^{T/2} ≡ −1 mod p):
(b^h)² = b^T = 1 и b^h ≠ 1 (иначе T ∣ h ⟹ 2h ∣ h), а x² = 1, x ≠ 1 ⟹ x = −1. -/
lemma os_pow_half_eq_neg_one (p : ℕ) [Fact p.Prime] {b : ZMod p} {T h : ℕ}
    (hord : orderOf b = T) (hT : T = 2 * h) (hpos : 0 < h) : b ^ h = -1 := by
  have hT2 : h * 2 = T := by omega
  have hpow1 : b ^ T = 1 := by simpa [hord] using pow_orderOf_eq_one (x := b)
  have hy2 : (b ^ h) ^ 2 = 1 := by
    calc
      (b ^ h) ^ 2 = b ^ (h * 2) := by rw [pow_mul]
      _ = b ^ T := by rw [hT2]
      _ = 1 := hpow1
  have hyne1 : b ^ h ≠ 1 := by
    intro h1
    have hd : orderOf b ∣ h := (orderOf_dvd_iff_pow_eq_one (x := b)).mpr h1
    rw [hord, hT] at hd
    have hle : 2 * h ≤ h := Nat.le_of_dvd hpos hd
    omega
  have hfac : (b ^ h - 1) * (b ^ h + 1) = 0 := by
    calc
      (b ^ h - 1) * (b ^ h + 1) = (b ^ h) ^ 2 - 1 := by ring
      _ = 0 := by rw [hy2]; norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact (hyne1 (sub_eq_zero.mp h1)).elim
  · simpa using (eq_neg_of_add_eq_zero_left h2)

/-- Теорема H (9-симметрия периода): P простое, gcd(b,P)=1, T = ord_P(b) чётно
(T = 2h), b ≥ 1. Тогда для цифр d_i = (b·r_i)/P периода 1/P:
    d_{i+h} = b − 1 − d_i   (i + h < T)
т.е. набор цифр каждой орбиты замкнут относительно d ↦ b−1−d (Миди-комплемент). -/
theorem os_nine_sym (p b T h : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (hb1 : 0 < b)
    (hord : orderOf (b : ZMod p) = T) (hT : T = 2 * h) (hpos : 0 < h) {i : ℕ}
    (_hi : i + h < T) : os_d p b (i + h) = b - 1 - os_d p b i := by
  have hbneg : (b : ZMod p) ^ h = -1 :=
    os_pow_half_eq_neg_one (p := p) (b := (b : ZMod p)) (T := T) (h := h) hord hT hpos
  exact os_digit_shift_h p b hcop hb1 hbneg

-- ============================================================
-- §5. Теорема G: отражение n ↔ P−n и символ Лежандра
-- ============================================================

/-- Символ Лежандра зависит только от класса a по модулю p (a b : ℤ). -/
theorem os_ls_eq_of_zmod_eq (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [h]

/-- Теорема G (отражение n ↔ P−n), мультипликативная форма:
(P−n)/P-символ = (−1/P)·(n/P): (P−n) ≡ −n (mod P) и мультипликативность. -/
theorem os_ls_reflect (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) :
    legendreSym p (((p - n : ℕ) : ℤ)) = legendreSym p (-1 : ℤ) * legendreSym p (n : ℤ) := by
  let w : ℤ := (-1 : ℤ) * (n : ℤ)
  -- класс: (p−n) ≡ −n ≡ (−1)·n = w (mod p), на уровне ℕ-кастов:
  have hnat : (((p - n : ℕ) : ZMod p) = ((-1 : ZMod p) * ((n : ℕ) : ZMod p))) := by
    calc
      ((p - n : ℕ) : ZMod p) = -(((n : ℕ) : ZMod p)) := os_zmod_p_sub_eq_neg p n hn
      _ = (-1 : ZMod p) * ((n : ℕ) : ZMod p) := by rw [neg_one_mul]
  have hcast : ((((p - n : ℕ) : ℤ) : ZMod p) = (w : ZMod p)) := by
    calc
      ((((p - n : ℕ) : ℤ) : ZMod p)) = (((p - n : ℕ) : ZMod p)) := by simp
      _ = (-1 : ZMod p) * (((n : ℕ) : ZMod p)) := hnat
      _ = (w : ZMod p) := by
        rw [Int.cast_mul]
        simp
  calc
    legendreSym p (((p - n : ℕ) : ℤ)) = legendreSym p w :=
      os_ls_eq_of_zmod_eq (p := p) hcast
    _ = legendreSym p (-1 : ℤ) * legendreSym p (n : ℤ) := by
      simpa [w] using (legendreSym.mul (p := p) (a := (-1 : ℤ)) (b := (n : ℤ)))

/-- (−1/P) = (−1)^{(P−1)/2} для нечётного простого P (дополнительный закон:
legendreSym.at_neg_one: (−1/P) = χ₄(P), а χ₄ P = (−1)^{P/2} для нечётного P;
P/2 = (P−1)/2). -/
theorem os_ls_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1 : ℤ) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  rcases (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hp2) with ⟨k, hk⟩
  have hk2 : p = 2 * k + 1 := by omega
  have hpodd : p % 2 = 1 := by
    rw [hk2]
    calc
      (2 * k + 1) % 2 = ((2 * k) % 2 + 1 % 2) % 2 := by rw [Nat.add_mod]
      _ = (0 + 1 % 2) % 2 := by
        rw [Nat.mod_eq_zero_of_dvd ⟨k, rfl⟩]
      _ = 1 := by norm_num
  have hdiv : p / 2 = (p - 1) / 2 := by
    rw [hk2]
    have hsub : (2 * k + 1) - 1 = 2 * k := by omega
    rw [hsub]
    calc
      (2 * k + 1) / 2 = k :=
        os_nat_div_eq (m := 2 * k + 1) (q := k) (d := 2) (s := 1) (by norm_num)
          (by rw [mul_comm k 2])
      _ = (2 * k) / 2 :=
        (os_nat_div_eq (m := 2 * k) (q := k) (d := 2) (s := 0) (by norm_num)
          (by rw [mul_comm k 2, Nat.add_zero])).symm
  calc
    legendreSym p (-1 : ℤ) = ZMod.χ₄ p := legendreSym.at_neg_one hp2
    _ = (-1 : ℤ) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hpodd
    _ = (-1 : ℤ) ^ ((p - 1) / 2) := by
      exact congrArg (fun e : ℕ => (-1 : ℤ) ^ e) hdiv

/-- Теорема G (полная форма): (P−n/P) = (−1)^{(P−1)/2}·(n/P). -/
theorem os_ls_reflect_pow (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : n ≤ p) :
    legendreSym p (((p - n : ℕ) : ℤ)) =
      (-1 : ℤ) ^ ((p - 1) / 2) * legendreSym p (n : ℤ) := by
  rw [os_ls_reflect p n hn, os_ls_neg_one p hp2]

/-- P ≡ 1 (mod 4): узор-палиндром — (P−n/P) = (n/P) (χ(−1) = 1). -/
theorem os_ls_palindrome (p n : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (hn : n ≤ p) :
    legendreSym p (((p - n : ℕ) : ℤ)) = legendreSym p (n : ℤ) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  rw [os_ls_reflect p n hn]
  have hneg : legendreSym p (-1 : ℤ) = 1 := by
    rw [legendreSym.at_neg_one hp2]
    exact ZMod.χ₄_nat_one_mod_four hp4
  rw [hneg]
  simp

/-- P ≡ 3 (mod 4): антисимметрия — (P−n/P) = −(n/P) (χ(−1) = −1). -/
theorem os_ls_antisym (p n : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hn : n ≤ p) :
    legendreSym p (((p - n : ℕ) : ℤ)) = -legendreSym p (n : ℤ) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  rw [os_ls_reflect p n hn]
  have hneg : legendreSym p (-1 : ℤ) = -1 := by
    rw [legendreSym.at_neg_one hp2]
    exact ZMod.χ₄_nat_three_mod_four hp4
  rw [hneg]
  ring

end OrbitSymmetry

end

/-! ===== Секция M1 (res-C4/M1, 08.09, osy_*): комплемент остатков/цифр, X-антисимметрия. Объединено при merge 08.09. ===== -/
namespace OrbitSymmetry

-- ============================================================
-- ОПРЕДЕЛЕНИЯ (адаптация os_r/os_d из orbit_shift.lean, rc=0)
-- ============================================================

/-- Остатки дроби n/p в базе b: r_i = (n·b^i) % p (r_0 = n%p = n при n < p). -/
def osy_r (p b n i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифры n/p: d_i = (b·r_i)/p = ⌊b·r_i/p⌋ (в ℕ). -/
def osy_d (p b n i : ℕ) : ℕ := (b * osy_r p b n i) / p

/-- Знак (−1)^i (в ℤ) — для знакопеременных сумм [копия s3_sgn/a2_sgn]. -/
def osy_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

/-- X = Σ_{i<p−1} (−1)^i·d_i — знакопеременная сумма цифр периода n/p
(полный период, T = p−1). -/
def osy_X (p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (p - 1), osy_sgn i * (osy_d p b n i : ℤ)

-- ============================================================
-- 1. ФУНДАМЕНТ ДЛИННОГО ДЕЛЕНИЯ
-- ============================================================

/-- Шаг остатков: (b·r_i) % p = r_{i+1}, т.е.
(b·((n·b^i) % p)) % p = (n·b^(i+1)) % p.
[копия orbit_shift.lean os_rest_step, rc=0] -/
theorem osy_rest_step (p b n i : ℕ) : (b * osy_r p b n i) % p = osy_r p b n (i + 1) := by
  unfold osy_r
  calc
    (b * ((n * b ^ i) % p)) % p = ((b % p) * (((n * b ^ i) % p) % p)) % p := by
      exact Nat.mul_mod b ((n * b ^ i) % p) p
    _ = ((b % p) * ((n * b ^ i) % p)) % p := by
      exact congrArg (fun x : ℕ => x % p)
        (congrArg (fun x : ℕ => (b % p) * x) (Nat.mod_mod (n * b ^ i) p))
    _ = (b * (n * b ^ i)) % p := by
      exact (Nat.mul_mod b (n * b ^ i) p).symm
    _ = (n * b ^ (i + 1)) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [Nat.pow_succ]
      ring

/-- Остаток лежит в [0, p): osy_r p b n i < p при 0 < p. -/
theorem osy_r_lt (p b n i : ℕ) (hp : 0 < p) : osy_r p b n i < p := by
  simpa [osy_r] using Nat.mod_lt (n * b ^ i) hp

/-- Длинное деление: b·r_i = d_i·p + r_{i+1} для ЛЮБОГО i (0 < p).
[копия orbit_shift.lean os_longdiv, rc=0] -/
theorem osy_longdiv (p b n i : ℕ) (_hp : 0 < p) :
    b * osy_r p b n i = osy_d p b n i * p + osy_r p b n (i + 1) := by
  have hnat : ((b * osy_r p b n i) / p) * p + (b * osy_r p b n i) % p
      = b * osy_r p b n i := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (b * osy_r p b n i) p)
  rw [osy_rest_step p b n i] at hnat
  simpa [osy_d] using hnat.symm

/-- Если простое p не делит b, то p не делит ни одну степень b^i
(индукция по i; шаг — разложение p ∣ b^i·b через Nat.Prime.dvd_mul). -/
theorem osy_prime_not_dvd_pow {p b i : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ b) :
    ¬ p ∣ b ^ i := by
  intro hbi
  induction i with
  | zero =>
      have hp1 : p ∣ 1 := by simpa using hbi
      have : p = 1 := Nat.dvd_one.mp hp1
      have h1p : 1 < p := hp.one_lt
      omega
  | succ i ih =>
      have hfac : p ∣ b ^ i * b := by
        simpa [pow_succ] using hbi
      rcases (Nat.Prime.dvd_mul hp).mp hfac with hpbi | hpb
      · exact ih hpbi
      · exact h hpb

/-- Остаток r_i(n/p) ≠ 0: p ∤ n·b^i, так как p простое, p ∤ n
(0 < n < p) и p ∤ b (hcop: gcd b p = 1). -/
theorem osy_r_ne_zero (p b n i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hn0 : 0 < n) (hnp : n < p) : osy_r p b n i ≠ 0 := by
  intro hz
  have hpd : p ∣ n * b ^ i := Nat.dvd_of_mod_eq_zero (by simpa [osy_r] using hz)
  have hpnd : ¬ p ∣ n := by
    intro hpn
    have hnz : n = 0 := Nat.eq_zero_of_dvd_of_lt hpn hnp
    omega
  have hpb : ¬ p ∣ b := by
    intro hb
    have hg : p ∣ Nat.gcd b p := Nat.dvd_gcd hb (dvd_refl p)
    have hg1 : Nat.gcd b p = 1 := hcop.gcd_eq_one
    have hp1 : p = 1 := (Nat.dvd_one.mp (by simpa [hg1] using hg))
    have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    omega
  have hpb' : ¬ p ∣ b ^ i := osy_prime_not_dvd_pow (Fact.out : p.Prime) hpb
  rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hpd with hpn | hbi
  · exact hpnd hpn
  · exact hpb' hbi

/-- Цифра меньше базы: d_i < b (0 < b, 0 < p). [копия mg_digit_lt, rc=0] -/
theorem osy_digit_lt (p b n i : ℕ) (hb : 0 < b) (hp : 0 < p) : osy_d p b n i < b := by
  unfold osy_d
  have hrm : osy_r p b n i < p := osy_r_lt p b n i hp
  have hb1 : b * osy_r p b n i < b * p := (Nat.mul_lt_mul_left hb).mpr hrm
  have hb2 : b * osy_r p b n i < p * b := by simpa [Nat.mul_comm] using hb1
  exact Nat.div_lt_of_lt_mul hb2

/-- Цифра ограничена сверху: d_i ≤ b−1 (0 < b, 0 < p). [копия mg_digit_le, rc=0] -/
theorem osy_digit_le (p b n i : ℕ) (hb : 0 < b) (hp : 0 < p) : osy_d p b n i ≤ b - 1 := by
  have hd : osy_d p b n i < b := osy_digit_lt p b n i hb hp
  omega

-- ============================================================
-- 2. КОМПЛЕМЕНТ ОСТАТКОВ: r_i((p−n)/p) + r_i(n/p) = p
-- ============================================================

/-- Если x, y < p, y > 0 и (x + y) % p = 0, то x + y = p
(x + y кратно p, положительно и меньше 2p ⟹ равно p). -/
theorem osy_eq_p_of_sum_mod {x y p : ℕ} (hx : x < p) (hy : y < p) (hy0 : 0 < y)
    (hmod : (x + y) % p = 0) : x + y = p := by
  have hs0 : 0 < x + y := by omega
  have hs2 : x + y < 2 * p := by omega
  have hd : p ∣ x + y := Nat.dvd_of_mod_eq_zero hmod
  rcases hd with ⟨k, hk⟩
  have hk_pos : k ≠ 0 := by
    intro hkz
    have : x + y = 0 := by simpa [hkz] using hk
    omega
  have hk_ge1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk_pos)
  have hk_le1 : k ≤ 1 := by
    by_contra hk1
    have h2 : 2 ≤ k := by omega
    have hle : 2 * p ≤ x + y := by
      calc
        2 * p ≤ k * p := Nat.mul_le_mul_right p h2
        _ = x + y := by simpa [Nat.mul_comm] using hk.symm
    omega
  have hk1 : k = 1 := by omega
  rw [hk1] at hk
  simpa using hk

/-- КОМПЛЕМЕНТ ОСТАТКОВ (сумма = p): остатки (p−n)/p и n/p на позиции i
в сумме дают p: osy_r p b (p−n) i + osy_r p b n i = p.
Доказательство: ((p−n)·b^i) % p + (n·b^i) % p ≡ (p−n)·b^i + n·b^i
= p·b^i ≡ 0 (mod p); оба остатка положительны (p простое, p∤n, p∤b)
и меньше p ⟹ сумма равна p (osy_eq_p_of_sum_mod). -/
theorem osy_compl_r_sum (p b n i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hn0 : 0 < n) (hnp : n < p) : osy_r p b (p - n) i + osy_r p b n i = p := by
  have hp : 0 < p := by
    exact lt_trans (by decide : 0 < 1) (Nat.Prime.one_lt (Fact.out : p.Prime))
  have hAC : (p - n) * b ^ i + n * b ^ i = p * b ^ i := by
    calc
      (p - n) * b ^ i + n * b ^ i = (p - n + n) * b ^ i := by rw [← Nat.add_mul]
      _ = p * b ^ i := by rw [Nat.sub_add_cancel (le_of_lt hnp)]
  have hmod : (((p - n) * b ^ i) % p + (n * b ^ i) % p) % p = 0 := by
    calc
      (((p - n) * b ^ i) % p + (n * b ^ i) % p) % p
          = ((p - n) * b ^ i + n * b ^ i) % p := by
            exact (Nat.add_mod ((p - n) * b ^ i) (n * b ^ i) p).symm
      _ = (p * b ^ i) % p := by rw [hAC]
      _ = 0 := Nat.mod_eq_zero_of_dvd ⟨b ^ i, rfl⟩
  unfold osy_r
  exact osy_eq_p_of_sum_mod (x := ((p - n) * b ^ i) % p) (y := (n * b ^ i) % p)
    (Nat.mod_lt ((p - n) * b ^ i) hp)
    (Nat.mod_lt (n * b ^ i) hp)
    (by
      have hne : (n * b ^ i) % p ≠ 0 := osy_r_ne_zero p b n i hcop hn0 hnp
      simpa using Nat.pos_of_ne_zero hne)
    hmod

/-- КОМПЛЕМЕНТ ОСТАТКОВ (разность): osy_r p b (p−n) i = p − osy_r p b n i
(следствие суммы; остаток r_i(n/p) < p, вычитание корректно). -/
theorem osy_compl_r (p b n i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hn0 : 0 < n) (hnp : n < p) : osy_r p b (p - n) i = p - osy_r p b n i := by
  have hsum := osy_compl_r_sum p b n i hcop hn0 hnp
  have hp : 0 < p := by
    exact lt_trans (by decide : 0 < 1) (Nat.Prime.one_lt (Fact.out : p.Prime))
  have hlt : osy_r p b n i < p := osy_r_lt p b n i hp
  omega

-- ============================================================
-- 3. ГЛАВНОЕ: КОМПЛЕМЕНТ ЦИФР d_i((p−n)/p) = (b−1) − d_i(n/p)
-- ============================================================

/-- Алгебра шага: если r′ = p − r (0 < r < p) — комплементарный остаток
и следующий остаток (b·r) mod p ненулевой, то цифра при r′ —
комплемент цифры при r: ⌊b·r′/p⌋ = (b−1) − ⌊b·r/p⌋.
Доказательство: b·(p−r) = (b−1−q)·p + (p−u) (q = ⌊b·r/p⌋, u = (b·r)%p,
0 < u < p ⟹ остаток p−u корректен) — деление даёт частное b−1−q.
[копия midy_general.lean mg_compl_digit_aux, rc=0] -/
theorem osy_compl_digit_aux (b p r : ℕ) (hb : 0 < b) (hr0 : 0 < r) (hrp : r < p)
    (hu0 : 0 < (b * r) % p) :
    (b * (p - r)) / p = b - 1 - (b * r) / p := by
  set q : ℕ := (b * r) / p
  set u : ℕ := (b * r) % p
  have hp : 0 < p := by omega
  have hq : q < b := by
    dsimp [q]
    have hb1 : b * r < b * p := (Nat.mul_lt_mul_left hb).mpr hrp
    have hb2 : b * r < p * b := by simpa [Nat.mul_comm] using hb1
    exact Nat.div_lt_of_lt_mul hb2
  have hq1 : q ≤ b - 1 := by omega
  have hu : u < p := by dsimp [u]; exact Nat.mod_lt (b * r) hp
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have hbr : q * p + u = b * r := by
    dsimp [q, u]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (b * r) p)
  -- b·(p−r) = (b−1−q)·p + (p−u): доказываем кастом в ℤ
  have hsplitN : b * (p - r) = (b - 1 - q) * p + (p - u) := by
    have hbrZ : (b : ℤ) * (r : ℤ) = (q : ℤ) * (p : ℤ) + (u : ℤ) := by
      exact_mod_cast hbr.symm
    have hcast1 : (((b - 1 - q : ℕ) : ℤ)) = (b : ℤ) - 1 - (q : ℤ) := by
      rw [Nat.cast_sub hq1]
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      ring
    have hcast2 : (((p - u : ℕ) : ℤ)) = (p : ℤ) - (u : ℤ) := by
      exact Nat.cast_sub (le_of_lt hu)
    have hz : ((b * (p - r) : ℕ) : ℤ) = ((((b - 1 - q) * p + (p - u)) : ℕ) : ℤ) := by
      calc
        ((b * (p - r) : ℕ) : ℤ) = (b : ℤ) * (((p - r : ℕ) : ℤ)) := by
          rw [Nat.cast_mul]
        _ = (b : ℤ) * ((p : ℤ) - (r : ℤ)) := by rw [Nat.cast_sub (le_of_lt hrp)]
        _ = (b : ℤ) * (p : ℤ) - (b : ℤ) * (r : ℤ) := by ring
        _ = (b : ℤ) * (p : ℤ) - ((q : ℤ) * (p : ℤ) + (u : ℤ)) := by rw [hbrZ]
        _ = ((b : ℤ) - 1 - (q : ℤ)) * (p : ℤ) + ((p : ℤ) - (u : ℤ)) := by ring
        _ = (((b - 1 - q : ℕ) : ℤ)) * (p : ℤ) + (((p - u : ℕ) : ℤ)) := by
            rw [hcast1, hcast2]
        _ = ((((b - 1 - q) * p + (p - u)) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul]
    exact_mod_cast hz
  have hs2 : p - u < p := by omega
  have hdiv : (b * (p - r)) / p = b - 1 - q := by
    apply Nat.div_eq_of_lt_le <;> nlinarith [hsplitN, hs2]
  simpa [q] using hdiv

/-- ГЛАВНАЯ ЛЕММА (КОМПЛЕМЕНТ ЦИФР): для простого p, gcd(b,p)=1,
0 < n < p и ЛЮБОЙ позиции i цифра периода (p−n)/p — поразрядный
(b−1)-комплемент цифры n/p: osy_d p b (p−n) i = (b−1) − osy_d p b n i.
Доказательство: остатки комплементарны (osy_compl_r), все остатки
ненулевые (osy_r_ne_zero для i и i+1) ⟹ osy_compl_digit_aux. -/
theorem osy_compl_digit (p b n i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (hn0 : 0 < n) (hnp : n < p) :
    osy_d p b (p - n) i = b - 1 - osy_d p b n i := by
  have hp : 0 < p := by
    exact lt_trans (by decide : 0 < 1) (Nat.Prime.one_lt (Fact.out : p.Prime))
  unfold osy_d
  rw [osy_compl_r p b n i hcop hn0 hnp]
  have hr0 : 0 < osy_r p b n i := Nat.pos_of_ne_zero (osy_r_ne_zero p b n i hcop hn0 hnp)
  have hrp : osy_r p b n i < p := osy_r_lt p b n i hp
  have hu0 : 0 < (b * osy_r p b n i) % p := by
    rw [osy_rest_step p b n i]
    exact Nat.pos_of_ne_zero (osy_r_ne_zero p b n (i + 1) hcop hn0 hnp)
  exact osy_compl_digit_aux b p (osy_r p b n i) hb hr0 hrp hu0

-- ============================================================
-- 4. СЛЕДСТВИЕ: АНТИСИММЕТРИЯ ЗНАКОПЕРЕМЕННЫХ СУММ X(p−n) = −X(n)
--    (полный период: T = p−1 чётно при нечётном p; Σ_{i<T}(−1)^i = 0)
-- ============================================================

/-- (−1)^{2m} = 1. [копия x_13z_int.lean a2_sgn_two_mul, rc=0] -/
theorem osy_sgn_two_mul (m : ℕ) : osy_sgn (2 * m) = 1 := by
  unfold osy_sgn
  rw [pow_mul]
  rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num]
  simp

/-- (−1)^{2m+1} = −1. [копия x_13z_int.lean a2_sgn_two_mul_add_one, rc=0] -/
theorem osy_sgn_two_mul_add_one (m : ℕ) : osy_sgn (2 * m + 1) = -1 := by
  unfold osy_sgn
  rw [pow_succ]
  rw [show ((-1 : ℤ) ^ (2 * m)) = 1 by exact osy_sgn_two_mul m]
  norm_num

/-- Знакопеременная сумма по чётному числу членов равна 0:
Σ_{i<2m} (−1)^i = 0 (пары (1, −1) сокращаются; индукция по m). -/
theorem osy_alt_sum_zero (m : ℕ) : (∑ i ∈ Finset.range (2 * m), osy_sgn i) = 0 := by
  induction m with
  | zero =>
      simp [osy_sgn]
  | succ m ih =>
      have hcard : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [ih, osy_sgn_two_mul m, osy_sgn_two_mul_add_one m]
      norm_num

/-- АНТИСИММЕТРИЯ X (для G/H-симметрий): для полного периода
(T = p−1, p нечётно — p % 2 = 1) знакопеременная сумма цифр
периода (p−n)/p равна минус знакопеременной сумме для n/p:
osy_X p b (p−n) = −osy_X p b n.
Доказательство: d_i(p−n) = (b−1) − d_i(n) (osy_compl_digit) ⟹
X(p−n) = (b−1)·Σ(−1)^i − X(n) = −X(n), так как Σ_{i<p−1}(−1)^i = 0
(p−1 = 2·(p/2) чётно, osy_alt_sum_zero). -/
theorem osy_X_neg (p b n : ℕ) [Fact p.Prime] (hpodd : p % 2 = 1)
    (hcop : Nat.Coprime b p) (hb : 0 < b) (hn0 : 0 < n) (hnp : n < p) :
    osy_X p b (p - n) = -osy_X p b n := by
  have hp : 0 < p := by
    exact lt_trans (by decide : 0 < 1) (Nat.Prime.one_lt (Fact.out : p.Prime))
  unfold osy_X
  have hsum :
      (∑ i ∈ Finset.range (p - 1),
          osy_sgn i * ((osy_d p b (p - n) i : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (p - 1),
            (osy_sgn i * ((b : ℤ) - 1) - osy_sgn i * (osy_d p b n i : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hd : osy_d p b (p - n) i = b - 1 - osy_d p b n i :=
      osy_compl_digit p b n i hcop hb hn0 hnp
    have hdle : osy_d p b n i ≤ b - 1 := osy_digit_le p b n i hb hp
    have hcast : (((b - 1 - osy_d p b n i : ℕ) : ℤ))
        = (b : ℤ) - 1 - (osy_d p b n i : ℤ) := by
      rw [Nat.cast_sub hdle]
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      ring
    calc
      osy_sgn i * ((osy_d p b (p - n) i : ℕ) : ℤ)
          = osy_sgn i * (((b - 1 - osy_d p b n i : ℕ) : ℤ)) := by rw [hd]
      _ = osy_sgn i * ((b : ℤ) - 1 - (osy_d p b n i : ℤ)) := by rw [hcast]
      _ = osy_sgn i * ((b : ℤ) - 1) - osy_sgn i * (osy_d p b n i : ℤ) := by ring
  rw [hsum]
  rw [Finset.sum_sub_distrib]
  have hfactor : (∑ i ∈ Finset.range (p - 1), osy_sgn i * ((b : ℤ) - 1))
      = (∑ i ∈ Finset.range (p - 1), osy_sgn i) * ((b : ℤ) - 1) := by
    exact (Finset.sum_mul (Finset.range (p - 1)) (fun i => osy_sgn i)
      ((b : ℤ) - 1)).symm
  rw [hfactor]
  have hpe : p - 1 = 2 * (p / 2) := by
    have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
    rw [hpodd] at hdm
    omega
  have hsum0 : (∑ i ∈ Finset.range (p - 1), osy_sgn i) = 0 := by
    simpa [hpe] using osy_alt_sum_zero (p / 2)
  rw [hsum0]
  ring
