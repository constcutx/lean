import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-!
# diagonals.lean — критерий ДИАГОНАЛЕЙ (d,d) в периодах 1/p (теоремы 12ooo / 12rrr)

Текст (ath/docs/theorems.md, раздел IXc): для full-reptend p (база b = 10,
T = ord = p−1) пара подряд идущих цифр (d,d) в периоде 1/p есть ⟺ интервал
[11·d·p/100, (11·d+1)·p/100) содержит целое r ∈ [1, p−1] (т.е. ⌊100·r/p⌋ = 11·d).
Обобщение на базу b: интервал [((b+1)·d·p)/b², (((b+1)·d+1)·p)/b²), т.е.
⌊b²·r/p⌋ = (b+1)·d. Теорема 12rrr: для k-го рептенда (период T = (p−1)/k,
числитель n): (d,d) есть ⟺ тот же интервал содержит остаток ИЗ ОРБИТЫ числителя n.

Идея доказательства (как у пользователя): остатки длинного деления n/p в базе b:
r_i = (n·b^i) % p, цифры d_i = (b·r_i)/p; сдвиг r_{i+1} = (b·r_i) % p, и длинное
деление b·r_i = p·d_i + r_{i+1}. Тогда
  b²·r_i = b·(b·r_i) = b·(p·d_i + r_{i+1}) = p·(b·d_i) + (p·d_{i+1} + r_{i+2})
        = p·(b·d_i + d_{i+1}) + r_{i+2},  r_{i+2} < p,
откуда ⌊b²·r_i/p⌋ = b·d_i + d_{i+1} (лемма dg_floor_two_n). Для цифр d_i, d_{i+1}, d < b:
  (d_i = d ∧ d_{i+1} = d) ⟺ b·d_i + d_{i+1} = (b+1)·d   (лемма dg_digit_rep_iff)
(«двузначная запись» (b+1)·d в базе b единственна). Наконец для любых q, x:
  ⌊x/p⌋ = q ⟺ q·p ≤ x < (q+1)·p                        (лемма dg_div_eq_iff).
Собирая: (d_i = d ∧ d_{i+1} = d) ⟺ q·p ≤ b²·r_i < (q+1)·p с q = (b+1)·d
(лемма dg_pair_iff_interval — поточечная, верна для ЛЮБОЙ орбиты, откуда сразу
теорема 12rrr). Для full p остатки i ↦ r_i (i < p−1) пробегают все 1..p−1
(биекция: r_i ≠ 0 из взаимной простоты, инъективность из orderOf = p−1 через
ZMod, сюръективность по мощности) — отсюда теорема 12ooo.

Все величины — натуральные; интервал записан без дробей (умножением на p).
Самодостаточно: import Mathlib; namespace Diagonals.
-/

namespace Diagonals

noncomputable section

-- ============================================================
-- §0. ОБЩАЯ АРИФМЕТИКА ДЕЛЕНИЯ (Nat)
-- ============================================================

/-- m = q·d + s и s < d ⟹ m/d = q. -/
theorem dg_nat_div_eq {m q d s : ℕ} (hs : s < d) (h : m = q * d + s) :
    m / d = q := by
  apply Nat.div_eq_of_lt_le (m := m) (n := d) (k := q)
  · rw [h]
    exact Nat.le_add_right (q * d) s
  · rw [h]
    rw [Nat.add_mul, one_mul]
    omega

/-- ⌊x/p⌋ = q ⟺ q·p ≤ x ∧ x < (q+1)·p (0 < p). -/
theorem dg_div_eq_iff (p q x : ℕ) (hp : 0 < p) :
    x / p = q ↔ q * p ≤ x ∧ x < (q + 1) * p := by
  constructor
  · intro h
    constructor
    · calc
        q * p = (x / p) * p := by rw [h]
        _ ≤ (x / p) * p + x % p := Nat.le_add_right ((x / p) * p) (x % p)
        _ = x := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod x p
    · calc
        x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
        _ < p * (x / p) + p := by
          have hmod : x % p < p := Nat.mod_lt x hp
          omega
        _ = q * p + p := by rw [h, Nat.mul_comm p q]
        _ = (q + 1) * p := by rw [Nat.add_mul, one_mul]
  · intro h
    rcases h with ⟨h1, h2⟩
    apply Nat.div_eq_of_lt_le (m := x) (n := p) (k := q)
    · exact h1
    · exact h2

/-- a < p·b ⟹ a/p < b. -/
theorem dg_div_lt_of_lt_mul {a p b : ℕ} (h : a < p * b) :
    a / p < b := by
  by_contra hnot
  have hb' : b ≤ a / p := Nat.le_of_not_gt hnot
  have hmul : b * p ≤ (a / p) * p := Nat.mul_le_mul_right p hb'
  have hdm : (a / p) * p ≤ a := Nat.div_mul_le_self a p
  have hle : b * p ≤ a := le_trans hmul hdm
  have hlt : a < b * p := by
    simpa [Nat.mul_comm] using h
  omega

/-- Мультипликативность mod: (a·(x%p))%p = (a·x)%p. -/
lemma dg_mul_mod_mod (a x p : ℕ) : (a * (x % p)) % p = (a * x) % p := by
  calc
    (a * (x % p)) % p = (a % p) * ((x % p) % p) % p := by rw [Nat.mul_mod]
    _ = (a % p) * (x % p) % p := by rw [Nat.mod_mod]
    _ = (a * x) % p := by rw [← Nat.mul_mod]

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ: остатки, цифры, интервальный критерий
-- ============================================================

/-- Остатки длинного деления n/p в базе b: r_i = (n·b^i) % p (для 1 ≤ n < p
это орбита числителя n; r_0 = n). -/
def dg_rn (p b n : ℕ) (i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифры «деления в столбик»: d_i = (b·r_i)/p = ⌊b·r_i/p⌋ (Nat-деление). -/
def dg_dn (p b n : ℕ) (i : ℕ) : ℕ := (b * dg_rn p b n i) / p

/-- Интервальный критерий (база b, цифра d, остаток r): интервал
[((b+1)·d·p)/b², (((b+1)·d+1)·p)/b²) содержит r в Nat-форме (без дробей):
((b+1)·d)·p ≤ b²·r ∧ b²·r < (((b+1)·d)+1)·p, т.е. ⌊b²·r/p⌋ = (b+1)·d. -/
def dg_interval (p b d r : ℕ) : Prop :=
  ((b + 1) * d) * p ≤ b ^ 2 * r ∧ b ^ 2 * r < (((b + 1) * d) + 1) * p

-- ============================================================
-- §2. СДВИГ ОСТАТКА И ДЛИННОЕ ДЕЛЕНИЕ
-- ============================================================

/-- Сдвиг остатка: r_{i+1} = (b·r_i) % p (орбита n/p в базе b). -/
lemma dg_shift_n (p b n i : ℕ) : dg_rn p b n (i + 1) = (b * dg_rn p b n i) % p := by
  calc
    dg_rn p b n (i + 1) = (n * b ^ (i + 1)) % p := rfl
    _ = (n * (b ^ i * b)) % p := by rw [pow_succ]
    _ = ((n * b ^ i) * b) % p := by rw [← Nat.mul_assoc]
    _ = (b * (n * b ^ i)) % p := by rw [Nat.mul_comm (n * b ^ i) b]
    _ = (b * ((n * b ^ i) % p)) % p := by rw [← dg_mul_mod_mod]
    _ = (b * dg_rn p b n i) % p := rfl

/-- Остаток r_i < p (0 < p). -/
lemma dg_rn_lt (p b n i : ℕ) (hp : 0 < p) : dg_rn p b n i < p := by
  unfold dg_rn
  exact Nat.mod_lt (n * b ^ i) hp

/-- Цифра d_i < b (0 < p, 0 < b): (b·r_i)/p < b. -/
lemma dg_dn_lt (p b n i : ℕ) (hp : 0 < p) (hb : 0 < b) : dg_dn p b n i < b := by
  unfold dg_dn
  apply dg_div_lt_of_lt_mul (a := b * dg_rn p b n i) (p := p) (b := b)
  have hr : dg_rn p b n i < p := dg_rn_lt p b n i hp
  calc
    b * dg_rn p b n i < b * p := Nat.mul_lt_mul_of_pos_left hr hb
    _ = p * b := Nat.mul_comm b p

/-- Длинное деление: b·r_i = p·d_i + r_{i+1} (для всех i). -/
lemma dg_longdiv (p b n i : ℕ) :
    b * dg_rn p b n i = dg_dn p b n i * p + dg_rn p b n (i + 1) := by
  have hnat := Nat.div_add_mod (b * dg_rn p b n i) p
  -- hnat : p·((b·r)/p) + (b·r)%p = b·r
  have hrem : (b * dg_rn p b n i) % p = dg_rn p b n (i + 1) := (dg_shift_n p b n i).symm
  have hnat' : (b * dg_rn p b n i) / p * p + dg_rn p b n (i + 1) = b * dg_rn p b n i := by
    rw [hrem] at hnat
    simpa [Nat.mul_comm] using hnat
  unfold dg_dn
  exact hnat'.symm

-- ============================================================
-- §3. КЛЮЧЕВАЯ ЛЕММА «ДВЕ ЦИФРЫ»: ⌊b²·r_i/p⌋ = b·d_i + d_{i+1}
-- ============================================================

/-- (b²·r_i)/p = b·d_i + d_{i+1}: две цифры длинного деления «склеиваются»
в одну двузначную «глыбу» ⌊b²·r_i/p⌋. -/
lemma dg_floor_two_n (p b n i : ℕ) (hp : 0 < p) :
    (b ^ 2 * dg_rn p b n i) / p = b * dg_dn p b n i + dg_dn p b n (i + 1) := by
  set r0 : ℕ := dg_rn p b n i
  set r1 : ℕ := dg_rn p b n (i + 1)
  set r2 : ℕ := dg_rn p b n (i + 2)
  set q0 : ℕ := dg_dn p b n i
  set q1 : ℕ := dg_dn p b n (i + 1)
  have h01 : b * r0 = q0 * p + r1 := by
    dsimp [r0, r1, q0]
    exact dg_longdiv p b n i
  have h12 : b * r1 = q1 * p + r2 := by
    dsimp [r1, r2, q1]
    exact dg_longdiv p b n (i + 1)
  have hr2 : r2 < p := by
    dsimp [r2]
    exact dg_rn_lt p b n (i + 2) hp
  have hsum : b ^ 2 * r0 = (b * q0 + q1) * p + r2 := by
    calc
      b ^ 2 * r0 = b * (b * r0) := by ring
      _ = b * (q0 * p + r1) := by rw [h01]
      _ = b * (q0 * p) + b * r1 := by ring
      _ = b * (q0 * p) + (q1 * p + r2) := by rw [h12]
      _ = p * (b * q0) + (p * q1 + r2) := by ring
      _ = (b * q0 + q1) * p + r2 := by ring
  exact dg_nat_div_eq (m := b ^ 2 * r0) (q := b * q0 + q1) (d := p) (s := r2) hr2 hsum

-- ============================================================
-- §4. ЦИФРОВОЕ ПРЕДСТАВЛЕНИЕ: b·a + c = (b+1)·d ⟺ a = d ∧ c = d
-- ============================================================

/-- В базе b (0 < b), для цифр a, c, d < b: b·a + c = (b+1)·d ⟺ a = d ∧ c = d
(представление (b+1)·d как «двузначного» числа b·a + c единственно). -/
theorem dg_digit_rep_iff {a c d b : ℕ} (hb : 0 < b) (ha : a < b) (hc : c < b)
    (hd : d < b) : b * a + c = (b + 1) * d ↔ a = d ∧ c = d := by
  have hsucc : (b + 1) * d = b * d + d := by
    rw [Nat.add_mul, one_mul]
  constructor
  · intro h
    -- mod b: c ≡ d (mod b), обе < b ⟹ c = d
    have hdm1 := Nat.div_add_mod (b * a + c) b
    have hdiv1 : (b * a + c) / b = a :=
      dg_nat_div_eq (m := b * a + c) (q := a) (d := b) (s := c) hc (by rw [mul_comm a b])
    have hdm1' : b * a + c = b * a + (b * a + c) % b := by
      rw [hdiv1] at hdm1
      exact hdm1.symm
    have hml : (b * a + c) % b = c := (Nat.add_left_cancel hdm1').symm
    have hmodb : (b * d + d) % b = d := by
      have hdivm : (b * d + d) / b = d :=
        dg_nat_div_eq (m := b * d + d) (q := d) (d := b) (s := d) hd (by rw [mul_comm b d])
      have hdm := Nat.div_add_mod (b * d + d) b
      have hdm' : b * d + d = b * d + (b * d + d) % b := by
        rw [hdivm] at hdm
        exact hdm.symm
      exact (Nat.add_left_cancel hdm').symm
    have hmr : ((b + 1) * d) % b = d := by
      rw [hsucc]
      exact hmodb
    have hm : (b * a + c) % b = ((b + 1) * d) % b := congrArg (fun x : ℕ => x % b) h
    have hcd : c = d := by
      calc
        c = (b * a + c) % b := hml.symm
        _ = ((b + 1) * d) % b := hm
        _ = d := hmr
    -- сокращение: b·a = b·d ⟹ a = d
    have h' : b * a + d = b * d + d := by
      rw [hcd] at h
      rwa [hsucc] at h
    have hba : b * a = b * d := Nat.add_right_cancel h'
    -- сокращение на b > 0: из b·a = b·d выводим a = d (через (b·x)/b = x)
    have ha : a = (b * a) / b := by
      exact (dg_nat_div_eq (m := b * a) (q := a) (d := b) (s := 0) hb (by ring)).symm
    have hba' : (b * a) / b = (b * d) / b := congrArg (fun x : ℕ => x / b) hba
    have hd' : d = (b * d) / b := by
      exact (dg_nat_div_eq (m := b * d) (q := d) (d := b) (s := 0) hb (by ring)).symm
    have had : a = d := by
      calc
        a = (b * a) / b := ha
        _ = (b * d) / b := hba'
        _ = d := hd'.symm
    exact ⟨had, hcd⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩
    rw [hsucc]

-- ============================================================
-- §5. ПОТОЧЕЧНЫЙ КРИТЕРИЙ: (d_i = d ∧ d_{i+1} = d) ⟺ интервал для r_i
-- ============================================================

/-- Поточечная версия (верна для любой орбиты n/p, любого i, без каких-либо
условий на порядок!): пара подряд идущих цифр (d, d) на позиции i есть ⟺
интервальный критерий выполнен для остатка r_i. -/
lemma dg_pair_iff_interval (p b n d i : ℕ) (hp : 0 < p) (hb : 0 < b) (hd : d < b) :
    dg_dn p b n i = d ∧ dg_dn p b n (i + 1) = d ↔ dg_interval p b d (dg_rn p b n i) := by
  have hfloor : (b ^ 2 * dg_rn p b n i) / p = b * dg_dn p b n i + dg_dn p b n (i + 1) :=
    dg_floor_two_n p b n i hp
  have hrep :
      b * dg_dn p b n i + dg_dn p b n (i + 1) = (b + 1) * d
        ↔ dg_dn p b n i = d ∧ dg_dn p b n (i + 1) = d :=
    dg_digit_rep_iff hb (dg_dn_lt p b n i hp hb) (dg_dn_lt p b n (i + 1) hp hb) hd
  constructor
  · intro hpair
    have hdiv : (b ^ 2 * dg_rn p b n i) / p = (b + 1) * d := by
      rw [hfloor]
      exact hrep.mpr hpair
    simpa [dg_interval] using
      (dg_div_eq_iff p ((b + 1) * d) (b ^ 2 * dg_rn p b n i) hp).mp hdiv
  · intro hinter
    have hdiv : (b ^ 2 * dg_rn p b n i) / p = (b + 1) * d := by
      exact (dg_div_eq_iff p ((b + 1) * d) (b ^ 2 * dg_rn p b n i) hp).mpr
        (by simpa [dg_interval] using hinter)
    have heq : b * dg_dn p b n i + dg_dn p b n (i + 1) = (b + 1) * d := by
      rwa [← hfloor]
    exact hrep.mp heq

-- ============================================================
-- §6. FULL p: БИЕКЦИЯ i ↦ r_i (range (p−1)) ↔ Icc 1 (p−1)
-- ============================================================

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p). -/
lemma dg_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- Инъективность степеней примитивного корня: из (↑b)^i = (↑b)^j и
i, j < p−1 следует i = j (порядок p−1 делит i−j по модулю p−1). -/
theorem dg_zmod_pow_inj (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) {i j : ℕ} (hi : i < p - 1) (hj : j < p - 1)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    omega
  have hcong : i ≡ j [MOD p - 1] := by
    simpa [hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность остатков: r_i = r_j и i, j < p−1 → i = j (n = 1). -/
theorem dg_hinj_lt (p b : ℕ) [Fact p.Prime] (hord : orderOf (b : ZMod p) = p - 1)
    {i j : ℕ} (hi : i < p - 1) (hj : j < p - 1)
    (h : dg_rn p b 1 i = dg_rn p b 1 j) : i = j := by
  have hz0 : ((b ^ i % p : ℕ) : ZMod p) = ((b ^ j % p : ℕ) : ZMod p) := by
    exact congrArg (fun x : ℕ => (x : ZMod p)) (by simpa [dg_rn] using h)
  have hz1 : ((b ^ i : ℕ) : ZMod p) = ((b ^ j : ℕ) : ZMod p) := by
    simpa [dg_zmod_mod_natCast] using hz0
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa using hz1
  exact dg_zmod_pow_inj p b hord hi hj hpow

/-- Set.InjOn-форма (для кардинальностей Finset): инъективна на range (p−1). -/
theorem dg_injOn (p b : ℕ) [Fact p.Prime] (hord : orderOf (b : ZMod p) = p - 1) :
    Set.InjOn (fun i : ℕ => dg_rn p b 1 i) (Finset.range (p - 1) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < p - 1 := by simpa using hi
  have hj' : j < p - 1 := by simpa using hj
  exact dg_hinj_lt p b hord hi' hj' h

/-- Остаток r_i ≠ 0 (n = 1, p простое, gcd(b,p) = 1): p ∤ b^i. -/
theorem dg_rn_one_ne_zero (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (i : ℕ) :
    dg_rn p b 1 i ≠ 0 := by
  intro hz
  have hpd : p ∣ b ^ i := Nat.dvd_of_mod_eq_zero (by simpa [dg_rn] using hz)
  have hc : Nat.Coprime (b ^ i) p := hcop.pow_left i
  have hg : p ∣ Nat.gcd (b ^ i) p := Nat.dvd_gcd hpd (dvd_refl p)
  have hg1 : Nat.gcd (b ^ i) p = 1 := hc.gcd_eq_one
  have hp1 : p = 1 := (Nat.dvd_one.mp (by simpa [hg1] using hg))
  have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  omega

/-- Образ в Icc 1 (p−1): для i < p−1 выполнено r_i ∈ Icc 1 (p−1). -/
theorem dg_map_mem (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    ∀ i, i < p - 1 → dg_rn p b 1 i ∈ Finset.Icc 1 (p - 1) := by
  intro i hi
  rw [Finset.mem_Icc]
  constructor
  · have hpz : 0 < dg_rn p b 1 i := Nat.pos_of_ne_zero (dg_rn_one_ne_zero p b hcop i)
    omega
  · have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    have hlt : dg_rn p b 1 i < p := dg_rn_lt p b 1 i (by omega)
    omega

/-- Сюръективность: всякий x ∈ Icc 1 (p−1) есть r_i для i < p−1.
Доказательство по мощности: образ S инъективного отображения range (p−1)
имеет card p−1 и лежит в Icc 1 (p−1), у которого card тоже p−1 ⟹ S = Icc. -/
theorem dg_surj_mem (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    ∀ x, x ∈ Finset.Icc 1 (p - 1) → ∃ i, i < p - 1 ∧ dg_rn p b 1 i = x := by
  classical
  intro x hx
  let S : Finset ℕ := (Finset.range (p - 1)).image (fun i : ℕ => dg_rn p b 1 i)
  have hSsub : S ⊆ Finset.Icc 1 (p - 1) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    exact dg_map_mem p b hcop a (Finset.mem_range.mp ha)
  have hcardS : S.card = p - 1 := by
    unfold S
    exact (Finset.card_image_of_injOn (dg_injOn p b hord)).trans (Finset.card_range (p - 1))
  have hcardI : (Finset.Icc 1 (p - 1)).card = p - 1 := by
    rw [Nat.card_Icc]
    omega
  have hEq : S = Finset.Icc 1 (p - 1) := by
    exact Finset.eq_of_subset_of_card_le hSsub (by rw [hcardI, hcardS])
  have hxS : x ∈ S := by
    simpa [hEq] using hx
  rw [Finset.mem_image] at hxS
  rcases hxS with ⟨a, ha, rfl⟩
  exact ⟨a, Finset.mem_range.mp ha, rfl⟩

-- ============================================================
-- §7. ТЕОРЕМА 12ooo (ДИАГОНАЛИ (d,d), full-reptend p)
-- ============================================================

/-- Теорема 12ooo (ДИАГОНАЛИ (d,d)). Для простого p, базы b ≥ 2, полного
периода (порядок b по модулю p равен p−1, т.е. T = ord = p−1) и взаимно
простого b: пара подряд идущих цифр (d,d) в периоде 1/p есть (позиции
i = 0..p−2; период рассматривается как бесконечное повторение, так что пара
(d_{p−2}, d_0) — «склейка» — тоже учитывается, что отвечает остатку r_{p−2})
⟺ интервал [((b+1)·d·p)/b², (((b+1)·d+1)·p)/b²) содержит целое r ∈ [1, p−1],
т.е. ((b+1)·d)·p ≤ b²·r < (((b+1)·d)+1)·p. Для b = 10: [11·d·p/100, (11·d+1)·p/100).
Цифры/остатки: r_i = (b^i) % p, d_i = (b·r_i)/p (r_0 = 1). -/
theorem dg_full_diagonal_iff (p b d : ℕ) [Fact p.Prime] (hb : 2 ≤ b) (hd : d < b)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    (∃ i < p - 1, dg_dn p b 1 i = d ∧ dg_dn p b 1 (i + 1) = d)
      ↔ ∃ r ∈ Finset.Icc 1 (p - 1), dg_interval p b d r := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hb0 : 0 < b := by omega
  constructor
  · intro h
    rcases h with ⟨i, hi, hpair⟩
    have hinter : dg_interval p b d (dg_rn p b 1 i) :=
      (dg_pair_iff_interval p b 1 d i hp hb0 hd).mp hpair
    exact ⟨dg_rn p b 1 i, dg_map_mem p b hcop i hi, hinter⟩
  · intro h
    rcases h with ⟨r, hrm, hinter⟩
    rcases dg_surj_mem p b hcop hord r hrm with ⟨i, hi, hri⟩
    have hpair : dg_dn p b 1 i = d ∧ dg_dn p b 1 (i + 1) = d :=
      (dg_pair_iff_interval p b 1 d i hp hb0 hd).mpr (by simpa [hri] using hinter)
    exact ⟨i, hi, hpair⟩

-- ============================================================
-- §8. ТЕОРЕМА 12rrr (ДИАГОНАЛИ n-th: орбита числителя n)
-- ============================================================

/-- Теорема 12rrr (ДИАГОНАЛИ n-th). Для k-го рептенда — периода длины
T = (p−1)/k разложения n/p (орбита числителя n: r_i = (n·b^i) % p,
i = 0..T−1): пара подряд идущих цифр (d,d) в периоде есть ⟺ тот же интервал
[((b+1)·d·p)/b², (((b+1)·d+1)·p)/b²) содержит остаток r_i ИЗ ОРБИТЫ
(т.е. интервальный критерий выполнен для некоторого r_i, i < T).
Верно для любой длины T (в частности T = (p−1)/k или T = p−1). -/
theorem dg_orbit_diagonal_iff (p b n d T : ℕ) [Fact p.Prime] (hb : 2 ≤ b)
    (hd : d < b) :
    (∃ i < T, dg_dn p b n i = d ∧ dg_dn p b n (i + 1) = d)
      ↔ ∃ i < T, dg_interval p b d (dg_rn p b n i) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hb0 : 0 < b := by omega
  constructor
  · intro h
    rcases h with ⟨i, hi, hpair⟩
    exact ⟨i, hi, (dg_pair_iff_interval p b n d i hp hb0 hd).mp hpair⟩
  · intro h
    rcases h with ⟨i, hi, hinter⟩
    exact ⟨i, hi, (dg_pair_iff_interval p b n d i hp hb0 hd).mpr hinter⟩

end

end Diagonals
