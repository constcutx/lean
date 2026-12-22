import Mathlib

import x_alt_half
import orbit_legendre

set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

/-!
# x_alt_half_full2.lean — ОБЩИЙ ψ₄ (ЛЮБОЙ p ≡ 5 (mod 8)) ЧЕРЕЗ КЛАССЫ C_j: xh_main БЕЗ АКСИОМ

В x_alt_half_full.lean (namespace XAltHalfFull) конкретный ψ₄ был построен
ТОЛЬКО для p = 13 перебором interval_cases. Здесь строится ψ₄ для ЛЮБОГО
p ≡ 5 (mod 8) (полупериод: orderOf (b : ZMod p) = (p−1)/2) по ПРИМИТИВНОМУ
корню g (гипотеза hg : orderOf (g : ZMod p) = p−1) через КЛАССЫ:

    C_j := { x : ZMod p | ∃ t, x = g^(4·t + j) }   (j = 0..3; t ∈ ℕ БЕЗ
    ограничения — классы инвариантны к t по модулю (p−1)/4, т.к. g^(p−1) = 1;
    индекс j считается по mod 4: C_j = C_{j % 4} как множества);

    b2d_psi p g x := if x = 0 then 0
                     else if x ∈ C₀ then 1 else if x ∈ C₁ then I
                     else if x ∈ C₂ then −1 else −I   (x ≠ 0 лежит ровно в
    одном классе: x = g^m, m < p−1, m ≡ j (mod 4)).

Ключевая лемма значений: b2d_psi(g^m) = I^(m % 4) (b2d_psi_pow), из которой
выводятся ВСЕ аксиомы xh_main для ψ := b2d_psiN p g (ψN r := ψ (r : ZMod p)):
  • b2a_char (hmod — класс mod p; hmul — мультипликативность: (g^m)(g^n) =
    g^(m+n), I^(m%4)·I^(n%4) = I^((m+n)%4); hne0 — значения ±1, ±I ≠ 0);
  • ψ(b) = −1: b = g^a (примитивность), a чётно (b^((p−1)/2) = 1, порядок
    g делит a·(p−1)/2) и 4 ∤ a (иначе b^((p−1)/4) = 1, но порядок b =
    (p−1)/2 = 2·(p−1)/4) ⟹ a ≡ 2 (mod 4) ⟹ b = g^(4t+2) ∈ C₂ ⟹ ψ(b) = I² = −1;
  • hOrb: ψ(r) = ±1 на орбите: r = b^i mod p, b = g^(4t+2) ⟹
    ψ(r) = I^((4t+2)i mod 4) = (−1)^i;
  • hNRe: Re ψ(r) = 0 вне орбиты: r ∉ ⟨b⟩ ⟹ r — не-квадратичный вычет ⟹
    dlog-показатель m(r) НЕЧЁТЕН (иначе r = (g^{m/2})² = b^t по индексу 2
    подгруппы — ol_square_mem_powers из orbit_legendre) ⟹ ψ(r) = ±I.
После этого XAltHalf.xh_main применяется БЕЗ абстрактных гипотез (только
p % 8 = 5, примитивность g, порядок b):

  xh_main_full (p b g) : Σ_{i<T} d_i·ψ₄(r_i) = (b+1)·Re B₁,ψ₄
  b2d_digit_full     : Σ_{i<T} d_i·(−1)^i = (b+1)·Re B₁,ψ₄   (ψ₄(r_i) = (−1)^i)

САМОДОСТАТОЧНОСТЬ: import Mathlib + x_alt_half (XAltHalf.xh_main/xh_orbit,
XAltHalfPre.b2a_char/b2a_bern, ConvS3Real.r3_r/r3_d/r3_zmod_mod_natCast/
r3_zmod_pow_inj/r3_surj_mem) + orbit_legendre (OrbitLegendre.ol_pow_two_mul,
ol_T_two_mul, ol_b_ne_zero, ol_square_mem_powers, ol_zmod_ne_zero_of_ne_zero_lt);
namespace XAltHalfFull2, префикс b2d_. БЕЗ sorry.
-/

noncomputable section

open scoped BigOperators

namespace XAltHalfFull2

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ: классы C_j, ψ₄ : ZMod p → ℂ, ψN : ℕ → ℂ
-- ============================================================

/-- Класс C_j = {g^(4t+j) : t : ℕ} ⊆ ZMod p (j ∈ ℕ, «по модулю 4»:
C_j = C_{j mod 4}; при p ≡ 5 (mod 8) классы C₀..C₃ разбивают ненулевые
элементы). -/
def b2d_cls (p g j : ℕ) : Set (ZMod p) :=
  {x | ∃ t : ℕ, x = (g : ZMod p) ^ (4 * t + j)}

/-- ψ₄ : ZMod p → ℂ — характер порядка 4 по примитивному корню g:
ψ₄(g^(4t)) = 1, ψ₄(g^(4t+1)) = I, ψ₄(g^(4t+2)) = −1, ψ₄(g^(4t+3)) = −I,
ψ₄(0) = 0. -/
noncomputable def b2d_psi (p g : ℕ) : ZMod p → ℂ := by
  classical
  exact fun x =>
    if x = 0 then 0
    else if x ∈ b2d_cls p g 0 then 1
    else if x ∈ b2d_cls p g 1 then Complex.I
    else if x ∈ b2d_cls p g 2 then -1
    else -Complex.I

/-- ψ₄ на натуральных вычетах: ψN(r) = ψ₄(r mod p). -/
def b2d_psiN (p g : ℕ) (r : ℕ) : ℂ := b2d_psi p g (r : ZMod p)

-- ============================================================
-- §2. АРИФМЕТИКА p ≡ 5 (mod 8) (p−1 = 4·((p−1)/4), T = 2·((p−1)/4))
-- ============================================================

/-- 0 < p − 1 из p ≥ 2. -/
lemma b2d_pm1_pos (p : ℕ) [Fact p.Prime] : 0 < p - 1 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- p ≡ 5 (mod 8) ⟹ 5 ≤ p. -/
lemma b2d_p_ge5 (p : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5) : 5 ≤ p := by
  have hdm : p = 8 * (p / 8) + p % 8 := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod p 8).symm
  rw [hdm, hp5]
  omega

/-- p ≡ 5 (mod 8) ⟹ p ≠ 2 (p нечётно). -/
lemma b2d_p_ne_two (p : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5) : p ≠ 2 := by
  intro h
  rw [h] at hp5
  norm_num at hp5

/-- 4 ≤ p−1 из p ≥ 5. -/
lemma b2d_pm1_ge4 (p : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5) : 4 ≤ p - 1 := by
  have h5 : 5 ≤ p := b2d_p_ge5 p hp5
  simpa using (Nat.sub_le_sub_right h5 1)

/-- 0 < (p−1)/4 (q ≥ 1). -/
lemma b2d_q_pos (p : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5) : 0 < (p - 1) / 4 := by
  exact Nat.div_pos (b2d_pm1_ge4 p hp5) (by norm_num : 0 < 4)

/-- p−1 = 4·(2·(p/8) + 1) (явное представление: p = 8·(p/8)+5). -/
lemma b2d_pm1_4mul (p : ℕ) (hp5 : p % 8 = 5) : p - 1 = 4 * (2 * (p / 8) + 1) := by
  have hdm : p = 8 * (p / 8) + p % 8 := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod p 8).symm
  rw [hp5] at hdm
  have h1 : p - 1 = 8 * (p / 8) + 4 := by omega
  rw [h1]
  ring

/-- p−1 = 4·((p−1)/4) (4 | p−1). -/
lemma b2d_pm1_eq_4q (p : ℕ) (hp5 : p % 8 = 5) : p - 1 = 4 * ((p - 1) / 4) := by
  have hm0 : (p - 1) % 4 = 0 := by
    rw [b2d_pm1_4mul p hp5]
    exact Nat.mod_eq_zero_of_dvd ⟨2 * (p / 8) + 1, rfl⟩
  have hm := (Nat.div_add_mod (p - 1) 4)
  rw [hm0] at hm
  exact by
    simpa [Nat.mul_comm, Nat.add_comm] using hm.symm

/-- T = (p−1)/2 = 2·((p−1)/4) (порядок b вдвое больше q). -/
lemma b2d_T_eq_2q (p : ℕ) (hp5 : p % 8 = 5) : (p - 1) / 2 = 2 * ((p - 1) / 4) := by
  have hq : p - 1 = 4 * ((p - 1) / 4) := b2d_pm1_eq_4q p hp5
  have hdiv : (p - 1) / 2 = 2 * ((p - 1) / 4) := by
    exact ConvS3Real.s3_nat_div_eq (m := p - 1) (q := 2 * ((p - 1) / 4)) (d := 2) (s := 0)
      (by norm_num)
      (by
        calc
          p - 1 = 4 * ((p - 1) / 4) := hq
          _ = (2 * ((p - 1) / 4)) * 2 := by ring
          _ = (2 * ((p - 1) / 4)) * 2 + 0 := by simp)
  exact hdiv

-- ============================================================
-- §3. СТЕПЕНИ I (ℂ): I⁴ = 1, редукция показателя по mod 4
-- ============================================================

private lemma b2d_I_sq : Complex.I ^ 2 = -1 := by
  rw [pow_two]
  exact Complex.I_mul_I

private lemma b2d_I_cb : Complex.I ^ 3 = -Complex.I := by
  calc
    Complex.I ^ 3 = Complex.I ^ 2 * Complex.I ^ 1 := by
      rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add]
    _ = -Complex.I := by
      rw [b2d_I_sq]
      simp

/-- I⁴ = 1. -/
lemma b2d_I_pow_four : Complex.I ^ 4 = 1 := by norm_num

/-- I^k = I^(k % 4) (показатель по модулю 4). -/
lemma b2d_I_pow_mod4 (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  have hk : k = k % 4 + 4 * (k / 4) := (Nat.mod_add_div k 4).symm
  calc
    Complex.I ^ k = Complex.I ^ (k % 4 + 4 * (k / 4)) :=
      congrArg (fun e : ℕ => Complex.I ^ e) hk
    _ = Complex.I ^ (k % 4) * Complex.I ^ (4 * (k / 4)) := by rw [pow_add]
    _ = Complex.I ^ (k % 4) * 1 := by
      congr 1
      rw [pow_mul Complex.I 4 (k / 4)]
      rw [b2d_I_pow_four]
      simp
    _ = Complex.I ^ (k % 4) := by simp

/-- I^(2u) = (−1)^u. -/
lemma b2d_I_pow_two_mul (u : ℕ) : Complex.I ^ (2 * u) = (-1 : ℂ) ^ u := by
  calc
    Complex.I ^ (2 * u) = (Complex.I ^ 2) ^ u := pow_mul Complex.I 2 u
    _ = (-1 : ℂ) ^ u := by
      congr 1
      rw [pow_two]
      exact Complex.I_mul_I

/-- I^(2u+1) = I·(−1)^u. -/
lemma b2d_I_pow_odd (u : ℕ) : Complex.I ^ (2 * u + 1) = Complex.I * (-1 : ℂ) ^ u := by
  calc
    Complex.I ^ (2 * u + 1) = Complex.I ^ (2 * u) * Complex.I ^ 1 := by rw [pow_add]
    _ = Complex.I ^ (2 * u) * Complex.I := by simp
    _ = Complex.I * (-1 : ℂ) ^ u := by
      rw [b2d_I_pow_two_mul u]
      ring

/-- (−1)^i = ±1. -/
lemma b2d_neg_one_pow_or (i : ℕ) : (-1 : ℂ) ^ i = 1 ∨ (-1 : ℂ) ^ i = -1 := by
  induction i with
  | zero => left; simp
  | succ i ih =>
      rcases ih with hi | hi
      · right
        rw [pow_succ, hi]
        norm_num
      · left
        rw [pow_succ, hi]
        norm_num

-- ============================================================
-- §4. МОДУЛЯРНАЯ АРИФМЕТИКА ℕ: (x % 4·c) % 4 = x % 4, (4t+j) % 4 = j % 4
-- ============================================================

/-- (x % (4·c)) % 4 = x % 4 (4 | 4·c). -/
lemma b2d_mod_mod_four_mul (x c : ℕ) : (x % (4 * c)) % 4 = x % 4 := by
  have hm : x = x % (4 * c) + (4 * c) * (x / (4 * c)) := (Nat.mod_add_div x (4 * c)).symm
  have h40 : (4 * c) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨c, rfl⟩
  have hx : x % 4 = (x % (4 * c)) % 4 := by
    rw [hm, Nat.add_mod, Nat.mul_mod, h40]
    simp [Nat.mod_mod]
  exact hx.symm

/-- (x % (p−1)) % 4 = x % 4 при p ≡ 5 (mod 8) (4 | p−1). -/
lemma b2d_mod_pm1_mod4 (p : ℕ) (hp5 : p % 8 = 5) (x : ℕ) : (x % (p - 1)) % 4 = x % 4 := by
  rw [b2d_pm1_4mul p hp5]
  exact b2d_mod_mod_four_mul x (2 * (p / 8) + 1)

/-- (4·t + j) % 4 = j % 4. -/
lemma b2d_exp4_mod (t j : ℕ) : (4 * t + j) % 4 = j % 4 := by
  rw [Nat.add_mod, Nat.mul_mod]
  have h40 : 4 % 4 = 0 := by norm_num
  rw [h40]
  simp [Nat.mod_mod]

-- ============================================================
-- §5. ПРИМИТИВНЫЙ КОРЕНЬ g: g ≠ 0, степени сюръективны на ненулевые
-- ============================================================

/-- g ≠ 0 в ZMod p (0 не имеет положительного порядка). -/
lemma b2d_g_ne_zero (p g : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1) :
    (g : ZMod p) ≠ 0 := by
  have hpow1 : (g : ZMod p) ^ (p - 1) = 1 := by
    simpa [hg] using (pow_orderOf_eq_one (x := (g : ZMod p)))
  intro hz
  have h0 : (0 : ZMod p) ^ (p - 1) = 1 := by simpa [hz] using hpow1
  have h0' : (0 : ZMod p) ^ (p - 1) = 0 := by
    exact zero_pow (ne_of_gt (b2d_pm1_pos p))
  exact one_ne_zero ((h0'.symm.trans h0).symm)

/-- Степени ненулевого g не зануляются. -/
lemma b2d_g_pow_ne_zero (p g : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1)
    (m : ℕ) : (g : ZMod p) ^ m ≠ 0 := by
  exact pow_ne_zero m (b2d_g_ne_zero p g hg)

/-- Ненулевой элемент ZMod p взаимно прост с p. -/
lemma b2d_coprime_of_zmod_ne_zero (p a : ℕ) [Fact p.Prime] (ha : (a : ZMod p) ≠ 0) :
    Nat.Coprime a p := by
  have hmod : a % p ≠ 0 := by
    intro hz
    apply ha
    calc
      (a : ZMod p) = ((a % p : ℕ) : ZMod p) := (ConvS3Real.r3_zmod_mod_natCast p a).symm
      _ = 0 := by simp [hz]
  have hnd : ¬ p ∣ a := by
    intro hd
    exact hmod (Nat.mod_eq_zero_of_dvd hd)
  have hcop' : p.Coprime a := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hnd
  exact Nat.coprime_comm.mpr hcop'

/-- g взаимно прост с p. -/
lemma b2d_coprime_g (p g : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1) :
    Nat.Coprime g p :=
  b2d_coprime_of_zmod_ne_zero p g (b2d_g_ne_zero p g hg)

/-- Редукция показателя по модулю p−1: g^a = g^(a % (p−1)). -/
lemma b2d_pow_mod (p g a : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1) :
    (g : ZMod p) ^ a = (g : ZMod p) ^ (a % (p - 1)) := by
  have hpowT : (g : ZMod p) ^ (p - 1) = 1 := by
    simpa [hg] using (pow_orderOf_eq_one (x := (g : ZMod p)))
  calc
    (g : ZMod p) ^ a
        = (g : ZMod p) ^ ((p - 1) * (a / (p - 1)) + a % (p - 1)) := by
          congr 1
          calc
            a = a % (p - 1) + (p - 1) * (a / (p - 1)) := (Nat.mod_add_div a (p - 1)).symm
            _ = (p - 1) * (a / (p - 1)) + a % (p - 1) := by rw [Nat.add_comm]
    _ = ((g : ZMod p) ^ (p - 1)) ^ (a / (p - 1)) * (g : ZMod p) ^ (a % (p - 1)) := by
          rw [pow_add, pow_mul]
    _ = (g : ZMod p) ^ (a % (p - 1)) := by
          rw [hpowT]
          simp

/-- ДИСКРЕТНЫЙ ЛОГАРИФМ ПО ПРИМИТИВНОМУ КОРНЮ: x ≠ 0 ⟹ ∃ m < p−1,
x = g^m. (Сюръективность степеней g: канонический представитель x.val ∈
Icc 1 (p−1) попадает в образ i ↦ (g^i)%p — ConvS3Real.r3_surj_mem.) -/
lemma b2d_dlog (p g : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1)
    (x : ZMod p) (hx0 : x ≠ 0) : ∃ m : ℕ, m < p - 1 ∧ x = (g : ZMod p) ^ m := by
  classical
  haveI : NeZero p := ⟨by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega⟩
  have hcop : Nat.Coprime g p := b2d_coprime_g p g hg
  have hv : ((x.val : ℕ) : ZMod p) = x := (ZMod.natCast_zmod_val x)
  have hvlt : x.val < p := ZMod.val_lt x
  have hvne : x.val ≠ 0 := by
    intro hz
    apply hx0
    calc
      x = ((x.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val x).symm
      _ = 0 := by simp [hz]
  have hIcc : x.val ∈ Finset.Icc 1 (p - 1) := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  rcases ConvS3Real.r3_surj_mem p g hcop hg x.val hIcc with ⟨i, hi, hri⟩
  refine ⟨i, hi, ?_⟩
  calc
    x = ((x.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val x).symm
    _ = ((ConvS3Real.r3_r p g i : ℕ) : ZMod p) := by rw [← hri]
    _ = (g : ZMod p) ^ i := by
      unfold ConvS3Real.r3_r
      rw [ConvS3Real.r3_zmod_mod_natCast p (g ^ i), Nat.cast_pow]

-- ============================================================
-- §6. КЛАССЫ: членство g^m ∈ C_{m%4}, РАЗБИЕНИЕ (дизъюнктность mod 4)
-- ============================================================

/-- g^m ∈ C_{m % 4} (t = m/4: m = 4·(m/4) + m%4). -/
lemma b2d_cls_exp (p g m : ℕ) : (g : ZMod p) ^ m ∈ b2d_cls p g (m % 4) := by
  unfold b2d_cls
  refine ⟨m / 4, ?_⟩
  congr 1
  have hm : m = 4 * (m / 4) + m % 4 := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using (Nat.div_add_mod m 4).symm
  exact hm

/-- Дизъюнктность классов (mod 4): x ≠ 0, x ∈ C_j ∩ C_k ⟹ j ≡ k (mod 4).
Доказательство: dlog x = g^m (m < p−1); g^m = g^(4t+j) = g^(4s+k) ⟹
редукция показателей mod (p−1) и инъективность степеней (порядок p−1)
⟹ m = (4t+j)%(p−1) = (4s+k)%(p−1); mod 4 (4 | p−1): j%4 = k%4. -/
lemma b2d_cls_disj (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) {x : ZMod p} {j k : ℕ}
    (hx0 : x ≠ 0) (hxj : x ∈ b2d_cls p g j) (hxk : x ∈ b2d_cls p g k) :
    j % 4 = k % 4 := by
  rcases b2d_dlog p g hg x hx0 with ⟨m, hm, hxm⟩
  rcases hxj with ⟨t, hxt⟩
  rcases hxk with ⟨s, hxs⟩
  have hpow1 : (g : ZMod p) ^ m = (g : ZMod p) ^ ((4 * t + j) % (p - 1)) := by
    calc
      (g : ZMod p) ^ m = x := hxm.symm
      _ = (g : ZMod p) ^ (4 * t + j) := hxt
      _ = (g : ZMod p) ^ ((4 * t + j) % (p - 1)) := b2d_pow_mod p g (4 * t + j) hg
  have hme1 : m = (4 * t + j) % (p - 1) :=
    ConvS3Real.r3_zmod_pow_inj p g hg hm (Nat.mod_lt (4 * t + j) (b2d_pm1_pos p)) hpow1
  have hpow2 : (g : ZMod p) ^ m = (g : ZMod p) ^ ((4 * s + k) % (p - 1)) := by
    calc
      (g : ZMod p) ^ m = x := hxm.symm
      _ = (g : ZMod p) ^ (4 * s + k) := hxs
      _ = (g : ZMod p) ^ ((4 * s + k) % (p - 1)) := b2d_pow_mod p g (4 * s + k) hg
  have hme2 : m = (4 * s + k) % (p - 1) :=
    ConvS3Real.r3_zmod_pow_inj p g hg hm (Nat.mod_lt (4 * s + k) (b2d_pm1_pos p)) hpow2
  have heq : (4 * t + j) % (p - 1) = (4 * s + k) % (p - 1) := by
    calc
      (4 * t + j) % (p - 1) = m := hme1.symm
      _ = (4 * s + k) % (p - 1) := hme2
  calc
    j % 4 = ((4 * t + j) % (p - 1)) % 4 := by
      rw [b2d_mod_pm1_mod4 p hp5 (4 * t + j), b2d_exp4_mod t j]
    _ = ((4 * s + k) % (p - 1)) % 4 := by rw [heq]
    _ = k % 4 := by
      rw [b2d_mod_pm1_mod4 p hp5 (4 * s + k), b2d_exp4_mod s k]

/-- x ∈ C_j (j < 4) и k < 4, j ≠ k ⟹ x ∉ C_k (для «цепочки значений» ψ₄). -/
lemma b2d_cls_not_mem_of_ne_mod (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) {x : ZMod p} {j k : ℕ} (hj : j < 4) (hk : k < 4)
    (hne : j ≠ k) (hx0 : x ≠ 0) (hxj : x ∈ b2d_cls p g j) : x ∉ b2d_cls p g k := by
  intro hxk
  have hd := b2d_cls_disj p g hp5 hg hx0 hxk hxj
  have hj' : j % 4 = j := Nat.mod_eq_of_lt hj
  have hk' : k % 4 = k := Nat.mod_eq_of_lt hk
  rw [hk', hj'] at hd
  exact hne hd.symm

-- ============================================================
-- §7. ЗНАЧЕНИЯ ψ₄: на классе C_j (j < 4) значение I^j; ψ(g^m) = I^(m%4)
-- ============================================================

/-- Значение на классе: x ≠ 0, x ∈ C_j, j < 4 ⟹ ψ₄(x) = I^j
(разбор j = 0..3 по цепочке if'ов + дизъюнктность C₀..C₃). -/
lemma b2d_psi_of_cls (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) {x : ZMod p} {j : ℕ} (hj : j < 4)
    (hx0 : x ≠ 0) (hxj : x ∈ b2d_cls p g j) : b2d_psi p g x = Complex.I ^ j := by
  interval_cases j
  · unfold b2d_psi
    simp [hx0, hxj]
  · have hnot0 : x ∉ b2d_cls p g 0 :=
      b2d_cls_not_mem_of_ne_mod p g hp5 hg (by norm_num : (1 : ℕ) < 4)
        (by norm_num : (0 : ℕ) < 4) (by norm_num : (1 : ℕ) ≠ 0) hx0 hxj
    unfold b2d_psi
    simp [hx0, hnot0, hxj]
  · have hnot0 : x ∉ b2d_cls p g 0 :=
      b2d_cls_not_mem_of_ne_mod p g hp5 hg (by norm_num : (2 : ℕ) < 4)
        (by norm_num : (0 : ℕ) < 4) (by norm_num : (2 : ℕ) ≠ 0) hx0 hxj
    have hnot1 : x ∉ b2d_cls p g 1 :=
      b2d_cls_not_mem_of_ne_mod p g hp5 hg (by norm_num : (2 : ℕ) < 4)
        (by norm_num : (1 : ℕ) < 4) (by norm_num : (2 : ℕ) ≠ 1) hx0 hxj
    unfold b2d_psi
    simp [hx0, hnot0, hnot1, hxj]
  · have hnot0 : x ∉ b2d_cls p g 0 :=
      b2d_cls_not_mem_of_ne_mod p g hp5 hg (by norm_num : (3 : ℕ) < 4)
        (by norm_num : (0 : ℕ) < 4) (by norm_num : (3 : ℕ) ≠ 0) hx0 hxj
    have hnot1 : x ∉ b2d_cls p g 1 :=
      b2d_cls_not_mem_of_ne_mod p g hp5 hg (by norm_num : (3 : ℕ) < 4)
        (by norm_num : (1 : ℕ) < 4) (by norm_num : (3 : ℕ) ≠ 1) hx0 hxj
    have hnot2 : x ∉ b2d_cls p g 2 :=
      b2d_cls_not_mem_of_ne_mod p g hp5 hg (by norm_num : (3 : ℕ) < 4)
        (by norm_num : (2 : ℕ) < 4) (by norm_num : (3 : ℕ) ≠ 2) hx0 hxj
    unfold b2d_psi
    simp [hx0, hnot0, hnot1, hnot2, hxj]

/-- КЛЮЧЕВАЯ ЛЕММА ЗНАЧЕНИЙ: ψ₄(g^m) = I^(m % 4) для ЛЮБОГО m. -/
lemma b2d_psi_pow (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (m : ℕ) :
    b2d_psi p g ((g : ZMod p) ^ m) = Complex.I ^ (m % 4) := by
  exact b2d_psi_of_cls p g hp5 hg (Nat.mod_lt m (by norm_num : 0 < 4))
    (b2d_g_pow_ne_zero p g hg m) (b2d_cls_exp p g m)

/-- I ≠ 0 (мнимая компонента 1). -/
private lemma b2d_I_ne_zero : Complex.I ≠ 0 := by
  intro h
  have him : (1 : ℝ) = 0 := by
    simpa using congrArg Complex.im h
  norm_num at him

/-- ψ₄(x) ≠ 0 для x ≠ 0: x = g^m, ψ(g^m) = I^(m%4) = ±1, ±I ≠ 0. -/
lemma b2d_psi_ne_zero (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (x : ZMod p) (hx0 : x ≠ 0) :
    b2d_psi p g x ≠ 0 := by
  rcases b2d_dlog p g hg x hx0 with ⟨m, _hm, hxm⟩
  rw [hxm]
  rw [b2d_psi_pow p g hp5 hg m]
  by_cases h0 : m % 4 = 0
  · rw [h0]
    norm_num
  · by_cases h1 : m % 4 = 1
    · rw [h1]
      simpa using b2d_I_ne_zero
    · by_cases h2 : m % 4 = 2
      · rw [h2]
        rw [b2d_I_sq]
        norm_num
      · have h3 : m % 4 = 3 := by omega
        rw [h3]
        rw [b2d_I_cb]
        exact neg_ne_zero.mpr b2d_I_ne_zero

-- ============================================================
-- §8. АКСИОМЫ b2a_char ДЛЯ ψ := b2d_psiN p g (hmod/hmul/hne0)
-- ============================================================

/-- x % p ≠ 0 ⟹ (x : ZMod p) ≠ 0. -/
lemma b2d_cast_ne_zero (p x : ℕ) [Fact p.Prime] (hx : x % p ≠ 0) : (x : ZMod p) ≠ 0 := by
  intro hz
  have hz' : ((x % p : ℕ) : ZMod p) = 0 := by
    rw [ConvS3Real.r3_zmod_mod_natCast p x]
    exact hz
  have hlt : x % p < p := Nat.mod_lt x (by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega)
  exact OrbitLegendre.ol_zmod_ne_zero_of_ne_zero_lt p (x % p) hx hlt hz'

/-- hmod: ψN зависит только от класса mod p. -/
lemma b2d_hmod (p g : ℕ) (x : ℕ) : b2d_psiN p g (x % p) = b2d_psiN p g x := by
  unfold b2d_psiN
  congr 1
  exact ConvS3Real.r3_zmod_mod_natCast p x

/-- Мультипликативность ψ₄ на ненулевых элементах ZMod p:
ψ(x·y) = ψ(x)·ψ(y) (dlog: x = g^m, y = g^n; ψ(g^{m+n}) = I^((m+n)%4);
I-показатели мультипликативны). -/
lemma b2d_psi_mul (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (x y : ZMod p) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    b2d_psi p g (x * y) = b2d_psi p g x * b2d_psi p g y := by
  rcases b2d_dlog p g hg x hx0 with ⟨m, _hm, hxm⟩
  rcases b2d_dlog p g hg y hy0 with ⟨n, _hn, hyn⟩
  rw [hxm, hyn]
  rw [← pow_add]
  rw [b2d_psi_pow p g hp5 hg (m + n), b2d_psi_pow p g hp5 hg m, b2d_psi_pow p g hp5 hg n]
  rw [← b2d_I_pow_mod4 (m + n), ← b2d_I_pow_mod4 m, ← b2d_I_pow_mod4 n]
  rw [pow_add]

/-- hmul (ℕ-версия): ψN мультипликативна на вычетах-единицах. -/
lemma b2d_hmulN (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (x y : ℕ) (hx : x % p ≠ 0) (hy : y % p ≠ 0) :
    b2d_psiN p g (x * y) = b2d_psiN p g x * b2d_psiN p g y := by
  unfold b2d_psiN
  rw [Nat.cast_mul]
  exact b2d_psi_mul p g hp5 hg (x : ZMod p) (y : ZMod p)
    (b2d_cast_ne_zero p x hx) (b2d_cast_ne_zero p y hy)

/-- hne0 (ℕ-версия): ψN не зануляется на вычетах-единицах. -/
lemma b2d_hne0N (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (x : ℕ) (hx : x % p ≠ 0) : b2d_psiN p g x ≠ 0 := by
  unfold b2d_psiN
  exact b2d_psi_ne_zero p g hp5 hg (x : ZMod p) (b2d_cast_ne_zero p x hx)

/-- b2a_char p (b2d_psiN p g): все три аксиомы характера. -/
lemma b2d_char (p g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) : XAltHalfPre.b2a_char p (b2d_psiN p g) := by
  unfold XAltHalfPre.b2a_char
  constructor
  · intro x
    exact b2d_hmod p g x
  · constructor
    · intro x y hx hy
      exact b2d_hmulN p g hp5 hg x y hx hy
    · intro x hx
      exact b2d_hne0N p g hp5 hg x hx

-- ============================================================
-- §9. b ПОРЯДКА (p−1)/2: b = g^(4t+2) ∈ C₂ ⟹ ψ(b) = −1
-- ============================================================

/-- Показатель b чётный: из (b : ZMod p) = g^a следует 2 | a.
(b^((p−1)/2) = 1 ⟹ g^(a·(p−1)/2) = 1 ⟹ порядок g = p−1 делит
a·(p−1)/2 ⟹ 2·T | a·T ⟹ 2 | a.) -/
private lemma b2d_b_exp_even (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    {a : ℕ} (hba : (b : ZMod p) = (g : ZMod p) ^ a) : 2 ∣ a := by
  have hbT : (b : ZMod p) ^ ((p - 1) / 2) = 1 := OrbitLegendre.ol_pow_two_mul p b hord
  have hgaT : (g : ZMod p) ^ (a * ((p - 1) / 2)) = 1 := by
    calc
      (g : ZMod p) ^ (a * ((p - 1) / 2))
          = ((g : ZMod p) ^ a) ^ ((p - 1) / 2) := pow_mul (g : ZMod p) a ((p - 1) / 2)
      _ = (b : ZMod p) ^ ((p - 1) / 2) := by rw [← hba]
      _ = 1 := hbT
  have hdvd : p - 1 ∣ a * ((p - 1) / 2) := by
    simpa [hg] using ((orderOf_dvd_iff_pow_eq_one (x := (g : ZMod p))).mpr hgaT)
  have htwo : p - 1 = 2 * ((p - 1) / 2) := OrbitLegendre.ol_T_two_mul p (b2d_p_ne_two p hp5)
  rcases hdvd with ⟨c, hc⟩
  have hTpos : 0 < (p - 1) / 2 := OrbitLegendre.ol_T_pos p (b2d_p_ne_two p hp5)
  have hc' : a * ((p - 1) / 2) = (2 * c) * ((p - 1) / 2) := by
    nlinarith [hc, htwo]
  refine ⟨c, ?_⟩
  exact Nat.mul_right_cancel hTpos hc'

/-- Если 4 | a (b = g^a), то b^((p−1)/4) = 1 — противоречие с порядком
b = 2·((p−1)/4). Следствие: 4 ∤ a. -/
private lemma b2d_b_exp_not_four (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    {a : ℕ} (hba : (b : ZMod p) = (g : ZMod p) ^ a) : ¬ 4 ∣ a := by
  intro h4
  have hqpos : 0 < (p - 1) / 4 := b2d_q_pos p hp5
  have hbq : (b : ZMod p) ^ ((p - 1) / 4) = 1 := by
    rcases h4 with ⟨w, hw⟩
    have h4q : 4 * ((p - 1) / 4) = p - 1 := (b2d_pm1_eq_4q p hp5).symm
    calc
      (b : ZMod p) ^ ((p - 1) / 4)
          = ((g : ZMod p) ^ a) ^ ((p - 1) / 4) := by rw [hba]
      _ = (g : ZMod p) ^ (a * ((p - 1) / 4)) := (pow_mul (g : ZMod p) a ((p - 1) / 4)).symm
      _ = (g : ZMod p) ^ (4 * w * ((p - 1) / 4)) := by rw [hw]
      _ = (g : ZMod p) ^ (w * (p - 1)) := by
        congr 1
        have hmul : 4 * w * ((p - 1) / 4) = w * (4 * ((p - 1) / 4)) := by ring
        rw [hmul, h4q]
      _ = 1 := by
        have hg1 : (g : ZMod p) ^ (p - 1) = 1 := by
          simpa [hg] using (pow_orderOf_eq_one (x := (g : ZMod p)))
        calc
          (g : ZMod p) ^ (w * (p - 1)) = (g : ZMod p) ^ ((p - 1) * w) :=
            congrArg (fun e : ℕ => (g : ZMod p) ^ e) (Nat.mul_comm w (p - 1))
          _ = ((g : ZMod p) ^ (p - 1)) ^ w := pow_mul (g : ZMod p) (p - 1) w
          _ = 1 := by
            rw [hg1]
            simp
  have hordq : orderOf (b : ZMod p) ∣ (p - 1) / 4 :=
    (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hbq
  have hd : (p - 1) / 2 ∣ (p - 1) / 4 := by
    simpa [hord] using hordq
  have hle : (p - 1) / 2 ≤ (p - 1) / 4 := Nat.le_of_dvd hqpos hd
  have hT2q : (p - 1) / 2 = 2 * ((p - 1) / 4) := b2d_T_eq_2q p hp5
  omega

/-- b = g^(4t+2) для некоторого t: b ∈ C₂. (dlog b = g^a; 2 | a ⟹ a = 2c;
4 ∤ a ⟹ c нечётен ⟹ c = 2t+1 ⟹ a = 4t+2.) -/
lemma b2d_b_exp4 (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ∃ t : ℕ, (b : ZMod p) = (g : ZMod p) ^ (4 * t + 2) := by
  have hb0 : (b : ZMod p) ≠ 0 := OrbitLegendre.ol_b_ne_zero p b (b2d_p_ne_two p hp5) hord
  rcases b2d_dlog p g hg (b : ZMod p) hb0 with ⟨a, _ha, hba⟩
  have h2 : 2 ∣ a := b2d_b_exp_even p b g hp5 hg hord hba
  have hnot4 : ¬ 4 ∣ a := b2d_b_exp_not_four p b g hp5 hg hord hba
  rcases h2 with ⟨c, hc⟩
  have hcodd : ¬ 2 ∣ c := by
    intro h2c
    rcases h2c with ⟨u, hu⟩
    apply hnot4
    refine ⟨u, ?_⟩
    calc
      a = 2 * c := hc
      _ = 2 * (2 * u) := by rw [hu]
      _ = 4 * u := by ring
  have hmod1 : c % 2 = 1 := by
    have hlt : c % 2 < 2 := Nat.mod_lt c (by norm_num)
    by_contra hne
    have h0 : c % 2 = 0 := by omega
    apply hcodd
    refine ⟨c / 2, ?_⟩
    have hm : c = c % 2 + 2 * (c / 2) := (Nat.mod_add_div c 2).symm
    rw [h0] at hm
    simpa using hm
  refine ⟨c / 2, ?_⟩
  have hc3 : c = 2 * (c / 2) + 1 := by
    have hm : c = c % 2 + 2 * (c / 2) := (Nat.mod_add_div c 2).symm
    rw [hmod1] at hm
    rw [Nat.add_comm] at hm
    exact hm
  calc
    (b : ZMod p) = (g : ZMod p) ^ a := hba
    _ = (g : ZMod p) ^ (2 * c) := by rw [hc]
    _ = (g : ZMod p) ^ (2 * (2 * (c / 2) + 1)) :=
      congrArg (fun e : ℕ => (g : ZMod p) ^ e) (congrArg (fun t : ℕ => 2 * t) hc3)
    _ = (g : ZMod p) ^ (4 * (c / 2) + 2) :=
      congrArg (fun e : ℕ => (g : ZMod p) ^ e) (by ring : 2 * (2 * (c / 2) + 1) = 4 * (c / 2) + 2)

/-- ψ₄(b) = −1 (b ∈ C₂ ⟹ ψ = I²). -/
lemma b2d_psi_b (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    b2d_psiN p g b = -1 := by
  unfold b2d_psiN
  rcases b2d_b_exp4 p b g hp5 hg hord with ⟨t, hbt⟩
  calc
    b2d_psi p g (b : ZMod p) = b2d_psi p g ((g : ZMod p) ^ (4 * t + 2)) := by rw [hbt]
    _ = Complex.I ^ ((4 * t + 2) % 4) := b2d_psi_pow p g hp5 hg (4 * t + 2)
    _ = Complex.I ^ (2 % 4) := by rw [b2d_exp4_mod t 2]
    _ = Complex.I ^ 2 := by rw [show (2 : ℕ) % 4 = 2 by norm_num]
    _ = -1 := b2d_I_sq

-- ============================================================
-- §10. ОРБИТА: ψ₄(r_i) = (−1)^i (r_i = b^i mod p), hOrb
-- ============================================================

/-- ψ₄(b^i) = (−1)^i для ЛЮБОГО i (b = g^(4t+2) ⟹
ψ(g^{(4t+2)·i}) = I^((4ti+2i)%4) = I^(2i) = (−1)^i). -/
lemma b2d_psi_pow_b (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) (i : ℕ) :
    b2d_psi p g ((b : ZMod p) ^ i) = (-1 : ℂ) ^ i := by
  rcases b2d_b_exp4 p b g hp5 hg hord with ⟨t, hbt⟩
  calc
    b2d_psi p g ((b : ZMod p) ^ i) = b2d_psi p g ((g : ZMod p) ^ ((4 * t + 2) * i)) := by
      rw [hbt]
      rw [(pow_mul (g : ZMod p) (4 * t + 2) i).symm]
    _ = b2d_psi p g ((g : ZMod p) ^ (4 * (t * i) + 2 * i)) :=
      congrArg (fun e : ℕ => b2d_psi p g ((g : ZMod p) ^ e))
        (by ring : (4 * t + 2) * i = 4 * (t * i) + 2 * i)
    _ = Complex.I ^ ((4 * (t * i) + 2 * i) % 4) := b2d_psi_pow p g hp5 hg (4 * (t * i) + 2 * i)
    _ = (-1 : ℂ) ^ i := by
      have hmod : (4 * (t * i) + 2 * i) % 4 = (2 * i) % 4 := b2d_exp4_mod (t * i) (2 * i)
      rw [hmod]
      calc
        Complex.I ^ ((2 * i) % 4) = Complex.I ^ (2 * i) := (b2d_I_pow_mod4 (2 * i)).symm
        _ = (-1 : ℂ) ^ i := b2d_I_pow_two_mul i

/-- ψ₄(r_i) = (−1)^i для остатков орбиты r_i = (b^i) % p. -/
lemma b2d_psiN_orbit_pow (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) (i : ℕ) :
    b2d_psiN p g (ConvS3Real.r3_r p b i) = (-1 : ℂ) ^ i := by
  unfold b2d_psiN ConvS3Real.r3_r
  have hz : (((b ^ i) % p : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
    calc
      (((b ^ i) % p : ℕ) : ZMod p) = ((b ^ i : ℕ) : ZMod p) := ConvS3Real.r3_zmod_mod_natCast p (b ^ i)
      _ = (b : ZMod p) ^ i := by rw [Nat.cast_pow]
  rw [hz]
  exact b2d_psi_pow_b p b g hp5 hg hord i

/-- hOrb: ψ₄ = ±1 на орбите ⟨b⟩ (значение (−1)^i). -/
lemma b2d_hOrb (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ∀ r : ℕ, r ∈ XAltHalf.xh_orbit p b → b2d_psiN p g r = 1 ∨ b2d_psiN p g r = -1 := by
  intro r hr
  rw [XAltHalf.xh_orbit] at hr
  rw [Finset.mem_image] at hr
  rcases hr with ⟨i, _hi, hri⟩
  rw [← hri, b2d_psiN_orbit_pow p b g hp5 hg hord i]
  exact b2d_neg_one_pow_or i

-- ============================================================
-- §11. hNRe: Re ψ₄ = 0 ВНЕ орбиты (r ∉ ⟨b⟩ ⟹ r — не-вычет ⟹ dlog нечётен)
-- ============================================================

/-- Re (I·(−1)^u) = 0 ((−1)^u = ±1 вещественно). -/
lemma b2d_re_I_mul_neg_one_pow (u : ℕ) : Complex.re (Complex.I * (-1 : ℂ) ^ u) = 0 := by
  rcases (b2d_neg_one_pow_or u) with h1 | hneg1
  · rw [h1]
    norm_num
  · rw [hneg1]
    norm_num

/-- Re ψ₄(g^m) = 0 для нечётного m (ψ = I^(m%4) = ±I). -/
lemma b2d_psi_re_pow_odd (p g m : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hodd : Odd m) :
    Complex.re (b2d_psi p g ((g : ZMod p) ^ m)) = 0 := by
  rcases hodd with ⟨u, hu⟩
  rw [hu]
  rw [b2d_psi_pow p g hp5 hg (2 * u + 1)]
  rw [← b2d_I_pow_mod4 (2 * u + 1)]
  rw [b2d_I_pow_odd u]
  exact b2d_re_I_mul_neg_one_pow u

/-- hNRe: Re ψ₄(r) = 0 для r ∈ Icc 1 (p−1) вне орбиты.
(r ∉ ⟨b⟩ ⟹ (r : ZMod p) = g^m с НЕЧЁТНЫМ m — иначе r = (g^{m/2})² = b^t,
t < (p−1)/2 по индексу 2 подгруппы (ol_square_mem_powers), и r ∈ орбита;
нечётность m ⟹ ψ(r) = ±I ⟹ Re = 0.) -/
lemma b2d_hNRe (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) → r ∉ XAltHalf.xh_orbit p b →
      Complex.re (b2d_psiN p g r) = 0 := by
  intro r hrIcc hrnot
  rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hr2⟩
  have hrlt : r < p := by omega
  have hrz0 : (r : ZMod p) ≠ 0 := OrbitLegendre.ol_zmod_ne_zero_of_ne_zero_lt p r (by omega) hrlt
  rcases b2d_dlog p g hg (r : ZMod p) hrz0 with ⟨m, _hm, hrm⟩
  have hmodd : Odd m := by
    have hlt2 : m % 2 < 2 := Nat.mod_lt m (by norm_num)
    by_cases h1 : m % 2 = 1
    · refine ⟨m / 2, ?_⟩
      have hm2 : m = m % 2 + 2 * (m / 2) := (Nat.mod_add_div m 2).symm
      rw [h1] at hm2
      rw [Nat.add_comm] at hm2
      exact hm2
    · have h0 : m % 2 = 0 := by omega
      have hm2 : m = 2 * (m / 2) := by
        have hm2' : m = m % 2 + 2 * (m / 2) := (Nat.mod_add_div m 2).symm
        rw [h0] at hm2'
        simpa using hm2'
      have hme : m = (m / 2) * 2 := hm2.trans (Nat.mul_comm 2 (m / 2))
      have hpowrel : (g : ZMod p) ^ m = ((g : ZMod p) ^ (m / 2)) ^ 2 := by
        calc
          (g : ZMod p) ^ m = (g : ZMod p) ^ ((m / 2) * 2) :=
            congrArg (fun e : ℕ => (g : ZMod p) ^ e) hme
          _ = ((g : ZMod p) ^ (m / 2)) ^ 2 := pow_mul (g : ZMod p) (m / 2) 2
      rcases (OrbitLegendre.ol_square_mem_powers p b (b2d_p_ne_two p hp5) hord
          ((g : ZMod p) ^ (m / 2)) (b2d_g_pow_ne_zero p g hg (m / 2))) with ⟨t, ht, hbt⟩
      have hmem : r ∈ XAltHalf.xh_orbit p b := by
        rw [XAltHalf.xh_orbit]
        rw [Finset.mem_image]
        refine ⟨t, Finset.mem_range.mpr ht, ?_⟩
        have hz : (r : ZMod p) = (b : ZMod p) ^ t := by
          calc
            (r : ZMod p) = (g : ZMod p) ^ m := hrm
            _ = ((g : ZMod p) ^ (m / 2)) ^ 2 := hpowrel
            _ = (b : ZMod p) ^ t := hbt.symm
        have hnat : r % p = b ^ t % p := by
          have hz' : (r : ZMod p) = ((b ^ t : ℕ) : ZMod p) := by
            simpa [Nat.cast_pow] using hz
          exact (ZMod.natCast_eq_natCast_iff' r (b ^ t) p).mp hz'
        unfold ConvS3Real.r3_r
        calc
          (b ^ t) % p = r % p := hnat.symm
          _ = r := Nat.mod_eq_of_lt hrlt
      exact False.elim (hrnot hmem)
  calc
    Complex.re (b2d_psiN p g r) = Complex.re (b2d_psi p g (r : ZMod p)) := rfl
    _ = Complex.re (b2d_psi p g ((g : ZMod p) ^ m)) := by rw [hrm]
    _ = 0 := b2d_psi_re_pow_odd p g m hp5 hg hmodd

-- ============================================================
-- §12. ФИНАЛ: xh_main БЕЗ абстрактных аксиом (только p % 8 = 5, g, порядок b)
-- ============================================================

/-- hcop b p из порядка b (b ≠ 0). -/
private lemma b2d_coprime_b (p b : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : Nat.Coprime b p :=
  b2d_coprime_of_zmod_ne_zero p b (OrbitLegendre.ol_b_ne_zero p b (b2d_p_ne_two p hp5) hord)

/-- ФИНАЛ (B2, k=2, ОБЩИЙ p ≡ 5 (mod 8)): для полупериода
ord_p(b) = (p−1)/2 и примитивного корня g (orderOf (g : ZMod p) = p−1)
ψ₄ := b2d_psiN p g удовлетворяет всем аксиомам xh_main, поэтому
    X = Σ_{i<T} d_i·ψ₄(r_i) = (b+1)·Re B₁,ψ₄  БЕЗ абстрактных аксиом.
(ψ₄(r_i) = (−1)^i, d_i = r3_d — цифры длинного деления 1/p в базе b.) -/
theorem xh_main_full (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (∑ i ∈ Finset.range ((p - 1) / 2),
        (ConvS3Real.r3_d p b i : ℂ) * b2d_psiN p g (ConvS3Real.r3_r p b i))
      = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p (b2d_psiN p g)) : ℂ) := by
  simpa using (XAltHalf.xh_main p b hp5 (b2d_coprime_b p b hp5 hord) hord
    (ψ := b2d_psiN p g) (b2d_char p g hp5 hg) (b2d_psi_b p b g hp5 hg hord)
    (b2d_hOrb p b g hp5 hg hord) (b2d_hNRe p b g hp5 hg hord))

/-- ЦИФРОВАЯ ФОРМА (общий p ≡ 5 (mod 8), half-reptend): знакопеременная сумма
цифр периода Σ_{i<T} d_i·(−1)^i = (b+1)·Re B₁,ψ₄ (ψ₄(r_i) = (−1)^i). -/
theorem b2d_digit_full (p b g : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (∑ i ∈ Finset.range ((p - 1) / 2), (ConvS3Real.r3_d p b i : ℂ) * (-1 : ℂ) ^ i)
      = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p (b2d_psiN p g)) : ℂ) := by
  calc
    (∑ i ∈ Finset.range ((p - 1) / 2), (ConvS3Real.r3_d p b i : ℂ) * (-1 : ℂ) ^ i)
        = ∑ i ∈ Finset.range ((p - 1) / 2),
            (ConvS3Real.r3_d p b i : ℂ) * b2d_psiN p g (ConvS3Real.r3_r p b i) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [← b2d_psiN_orbit_pow p b g hp5 hg hord i]
    _ = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p (b2d_psiN p g)) : ℂ) :=
          xh_main_full p b g hp5 hg hord

end XAltHalfFull2
