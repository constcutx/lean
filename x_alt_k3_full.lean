import Mathlib

import x_alt_k3
import x_alt_half_full2
import x_13z_int

set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

/-!
# x_alt_k3_full.lean — БЕЗУСЛОВНЫЙ k=3: ψ₆ ЧЕРЕЗ КЛАССЫ mod 6 (D_j) ⟹ x3_main БЕЗ АКСИОМ

В x_alt_k3.lean финальная теорема XAltK3.x3_main доказана ПРИ АБСТРАКТНЫХ
гипотезах-связях hpsi3 (ψ³ = χ₂) и hre_off (2·Re ψ + χ₂ = 0 вне орбиты).
Здесь обе связи ВЫВОДЯТСЯ для конкретного характера порядка 6, построенного
по примитивному корню g (гипотеза hg : orderOf (g : ZMod p) = p−1) и
b = g³ (гипотеза hb3 : (b : ZMod p) = (g : ZMod p)^3):

    D_j := { x : ZMod p | ∃ t, x = g^(6·t + j) }   (j = 0..5; классы mod 6;
    кубы = D₀ ∪ D₃ = подгруппа ⟨b⟩ = орбита, индекс 3);

    b3e_psi w p g x := if x = 0 then 0
                       else if x ∈ D₀ then 1
                       else if x ∈ D₁ then w else if x ∈ D₂ then w²
                       else if x ∈ D₃ then w³ else if x ∈ D₄ then w⁴
                       else w⁵

где w : ℂ — «ζ₆»: примитивный корень 6-й степени, формализованный СИМВОЛИЧЕСКИ
с минимальными свойствами (как гипотезы финальной теоремы; конкретизация
w := (1 + i·√3)/2 возможна отдельно — см. отчёт):
    hw3    : w³ = −1            (из него w⁶ = 1, w⁴ = −w, w⁵ = −w²)
    hw_re  : Re w = 1/2         (класс D₁)
    hw2_re : Re(w²) = −1/2      (класс D₂; Re w⁴ = −1/2, Re w⁵ = 1/2 —
                                 из w⁴ = −w, w⁵ = −w²).

ВЫВОД СВЯЗЕЙ (этапы):
  • hpsi3: (ψ₆(r))³ = (r/p) для r ∈ Icc 1 (p−1): r = g^m (дискретный логарифм,
    b2d_dlog), ψ₆(g^m) = w^(m%6) (b3e_psi_pow) ⟹ LHS = (w³)^(m%6) = (−1)^(m%6);
    RHS: символ Лежандра на g^m: X13zInt.a2_z13_int (p ≡ 7 mod 12 ⟹ p % 4 = 3,
    порядок g = p−1) ⟹ (r/p) = (−1)^m = (−1)^(m%6).  — b3e_hpsi3_unit.
  • hre_off (для r ∈ Icc 1 (p−1), r ∉ орбита): r = g^m, r ∉ ⟨b⟩ = кубы
    ⟹ m % 6 ∉ {0, 3} (иначе r = (g^q)³ ∈ кубы = ⟨b⟩ — b3e_cube_rep +
    b3e_orbit_of_cube, «куб есть степень b» из b = g³ и порядков)
    ⟹ m % 6 ∈ {1, 2, 4, 5} ⟹ ψ₆(r) = w^j с Re-значениями ±1/2,
    χ₂(r) = (−1)^m = (−1)^j: 2·Re ψ + χ₂ = 0.  — b3e_hre_off_unit.

ВАЖНОЕ ОГРАНИЧЕНИЕ (замечено при формализации): гипотеза x3_main hre_off
сформулирована ГЛОБАЛЬНО (∀ r ∉ орбита), а для конкретного ψ она ВЕРНА
только на вычетах r ∈ Icc 1 (p−1): для r = p + x с кубом x левая часть
2·Reψ(r) + χ₂(r) = 3·ψ(x) ≠ 0. Поэтому ФИНАЛ ниже (b3e_identity_3X,
b3e_main_full) — ЛОКАЛЬНАЯ версия сборки x3_main с Icc-ограниченными
гипотезами hpsi3I/hre_offI (это ровно те r, по которым идут суммы свёртки
b2a_convolve/x3_E — b3e_main_full содержит ту же целевую формулу X =
(b+1)·(2·Re B₁,ψ − h₋)/3, но с ВЫВЕДЕННЫМИ связями, а не аксиомами).

САМОДОСТАТОЧНОСТЬ: import Mathlib + x_alt_k3 (XAltK3.x3_*, xh_rehat,
b2a_char/bern, r3_r/r3_d) + x_alt_half_full2 (XAltHalfFull2.b2d_dlog,
b2d_pow_mod, b2d_g_ne_zero, b2d_g_pow_ne_zero, b2d_cast_ne_zero,
b2d_pm1_pos) + x_13z_int (X13zInt.a2_z13_int — символ Лежандра на степени
примитивного корня в ℤ). namespace XAltK3Full, префикс b3e_. БЕЗ sorry.
-/

noncomputable section

open scoped BigOperators

namespace XAltK3Full

-- ============================================================
-- §0. w-МЕХАНИКА (символический ζ₆): w³ = −1 ⟹ w⁶ = 1, w⁴ = −w, w⁵ = −w²;
-- значения Re w^j для j = 1, 2, 4, 5 (из гипотез Re w = 1/2, Re w² = −1/2)
-- ============================================================

/-- w⁶ = 1 из w³ = −1 (гипотеза hw3). -/
lemma b3e_w_pow_six {w : ℂ} (hw3 : w ^ 3 = -1) : w ^ 6 = 1 := by
  calc
    w ^ 6 = w ^ (3 + 3) := congrArg (fun e : ℕ => w ^ e) (by norm_num)
    _ = w ^ 3 * w ^ 3 := by rw [pow_add]
    _ = (-1 : ℂ) * (-1 : ℂ) := by rw [hw3]
    _ = 1 := by norm_num

/-- w^k = w^(k % 6) (показатель по модулю 6, w⁶ = 1). -/
lemma b3e_w_pow_mod6 {w : ℂ} (hw6 : w ^ 6 = 1) (k : ℕ) : w ^ k = w ^ (k % 6) := by
  have hk : k = k % 6 + 6 * (k / 6) := (Nat.mod_add_div k 6).symm
  calc
    w ^ k = w ^ (k % 6 + 6 * (k / 6)) := congrArg (fun e : ℕ => w ^ e) hk
    _ = w ^ (k % 6) * w ^ (6 * (k / 6)) := by rw [pow_add]
    _ = w ^ (k % 6) * 1 := by
      congr 1
      rw [pow_mul w 6 (k / 6), hw6]
      simp
    _ = w ^ (k % 6) := by simp

/-- w⁴ = −w из w³ = −1. -/
lemma b3e_w_pow_four {w : ℂ} (hw3 : w ^ 3 = -1) : w ^ 4 = -w := by
  calc
    w ^ 4 = w ^ (3 + 1) := congrArg (fun e : ℕ => w ^ e) (by norm_num : (4 : ℕ) = 3 + 1)
    _ = w ^ 3 * w ^ 1 := by rw [pow_add]
    _ = (-1 : ℂ) * w := by rw [hw3, pow_one]
    _ = -w := by ring

/-- w⁵ = −(w²) из w³ = −1. -/
lemma b3e_w_pow_five {w : ℂ} (hw3 : w ^ 3 = -1) : w ^ 5 = -(w ^ 2) := by
  calc
    w ^ 5 = w ^ (3 + 2) := congrArg (fun e : ℕ => w ^ e) (by norm_num : (5 : ℕ) = 3 + 2)
    _ = w ^ 3 * w ^ 2 := by rw [pow_add]
    _ = (-1 : ℂ) * w ^ 2 := by rw [hw3]
    _ = -(w ^ 2) := by ring

/-- (Re(−z) : ℂ) = −(Re z : ℂ). -/
lemma b3e_re_neg (z : ℂ) : (Complex.re (-z) : ℂ) = -(Complex.re z : ℂ) := by
  rw [← Complex.ofReal_neg]
  congr 1

/-- Re(w⁴) = −1/2: из w⁴ = −w и Re w = 1/2. -/
lemma b3e_re_w4 {w : ℂ} (hw3 : w ^ 3 = -1)
    (hw_re : (Complex.re w : ℂ) = 1 / 2) : (Complex.re (w ^ 4) : ℂ) = -1 / 2 := by
  calc
    (Complex.re (w ^ 4) : ℂ) = (Complex.re (-w) : ℂ) := by rw [b3e_w_pow_four hw3]
    _ = -(Complex.re w : ℂ) := b3e_re_neg w
    _ = -(1 / 2 : ℂ) := by rw [hw_re]
    _ = -1 / 2 := by ring

/-- Re(w⁵) = 1/2: из w⁵ = −(w²) и Re(w²) = −1/2. -/
lemma b3e_re_w5 {w : ℂ} (hw3 : w ^ 3 = -1)
    (hw2_re : (Complex.re (w ^ 2) : ℂ) = -1 / 2) : (Complex.re (w ^ 5) : ℂ) = 1 / 2 := by
  calc
    (Complex.re (w ^ 5) : ℂ) = (Complex.re (-(w ^ 2)) : ℂ) := by rw [b3e_w_pow_five hw3]
    _ = -(Complex.re (w ^ 2) : ℂ) := b3e_re_neg (w ^ 2)
    _ = -(-1 / 2 : ℂ) := by rw [hw2_re]
    _ = 1 / 2 := by ring

/-- (−1 : ℂ)^k = (−1 : ℂ)^(k % 6). -/
lemma b3e_neg_one_pow_mod6 (k : ℕ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 6) := by
  have hk : k = k % 6 + 6 * (k / 6) := (Nat.mod_add_div k 6).symm
  have hneg6 : (-1 : ℂ) ^ 6 = 1 := by norm_num
  calc
    (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 6 + 6 * (k / 6)) :=
      congrArg (fun e : ℕ => (-1 : ℂ) ^ e) hk
    _ = (-1 : ℂ) ^ (k % 6) * (-1 : ℂ) ^ (6 * (k / 6)) := by rw [pow_add]
    _ = (-1 : ℂ) ^ (k % 6) * 1 := by
      congr 1
      rw [pow_mul (-1 : ℂ) 6 (k / 6), hneg6]
      simp
    _ = (-1 : ℂ) ^ (k % 6) := by simp

/-- Каст ℤ-степени −1 в ℂ: (↑((−1 : ℤ)^m) : ℂ) = (−1 : ℂ)^m (индукция). -/
lemma b3e_int_cast_neg_one_pow (m : ℕ) : ((-1 : ℤ) ^ m : ℂ) = (-1 : ℂ) ^ m := by
  have hcast : ((-1 : ℤ) : ℂ) = (-1 : ℂ) := by norm_num
  exact congrArg (fun z : ℂ => z ^ m) hcast

/-- Ветви k % 6 ∈ {1,2,4,5} при k % 6 < 6 и k % 6 ∉ {0,3}. -/
lemma b3e_mod6_cases {k : ℕ} (hk : k < 6) (hne : ¬ (k = 0 ∨ k = 3)) :
    k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
  interval_cases k
  · exfalso
    exact hne (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso
    exact hne (Or.inr rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- «Rê-гашение» вне кубов: для k ∈ {1,2,4,5} (значения w^j = ζ₆^j при
ψ₆ = ζ₆): 2·Re(w^k) + (−1)^k = 0 (в ℂ). -/
lemma b3e_re_off_aux {w : ℂ} {k : ℕ} (hw3 : w ^ 3 = -1)
    (hw_re : (Complex.re w : ℂ) = 1 / 2)
    (hw2_re : (Complex.re (w ^ 2) : ℂ) = -1 / 2)
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) :
    (2 : ℂ) * (Complex.re (w ^ k) : ℂ) + (-1 : ℂ) ^ k = 0 := by
  rcases hk with h1 | h2 | h4 | h5
  · rw [h1]
    have hn : (-1 : ℂ) ^ 1 = -1 := by norm_num
    rw [pow_one, hn]
    rw [hw_re]
    ring
  · rw [h2]
    have hn : (-1 : ℂ) ^ 2 = 1 := by norm_num
    rw [hn]
    rw [hw2_re]
    ring
  · rw [h4]
    have hn : (-1 : ℂ) ^ 4 = 1 := by norm_num
    rw [hn]
    rw [b3e_re_w4 hw3 hw_re]
    ring
  · rw [h5]
    have hn : (-1 : ℂ) ^ 5 = -1 := by norm_num
    rw [hn]
    rw [b3e_re_w5 hw3 hw2_re]
    ring

-- ============================================================
-- §1. АРИФМЕТИКА p ≡ 7 (mod 12): 6 | p−1, p % 4 = 3, 0 < (p−1)/3
-- ============================================================

/-- p ≡ 7 (mod 12) ⟹ p−1 = 6·(2·(p/12) + 1) (явное представление). -/
lemma b3e_pm1_6mul (p : ℕ) (hp12 : p % 12 = 7) : p - 1 = 6 * (2 * (p / 12) + 1) := by
  have hdm : p = 12 * (p / 12) + p % 12 := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using (Nat.div_add_mod p 12).symm
  have h1 : p - 1 = 12 * (p / 12) + 6 := by omega
  calc
    p - 1 = 12 * (p / 12) + 6 := h1
    _ = 6 * (2 * (p / 12) + 1) := by ring

/-- p ≡ 7 (mod 12) ⟹ p % 4 = 3 (нужно для χ₂-моста a2_z13_int). -/
lemma b3e_mod4_of_mod12 (p : ℕ) (hp12 : p % 12 = 7) : p % 4 = 3 := by
  have hdm : p = 12 * (p / 12) + p % 12 := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using (Nat.div_add_mod p 12).symm
  have h1 : p % 4 = (12 * (p / 12) + 7) % 4 := by
    congr 1
    omega
  calc
    p % 4 = (12 * (p / 12) + 7) % 4 := h1
    _ = 3 := by
      rw [Nat.add_mod]
      have hz : (12 * (p / 12)) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨3 * (p / 12), by ring⟩
      rw [hz]

/-- (x % (6·c)) % 6 = x % 6 (6 | 6·c). -/
lemma b3e_mod_mod_six_mul (x c : ℕ) : (x % (6 * c)) % 6 = x % 6 := by
  have hm : x = x % (6 * c) + (6 * c) * (x / (6 * c)) := (Nat.mod_add_div x (6 * c)).symm
  have h60 : (6 * c) % 6 = 0 := Nat.mod_eq_zero_of_dvd ⟨c, rfl⟩
  have hx : x % 6 = (x % (6 * c)) % 6 := by
    rw [hm, Nat.add_mod, Nat.mul_mod, h60]
    simp [Nat.mod_mod]
  exact hx.symm

/-- (x % (p−1)) % 6 = x % 6 при p ≡ 7 (mod 12) (6 | p−1). -/
lemma b3e_mod_pm1_mod6 (p : ℕ) (hp12 : p % 12 = 7) (x : ℕ) : (x % (p - 1)) % 6 = x % 6 := by
  rw [b3e_pm1_6mul p hp12]
  exact b3e_mod_mod_six_mul x (2 * (p / 12) + 1)

/-- (6·t + j) % 6 = j % 6. -/
lemma b3e_exp6_mod (t j : ℕ) : (6 * t + j) % 6 = j % 6 := by
  rw [Nat.add_mod, Nat.mul_mod]
  have h60 : 6 % 6 = 0 := by norm_num
  rw [h60]
  simp [Nat.mod_mod]

-- ============================================================
-- §2. КЛАССЫ mod 6: D_j = {g^(6t+j)}, разбиение ненулевых по j % 6
-- ============================================================

/-- Класс D_j = {g^(6t+j) : t : ℕ} ⊆ ZMod p («по модулю 6»: D_j = D_{j%6};
при p ≡ 7 (mod 12) классы D₀..D₅ разбивают ненулевые элементы). -/
def b3e_cls (p g j : ℕ) : Set (ZMod p) :=
  {x | ∃ t : ℕ, x = (g : ZMod p) ^ (6 * t + j)}

/-- g^m ∈ D_{m % 6} (t = m/6: m = 6·(m/6) + m%6). -/
lemma b3e_cls_exp (p g m : ℕ) : (g : ZMod p) ^ m ∈ b3e_cls p g (m % 6) := by
  unfold b3e_cls
  refine ⟨m / 6, ?_⟩
  congr 1
  have hm : m = 6 * (m / 6) + m % 6 := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using (Nat.div_add_mod m 6).symm
  exact hm

/-- Дизъюнктность классов (mod 6): x ≠ 0, x ∈ D_j ∩ D_k ⟹ j ≡ k (mod 6).
Доказательство — копия b2d_cls_disj (модуль 6 вместо 4): dlog x = g^m
(m < p−1); g^m = g^(6t+j) = g^(6s+k) ⟹ редукция показателей mod (p−1)
и инъективность степеней (порядок p−1) ⟹ m = ... mod p−1; mod 6 (6 | p−1):
j%6 = k%6. -/
lemma b3e_cls_disj (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) {x : ZMod p} {j k : ℕ}
    (hx0 : x ≠ 0) (hxj : x ∈ b3e_cls p g j) (hxk : x ∈ b3e_cls p g k) :
    j % 6 = k % 6 := by
  rcases XAltHalfFull2.b2d_dlog p g hg x hx0 with ⟨m, hm, hxm⟩
  rcases hxj with ⟨t, hxt⟩
  rcases hxk with ⟨s, hxs⟩
  have hpow1 : (g : ZMod p) ^ m = (g : ZMod p) ^ ((6 * t + j) % (p - 1)) := by
    calc
      (g : ZMod p) ^ m = x := hxm.symm
      _ = (g : ZMod p) ^ (6 * t + j) := hxt
      _ = (g : ZMod p) ^ ((6 * t + j) % (p - 1)) :=
        XAltHalfFull2.b2d_pow_mod p g (6 * t + j) hg
  have hme1 : m = (6 * t + j) % (p - 1) :=
    ConvS3Real.r3_zmod_pow_inj p g hg hm (Nat.mod_lt (6 * t + j) (XAltHalfFull2.b2d_pm1_pos p))
      hpow1
  have hpow2 : (g : ZMod p) ^ m = (g : ZMod p) ^ ((6 * s + k) % (p - 1)) := by
    calc
      (g : ZMod p) ^ m = x := hxm.symm
      _ = (g : ZMod p) ^ (6 * s + k) := hxs
      _ = (g : ZMod p) ^ ((6 * s + k) % (p - 1)) :=
        XAltHalfFull2.b2d_pow_mod p g (6 * s + k) hg
  have hme2 : m = (6 * s + k) % (p - 1) :=
    ConvS3Real.r3_zmod_pow_inj p g hg hm (Nat.mod_lt (6 * s + k) (XAltHalfFull2.b2d_pm1_pos p))
      hpow2
  have heq : (6 * t + j) % (p - 1) = (6 * s + k) % (p - 1) := by
    calc
      (6 * t + j) % (p - 1) = m := hme1.symm
      _ = (6 * s + k) % (p - 1) := hme2
  calc
    j % 6 = ((6 * t + j) % (p - 1)) % 6 := by
      rw [b3e_mod_pm1_mod6 p hp12 (6 * t + j), b3e_exp6_mod t j]
    _ = ((6 * s + k) % (p - 1)) % 6 := by rw [heq]
    _ = k % 6 := by
      rw [b3e_mod_pm1_mod6 p hp12 (6 * s + k), b3e_exp6_mod s k]

/-- x ∈ D_j (j < 6) и k < 6, j ≠ k ⟹ x ∉ D_k. -/
lemma b3e_cls_not_mem_of_ne_mod (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) {x : ZMod p} {j k : ℕ} (hj : j < 6) (hk : k < 6)
    (hne : j ≠ k) (hx0 : x ≠ 0) (hxj : x ∈ b3e_cls p g j) : x ∉ b3e_cls p g k := by
  intro hxk
  have hd := b3e_cls_disj p g hp12 hg hx0 hxk hxj
  have hj' : j % 6 = j := Nat.mod_eq_of_lt hj
  have hk' : k % 6 = k := Nat.mod_eq_of_lt hk
  rw [hk', hj'] at hd
  exact hne hd.symm

-- ============================================================
-- §3. ψ₆ : ZMod p → ℂ ПО КЛАССАМ (значения w^j на D_j) И ЕГО ЗНАЧЕНИЯ
-- ============================================================

/-- ψ₆ : ZMod p → ℂ — характер порядка 6 по примитивному корню g:
ψ₆(g^(6t)) = 1, ψ₆(g^(6t+1)) = w, ψ₆(g^(6t+2)) = w², ψ₆(g^(6t+3)) = w³,
ψ₆(g^(6t+4)) = w⁴, ψ₆(g^(6t+5)) = w⁵, ψ₆(0) = 0. -/
noncomputable def b3e_psi (w : ℂ) (p g : ℕ) : ZMod p → ℂ := by
  classical
  exact fun x =>
    if x = 0 then 0
    else if x ∈ b3e_cls p g 0 then 1
    else if x ∈ b3e_cls p g 1 then w
    else if x ∈ b3e_cls p g 2 then w ^ 2
    else if x ∈ b3e_cls p g 3 then w ^ 3
    else if x ∈ b3e_cls p g 4 then w ^ 4
    else w ^ 5

/-- ψ₆ на натуральных вычетах: ψN(r) = ψ₆(r mod p). -/
def b3e_psiN (w : ℂ) (p g : ℕ) (r : ℕ) : ℂ := b3e_psi w p g (r : ZMod p)

/-- Значение на классе: x ≠ 0, x ∈ D_j, j < 6 ⟹ ψ₆(x) = w^j
(разбор j = 0..5 по цепочке if'ов + дизъюнктность D₀..D₅). -/
lemma b3e_psi_of_cls (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) {x : ZMod p} {j : ℕ} (hj : j < 6)
    (hx0 : x ≠ 0) (hxj : x ∈ b3e_cls p g j) : b3e_psi w p g x = w ^ j := by
  interval_cases j
  · unfold b3e_psi
    simp [hx0, hxj]
  · have hnot0 : x ∉ b3e_cls p g 0 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (1 : ℕ) < 6)
        (by norm_num : (0 : ℕ) < 6) (by norm_num : (1 : ℕ) ≠ 0) hx0 hxj
    unfold b3e_psi
    simp [hx0, hnot0, hxj]
  · have hnot0 : x ∉ b3e_cls p g 0 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (2 : ℕ) < 6)
        (by norm_num : (0 : ℕ) < 6) (by norm_num : (2 : ℕ) ≠ 0) hx0 hxj
    have hnot1 : x ∉ b3e_cls p g 1 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (2 : ℕ) < 6)
        (by norm_num : (1 : ℕ) < 6) (by norm_num : (2 : ℕ) ≠ 1) hx0 hxj
    unfold b3e_psi
    simp [hx0, hnot0, hnot1, hxj]
  · have hnot0 : x ∉ b3e_cls p g 0 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (3 : ℕ) < 6)
        (by norm_num : (0 : ℕ) < 6) (by norm_num : (3 : ℕ) ≠ 0) hx0 hxj
    have hnot1 : x ∉ b3e_cls p g 1 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (3 : ℕ) < 6)
        (by norm_num : (1 : ℕ) < 6) (by norm_num : (3 : ℕ) ≠ 1) hx0 hxj
    have hnot2 : x ∉ b3e_cls p g 2 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (3 : ℕ) < 6)
        (by norm_num : (2 : ℕ) < 6) (by norm_num : (3 : ℕ) ≠ 2) hx0 hxj
    unfold b3e_psi
    simp [hx0, hnot0, hnot1, hnot2, hxj]
  · have hnot0 : x ∉ b3e_cls p g 0 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (4 : ℕ) < 6)
        (by norm_num : (0 : ℕ) < 6) (by norm_num : (4 : ℕ) ≠ 0) hx0 hxj
    have hnot1 : x ∉ b3e_cls p g 1 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (4 : ℕ) < 6)
        (by norm_num : (1 : ℕ) < 6) (by norm_num : (4 : ℕ) ≠ 1) hx0 hxj
    have hnot2 : x ∉ b3e_cls p g 2 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (4 : ℕ) < 6)
        (by norm_num : (2 : ℕ) < 6) (by norm_num : (4 : ℕ) ≠ 2) hx0 hxj
    have hnot3 : x ∉ b3e_cls p g 3 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (4 : ℕ) < 6)
        (by norm_num : (3 : ℕ) < 6) (by norm_num : (4 : ℕ) ≠ 3) hx0 hxj
    unfold b3e_psi
    simp [hx0, hnot0, hnot1, hnot2, hnot3, hxj]
  · have hnot0 : x ∉ b3e_cls p g 0 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (5 : ℕ) < 6)
        (by norm_num : (0 : ℕ) < 6) (by norm_num : (5 : ℕ) ≠ 0) hx0 hxj
    have hnot1 : x ∉ b3e_cls p g 1 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (5 : ℕ) < 6)
        (by norm_num : (1 : ℕ) < 6) (by norm_num : (5 : ℕ) ≠ 1) hx0 hxj
    have hnot2 : x ∉ b3e_cls p g 2 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (5 : ℕ) < 6)
        (by norm_num : (2 : ℕ) < 6) (by norm_num : (5 : ℕ) ≠ 2) hx0 hxj
    have hnot3 : x ∉ b3e_cls p g 3 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (5 : ℕ) < 6)
        (by norm_num : (3 : ℕ) < 6) (by norm_num : (5 : ℕ) ≠ 3) hx0 hxj
    have hnot4 : x ∉ b3e_cls p g 4 :=
      b3e_cls_not_mem_of_ne_mod p g hp12 hg (by norm_num : (5 : ℕ) < 6)
        (by norm_num : (4 : ℕ) < 6) (by norm_num : (5 : ℕ) ≠ 4) hx0 hxj
    unfold b3e_psi
    simp [hx0, hnot0, hnot1, hnot2, hnot3, hnot4, hxj]

/-- КЛЮЧЕВАЯ ЛЕММА ЗНАЧЕНИЙ: ψ₆(g^m) = w^(m % 6) для ЛЮБОГО m. -/
lemma b3e_psi_pow (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (m : ℕ) :
    b3e_psi w p g ((g : ZMod p) ^ m) = w ^ (m % 6) := by
  exact b3e_psi_of_cls w p g hp12 hg (Nat.mod_lt m (by norm_num : 0 < 6))
    (XAltHalfFull2.b2d_g_pow_ne_zero p g hg m) (b3e_cls_exp p g m)

/-- w ≠ 0 из w³ = −1. -/
private lemma b3e_w_ne_zero {w : ℂ} (hw3 : w ^ 3 = -1) : w ≠ 0 := by
  intro hwz
  rw [hwz] at hw3
  rw [zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at hw3
  norm_num at hw3

/-- ψ₆(x) ≠ 0 для x ≠ 0: x = g^m, ψ(g^m) = w^(m%6), w ≠ 0 (из w³ = −1). -/
lemma b3e_psi_ne_zero (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hw3 : w ^ 3 = -1)
    (x : ZMod p) (hx0 : x ≠ 0) : b3e_psi w p g x ≠ 0 := by
  rcases XAltHalfFull2.b2d_dlog p g hg x hx0 with ⟨m, _hm, hxm⟩
  rw [hxm]
  rw [b3e_psi_pow w p g hp12 hg m]
  exact pow_ne_zero (m % 6) (b3e_w_ne_zero hw3)

/-- Мультипликативность ψ₆ на ненулевых элементах ZMod p:
ψ(x·y) = ψ(x)·ψ(y) (dlog: x = g^m, y = g^n; ψ(g^{m+n}) = w^((m+n)%6);
w-показатели мультипликативны при w⁶ = 1). -/
lemma b3e_psi_mul (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hw3 : w ^ 3 = -1)
    (x y : ZMod p) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    b3e_psi w p g (x * y) = b3e_psi w p g x * b3e_psi w p g y := by
  have hw6 : w ^ 6 = 1 := b3e_w_pow_six hw3
  rcases XAltHalfFull2.b2d_dlog p g hg x hx0 with ⟨m, _hm, hxm⟩
  rcases XAltHalfFull2.b2d_dlog p g hg y hy0 with ⟨n, _hn, hyn⟩
  rw [hxm, hyn]
  rw [← pow_add]
  rw [b3e_psi_pow w p g hp12 hg (m + n), b3e_psi_pow w p g hp12 hg m,
    b3e_psi_pow w p g hp12 hg n]
  rw [← b3e_w_pow_mod6 hw6 (m + n), ← b3e_w_pow_mod6 hw6 m, ← b3e_w_pow_mod6 hw6 n]
  rw [pow_add]

-- ============================================================
-- §4. АКСИОМЫ b2a_char ДЛЯ ψ := b3e_psiN w p g
-- ============================================================

/-- hmod: ψN зависит только от класса mod p. -/
lemma b3e_hmod (w : ℂ) (p g : ℕ) (x : ℕ) : b3e_psiN w p g (x % p) = b3e_psiN w p g x := by
  unfold b3e_psiN
  congr 1
  exact ConvS3Real.r3_zmod_mod_natCast p x

/-- hmul (ℕ-версия): ψN мультипликативна на вычетах-единицах. -/
lemma b3e_hmulN (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hw3 : w ^ 3 = -1)
    (x y : ℕ) (hx : x % p ≠ 0) (hy : y % p ≠ 0) :
    b3e_psiN w p g (x * y) = b3e_psiN w p g x * b3e_psiN w p g y := by
  unfold b3e_psiN
  rw [Nat.cast_mul]
  exact b3e_psi_mul w p g hp12 hg hw3 (x : ZMod p) (y : ZMod p)
    (XAltHalfFull2.b2d_cast_ne_zero p x hx) (XAltHalfFull2.b2d_cast_ne_zero p y hy)

/-- hne0 (ℕ-версия): ψN не зануляется на вычетах-единицах. -/
lemma b3e_hne0N (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hw3 : w ^ 3 = -1)
    (x : ℕ) (hx : x % p ≠ 0) : b3e_psiN w p g x ≠ 0 := by
  unfold b3e_psiN
  exact b3e_psi_ne_zero w p g hp12 hg hw3 (x : ZMod p) (XAltHalfFull2.b2d_cast_ne_zero p x hx)

/-- b2a_char p (b3e_psiN w p g): все три аксиомы характера (из hw3). -/
lemma b3e_char (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hw3 : w ^ 3 = -1) :
    XAltHalfPre.b2a_char p (b3e_psiN w p g) := by
  unfold XAltHalfPre.b2a_char
  constructor
  · intro x
    exact b3e_hmod w p g x
  · constructor
    · intro x y hx hy
      exact b3e_hmulN w p g hp12 hg hw3 x y hx hy
    · intro x hx
      exact b3e_hne0N w p g hp12 hg hw3 x hx

/-- ψ₆(b) = −1: b = g³ (hb3) ∈ D₃ ⟹ ψ(b) = w³ = −1. -/
lemma b3e_psi_b (w : ℂ) (p b g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hb3 : (b : ZMod p) = (g : ZMod p) ^ 3)
    (hw3 : w ^ 3 = -1) : b3e_psiN w p g b = -1 := by
  unfold b3e_psiN
  rw [hb3]
  rw [b3e_psi_pow w p g hp12 hg 3]
  norm_num
  exact hw3

-- ============================================================
-- §5. χ₂-МОСТ (СИМВОЛ ЛЕЖАНДРА НА СТЕПЕНЯХ g) И ВЫВОД hpsi3 (ψ³ = χ₂)
-- ============================================================

/-- (r/p) = (−1)^m в ℂ для (r : ZMod p) = g^m, p ≡ 3 (mod 4), порядок g = p−1.
Вывод: X13zInt.a2_z13_int даёт равенство в ℤ (значения ±1: (−1 : ℤ)^m),
затем каст в ℂ. -/
lemma b3e_ls_pow_eq (p g : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hg : orderOf (g : ZMod p) = p - 1) {r : ℕ} (m : ℕ)
    (hr : (r : ZMod p) = (g : ZMod p) ^ m) :
    (legendreSym p (r : ℤ) : ℂ) = (-1 : ℂ) ^ m := by
  have hri : (((r : ℕ) : ℤ) : ZMod p) = (g : ZMod p) ^ m := by
    simpa using hr
  have hz : X13zInt.a2_sgn m = legendreSym p ((r : ℕ) : ℤ) :=
    X13zInt.a2_z13_int p hp4 hg m hri
  calc
    (legendreSym p (r : ℤ) : ℂ) = ((X13zInt.a2_sgn m : ℤ) : ℂ) := by rw [← hz]
    _ = ((-1 : ℤ) ^ m : ℂ) := by
      rw [X13zInt.a2_sgn]
      exact (Int.cast_pow (R := ℂ) (-1 : ℤ) m)
    _ = (-1 : ℂ) ^ m := by
      have hcast : ((-1 : ℤ) : ℂ) = (-1 : ℂ) := by norm_num
      exact congrArg (fun z : ℂ => z ^ m) hcast

/-- hpsi3 на вычетах-единицах: (ψ₆(r))³ = (r/p) для r % p ≠ 0.
(r = g^m: LHS = (w^(m%6))³ = (w³)^(m%6) = (−1)^(m%6); RHS = (−1)^m = (−1)^(m%6).) -/
lemma b3e_hpsi3_unit (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hw3 : w ^ 3 = -1)
    {r : ℕ} (hr : r % p ≠ 0) :
    (b3e_psiN w p g r) ^ 3 = (legendreSym p (r : ℤ) : ℂ) := by
  have hne0 : (r : ZMod p) ≠ 0 := XAltHalfFull2.b2d_cast_ne_zero p r hr
  rcases XAltHalfFull2.b2d_dlog p g hg (r : ZMod p) hne0 with ⟨m, _hm, hrm⟩
  have hp4 : p % 4 = 3 := b3e_mod4_of_mod12 p hp12
  have hpow : b3e_psiN w p g r = w ^ (m % 6) := by
    unfold b3e_psiN
    rw [hrm]
    exact b3e_psi_pow w p g hp12 hg m
  have hc : (legendreSym p (r : ℤ) : ℂ) = (-1 : ℂ) ^ (m % 6) := by
    calc
      (legendreSym p (r : ℤ) : ℂ) = (-1 : ℂ) ^ m := b3e_ls_pow_eq p g hp4 hg m hrm
      _ = (-1 : ℂ) ^ (m % 6) := b3e_neg_one_pow_mod6 m
  calc
    (b3e_psiN w p g r) ^ 3 = (w ^ (m % 6)) ^ 3 := by rw [hpow]
    _ = w ^ ((m % 6) * 3) := (pow_mul w (m % 6) 3).symm
    _ = w ^ (3 * (m % 6)) := congrArg (fun e : ℕ => w ^ e) (Nat.mul_comm (m % 6) 3)
    _ = (w ^ 3) ^ (m % 6) := pow_mul w 3 (m % 6)
    _ = (-1 : ℂ) ^ (m % 6) := by rw [hw3]
    _ = (legendreSym p (r : ℤ) : ℂ) := hc.symm

/-- hpsi3 на Icc 1 (p−1): вычеты Icc — единицы по mod p. -/
lemma b3e_hpsi3 (w : ℂ) (p g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hw3 : w ^ 3 = -1)
    {r : ℕ} (hrI : r ∈ Finset.Icc 1 (p - 1)) :
    (b3e_psiN w p g r) ^ 3 = (legendreSym p (r : ℤ) : ℂ) := by
  exact b3e_hpsi3_unit w p g hp12 hg hw3 (XAltHalfPre.b2a_mem_Icc_mod_ne_zero p hrI)

-- ============================================================
-- §6. КУБЫ = ОРБИТА ⟨b⟩ (b = g³, порядки): y³ ∈ ⟨b⟩, и r = g^m с m % 6 ∈ {0,3}
-- есть куб (⟹ r ∈ орбита для r ∈ Icc)
-- ============================================================

/-- Редукция показателя по модулю T = (p−1)/3 для b (порядок b = T). -/
lemma b3e_pow_mod_b (p b T u : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = T) (hTpos : 0 < T) :
    (b : ZMod p) ^ u = (b : ZMod p) ^ (u % T) := by
  have hpowT : (b : ZMod p) ^ T = 1 := by
    simpa [hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  calc
    (b : ZMod p) ^ u
        = (b : ZMod p) ^ (T * (u / T) + u % T) := by
          congr 1
          calc
            u = u % T + T * (u / T) := (Nat.mod_add_div u T).symm
            _ = T * (u / T) + u % T := by rw [Nat.add_comm]
    _ = ((b : ZMod p) ^ T) ^ (u / T) * (b : ZMod p) ^ (u % T) := by
          rw [pow_add, pow_mul]
    _ = (b : ZMod p) ^ (u % T) := by
          rw [hpowT]
          simp

/-- Куб есть степень b: y ≠ 0 ⟹ ∃ t < (p−1)/3, (b : ZMod p)^t = y³.
(y = g^u; y³ = (g³)^u = b^u; редукция показателя по порядку b = (p−1)/3.) -/
lemma b3e_cube_mem_powers (p b g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    (hb3 : (b : ZMod p) = (g : ZMod p) ^ 3) (y : ZMod p) (hy0 : y ≠ 0) :
    ∃ t : ℕ, t < (p - 1) / 3 ∧ (b : ZMod p) ^ t = y ^ 3 := by
  let T := (p - 1) / 3
  have hTpos : 0 < T := by
    dsimp [T]
    exact XAltK3.x3_pos_third p hp12
  rcases XAltHalfFull2.b2d_dlog p g hg y hy0 with ⟨u, _hu, hyu⟩
  refine ⟨u % T, Nat.mod_lt u hTpos, ?_⟩
  calc
    (b : ZMod p) ^ (u % T) = (b : ZMod p) ^ u :=
      (b3e_pow_mod_b p b T u hord hTpos).symm
    _ = ((g : ZMod p) ^ 3) ^ u := by rw [hb3]
    _ = (g : ZMod p) ^ (3 * u) := (pow_mul (g : ZMod p) 3 u).symm
    _ = (g : ZMod p) ^ (u * 3) := congrArg (fun e : ℕ => (g : ZMod p) ^ e) (Nat.mul_comm 3 u)
    _ = ((g : ZMod p) ^ u) ^ 3 := pow_mul (g : ZMod p) u 3
    _ = y ^ 3 := by rw [hyu]

/-- g^m с m % 6 ∈ {0, 3} — куб: g^(6q) = ((g^q)²)³, g^(6q+3) = (g^(2q+1))³. -/
lemma b3e_cube_rep (p g : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1)
    {m : ℕ} (hm : m % 6 = 0 ∨ m % 6 = 3) :
    ∃ y : ZMod p, y ≠ 0 ∧ (g : ZMod p) ^ m = y ^ 3 := by
  have hm6 : m = 6 * (m / 6) + m % 6 := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using (Nat.div_add_mod m 6).symm
  rcases hm with hm0 | hm3
  · refine ⟨(g : ZMod p) ^ (2 * (m / 6)), ?_, ?_⟩
    · exact pow_ne_zero (2 * (m / 6)) (XAltHalfFull2.b2d_g_ne_zero p g hg)
    · calc
        (g : ZMod p) ^ m = (g : ZMod p) ^ (6 * (m / 6)) :=
              congrArg (fun e : ℕ => (g : ZMod p) ^ e) (by simpa [hm0] using hm6)
        _ = (g : ZMod p) ^ ((2 * (m / 6)) * 3) :=
              congrArg (fun e : ℕ => (g : ZMod p) ^ e)
                (by ring : 6 * (m / 6) = (2 * (m / 6)) * 3)
        _ = ((g : ZMod p) ^ (2 * (m / 6))) ^ 3 := pow_mul (g : ZMod p) (2 * (m / 6)) 3
  · refine ⟨(g : ZMod p) ^ (2 * (m / 6) + 1), ?_, ?_⟩
    · exact pow_ne_zero (2 * (m / 6) + 1) (XAltHalfFull2.b2d_g_ne_zero p g hg)
    · calc
        (g : ZMod p) ^ m = (g : ZMod p) ^ (6 * (m / 6) + 3) :=
              congrArg (fun e : ℕ => (g : ZMod p) ^ e) (by simpa [hm3] using hm6)
        _ = (g : ZMod p) ^ ((2 * (m / 6) + 1) * 3) :=
              congrArg (fun e : ℕ => (g : ZMod p) ^ e)
                (by ring : 6 * (m / 6) + 3 = (2 * (m / 6) + 1) * 3)
        _ = ((g : ZMod p) ^ (2 * (m / 6) + 1)) ^ 3 :=
              pow_mul (g : ZMod p) (2 * (m / 6) + 1) 3

/-- r ∈ Icc 1 (p−1) и (r : ZMod p) = y³ (y ≠ 0) ⟹ r ∈ орбиту ⟨b⟩
(r < p: из равенства классов следует равенство натуральных остатков). -/
lemma b3e_orbit_of_cube (p b g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    (hg : orderOf (g : ZMod p) = p - 1) (hb3 : (b : ZMod p) = (g : ZMod p) ^ 3)
    {r : ℕ} (hrI : r ∈ Finset.Icc 1 (p - 1)) (y : ZMod p) (hy0 : y ≠ 0)
    (hry : (r : ZMod p) = y ^ 3) : r ∈ XAltK3.x3_orbit p b := by
  rcases b3e_cube_mem_powers p b g hp12 hg hord hb3 y hy0 with ⟨t, ht, hbt⟩
  have hrt : (r : ZMod p) = (b : ZMod p) ^ t := by
    calc
      (r : ZMod p) = y ^ 3 := hry
      _ = (b : ZMod p) ^ t := hbt.symm
  have hval : (b ^ t) % p = r := by
    have hnat : r % p = (b ^ t) % p := by
      exact (ZMod.natCast_eq_natCast_iff' r (b ^ t) p).mp (by
        calc
          (r : ZMod p) = (b : ZMod p) ^ t := hrt
          _ = ((b ^ t : ℕ) : ZMod p) := by rw [Nat.cast_pow])
    have hrlt : r < p := by
      rcases Finset.mem_Icc.mp hrI with ⟨_h1, hle⟩
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    calc
      (b ^ t) % p = r % p := hnat.symm
      _ = r := Nat.mod_eq_of_lt hrlt
  rw [XAltK3.x3_orbit, Finset.mem_image]
  refine ⟨t, Finset.mem_range.mpr ht, ?_⟩
  unfold ConvS3Real.r3_r
  exact hval

-- ============================================================
-- §7. ВЫВОД hre_off (НА Icc): 2·Re ψ₆(r) + χ₂(r) = 0 для r ∉ орбита
-- ============================================================

/-- hre_off на Icc-вычетах вне орбиты: r = g^m; r ∉ ⟨b⟩ = кубы
⟹ m % 6 ∉ {0,3} (b3e_cube_rep + b3e_orbit_of_cube) ⟹ m % 6 ∈ {1,2,4,5}
⟹ ψ₆(r) = w^j с Re w^j = ±1/2 (b3e_re_off_aux), χ₂(r) = (−1)^m = (−1)^j. -/
lemma b3e_hre_off_unit (w : ℂ) (p b g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hg : orderOf (g : ZMod p) = p - 1) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    (hb3 : (b : ZMod p) = (g : ZMod p) ^ 3) (hw3 : w ^ 3 = -1)
    (hw_re : (Complex.re w : ℂ) = 1 / 2)
    (hw2_re : (Complex.re (w ^ 2) : ℂ) = -1 / 2)
    {r : ℕ} (hrI : r ∈ Finset.Icc 1 (p - 1)) (hrno : r ∉ XAltK3.x3_orbit p b) :
    (2 : ℂ) * (Complex.re (b3e_psiN w p g r) : ℂ) + (legendreSym p (r : ℤ) : ℂ) = 0 := by
  have hne0 : (r : ZMod p) ≠ 0 := XAltHalfFull2.b2d_cast_ne_zero p r
    (XAltHalfPre.b2a_mem_Icc_mod_ne_zero p hrI)
  rcases XAltHalfFull2.b2d_dlog p g hg (r : ZMod p) hne0 with ⟨m, _hm, hrm⟩
  have hp4 : p % 4 = 3 := b3e_mod4_of_mod12 p hp12
  have hpsi_val : b3e_psiN w p g r = w ^ (m % 6) := by
    unfold b3e_psiN
    rw [hrm]
    exact b3e_psi_pow w p g hp12 hg m
  have hls : (legendreSym p (r : ℤ) : ℂ) = (-1 : ℂ) ^ (m % 6) := by
    calc
      (legendreSym p (r : ℤ) : ℂ) = (-1 : ℂ) ^ m := b3e_ls_pow_eq p g hp4 hg m hrm
      _ = (-1 : ℂ) ^ (m % 6) := b3e_neg_one_pow_mod6 m
  have hmne : ¬ (m % 6 = 0 ∨ m % 6 = 3) := by
    intro hm03
    rcases b3e_cube_rep p g hg hm03 with ⟨y, hy0, hy3⟩
    have hry : (r : ZMod p) = y ^ 3 := by
      calc
        (r : ZMod p) = (g : ZMod p) ^ m := hrm
        _ = y ^ 3 := hy3
    exact hrno (b3e_orbit_of_cube p b g hp12 hord hg hb3 hrI y hy0 hry)
  have hm6c : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 4 ∨ m % 6 = 5 :=
    b3e_mod6_cases (Nat.mod_lt m (by norm_num : 0 < 6)) hmne
  calc
    (2 : ℂ) * (Complex.re (b3e_psiN w p g r) : ℂ) + (legendreSym p (r : ℤ) : ℂ)
        = (2 : ℂ) * (Complex.re (w ^ (m % 6)) : ℂ) + (legendreSym p (r : ℤ) : ℂ) := by
          rw [hpsi_val]
    _ = (2 : ℂ) * (Complex.re (w ^ (m % 6)) : ℂ) + (-1 : ℂ) ^ (m % 6) := by
          rw [hls]
    _ = 0 := b3e_re_off_aux hw3 hw_re hw2_re hm6c

-- ============================================================
-- §8. ФИНАЛ: ЛОКАЛЬНАЯ (Icc-версия) СБОРКА x3_main ДЛЯ КОНКРЕТНОГО ψ₆
-- (копия XAltK3.x3_identity_3X/x3_main с гипотезами hpsi3I/hre_offI,
--  ограниченными на Icc 1 (p−1); связи выведены в §5/§7)
-- ============================================================

/-- χ₂ = ψ на орбите (из ψ³ = χ₂ на Icc и ψ = ±1 на орбите; копия
XAltK3.x3_chi2_on_orbit с Icc-ограниченной hpsi3I). -/
lemma b3e_chi2_on_orbit (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (hpsi3I : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) →
      (ψ r) ^ 3 = (legendreSym p (r : ℤ) : ℂ))
    (r : ℕ) (hr : r ∈ XAltK3.x3_orbit p b) :
    (legendreSym p (r : ℤ) : ℂ) = ψ r := by
  have h2v := XAltK3.x3_psi_orbit_two_valued p b hcop hψ hψb r hr
  rcases h2v with h1 | hneg1
  · calc
      (legendreSym p (r : ℤ) : ℂ) = (ψ r) ^ 3 :=
        (hpsi3I r (XAltK3.x3_orbit_mem_Icc p b hcop r hr)).symm
      _ = ψ r := by rw [h1]; norm_num
  · calc
      (legendreSym p (r : ℤ) : ℂ) = (ψ r) ^ 3 :=
        (hpsi3I r (XAltK3.x3_orbit_mem_Icc p b hcop r hr)).symm
      _ = ψ r := by rw [hneg1]; norm_num

/-- Rê-члены вне орбиты (Icc-версия копии XAltK3.x3_off_re). -/
lemma b3e_off_re (p b : ℕ) [Fact p.Prime] {ψ : ℕ → ℂ}
    (hre_offI : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) → r ∉ XAltK3.x3_orbit p b →
      (2 : ℂ) * (Complex.re (ψ r) : ℂ) + (legendreSym p (r : ℤ) : ℂ) = 0)
    (r : ℕ) (hrI : r ∈ Finset.Icc 1 (p - 1)) (hr : r ∉ XAltK3.x3_orbit p b) :
    XAltHalf.xh_rehat (ψ r * (((b * r) / p : ℕ) : ℂ))
      = -(XAltK3.x3_chi2 p r * (((b * r) / p : ℕ) : ℂ)) / 2 := by
  have h2nz : (2 : ℂ) ≠ 0 := by norm_num
  have hh' : (2 : ℂ) * (Complex.re (ψ r) : ℂ) + XAltK3.x3_chi2 p r = 0 := by
    simpa [XAltK3.x3_chi2] using hre_offI r hrI hr
  have hA : (2 : ℂ) * (Complex.re (ψ r) : ℂ) = -XAltK3.x3_chi2 p r := by
    calc
      (2 : ℂ) * (Complex.re (ψ r) : ℂ)
          = ((2 : ℂ) * (Complex.re (ψ r) : ℂ) + XAltK3.x3_chi2 p r) - XAltK3.x3_chi2 p r := by
            ring
      _ = -XAltK3.x3_chi2 p r := by rw [hh']; ring
  have hcoef : (Complex.re (ψ r) : ℂ) = -XAltK3.x3_chi2 p r / 2 := by
    calc
      (Complex.re (ψ r) : ℂ) = ((2 : ℂ) * (Complex.re (ψ r) : ℂ)) / 2 := by
            field_simp [h2nz]
      _ = -XAltK3.x3_chi2 p r / 2 := by rw [hA]
  calc
    XAltHalf.xh_rehat (ψ r * (((b * r) / p : ℕ) : ℂ))
        = (Complex.re (ψ r) : ℂ) * (((b * r) / p : ℕ) : ℂ) :=
          XAltK3.x3_re_mul_ofNat (ψ r) ((b * r) / p)
    _ = (-XAltK3.x3_chi2 p r / 2) * (((b * r) / p : ℕ) : ℂ) := by rw [hcoef]
    _ = -(XAltK3.x3_chi2 p r * (((b * r) / p : ℕ) : ℂ)) / 2 := by
          field_simp [h2nz]

/-- СБОРКА-ТОЖДЕСТВО (Icc-версия XAltK3.x3_identity_3X): 3·X = 2·Rê C + E,
где X = Σ_{r∈⟨b⟩}ψ(r)·⌊br/p⌋, C = b2a_convolve, E = x3_E — при связях
hpsi3I/hre_offI, проверенных на вычетах Icc 1 (p−1). -/
theorem b3e_identity_3X (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (hpsi3I : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) →
      (ψ r) ^ 3 = (legendreSym p (r : ℤ) : ℂ))
    (hre_offI : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) → r ∉ XAltK3.x3_orbit p b →
      (2 : ℂ) * (Complex.re (ψ r) : ℂ) + (legendreSym p (r : ℤ) : ℂ) = 0) :
    (3 : ℂ) * (∑ r ∈ XAltK3.x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))
      = (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + XAltK3.x3_E p b := by
  classical
  let G : ℕ → ℂ := fun r => ψ r * (((b * r) / p : ℕ) : ℂ)
  let K : ℕ → ℂ := fun r => XAltK3.x3_chi2 p r * (((b * r) / p : ℕ) : ℂ)
  let Off : Finset ℕ := (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∉ XAltK3.x3_orbit p b)
  have hCsplit : XAltHalfPre.b2a_convolve p b ψ
      = (∑ r ∈ XAltK3.x3_orbit p b, G r) + ∑ r ∈ Off, G r := by
    simpa [G, Off] using XAltK3.x3_convolve_split p b hcop ψ
  have hReC : XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
      = (∑ r ∈ XAltK3.x3_orbit p b, G r) + ∑ r ∈ Off, XAltHalf.xh_rehat (G r) := by
    calc
      XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
          = XAltHalf.xh_rehat ((∑ r ∈ XAltK3.x3_orbit p b, G r) + ∑ r ∈ Off, G r) := by
            rw [hCsplit]
      _ = XAltHalf.xh_rehat (∑ r ∈ XAltK3.x3_orbit p b, G r)
            + XAltHalf.xh_rehat (∑ r ∈ Off, G r) := by rw [map_add]
      _ = (∑ r ∈ XAltK3.x3_orbit p b, G r) + XAltHalf.xh_rehat (∑ r ∈ Off, G r) := by
            congr 1
            calc
              XAltHalf.xh_rehat (∑ r ∈ XAltK3.x3_orbit p b, G r)
                  = ∑ r ∈ XAltK3.x3_orbit p b, XAltHalf.xh_rehat (G r) := by
                    exact map_sum XAltHalf.xh_rehat G (XAltK3.x3_orbit p b)
              _ = ∑ r ∈ XAltK3.x3_orbit p b, G r := by
                    apply Finset.sum_congr rfl
                    intro r hr
                    dsimp [G]
                    exact XAltK3.x3_re_orbit p b hcop hψ hψb r hr
      _ = (∑ r ∈ XAltK3.x3_orbit p b, G r) + ∑ r ∈ Off, XAltHalf.xh_rehat (G r) := by
            congr 1
            exact map_sum XAltHalf.xh_rehat G Off
  have hE : XAltK3.x3_E p b = (∑ r ∈ XAltK3.x3_orbit p b, K r) + ∑ r ∈ Off, K r := by
    have hEsum : XAltK3.x3_E p b = ∑ r ∈ Finset.Icc 1 (p - 1), K r := by
      simpa [K] using XAltK3.x3_E_eq_sum p b
    have hs := Finset.sum_filter_add_sum_filter_not
      (s := Finset.Icc 1 (p - 1))
      (p := fun r : ℕ => r ∈ XAltK3.x3_orbit p b)
      (f := K)
    have hf : (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∈ XAltK3.x3_orbit p b)
        = XAltK3.x3_orbit p b := XAltK3.x3_orbit_eq_Icc_filter p b hcop
    rw [hf] at hs
    calc
      XAltK3.x3_E p b = ∑ r ∈ Finset.Icc 1 (p - 1), K r := hEsum
      _ = (∑ r ∈ XAltK3.x3_orbit p b, K r) + ∑ r ∈ Off, K r := by
            simpa [Off] using hs.symm
  have hKorb : (∑ r ∈ XAltK3.x3_orbit p b, K r) = ∑ r ∈ XAltK3.x3_orbit p b, G r := by
    apply Finset.sum_congr rfl
    intro r hr
    dsimp [K, G, XAltK3.x3_chi2]
    rw [b3e_chi2_on_orbit p b hcop hψ hψb hpsi3I r hr]
  have hOff : (2 : ℂ) * (∑ r ∈ Off, XAltHalf.xh_rehat (G r)) + ∑ r ∈ Off, K r = 0 := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun r hr => by
      have hrI : r ∈ Finset.Icc 1 (p - 1) := (Finset.mem_filter.mp hr).1
      have hro : r ∉ XAltK3.x3_orbit p b := (Finset.mem_filter.mp hr).2
      have hre : XAltHalf.xh_rehat (G r)
          = (Complex.re (ψ r) : ℂ) * (((b * r) / p : ℕ) : ℂ) := by
        dsimp [G]
        exact XAltK3.x3_re_mul_ofNat (ψ r) ((b * r) / p)
      have hzero : (2 : ℂ) * (Complex.re (ψ r) : ℂ) + XAltK3.x3_chi2 p r = 0 := by
        simpa [XAltK3.x3_chi2] using hre_offI r hrI hro
      calc
        (2 : ℂ) * XAltHalf.xh_rehat (G r) + K r
            = (2 : ℂ) * ((Complex.re (ψ r) : ℂ) * (((b * r) / p : ℕ) : ℂ)) + K r := by
              rw [hre]
        _ = ((2 : ℂ) * (Complex.re (ψ r) : ℂ) + XAltK3.x3_chi2 p r)
              * (((b * r) / p : ℕ) : ℂ) := by
              dsimp [K]
              ring
        _ = 0 := by rw [hzero]; ring)
  have hmain : (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + XAltK3.x3_E p b
      = 3 * (∑ r ∈ XAltK3.x3_orbit p b, G r) := by
    calc
      (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + XAltK3.x3_E p b
          = (2 : ℂ) * ((∑ r ∈ XAltK3.x3_orbit p b, G r) + ∑ r ∈ Off, XAltHalf.xh_rehat (G r))
              + ((∑ r ∈ XAltK3.x3_orbit p b, K r) + ∑ r ∈ Off, K r) := by
            rw [hReC, hE]
      _ = (3 : ℂ) * (∑ r ∈ XAltK3.x3_orbit p b, G r)
            + ((2 : ℂ) * (∑ r ∈ Off, XAltHalf.xh_rehat (G r)) + ∑ r ∈ Off, K r) := by
            rw [hKorb]
            ring
      _ = (3 : ℂ) * (∑ r ∈ XAltK3.x3_orbit p b, G r) + 0 := by rw [hOff]
      _ = 3 * (∑ r ∈ XAltK3.x3_orbit p b, G r) := by ring
  calc
    3 * (∑ r ∈ XAltK3.x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))
        = 3 * (∑ r ∈ XAltK3.x3_orbit p b, G r) := by simp [G]
    _ = (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + XAltK3.x3_E p b :=
          hmain.symm

/-- χ₂(b) = −1 напрямую: b = g³ ⟹ (b/p) = (g/p)³ = (−1)³ (a2_z13_int). -/
lemma b3e_chi2_b (p g : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hg : orderOf (g : ZMod p) = p - 1) {b : ℕ} (hb3 : (b : ZMod p) = (g : ZMod p) ^ 3) :
    legendreSym p (b : ℤ) = -1 := by
  have hc : (legendreSym p (b : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    calc
      (legendreSym p (b : ℤ) : ℂ) = (-1 : ℂ) ^ 3 := b3e_ls_pow_eq p g hp4 hg 3 hb3
      _ = -1 := by norm_num
      _ = ((-1 : ℤ) : ℂ) := by norm_num
  exact_mod_cast hc

/-- ФИНАЛ (k=3, БЕЗ АБСТРАКТНЫХ АКСИОМ-СВЯЗЕЙ): для полного 3-рептенда
p ≡ 7 (mod 12) (T = ord_p(b) = (p−1)/3), примитивного корня g (порядок p−1)
и b = g³ (hb3), ψ₆ := b3e_psiN w p g со свойствами ζ₆ (hw3: w³ = −1,
hw_re: Re w = 1/2, hw2_re: Re(w²) = −1/2) удовлетворяет ВСЕМ условиям
x3_main (связи hpsi3/hre_off выведены в §5/§7 на вычетах Icc 1 (p−1)),
поэтому
    X = Σ_{i<T} d_i·(−1)^i = (b+1)·(2·Re B₁,ψ₆ − h₋)/3.
(Сборка — локальная Icc-версия шагов XAltK3.x3_main: x3_X_sgn_eq_orbit →
b3e_identity_3X → b2a_half_bern + xh_rehat_bern_mul_b_add_one →
x3_E_eq_neg_hminus с χ₂(b) = −1 из b3e_chi2_b.) -/
theorem b3e_main_full (w : ℂ) (p b g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    (hg : orderOf (g : ZMod p) = p - 1) (hb3 : (b : ZMod p) = (g : ZMod p) ^ 3)
    (hw3 : w ^ 3 = -1) (hw_re : (Complex.re w : ℂ) = 1 / 2)
    (hw2_re : (Complex.re (w ^ 2) : ℂ) = -1 / 2) :
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ((-1 : ℂ) ^ i))
      = (((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p (b3e_psiN w p g)) : ℂ)
          - (XAltHminus.hminus p : ℂ))) / 3 := by
  have hp4 : p % 4 = 3 := b3e_mod4_of_mod12 p hp12
  have hψ : XAltHalfPre.b2a_char p (b3e_psiN w p g) := b3e_char w p g hp12 hg hw3
  have hψb : b3e_psiN w p g b = -1 := b3e_psi_b w p b g hp12 hg hb3 hw3
  have hpsi3I : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) →
      (b3e_psiN w p g r) ^ 3 = (legendreSym p (r : ℤ) : ℂ) := by
    intro r hrI
    exact b3e_hpsi3 w p g hp12 hg hw3 hrI
  have hreI : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) → r ∉ XAltK3.x3_orbit p b →
      (2 : ℂ) * (Complex.re (b3e_psiN w p g r) : ℂ) + (legendreSym p (r : ℤ) : ℂ) = 0 := by
    intro r hrI hrno
    exact b3e_hre_off_unit w p b g hp12 hg hord hb3 hw3 hw_re hw2_re hrI hrno
  have hX := XAltK3.x3_X_sgn_eq_orbit p b hp12 hcop hord (ψ := b3e_psiN w p g) hψ hψb
  have hId := b3e_identity_3X p b hcop (ψ := b3e_psiN w p g) hψ hψb hpsi3I hreI
  have hReC : XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b (b3e_psiN w p g))
      = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p (b3e_psiN w p g)) : ℂ) := by
    calc
      XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b (b3e_psiN w p g))
          = XAltHalf.xh_rehat (XAltHalfPre.b2a_bern p (b3e_psiN w p g) * ((b : ℂ) + 1)) := by
            congr 1
            rw [XAltHalfPre.b2a_half_bern p b hcop hψ hψb]
      _ = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p (b3e_psiN w p g)) : ℂ) :=
            XAltHalf.xh_rehat_bern_mul_b_add_one (XAltHalfPre.b2a_bern p (b3e_psiN w p g)) b
  have hχb : legendreSym p (b : ℤ) = -1 := b3e_chi2_b p g hp4 hg hb3
  have hE : XAltK3.x3_E p b = ((b : ℂ) + 1) * (-(XAltHminus.hminus p : ℂ)) :=
    XAltK3.x3_E_eq_neg_hminus p b hp12 hcop hχb
  have hR : (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b (b3e_psiN w p g))
        + XAltK3.x3_E p b
      = ((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p (b3e_psiN w p g)) : ℂ)
          - (XAltHminus.hminus p : ℂ)) := by
    rw [hReC, hE]
    ring
  have hEq : (3 : ℂ) * (∑ r ∈ XAltK3.x3_orbit p b,
        b3e_psiN w p g r * (((b * r) / p : ℕ) : ℂ))
      = ((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p (b3e_psiN w p g)) : ℂ)
          - (XAltHminus.hminus p : ℂ)) := hId.trans hR
  have h3nz : (3 : ℂ) ≠ 0 := by norm_num
  calc
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ((-1 : ℂ) ^ i))
        = ∑ r ∈ XAltK3.x3_orbit p b,
            b3e_psiN w p g r * (((b * r) / p : ℕ) : ℂ) := hX
    _ = ((3 : ℂ) * (∑ r ∈ XAltK3.x3_orbit p b,
            b3e_psiN w p g r * (((b * r) / p : ℕ) : ℂ))) / 3 := by
          field_simp [h3nz]
    _ = (((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p (b3e_psiN w p g)) : ℂ)
          - (XAltHminus.hminus p : ℂ))) / 3 := by rw [hEq]

-- ============================================================
-- §9. КОНКРЕТИЗАЦИЯ ζ₆ = (1 + i·√3)/2: b3e_w И ЕГО СВОЙСТВА
-- (w³ = −1, Re w = 1/2, Re(w²) = −1/2) ⟹ ПОЛНЫЙ БЕЗУСЛОВНЫЙ k=3:
-- b3e_main_full_zeta применяет b3e_main_full при w := b3e_w БЕЗ w-гипотез.
-- Выбор представления: b3e_w := ⟨1/2, √3/2⟩ (Complex.mk-форма ζ₆ =
-- cos(π/3) + i·sin(π/3)); квадратный корень — ТОЛЬКО Real.sqrt 3 : ℝ
-- (Real.sq_sqrt), без Complex.sqrt (в этой версии mathlib Complex.sqrt =
-- cpow-степень, и его (√a)² = a доказывается сложнее).
-- ============================================================

/-- ζ₆ = (1 + i·√3)/2 в координатной форме: w = ⟨Re, Im⟩ = ⟨1/2, √3/2⟩. -/
noncomputable def b3e_w : ℂ := ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩

/-- Re(ζ₆) = 1/2 (в ℝ). -/
lemma b3e_w_re_real : Complex.re b3e_w = (1 : ℝ) / 2 := by
  rfl

/-- ζ₆² = ⟨−1/2, √3/2⟩ (покомпонентно: (1/2)² − (√3/2)² = −1/2,
2·(1/2)·(√3/2) = √3/2; использует (√3)² = 3). -/
lemma b3e_w_sq_val : b3e_w ^ 2 = ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := by
  apply Complex.ext
  · simp [b3e_w, pow_two]
    have hs : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [hs]
  · simp [b3e_w, pow_two]
    ring

/-- Re(ζ₆) = 1/2 (в ℂ) — конкретизация hw_re. -/
lemma b3e_w_re : (Complex.re b3e_w : ℂ) = 1 / 2 := by
  rw [b3e_w_re_real]
  rw [Complex.ofReal_div]
  simp

/-- Re(ζ₆²) = −1/2 (в ℝ). -/
lemma b3e_w2_re_real : Complex.re (b3e_w ^ 2) = -(1 : ℝ) / 2 := by
  rw [b3e_w_sq_val]

/-- Re(ζ₆²) = −1/2 (в ℂ) — конкретизация hw2_re. -/
lemma b3e_w2_re : (Complex.re (b3e_w ^ 2) : ℂ) = -1 / 2 := by
  rw [b3e_w2_re_real]
  rw [Complex.ofReal_div, Complex.ofReal_neg]
  simp

/-- ζ₆³ = −1 (конкретизация hw3): ζ₆³ = ζ₆²·ζ₆ =
⟨−1/2, √3/2⟩·⟨1/2, √3/2⟩ = ⟨−1/4 − 3/4, −√3/4 + √3/4⟩ = ⟨−1, 0⟩. -/
lemma b3e_w_cube : b3e_w ^ 3 = -1 := by
  rw [pow_succ]
  rw [b3e_w_sq_val, b3e_w]
  apply Complex.ext
  · simp
    have hs : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [hs]
  · simp
    ring

/-- ПОЛНЫЙ БЕЗУСЛОВНЫЙ k=3 для КОНКРЕТНОГО ζ₆: p ≡ 7 (mod 12), полный
3-рептенд (ord_p(b) = (p−1)/3), примитивный корень g (порядок p−1), b = g³;
ψ₆ := b3e_psiN b3e_w p g (значения ζ₆^j на классах D_j). Связи hpsi3/hre_off
выведены в §5/§7, w-свойства конкретизированы (b3e_w_cube/b3e_w_re/b3e_w2_re),
поэтому
    X = Σ_{i<T} d_i·(−1)^i = (b+1)·(2·Re B₁,ψ₆ − h₋)/3   БЕЗ w-гипотез. -/
theorem b3e_main_full_zeta (p b g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    (hg : orderOf (g : ZMod p) = p - 1) (hb3 : (b : ZMod p) = (g : ZMod p) ^ 3) :
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ((-1 : ℂ) ^ i))
      = (((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p (b3e_psiN b3e_w p g)) : ℂ)
          - (XAltHminus.hminus p : ℂ))) / 3 := by
  exact b3e_main_full b3e_w p b g hp12 hcop hord hg hb3 b3e_w_cube b3e_w_re b3e_w2_re

end XAltK3Full
