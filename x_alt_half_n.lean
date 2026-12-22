import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Basic.Complex.Basic
import conv_s3_real
import x_alt_half

/-!
# x_alt_half_n.lean — k=2 ОБЩАЯ ТЕОРЕМА (числитель n): X(n/P) = (b+1)·Re(ψ(n)⁻¹·B₁,ψ)
# (задача M3; обобщение xah_main из x_alt_half.lean на произвольный числитель 1 ≤ n < p)

Полупериод (half-reptend): p ≡ 1 (mod 4), T = (p−1)/2 = ord_p(b) (чётно).
Период дроби n/P в базе b: остатки r'_i ≡ n·b^i (mod p), r'_i = (n·b^i) % p
(OrbitLegendre.ol_r p b n i), цифры d'_i = ⌊b·r'_i/p⌋ (xah_n_d),
X(n/P) := Σ_{i<T} (−1)^i·d'_i (xah_n_X).

ДОКАЗЫВАЕМ (закон (★) из verify_dft3b_half.md для k=2, проверен численно
148749/148749):
   (1) (целочисленная свёртка, n-версия xah_convolve_int)
       p·X(n/P) = (b+1)·S_H(n),   S_H(n) := Σ_{i<T}(−1)^i·r'_i;
       — сдвиг i ↦ (i+1) mod T работает: r'_T = (n·b^T)%p = n%p = r'_0.
   (2) (мост знак→ψ) ψ(r'_i) = ψ(n)·(−1)^i ⟹ S_H(n) = ψ(n)⁻¹·Σ_{a∈nH} ψ(a)·a
       (nH = {r'_i : i<T} — смежный класс; счётная классификация:
       nH ⊎ H = (ZMod p)ˣ при n ∉ H; nH = H при n ∈ H).
   (3) (Re-часть) для ψ с ψ² = χ₂ (hψsq): Re(ψ(n)⁻¹·Σ_a ψ(a)·a) = S_H(n):
       n ∈ H: ψ(n) = ±1 веществен, Re(Σ_H + Σ_{nH}) собирается по H;
       n ∉ H: ψ(n) = ±i: вклад Σ_H чисто мнимый, вклад Σ_{nH} = S_H(n).
   (4) (ФИНАЛ xah_n_main)
       X(n/P) = (b+1)·Re(ψ(n)⁻¹·B₁,ψ),   B₁,ψ := (1/p)·Σ_a ψ(a)·a.
   (5) (БЕЗУСЛОВНЫЙ xah_n_exists): p ≡ 5 (mod 8) ⟹ ∃ψ порядка 4 (ψ(b) = −1,
       ψ² = χ₂ автоматически — XAltHalf.секция 11) с формулой (4).

0 sorry/axiom/admit. Только полные имена. Численные свидетели — native_decide.
-/

noncomputable section

open scoped BigOperators

namespace XAltHalfN

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ (T и sgn — из XAltHalf/ConvS3Real; остатки n-периода —
--    OrbitLegendre.ol_r p b n i = (n·b^i) % p)
-- ============================================================

/-- d'_i := ⌊b·r'_i/p⌋ — цифры «деления в столбик» периода n/P (r'_i = ol_r p b n i). -/
def xah_n_d (p b n : ℕ) (i : ℕ) : ℕ := (b * OrbitLegendre.ol_r p b n i) / p

/-- X(n/P) := Σ_{i<T} (−1)^i·d'_i — знакопеременная сумма цифр периода n/P. -/
def xah_n_X (p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (XAltHalf.xah_T p), ConvS3Real.s3_sgn i * ((xah_n_d p b n i : ℕ) : ℤ)

/-- S_H(n) := Σ_{i<T} (−1)^i·r'_i — знакопеременная сумма остатков смежного
класса n·⟨b⟩ (представители r'_i = (n·b^i) % p). -/
def xah_n_SH (p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (XAltHalf.xah_T p), ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ)

/-- nH := {r'_i : i < T} ⊆ ZMod p — смежный класс (образ i ↦ класс остатка). -/
def xah_n_coset (p b n : ℕ) : Finset (ZMod p) :=
  (Finset.range (XAltHalf.xah_T p)).image (fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))

-- ============================================================
-- 2. ОСТАТКИ n-ПЕРИОДА: классы, концы, обёртка индекса
-- ============================================================

/-- Класс остатка: (r'_i : ZMod p) = (n : ZMod p)·(b : ZMod p)^i. -/
lemma xah_n_class (p b n i : ℕ) :
    ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) = (n : ZMod p) * (b : ZMod p) ^ i := by
  unfold OrbitLegendre.ol_r
  rw [OrbitLegendre.ol_zmod_mod_natCast]
  simp [Nat.cast_mul, Nat.cast_pow]

/-- r'_0 = n % p (r'_0 = (n·b^0)%p). -/
lemma xah_n_r_zero (p b n : ℕ) : OrbitLegendre.ol_r p b n 0 = n % p := by
  unfold OrbitLegendre.ol_r
  simp

/-- r'_i < p для всех i (0 < p). -/
lemma xah_n_r_lt (p b n i : ℕ) (hp : 0 < p) : OrbitLegendre.ol_r p b n i < p := by
  unfold OrbitLegendre.ol_r
  exact Nat.mod_lt (n * b ^ i) hp

/-- r'_T = n % p: остаток возвращается в начало (b^T ≡ 1 (mod p)). -/
lemma xah_n_r_T (p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    OrbitLegendre.ol_r p b n (XAltHalf.xah_T p) = n % p := by
  have hcl : ((OrbitLegendre.ol_r p b n (XAltHalf.xah_T p) : ℕ) : ZMod p) =
      ((n % p : ℕ) : ZMod p) := by
    calc
      ((OrbitLegendre.ol_r p b n (XAltHalf.xah_T p) : ℕ) : ZMod p)
          = (n : ZMod p) * (b : ZMod p) ^ XAltHalf.xah_T p := xah_n_class p b n (XAltHalf.xah_T p)
      _ = (n : ZMod p) * 1 := by rw [XAltHalf.xah_pow_order p b hord]
      _ = (n : ZMod p) := by rw [mul_one]
      _ = ((n % p : ℕ) : ZMod p) := by rw [OrbitLegendre.ol_zmod_mod_natCast p n]
  have hmod : OrbitLegendre.ol_r p b n (XAltHalf.xah_T p) ≡ n % p [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff (OrbitLegendre.ol_r p b n (XAltHalf.xah_T p)) (n % p) p).mp hcl
  exact Nat.ModEq.eq_of_lt_of_lt hmod
    (xah_n_r_lt p b n (XAltHalf.xah_T p) (Fact.out : p.Prime).pos)
    (Nat.mod_lt n (Fact.out : p.Prime).pos)

/-- Обёртка индекса: r'_{i+1} = r'_{(i+1) mod T} при i < T. -/
lemma xah_n_r_wrap (p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i : ℕ} (hi : i < XAltHalf.xah_T p) :
    OrbitLegendre.ol_r p b n ((i + 1) % XAltHalf.xah_T p) = OrbitLegendre.ol_r p b n (i + 1) := by
  by_cases hlt : i + 1 < XAltHalf.xah_T p
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = XAltHalf.xah_T p := by
      have hle : i + 1 ≤ XAltHalf.xah_T p := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    rw [xah_n_r_T p b n hord, xah_n_r_zero]

-- ============================================================
-- 3. ЦИФРЫ: b·r'_i = d'_i·p + r'_{i+1} (для любого i; d'_i = ⌊b·r'_i/p⌋)
-- ============================================================

/-- Вспомогательный mod-факт: (b·(x%p))%p = (b·x)%p. -/
lemma xah_n_mul_mod (b x p : ℕ) : (b * (x % p)) % p = (b * x) % p := by
  calc
    (b * (x % p)) % p = ((b % p) * ((x % p) % p)) % p := by rw [Nat.mul_mod]
    _ = ((b % p) * (x % p)) % p := by rw [Nat.mod_mod]
    _ = (b * x) % p := by rw [← Nat.mul_mod]

/-- Шаг остатка: (b·r'_i)%p = r'_{i+1} (мультипликативность mod). -/
lemma xah_n_next_mod (p b n i : ℕ) :
    (b * OrbitLegendre.ol_r p b n i) % p = OrbitLegendre.ol_r p b n (i + 1) := by
  unfold OrbitLegendre.ol_r
  calc
    (b * ((n * b ^ i) % p)) % p = (b * (n * b ^ i)) % p := xah_n_mul_mod b (n * b ^ i) p
    _ = (n * b ^ (i + 1)) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [pow_succ]
      ring
    _ = (n * b ^ (i + 1)) % p := rfl

/-- Длинное деление (в ℕ): b·r'_i = d'_i·p + r'_{i+1}. -/
lemma xah_n_digit_nat (p b n i : ℕ) :
    b * OrbitLegendre.ol_r p b n i = xah_n_d p b n i * p + OrbitLegendre.ol_r p b n (i + 1) := by
  have hnat := Nat.div_add_mod (b * OrbitLegendre.ol_r p b n i) p
  have hrem : (b * OrbitLegendre.ol_r p b n i) % p = OrbitLegendre.ol_r p b n (i + 1) :=
    xah_n_next_mod p b n i
  have hnat' : (b * OrbitLegendre.ol_r p b n i) / p * p + OrbitLegendre.ol_r p b n (i + 1) =
      b * OrbitLegendre.ol_r p b n i := by
    rw [hrem] at hnat
    simpa [Nat.mul_comm] using hnat
  simpa [xah_n_d] using hnat'.symm

/-- Цифра-идентичность (в ℤ): p·d'_i = b·r'_i − r'_{i+1}. -/
lemma xah_n_digit_int (p b n i : ℕ) :
    (p : ℤ) * ((xah_n_d p b n i : ℕ) : ℤ) =
      ((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ) - ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) := by
  have hz : ((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ) =
      ((xah_n_d p b n i * p : ℕ) : ℤ) + ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) := by
    exact_mod_cast (xah_n_digit_nat p b n i)
  calc
    (p : ℤ) * ((xah_n_d p b n i : ℕ) : ℤ)
        = (xah_n_d p b n i : ℤ) * (p : ℤ) := by ring
    _ = ((xah_n_d p b n i * p : ℕ) : ℤ) := by rw [Nat.cast_mul]
    _ = ((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ) - ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) := by
          rw [hz]
          ring

-- ============================================================
-- 4. ЦИКЛИЧЕСКИЙ СДВИГ и (1) СВЁРТКА p·X(n/P) = (b+1)·S_H(n)
-- ============================================================

/-- Терм-обёртка: sgn(i)·r'_{i+1} = −(sgn((i+1) mod T)·r'_{(i+1) mod T}) при i < T. -/
lemma xah_n_term_wrap (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i : ℕ} (hi : i < XAltHalf.xah_T p) :
    ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) =
      -(ConvS3Real.s3_sgn ((i + 1) % XAltHalf.xah_T p) *
        ((OrbitLegendre.ol_r p b n ((i + 1) % XAltHalf.xah_T p) : ℕ) : ℤ)) := by
  calc
    ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)
        = -(ConvS3Real.s3_sgn (i + 1) * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
          rw [XAltHalf.xah_sgn_succ]
          ring
    _ = -(ConvS3Real.s3_sgn ((i + 1) % XAltHalf.xah_T p) *
          ((OrbitLegendre.ol_r p b n ((i + 1) % XAltHalf.xah_T p) : ℕ) : ℤ)) := by
          rw [← XAltHalf.xah_sgn_wrap p hp1 hi, ← xah_n_r_wrap p b n hord hi]

/-- Σ_{i<T} sgn(i)·r'_{i+1} = −S_H(n). -/
lemma xah_n_shift_neg (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (∑ i ∈ Finset.range (XAltHalf.xah_T p),
        ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) = -xah_n_SH p b n := by
  calc
    (∑ i ∈ Finset.range (XAltHalf.xah_T p),
        ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            -(ConvS3Real.s3_sgn ((i + 1) % XAltHalf.xah_T p) *
              ((OrbitLegendre.ol_r p b n ((i + 1) % XAltHalf.xah_T p) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact xah_n_term_wrap p b n hp1 hord (Finset.mem_range.mp hi)
    _ = -(∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ConvS3Real.s3_sgn ((i + 1) % XAltHalf.xah_T p) *
              ((OrbitLegendre.ol_r p b n ((i + 1) % XAltHalf.xah_T p) : ℕ) : ℤ)) := by
          rw [Finset.sum_neg_distrib]
    _ = -(∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ)) := by
          congr 1
          exact XAltHalf.xah_shift_sum (XAltHalf.xah_T p) (XAltHalf.xah_T_pos p hp1)
            (fun i : ℕ => ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ))
    _ = -xah_n_SH p b n := rfl

/-- **(1) Целочисленная свёртка (n-версия)**: (p:ℤ)·X(n/P) = ((b+1:ℕ):ℤ)·S_H(n).
Доказательство: p·X = Σ sgn(i)·(b·r'_i − r'_{i+1}) [цифра-идентичность] =
b·S_H(n) − Σ sgn(i)·r'_{i+1} = b·S_H(n) + S_H(n) [xah_n_shift_neg: сдвиг
i ↦ (i+1) mod T, r'_T = r'_0] = (b+1)·S_H(n). -/
theorem xah_n_convolve_int (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (p : ℤ) * xah_n_X p b n = ((b + 1 : ℕ) : ℤ) * xah_n_SH p b n := by
  unfold xah_n_X
  calc
    (p : ℤ) * (∑ i ∈ Finset.range (XAltHalf.xah_T p),
        ConvS3Real.s3_sgn i * ((xah_n_d p b n i : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((xah_n_d p b n i : ℕ) : ℤ)) := by
          rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ConvS3Real.s3_sgn i *
              (((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ)
                - ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          have hd := xah_n_digit_int p b n i
          calc
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((xah_n_d p b n i : ℕ) : ℤ))
                = ConvS3Real.s3_sgn i * ((p : ℤ) * ((xah_n_d p b n i : ℕ) : ℤ)) := by
                  ring
            _ = ConvS3Real.s3_sgn i *
                  (((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ)
                    - ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
                  rw [hd]
    _ = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ((b : ℤ) * (ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ))
              - ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [Nat.cast_mul]
          ring
    _ = (b : ℤ) * (∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ))
        - ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
    _ = (b : ℤ) * xah_n_SH p b n - (-xah_n_SH p b n) := by
          rw [xah_n_shift_neg p b n hp1 hord]
          rfl
    _ = ((b + 1 : ℕ) : ℤ) * xah_n_SH p b n := by
          have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by
            rw [Nat.cast_add]
            norm_num
          rw [hb1]
          ring

-- ============================================================
-- 5. АРИФМЕТИКА: 2T = p−1 (p ≡ 1 (mod 4)); элементы Ĥ ≠ 0
-- ============================================================

/-- T·2 = p−1 при p ≡ 1 (mod 4) (T = 2·(p/4), p = 4·(p/4)+1). -/
lemma xah_n_T_mul_two (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) :
    XAltHalf.xah_T p * 2 = p - 1 := by
  calc
    XAltHalf.xah_T p * 2 = (2 * (p / 4)) * 2 := by rw [XAltHalf.xah_T_double p hp1]
    _ = 4 * (p / 4) := by ring
    _ = p - 1 := by
      have hpm := XAltHalf.xah_mod4 p hp1
      omega

/-- Элементы Ĥ = {r_i} ненулевые (0 ∉ Ĥ). -/
lemma xah_n_H_mem_ne_zero (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {x : ZMod p}
    (hx : x ∈ XAltHalf.xah_Himg p b) : x ≠ 0 := by
  intro hz
  exact (XAltHalf.xah_zero_not_mem_Himg p b hp1 hord) (by simpa [hz] using hx)

-- ============================================================
-- 6. ПОДГРУППОВЫЕ СВОЙСТВА Ĥ = {r_i} (замкнутость ×, ⁻¹)
-- ============================================================

/-- Ĥ замкнуто относительно умножения: x, y ∈ Ĥ ⟹ x·y ∈ Ĥ (b^i·b^j = b^{(i+j)%T}). -/
lemma xah_n_H_mul_mem (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {x y : ZMod p}
    (hx : x ∈ XAltHalf.xah_Himg p b) (hy : y ∈ XAltHalf.xah_Himg p b) :
    x * y ∈ XAltHalf.xah_Himg p b := by
  rcases Finset.mem_image.mp hx with ⟨i, _hi, hxi⟩
  rcases Finset.mem_image.mp hy with ⟨j, _hj, hyj⟩
  have hx' : x = (b : ZMod p) ^ i := by
    calc
      x = ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := hxi.symm
      _ = (b : ZMod p) ^ i := XAltHalf.xah_r_class p b i
  have hy' : y = (b : ZMod p) ^ j := by
    calc
      y = ((ConvS3Real.r3_r p b j : ℕ) : ZMod p) := hyj.symm
      _ = (b : ZMod p) ^ j := XAltHalf.xah_r_class p b j
  have hTpos : 0 < XAltHalf.xah_T p := XAltHalf.xah_T_pos p hp1
  let e : ℕ := (i + j) % XAltHalf.xah_T p
  have he : e < XAltHalf.xah_T p := by
    dsimp [e]
    exact Nat.mod_lt (i + j) hTpos
  refine Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, ?_⟩
  calc
    ((ConvS3Real.r3_r p b e : ℕ) : ZMod p) = (b : ZMod p) ^ e := XAltHalf.xah_r_class p b e
    _ = (b : ZMod p) ^ (i + j) := by
      dsimp [e]
      exact (OrbitLegendre.ol_bpow_eq_pow_mod p b (i + j) hord).symm
    _ = (b : ZMod p) ^ i * (b : ZMod p) ^ j := by rw [pow_add]
    _ = x * y := by rw [hx', hy']

/-- Ĥ замкнуто относительно обращения: x ∈ Ĥ ⟹ x⁻¹ ∈ Ĥ
(x = b^i: x⁻¹ = b^{(T−i)%T}; случай i = 0: x⁻¹ = 1). -/
lemma xah_n_H_inv_mem (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {x : ZMod p}
    (hx : x ∈ XAltHalf.xah_Himg p b) : x⁻¹ ∈ XAltHalf.xah_Himg p b := by
  rcases Finset.mem_image.mp hx with ⟨i, hi, hxi⟩
  have hx' : x = (b : ZMod p) ^ i := by
    calc
      x = ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := hxi.symm
      _ = (b : ZMod p) ^ i := XAltHalf.xah_r_class p b i
  have hTpos : 0 < XAltHalf.xah_T p := XAltHalf.xah_T_pos p hp1
  have hi' : i < XAltHalf.xah_T p := Finset.mem_range.mp hi
  by_cases hi0 : i = 0
  · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hTpos, ?_⟩
    calc
      ((ConvS3Real.r3_r p b 0 : ℕ) : ZMod p) = (b : ZMod p) ^ 0 := XAltHalf.xah_r_class p b 0
      _ = 1 := by simp
      _ = x⁻¹ := by
        rw [hx', hi0]
        simp
  · have hi1 : 1 ≤ i := by omega
    let e : ℕ := XAltHalf.xah_T p - i
    have he : e < XAltHalf.xah_T p := by omega
    have he1 : i + e = XAltHalf.xah_T p := by
      dsimp [e]
      omega
    have hprod : (b : ZMod p) ^ i * (b : ZMod p) ^ e = 1 := by
      calc
        (b : ZMod p) ^ i * (b : ZMod p) ^ e = (b : ZMod p) ^ (i + e) := by rw [pow_add]
        _ = (b : ZMod p) ^ XAltHalf.xah_T p := by rw [he1]
        _ = 1 := XAltHalf.xah_pow_order p b hord
    have hb0 : (b : ZMod p) ^ i ≠ 0 := XAltHalf.xah_g_pow_ne_zero p b hp1 hord (i := i)
    have hinv : (b : ZMod p) ^ e = ((b : ZMod p) ^ i)⁻¹ := by
      have hcancel : (b : ZMod p) ^ i * (b : ZMod p) ^ e =
          (b : ZMod p) ^ i * ((b : ZMod p) ^ i)⁻¹ := by
        rw [hprod]
        exact (mul_inv_cancel₀ hb0).symm
      exact mul_left_cancel₀ hb0 hcancel
    refine Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, ?_⟩
    calc
      ((ConvS3Real.r3_r p b e : ℕ) : ZMod p) = (b : ZMod p) ^ e := XAltHalf.xah_r_class p b e
      _ = ((b : ZMod p) ^ i)⁻¹ := hinv
      _ = x⁻¹ := by rw [hx']

/-- Образ Ĥ под умножением на x ∈ Ĥ равен Ĥ (x·Ĥ = Ĥ: включение по
замкнутости, равенство кардинальностей по инъективности умножения). -/
lemma xah_n_H_mul_image (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {x : ZMod p}
    (hx : x ∈ XAltHalf.xah_Himg p b) :
    (XAltHalf.xah_Himg p b).image (fun y : ZMod p => x * y) = XAltHalf.xah_Himg p b := by
  classical
  have hx0 : x ≠ 0 := xah_n_H_mem_ne_zero p b hp1 hord hx
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, hf⟩
    rw [← hf]
    exact xah_n_H_mul_mem p b hp1 hord hx hz
  · have hinj : Set.InjOn (fun y : ZMod p => x * y)
        (↑(XAltHalf.xah_Himg p b) : Set (ZMod p)) := by
      intro y1 _hy1 y2 _hy2 h
      exact mul_left_cancel₀ hx0 h
    rw [Finset.card_image_of_injOn hinj]

-- ============================================================
-- 7. СМЕЖНЫЙ КЛАСС nH = {r'_i : i < T} (xah_n_coset)
-- ============================================================

/-- nH = n̂·Ĥ (образ под умножением на (n : ZMod p)). -/
lemma xah_n_coset_mul_image (p b n : ℕ) :
    xah_n_coset p b n = (XAltHalf.xah_Himg p b).image (fun a : ZMod p => (n : ZMod p) * a) := by
  classical
  unfold xah_n_coset XAltHalf.xah_Himg
  calc
    (Finset.range (XAltHalf.xah_T p)).image
        (fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
        = (Finset.range (XAltHalf.xah_T p)).image
            (fun i : ℕ => (n : ZMod p) * (ConvS3Real.r3_r p b i : ZMod p)) := by
          apply congrArg (fun f : ℕ → ZMod p => (Finset.range (XAltHalf.xah_T p)).image f)
          funext i
          calc
            ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) = (n : ZMod p) * (b : ZMod p) ^ i :=
              xah_n_class p b n i
            _ = (n : ZMod p) * ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := by
                  rw [XAltHalf.xah_r_class p b i]
    _ = (XAltHalf.xah_Himg p b).image (fun a : ZMod p => (n : ZMod p) * a) := by
          unfold XAltHalf.xah_Himg
          rw [Finset.image_image]
          apply congrArg (fun f : ℕ → ZMod p => (Finset.range (XAltHalf.xah_T p)).image f)
          funext i
          rfl

/-- n ∈ Ĥ ⟹ nH = Ĥ (n̂·Ĥ = Ĥ). -/
lemma xah_n_coset_eq_H (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnH : (n : ZMod p) ∈ XAltHalf.xah_Himg p b) :
    xah_n_coset p b n = XAltHalf.xah_Himg p b := by
  calc
    xah_n_coset p b n = (XAltHalf.xah_Himg p b).image (fun a : ZMod p => (n : ZMod p) * a) :=
      xah_n_coset_mul_image p b n
    _ = XAltHalf.xah_Himg p b := xah_n_H_mul_image p b hp1 hord hnH

/-- r'_i ≠ 0 (n̂ ≠ 0, b̂ ≠ 0). -/
lemma xah_n_r_ne_zero (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0) {i : ℕ} :
    OrbitLegendre.ol_r p b n i ≠ 0 := by
  have hg : (b : ZMod p) ^ i ≠ 0 := XAltHalf.xah_g_pow_ne_zero p b hp1 hord (i := i)
  have hprod : (n : ZMod p) * (b : ZMod p) ^ i ≠ 0 := mul_ne_zero hnz hg
  intro hz
  apply hprod
  calc
    (n : ZMod p) * (b : ZMod p) ^ i = ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) :=
      (xah_n_class p b n i).symm
    _ = 0 := by
      rw [hz]
      norm_num

/-- Инъективность i ↦ (r'_i : ZMod p) на range T (n̂ ≠ 0 ⟹ сокращение). -/
lemma xah_n_cast_injOn (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0) :
    Set.InjOn (fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
      (Finset.range (XAltHalf.xah_T p) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < XAltHalf.xah_T p := by simpa using hi
  have hj' : j < XAltHalf.xah_T p := by simpa using hj
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    have hm : (n : ZMod p) * (b : ZMod p) ^ i = (n : ZMod p) * (b : ZMod p) ^ j := by
      simpa [xah_n_class p b n i, xah_n_class p b n j] using h
    exact mul_left_cancel₀ hnz hm
  exact XAltHalf.xah_pow_inj p b hp1 hord hi' hj' hpow

/-- |nH| = T. -/
lemma xah_n_card_coset (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0) :
    (xah_n_coset p b n).card = XAltHalf.xah_T p := by
  classical
  unfold xah_n_coset
  rw [Finset.card_image_of_injOn (xah_n_cast_injOn p b n hp1 hord hnz)]
  exact Finset.card_range (XAltHalf.xah_T p)

/-- 0 ∉ nH (все r'_i ≠ 0). -/
lemma xah_n_coset_zero_not_mem (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0) :
    (0 : ZMod p) ∉ xah_n_coset p b n := by
  intro h
  rcases Finset.mem_image.mp h with ⟨i, _hi, hfi⟩
  have hz : OrbitLegendre.ol_r p b n i = 0 := by
    have hv := congrArg ZMod.val hfi
    have hval : ZMod.val ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) =
        OrbitLegendre.ol_r p b n i := by
      rw [ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (xah_n_r_lt p b n i (Fact.out : p.Prime).pos)
    simpa [hval] using hv
  exact (xah_n_r_ne_zero p b n hp1 hord hnz (i := i)) hz

/-- n ∉ Ĥ, a = n̂·b̂^i ∈ Ĥ ⟹ n̂ ∈ Ĥ (противоречие): элементы nH вне Ĥ. -/
lemma xah_n_coset_notin_H (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (hnot : (n : ZMod p) ∉ XAltHalf.xah_Himg p b) :
    ∀ a : ZMod p, a ∈ xah_n_coset p b n → a ∉ XAltHalf.xah_Himg p b := by
  intro a ha haH
  rcases Finset.mem_image.mp ha with ⟨i, hi, hfi⟩
  have ha' : a = (n : ZMod p) * (b : ZMod p) ^ i := by
    calc
      a = ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) := hfi.symm
      _ = (n : ZMod p) * (b : ZMod p) ^ i := xah_n_class p b n i
  have hb : (b : ZMod p) ^ i ∈ XAltHalf.xah_Himg p b := by
    refine Finset.mem_image.mpr ⟨i, hi, XAltHalf.xah_r_class p b i⟩
  have hbinv : ((b : ZMod p) ^ i)⁻¹ ∈ XAltHalf.xah_Himg p b := xah_n_H_inv_mem p b hp1 hord hb
  have hprod : a * ((b : ZMod p) ^ i)⁻¹ ∈ XAltHalf.xah_Himg p b :=
    xah_n_H_mul_mem p b hp1 hord haH hbinv
  have hn : a * ((b : ZMod p) ^ i)⁻¹ = (n : ZMod p) := by
    rw [ha']
    rw [mul_assoc, mul_inv_cancel₀ (XAltHalf.xah_g_pow_ne_zero p b hp1 hord (i := i)), mul_one]
  exact hnot (by simpa [hn] using hprod)

-- ============================================================
-- 8. СЧЁТ: Ĥ ⊎ nH = (ZMod p) \ {0} ⟹ дополнение Ĥ = {0} ⊎ nH
-- ============================================================

/-- Ĥ ∪ nH = univ.erase 0 при n ∉ Ĥ: дизъюнктность (xah_n_coset_notin_H),
|Ĥ| = |nH| = T, 2T = p−1 = |univ.erase 0|. -/
lemma xah_n_H_union_coset (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0)
    (hnot : (n : ZMod p) ∉ XAltHalf.xah_Himg p b) :
    XAltHalf.xah_Himg p b ∪ xah_n_coset p b n = (Finset.univ.erase (0 : ZMod p)) := by
  classical
  have hdisj : Disjoint (XAltHalf.xah_Himg p b) (xah_n_coset p b n) := by
    rw [Finset.disjoint_left]
    intro a hH hC
    exact xah_n_coset_notin_H p b n hp1 hord hnot a hC hH
  have hsub : XAltHalf.xah_Himg p b ∪ xah_n_coset p b n ⊆ (Finset.univ.erase (0 : ZMod p)) := by
    intro a ha
    rw [Finset.mem_erase]
    constructor
    · rcases Finset.mem_union.mp ha with hH | hC
      · intro ha0
        exact (XAltHalf.xah_zero_not_mem_Himg p b hp1 hord) (by simpa [ha0] using hH)
      · intro ha0
        exact xah_n_coset_zero_not_mem p b n hp1 hord hnz (by simpa [ha0] using hC)
    · exact Finset.mem_univ a
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p))]
  rw [Finset.card_union_of_disjoint hdisj]
  rw [XAltHalf.xah_card_Himg p b hp1 hord, xah_n_card_coset p b n hp1 hord hnz]
  simp [ZMod.card]
  have h2 : XAltHalf.xah_T p * 2 = p - 1 := xah_n_T_mul_two p hp1
  omega

/-- filter(a ∉ Ĥ) = insert 0 (nH) при n ∉ Ĥ (0 ∉ Ĥ; ненулевые вне Ĥ
лежат в nH — из Ĥ ⊎ nH = univ.erase 0). -/
lemma xah_n_comp_insert_coset (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0)
    (hnot : (n : ZMod p) ∉ XAltHalf.xah_Himg p b) :
    (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)) =
      insert (0 : ZMod p) (xah_n_coset p b n) := by
  classical
  have hEq := xah_n_H_union_coset p b n hp1 hord hnz hnot
  ext a
  constructor
  · intro ha
    have haH : a ∉ XAltHalf.xah_Himg p b := (Finset.mem_filter.mp ha).2
    by_cases ha0 : a = 0
    · rw [ha0]
      simp
    · rw [Finset.mem_insert]
      right
      have hU : a ∈ (Finset.univ.erase (0 : ZMod p)) :=
        Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩
      have hUc : a ∈ XAltHalf.xah_Himg p b ∪ xah_n_coset p b n := by
        rw [hEq]
        exact hU
      rcases Finset.mem_union.mp hUc with hH | hC
      · exact False.elim (haH hH)
      · exact hC
  · intro ha
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_univ a
    · rw [Finset.mem_insert] at ha
      rcases ha with h0 | hC
      · simpa [h0] using (XAltHalf.xah_zero_not_mem_Himg p b hp1 hord)
      · exact xah_n_coset_notin_H p b n hp1 hord hnot a hC

/-- Сумма по дополнению Ĥ (включая 0) = сумма по смежному классу nH
(слагаемое a = 0 равно нулю). -/
lemma xah_n_sum_comp_eq_coset (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0)
    (hnot : (n : ZMod p) ∉ XAltHalf.xah_Himg p b) (ψ : MulChar (ZMod p) ℂ) :
    (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
        ψ a * (a.val : ℂ)) = ∑ a ∈ xah_n_coset p b n, ψ a * (a.val : ℂ) := by
  rw [xah_n_comp_insert_coset p b n hp1 hord hnz hnot]
  rw [Finset.sum_insert (xah_n_coset_zero_not_mem p b n hp1 hord hnz)]
  have h0 : ψ (0 : ZMod p) * ((0 : ZMod p).val : ℂ) = 0 := by simp
  rw [h0, zero_add]

-- ============================================================
-- 9. ЧИСЛЕННЫЕ СВИДЕТЕЛИ СВЁРТКИ (native_decide)
-- ============================================================

/-- Свидетель: X(2/13) (база 10) = −11 = X(1/13); S_H(2) = −13
(13·(−11) = 11·(−13)). -/
example : xah_n_X 13 10 2 = -11 := by
  native_decide

example : xah_n_SH 13 10 2 = -13 := by
  native_decide

example : 13 * xah_n_X 13 10 2 = 11 * xah_n_SH 13 10 2 := by
  native_decide

/-- Свидетель (p=5, b=4): X(2/5) = −1 ≠ X(1/5) = −3 (нетривиальный смежный
класс: c₁ = 1/3, |c₁| ≠ 1 — (n/p)-правило нарушено). -/
example : xah_n_X 5 4 2 = -1 := by
  native_decide

/-- Свидетель (p=13, b=4): X(2/13) = −5 = X(1/13). -/
example : xah_n_X 13 4 2 = -5 := by
  native_decide

/-- Свидетель (p=13, b=10, n=4 ∈ ⟨b⟩): X(4/13) = 11 = −X(1/13) (сдвиг). -/
example : xah_n_X 13 10 4 = 11 := by
  native_decide

-- ============================================================
-- 10. КОМПЛЕКСНЫЕ ВСПОМОГАТЕЛЬНЫЕ: val, ψ-значения, conj-факты
-- ============================================================

/-- val(r'_i-класса) = r'_i (канонический представитель). -/
lemma xah_n_val (p b n i : ℕ) (hp : 0 < p) :
    ZMod.val ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) = OrbitLegendre.ol_r p b n i := by
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (xah_n_r_lt p b n i hp)

/-- ψ(r'_i) = ψ(n̂)·(−1)^i: значение характера на остатке n-периода (ψ(b) = −1). -/
lemma xah_n_psi_class (p b n i : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) = ψ (n : ZMod p) * (-1 : ℂ) ^ i := by
  calc
    ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) = ψ ((n : ZMod p) * (b : ZMod p) ^ i) := by
      rw [xah_n_class p b n i]
    _ = ψ (n : ZMod p) * ψ ((b : ZMod p) ^ i) := by rw [map_mul]
    _ = ψ (n : ZMod p) * (ψ (b : ZMod p)) ^ i := by rw [map_pow]
    _ = ψ (n : ZMod p) * (-1 : ℂ) ^ i := by rw [hψb]

/-- ψ(n̂) ≠ 0 для n̂ ≠ 0 (n̂ — единица: ψ(n̂)·ψ(n̂⁻¹) = ψ(n̂·n̂⁻¹) = ψ(1) = 1). -/
lemma xah_n_psi_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) (hnz : (n : ZMod p) ≠ 0)
    (ψ : MulChar (ZMod p) ℂ) : ψ (n : ZMod p) ≠ 0 := by
  intro hz
  have hprod : ψ (n : ZMod p) * ψ ((n : ZMod p)⁻¹) = 1 := by
    calc
      ψ (n : ZMod p) * ψ ((n : ZMod p)⁻¹) = ψ ((n : ZMod p) * (n : ZMod p)⁻¹) := by
        rw [← map_mul]
      _ = ψ (1 : ZMod p) := by rw [mul_inv_cancel₀ hnz]
      _ = 1 := by rw [map_one]
  have h0 : (0 : ℂ) = 1 := by
    rw [hz] at hprod
    simpa using hprod
  exact one_ne_zero h0.symm

/-- conj-лемма: conj z = −z ⟹ conj(z⁻¹) = −(z⁻¹). -/
lemma xah_n_conj_inv {z : ℂ} (hz : starRingEnd ℂ z = -z) :
    starRingEnd ℂ (z⁻¹) = -(z⁻¹) := by
  calc
    starRingEnd ℂ (z⁻¹) = (starRingEnd ℂ z)⁻¹ := by rw [Complex.conj_inv]
    _ = (-z)⁻¹ := by rw [hz]
    _ = -(z⁻¹) := by rw [inv_neg]

/-- re((k:ℂ)·z) = (k:ℂ)·re z (k : ℕ вещественно). -/
lemma xah_n_re_nat_mul (k : ℕ) (z : ℂ) :
    (Complex.re (((k : ℕ) : ℂ) * z) : ℂ) = ((k : ℕ) : ℂ) * (Complex.re z : ℂ) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.re_eq_add_conj]
  rw [Complex.re_eq_add_conj]
  field_simp [h2]
  rw [map_mul (starRingEnd ℂ), Complex.conj_natCast]
  ring

/-- conj(Σ_{a∈Ĥ}ψ(a)·a) = Σ_{a∈Ĥ}ψ(a)·a: ψ веществен на Ĥ (±1). -/
lemma xah_n_conj_SHimg (p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    starRingEnd ℂ (XAltHalf.xah_SHimg p b ψ) = XAltHalf.xah_SHimg p b ψ := by
  unfold XAltHalf.xah_SHimg
  rw [map_sum (starRingEnd ℂ)]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    starRingEnd ℂ (ψ a * (a.val : ℂ)) = starRingEnd ℂ (ψ a) * starRingEnd ℂ ((a.val : ℕ) : ℂ) := by
      rw [map_mul (starRingEnd ℂ)]
    _ = ψ a * starRingEnd ℂ ((a.val : ℕ) : ℂ) := by rw [XAltHalf.xah_psi_real p b ψ hψb a ha]
    _ = ψ a * (a.val : ℂ) := by rw [Complex.conj_natCast]

/-- conj(Σ_{a∉Ĥ}ψ(a)·a) = −Σ_{a∉Ĥ}ψ(a)·a (вне Ĥ: conj(ψ a) = −ψ a из
ψ² = χ₂; включая a = 0: ψ(0) = 0, слагаемое нулевое). -/
lemma xah_n_conj_comp_sum (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (ψ : MulChar (ZMod p) ℂ)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    starRingEnd ℂ (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
        ψ a * (a.val : ℂ)) =
      -(∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
        ψ a * (a.val : ℂ)) := by
  calc
    starRingEnd ℂ (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
        ψ a * (a.val : ℂ))
        = ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
            starRingEnd ℂ (ψ a * (a.val : ℂ)) := by
          rw [map_sum (starRingEnd ℂ)]
    _ = ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
            -(ψ a * (a.val : ℂ)) := by
          apply Finset.sum_congr rfl
          intro a ha
          have haC : a ∉ XAltHalf.xah_Himg p b := (Finset.mem_filter.mp ha).2
          have hc := XAltHalf.xah_psi_conj_neg_of_sq p b hp1 hord ψ hψsq a haC
          calc
            starRingEnd ℂ (ψ a * (a.val : ℂ)) = starRingEnd ℂ (ψ a) * starRingEnd ℂ ((a.val : ℕ) : ℂ) := by
              rw [map_mul (starRingEnd ℂ)]
            _ = -(ψ a) * starRingEnd ℂ ((a.val : ℕ) : ℂ) := by rw [hc]
            _ = -(ψ a * (a.val : ℂ)) := by rw [Complex.conj_natCast]; ring
    _ = -(∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
        ψ a * (a.val : ℂ)) := by
          rw [Finset.sum_neg_distrib]

-- ============================================================
-- 11. (2) МОСТ: Σ_{a∈nH}ψ(a)·a = ψ(n̂)·S_H(n)
-- ============================================================

/-- **(мост)** Сумма по смежному классу nH: переиндексация i ↦ r'_i
(биекция xah_n_cast_injOn) + ψ(r'_i) = ψ(n̂)·(−1)^i (xah_n_psi_class):

    Σ_{a∈nH}ψ(a)·(a.val) = ψ(n̂)·S_H(n)  (в ℂ). -/
theorem xah_n_coset_sum_eq_psi_mul_SH (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    (∑ a ∈ xah_n_coset p b n, ψ a * (a.val : ℂ)) = ψ (n : ZMod p) * (xah_n_SH p b n : ℂ) := by
  calc
    (∑ a ∈ xah_n_coset p b n, ψ a * (a.val : ℂ))
        = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)
              * (((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p).val : ℂ) := by
          unfold xah_n_coset
          exact (Finset.sum_image
            (f := fun a : ZMod p => ψ a * (a.val : ℂ))
            (g := fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
            (s := Finset.range (XAltHalf.xah_T p))
            (xah_n_cast_injOn p b n hp1 hord hnz))
    _ = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [xah_n_val p b n i (Fact.out : p.Prime).pos]
    _ = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            (ψ (n : ZMod p) * (-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [xah_n_psi_class p b n i ψ hψb]
    _ = ∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ψ (n : ZMod p) * (((-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [mul_assoc]
    _ = ψ (n : ZMod p) * (∑ i ∈ Finset.range (XAltHalf.xah_T p),
            ((-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
          rw [← Finset.mul_sum]
    _ = ψ (n : ZMod p) * (xah_n_SH p b n : ℂ) := by
          unfold xah_n_SH
          rw [Int.cast_sum]
          apply congrArg (fun x : ℂ => ψ (n : ZMod p) * x)
          apply Finset.sum_congr rfl
          intro i _hi
          rw [← XAltHalf.xah_sgn_c_cast i]
          norm_num

-- ============================================================
-- 12. (3) ЯДРО: (xah_n_SH : ℂ) = Re(ψ(n̂)⁻¹·S_all) — случай n ∉ Ĥ
-- ============================================================

/-- Случай n ∉ Ĥ (n — «невычет»): ψ(n̂) = ±i. Разложение S_all = Σ_H + Σ_comp
(xah_sum_split): вклад Σ_H после умножения на ψ(n̂)⁻¹ чисто мнимый (Σ_H
вещественна, ψ(n̂)⁻¹ — ±i: conj-факт xah_n_conj_comp_sum), вклад Σ_comp =
Σ_{nH} = ψ(n̂)·S_H(n) (мост); Re-часть = S_H(n). -/
theorem xah_n_SH_eq_Re_nonres (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0)
    (hnot : (n : ZMod p) ∉ XAltHalf.xah_Himg p b) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    (xah_n_SH p b n : ℂ) = ((Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)) : ℂ) := by
  have hψnz : ψ (n : ZMod p) ≠ 0 := xah_n_psi_ne_zero p n hnz ψ
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.re_eq_add_conj]
  let SC := ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
      ψ a * (a.val : ℂ)
  have hsplit : XAltHalf.xah_Sall p ψ = XAltHalf.xah_SHimg p b ψ + SC := by
    unfold SC XAltHalf.xah_Sall XAltHalf.xah_SHimg
    rw [XAltHalf.xah_sum_split p (XAltHalf.xah_Himg p b) (fun a : ZMod p => ψ a * (a.val : ℂ))]
  have hconjn : starRingEnd ℂ (ψ (n : ZMod p)) = -ψ (n : ZMod p) :=
    XAltHalf.xah_psi_conj_neg_of_sq p b hp1 hord ψ hψsq (n : ZMod p) hnot
  have hconjninv : starRingEnd ℂ ((ψ (n : ZMod p))⁻¹) = -((ψ (n : ZMod p))⁻¹) :=
    xah_n_conj_inv hconjn
  have hconjSC : starRingEnd ℂ SC = -SC := by
    unfold SC
    exact xah_n_conj_comp_sum p b hp1 hord ψ hψsq
  have hconjSH : starRingEnd ℂ (XAltHalf.xah_SHimg p b ψ) = XAltHalf.xah_SHimg p b ψ :=
    xah_n_conj_SHimg p b ψ hψb
  have hSC : SC = ψ (n : ZMod p) * (xah_n_SH p b n : ℂ) := by
    unfold SC
    calc
      (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ XAltHalf.xah_Himg p b)),
          ψ a * (a.val : ℂ)) = ∑ a ∈ xah_n_coset p b n, ψ a * (a.val : ℂ) :=
        xah_n_sum_comp_eq_coset p b n hp1 hord hnz hnot ψ
      _ = ψ (n : ZMod p) * (xah_n_SH p b n : ℂ) :=
        xah_n_coset_sum_eq_psi_mul_SH p b n hp1 hord hnz ψ hψb
  have hconjSall : starRingEnd ℂ (XAltHalf.xah_Sall p ψ) = XAltHalf.xah_SHimg p b ψ - SC := by
    calc
      starRingEnd ℂ (XAltHalf.xah_Sall p ψ) = starRingEnd ℂ (XAltHalf.xah_SHimg p b ψ + SC) := by
        rw [hsplit]
      _ = starRingEnd ℂ (XAltHalf.xah_SHimg p b ψ) + starRingEnd ℂ SC := by
        rw [map_add (starRingEnd ℂ)]
      _ = XAltHalf.xah_SHimg p b ψ + (-SC) := by rw [hconjSH, hconjSC]
      _ = XAltHalf.xah_SHimg p b ψ - SC := by ring
  have hconjz : starRingEnd ℂ ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ) =
      -((ψ (n : ZMod p))⁻¹) * (XAltHalf.xah_SHimg p b ψ - SC) := by
    calc
      starRingEnd ℂ ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)
          = starRingEnd ℂ ((ψ (n : ZMod p))⁻¹) * starRingEnd ℂ (XAltHalf.xah_Sall p ψ) := by
            rw [map_mul (starRingEnd ℂ)]
      _ = -((ψ (n : ZMod p))⁻¹) * starRingEnd ℂ (XAltHalf.xah_Sall p ψ) := by rw [hconjninv]
      _ = -((ψ (n : ZMod p))⁻¹) * (XAltHalf.xah_SHimg p b ψ - SC) := by rw [hconjSall]
  have hzsum : (ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ
        + starRingEnd ℂ ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)
      = 2 * ((ψ (n : ZMod p))⁻¹ * SC) := by
    rw [hconjz]
    rw [hsplit]
    ring
  calc
    (xah_n_SH p b n : ℂ) = (ψ (n : ZMod p))⁻¹ * SC := by
      apply mul_left_cancel₀ hψnz
      calc
        ψ (n : ZMod p) * (xah_n_SH p b n : ℂ) = SC := hSC.symm
        _ = ψ (n : ZMod p) * ((ψ (n : ZMod p))⁻¹ * SC) := by
              rw [← mul_assoc, mul_inv_cancel₀ hψnz, one_mul]
    _ = ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ
          + starRingEnd ℂ ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)) / 2 := by
          rw [hzsum]
          field_simp [h2]

-- ============================================================
-- 13. (3) ЯДРО: (xah_n_SH : ℂ) = Re(ψ(n̂)⁻¹·S_all) — случай n ∈ Ĥ
-- ============================================================

/-- Случай n ∈ Ĥ (n — «вычет»): ψ(n̂) = ±1 веществен. nH = Ĥ
(xah_n_coset_eq_H) ⟹ ψ(n̂)·S_H(n) = Σ_{Ĥ}ψ(a)a = xah_SHimg (мост);
Re(ψ(n̂)⁻¹S_all) = ψ(n̂)⁻¹·Re(S_all) = ψ(n̂)⁻¹·(S_all + conj S_all)/2
(ψ(n̂)⁻¹ веществен), а xah_sall_half: (S_all + conj S_all)/2 = xah_SHimg. -/
theorem xah_n_SH_eq_Re_res (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0)
    (hnH : (n : ZMod p) ∈ XAltHalf.xah_Himg p b) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    (xah_n_SH p b n : ℂ) = ((Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)) : ℂ) := by
  have hψnz : ψ (n : ZMod p) ≠ 0 := xah_n_psi_ne_zero p n hnz ψ
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.re_eq_add_conj]
  have hreal : starRingEnd ℂ (ψ (n : ZMod p)) = ψ (n : ZMod p) :=
    XAltHalf.xah_psi_real p b ψ hψb (n : ZMod p) hnH
  have hrealinv : starRingEnd ℂ ((ψ (n : ZMod p))⁻¹) = (ψ (n : ZMod p))⁻¹ := by
    calc
      starRingEnd ℂ ((ψ (n : ZMod p))⁻¹) = (starRingEnd ℂ (ψ (n : ZMod p)))⁻¹ := by
        rw [Complex.conj_inv]
      _ = (ψ (n : ZMod p))⁻¹ := by rw [hreal]
  have hbrid : ψ (n : ZMod p) * (xah_n_SH p b n : ℂ) = XAltHalf.xah_SHimg p b ψ := by
    calc
      ψ (n : ZMod p) * (xah_n_SH p b n : ℂ)
          = ∑ a ∈ xah_n_coset p b n, ψ a * (a.val : ℂ) :=
            (xah_n_coset_sum_eq_psi_mul_SH p b n hp1 hord hnz ψ hψb).symm
      _ = XAltHalf.xah_SHimg p b ψ := by
            rw [xah_n_coset_eq_H p b n hp1 hord hnH]
            rfl
  have hS' : (xah_n_SH p b n : ℂ) = (ψ (n : ZMod p))⁻¹ * XAltHalf.xah_SHimg p b ψ := by
    apply mul_left_cancel₀ hψnz
    calc
      ψ (n : ZMod p) * (xah_n_SH p b n : ℂ) = XAltHalf.xah_SHimg p b ψ := hbrid
      _ = ψ (n : ZMod p) * ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_SHimg p b ψ) := by
            rw [← mul_assoc, mul_inv_cancel₀ hψnz, one_mul]
  have hψC : ∀ a : ZMod p, a ∉ XAltHalf.xah_Himg p b → starRingEnd ℂ (ψ a) = -ψ a :=
    XAltHalf.xah_psi_conj_neg_of_sq p b hp1 hord ψ hψsq
  have hhalf := XAltHalf.xah_sall_half p b ψ hψb hψC
  have hcs : starRingEnd ℂ ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ) =
      (ψ (n : ZMod p))⁻¹ * starRingEnd ℂ (XAltHalf.xah_Sall p ψ) := by
    calc
      starRingEnd ℂ ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)
          = starRingEnd ℂ ((ψ (n : ZMod p))⁻¹) * starRingEnd ℂ (XAltHalf.xah_Sall p ψ) := by
            rw [map_mul (starRingEnd ℂ)]
      _ = (ψ (n : ZMod p))⁻¹ * starRingEnd ℂ (XAltHalf.xah_Sall p ψ) := by rw [hrealinv]
  calc
    (xah_n_SH p b n : ℂ) = (ψ (n : ZMod p))⁻¹ * XAltHalf.xah_SHimg p b ψ := hS'
    _ = (ψ (n : ZMod p))⁻¹ * ((XAltHalf.xah_Sall p ψ + starRingEnd ℂ (XAltHalf.xah_Sall p ψ)) / 2) := by
          rw [hhalf]
    _ = ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ
          + starRingEnd ℂ ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)) / 2 := by
          rw [hcs]
          field_simp [h2]

-- ============================================================
-- 14. (3) ЯДРО (оба случая) и (4) ФИНАЛ
-- ============================================================

/-- **(3) Re-ядро**: (S_H(n) : ℂ) = Re(ψ(n̂)⁻¹·Σ_a ψ(a)·a) для любого
1-й/2-й смежного класса (by_cases на n ∈ Ĥ: xah_n_SH_eq_Re_res/_nonres). -/
theorem xah_n_SH_eq_Re (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hnz : (n : ZMod p) ≠ 0)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    (xah_n_SH p b n : ℂ) = ((Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ)) : ℂ) := by
  by_cases hnH : (n : ZMod p) ∈ XAltHalf.xah_Himg p b
  · exact xah_n_SH_eq_Re_res p b n hp1 hord hnz hnH ψ hψb hψsq
  · exact xah_n_SH_eq_Re_nonres p b n hp1 hord hnz hnH ψ hψb hψsq

/-- **(4) ФИНАЛ (k=2, закон (★) для числителя n)**: для half-reptend
(ord_p(b) = (p−1)/2, p ≡ 1 (mod 4)), 1 ≤ n < p и характера ψ с ψ(b) = −1,
ψ² = χ₂ (hψsq — снимается при порядке ψ = 4):

    X(n/P) = Σ_{i<T} (−1)^i·d'_i = (b+1)·Re(ψ(n)⁻¹·B₁,ψ),
    B₁,ψ := (1/p)·Σ_a ψ(a)·a.

Цепочка: свёртка (1) (xah_n_convolve_int) + Re-ядро (3) (xah_n_SH_eq_Re)
+ S_all = p·B₁,ψ (xah_sall_eq_p_mul_B1) + re((p:ℂ)·z) = (p:ℂ)·re z. -/
theorem xah_n_main (p b n : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hn1 : 1 ≤ n) (hnp : n < p)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    (xah_n_X p b n : ℂ) = ((b + 1 : ℕ) : ℂ) *
      (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ) := by
  have hn0 : n ≠ 0 := by omega
  have hnz : (n : ZMod p) ≠ 0 := OrbitLegendre.ol_zmod_ne_zero_of_ne_zero_lt p n hn0 hnp
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have h1 : (p : ℂ) * (xah_n_X p b n : ℂ) = ((b + 1 : ℕ) : ℂ) * (xah_n_SH p b n : ℂ) := by
    exact_mod_cast (xah_n_convolve_int p b n hp1 hord)
  have hSH : (xah_n_SH p b n : ℂ) =
      (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ) : ℂ) :=
    xah_n_SH_eq_Re p b n hp1 hord hnz ψ hψb hψsq
  have hB : XAltHalf.xah_Sall p ψ = (p : ℂ) * XAltHalf.xah_B1 p ψ :=
    XAltHalf.xah_sall_eq_p_mul_B1 p ψ
  have hre : (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ) : ℂ) =
      ((p : ℂ) * (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ)) := by
    calc
      (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ) : ℂ)
          = (Complex.re ((p : ℂ) * ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ)) : ℂ) := by
            congr 1
            rw [hB]
            ring_nf
      _ = ((p : ℂ) * (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ)) := by
            exact xah_n_re_nat_mul p ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ)
  have hA : (p : ℂ) * (xah_n_X p b n : ℂ) =
      (p : ℂ) * (((b + 1 : ℕ) : ℂ) *
        (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ)) := by
    calc
      (p : ℂ) * (xah_n_X p b n : ℂ) = ((b + 1 : ℕ) : ℂ) * (xah_n_SH p b n : ℂ) := h1
      _ = ((b + 1 : ℕ) : ℂ) * (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_Sall p ψ) : ℂ) := by
            rw [hSH]
      _ = ((b + 1 : ℕ) : ℂ) * ((p : ℂ) *
            (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ)) := by
            rw [hre]
      _ = (p : ℂ) * (((b + 1 : ℕ) : ℂ) *
            (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ)) := by
            ring_nf
  have hX : (xah_n_X p b n : ℂ) = ((b + 1 : ℕ) : ℂ) *
      (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ) := by
    exact mul_left_cancel₀ hpz hA
  exact hX

-- ============================================================
-- 15. (5) БЕЗУСЛОВНЫЙ ФИНАЛ: ∃ψ порядка 4 (ψ(b) = −1, ψ² = χ₂ — XAltHalf §11)
-- ============================================================

/-- **(5) Безусловный финал**: для half-reptend p ≡ 5 (mod 8) существует
характер ψ порядка 4 (XAltHalf.xah11_exists_order4; автоматически
ψ(b) = −1: xah11_psi_b_neg_one, ψ² = χ₂: xah11_psi_sq_quadratic) с

    X(n/P) = (b+1)·Re(ψ(n)⁻¹·B₁,ψ)   (1 ≤ n < p). -/
theorem xah_n_exists (p b n : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hn1 : 1 ≤ n) (hnp : n < p) :
    ∃ ψ : MulChar (ZMod p) ℂ,
      (xah_n_X p b n : ℂ) = ((b + 1 : ℕ) : ℂ) *
        (Complex.re ((ψ (n : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ) := by
  have hp1 : p % 4 = 1 := XAltHalf.xah11_p_mod4 p hp8
  rcases XAltHalf.xah11_exists_order4 p hp8 with ⟨ψ, hord4⟩
  refine ⟨ψ, ?_⟩
  exact xah_n_main p b n hp1 hord hn1 hnp ψ
    (XAltHalf.xah11_psi_b_neg_one p b hp8 hord hord4)
    (XAltHalf.xah11_psi_sq_quadratic p hp8 hord4)

-- ============================================================
-- 16. ЧИСЛЕННЫЕ СВИДЕТЕЛИ ФИНАЛА (применение xah_n_exists)
-- ============================================================

/-- Свидетель (p = 13, b = 10, n = 2 — невычет): X(2/13) = −11 =
(b+1)·Re(ψ(2)⁻¹·B₁,ψ) для ψ порядка 4. -/
example (h13 : Fact (Nat.Prime 13)) (hord : orderOf (10 : ZMod 13) = 6) :
    ∃ ψ : MulChar (ZMod 13) ℂ,
      (xah_n_X 13 10 2 : ℂ) = ((10 + 1 : ℕ) : ℂ) *
        (Complex.re ((ψ (2 : ZMod 13))⁻¹ * XAltHalf.xah_B1 13 ψ) : ℂ) := by
  exact xah_n_exists 13 10 2 (by norm_num : 13 % 8 = 5) hord (by norm_num : 1 ≤ 2) (by norm_num : 2 < 13)

/-- Свидетель (p = 5, b = 4, n = 2): X(2/5) = −1 ≠ X(1/5) = −3 (|c₁| = 1/3:
ни (n/p)-правила, ни ±1 на NQR-орбите — формула (★) работает). -/
example (h5 : Fact (Nat.Prime 5)) (hord : orderOf (4 : ZMod 5) = 2) :
    ∃ ψ : MulChar (ZMod 5) ℂ,
      (xah_n_X 5 4 2 : ℂ) = ((4 + 1 : ℕ) : ℂ) *
        (Complex.re ((ψ (2 : ZMod 5))⁻¹ * XAltHalf.xah_B1 5 ψ) : ℂ) := by
  exact xah_n_exists 5 4 2 (by norm_num : 5 % 8 = 5) hord (by norm_num : 1 ≤ 2) (by norm_num : 2 < 5)

end XAltHalfN
