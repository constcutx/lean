import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Basic.Complex.Basic
import conv_s3_real
import x_alt_kn
import x_alt_half_n

/-!
# x_alt_kn_n.lean — DFT-3b ЗАКОН (★) ДЛЯ ПРОИЗВОЛЬНОГО ЧИСЛИТЕЛЯ n И ОБЩЕГО k
#   X(n/P) = ((b+1)/k)·Σ_{m ∈ {1,3,…,2k−1}} ψ(n)^{−m}·B₁,ψ^m   (namespace XAltKnN)

k-й рептенд: простое p, ord_p(b) = T := (p−1)/k (k ≥ 1, k | p−1), T чётно.
Период дроби n/P в базе b: остатки r'_i ≡ n·b^i (mod p),
r'_i = (n·b^i) % p (OrbitLegendre.ol_r p b n i), цифры d'_i = ⌊b·r'_i/p⌋
(XAltHalfN.xah_n_d), X(n/P) := Σ_{i<T} (−1)^i·d'_i (xkn_n_X),
S_H(n) := Σ_{i<T} (−1)^i·r'_i (xkn_n_SH).

ДОКАЗЫВАЕМ (закон (★) из verify_dft3b_half.md, проверен численно
148749/148749; для k=1 сводится к (n/p)-ветви x_alt_numerator.lean):

   (1) (целочисленная свёртка, n-версия XAltKn.kn_convolve)
       (p:ℤ)·X(n/P) = ((b+1):ℤ)·S_H(n),  — сдвиг i ↦ (i+1) mod T работает:
       r'_T = (n·b^T)%p = n%p = r'_0 (порт xah_n_convolve_int с T = (p−1)/k).
   (2) (ψ-мост) ψ(r'_i) = ψ(n̂)·(−1)^i (ψ(b) = −1) — суммы по смежному классу
       nH := {r'_i : i < T}.
   (3) (РАЗЛОЖЕНИЕ — новое для общего k: единая формула БЕЗ Re-разбора)
       Σ_a (Σ_{j<k} x_a^{1+2j})·a.val = k·S_H(n),  x_a := ψ(n̂)⁻¹·ψ(a):
       на a ∈ nH: x_a = ±1 (x_a² = 1) ⟹ Σ_j x^{1+2j} = k·x_a — вклад
       Σ_{a∈nH} = k·S_H(n); вне nH: x_a^{2k} = 1, x_a² ≠ 1 (ядро ψ² равно H
       — XAltKn.kn_main_ker) ⟹ геометрическая сумма = 0.
   (4) (Фубини) Σ_a (Σ_j x_a^{1+2j})·a.val = p·Σ_j ψ(n)^{−(1+2j)}·B₁,ψ^{1+2j}
       (S_all,χ = p·B₁,χ: XAltKn.xkf_sall_eq_p_mul_B1).
   (5) (ФИНАЛ xkn_n_main) X(n/P) = ((b+1)/k)·Σ_{j<k} ψ(n)^{−(1+2j)}·B₁,ψ^{1+2j}
       — свёртка (1) + ядро (3) + Фубини (4), сокращение p и k.
   (6) (БЕЗУСЛОВНЫЙ xkn_n_exists): из гипотез о (k,p,b) существует характер
       ψ порядка 2k (XAltKn.xk_exists: 2k | p−1) с формулой (★);
       ψ(b) = −1 автоматически (XAltKn.xk_psi_b_neg_one).

Согласование с k=2 (XAltHalfN.xah_n_main): для k=2 формула (★) комплексная,
но сумма по m ∈ {1,3} вещественна: ψ(n)^{-1}B₁,ψ + ψ(n)^{-3}B₁,ψ³
= 2·Re(ψ(n)^{-1}B₁,ψ) — та же (b+1)·Re-форма x_alt_half_n.lean.

0 sorry/axiom/admit. Только полные имена.
-/

noncomputable section

open scoped BigOperators

namespace XAltKnN

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ (T = XAltKn.xkn_T p k = (p−1)/k; остатки n-периода —
--    XAltHalfN.xah_n_d / OrbitLegendre.ol_r; знак ConvS3Real.s3_sgn)
-- ============================================================

/-- X(n/P) := Σ_{i<T} (−1)^i·d'_i — знакопеременная сумма цифр периода n/P
k-го рептенда (T = (p−1)/k; d'_i = xah_n_d p b n i = ⌊b·r'_i/p⌋,
r'_i = ol_r p b n i = (n·b^i) % p). k = 2 ↔ XAltHalfN.xah_n_X. -/
def xkn_n_X (k p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
    ConvS3Real.s3_sgn i * ((XAltHalfN.xah_n_d p b n i : ℕ) : ℤ)

/-- S_H(n) := Σ_{i<T} (−1)^i·r'_i — знакопеременная сумма остатков смежного
класса n·⟨b⟩ (представители r'_i = ol_r p b n i). -/
def xkn_n_SH (k p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
    ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ)

/-- nH := {r'_i : i < T} ⊆ ZMod p — смежный класс (образ i ↦ класс остатка). -/
def xkn_n_coset (k p b n : ℕ) : Finset (ZMod p) :=
  (Finset.range (XAltKn.xkn_T p k)).image (fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))

/-- B-сумма (★): Σ_{j<k} ψ(n)^{−(1+2j)}·B₁,ψ^{1+2j},  B₁,χ = XAltKn.xkn_B1 p χ
(запись ψ(n)^{−m} через ((ψ n̂)⁻¹)^m — ψ(n̂) ≠ 0 при n̂ ≠ 0). -/
def xkn_n_Bsum (k p _b n : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ j ∈ Finset.range k,
    (((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j)) * XAltKn.xkn_B1 p (ψ ^ (1 + 2 * j))

/-- RHS закона (★): ((b+1:ℕ):ℂ)·((k:ℂ)⁻¹)·xkn_n_Bsum. -/
def xkn_n_rhs (k p b n : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) * xkn_n_Bsum k p b n ψ

-- ============================================================
-- 2. ОСТАТКИ n-ПЕРИОДА: конец периода r'_T = n%p, обёртка индекса
-- ============================================================

/-- r'_0 = n % p (r'_0 = (n·b^0)%p; XAltHalfN.xah_n_r_zero). -/
lemma xkn_n_r_zero (p b n : ℕ) : OrbitLegendre.ol_r p b n 0 = n % p :=
  XAltHalfN.xah_n_r_zero p b n

/-- r'_T = n % p: остаток возвращается в начало (b^T ≡ 1 (mod p), T = (p−1)/k). -/
lemma xkn_n_r_T (k p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) :
    OrbitLegendre.ol_r p b n (XAltKn.xkn_T p k) = n % p := by
  have hcl : ((OrbitLegendre.ol_r p b n (XAltKn.xkn_T p k) : ℕ) : ZMod p) =
      ((n % p : ℕ) : ZMod p) := by
    calc
      ((OrbitLegendre.ol_r p b n (XAltKn.xkn_T p k) : ℕ) : ZMod p)
          = (n : ZMod p) * (b : ZMod p) ^ XAltKn.xkn_T p k :=
            XAltHalfN.xah_n_class p b n (XAltKn.xkn_T p k)
      _ = (n : ZMod p) * 1 := by rw [XAltKn.xkn_pow_order p b k hord]
      _ = (n : ZMod p) := by rw [mul_one]
      _ = ((n % p : ℕ) : ZMod p) := by rw [OrbitLegendre.ol_zmod_mod_natCast p n]
  have hmod : OrbitLegendre.ol_r p b n (XAltKn.xkn_T p k) ≡ n % p [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff (OrbitLegendre.ol_r p b n (XAltKn.xkn_T p k))
      (n % p) p).mp hcl
  exact Nat.ModEq.eq_of_lt_of_lt hmod
    (XAltHalfN.xah_n_r_lt p b n (XAltKn.xkn_T p k) (Fact.out : p.Prime).pos)
    (Nat.mod_lt n (Fact.out : p.Prime).pos)

/-- Обёртка индекса: r'_{i+1} = r'_{(i+1) mod T} при i < T. -/
lemma xkn_n_r_wrap (k p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) {i : ℕ} (hi : i < XAltKn.xkn_T p k) :
    OrbitLegendre.ol_r p b n ((i + 1) % XAltKn.xkn_T p k) = OrbitLegendre.ol_r p b n (i + 1) := by
  by_cases hlt : i + 1 < XAltKn.xkn_T p k
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = XAltKn.xkn_T p k := by
      have hle : i + 1 ≤ XAltKn.xkn_T p k := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    rw [xkn_n_r_T k p b n hord, xkn_n_r_zero p b n]

-- ============================================================
-- 3. ЦИФРЫ и ЦИКЛИЧЕСКИЙ СДВИГ: (1) СВЁРТКА p·X(n/P) = (b+1)·S_H(n)
--    (порт XAltHalfN.xah_n_convolve_int: T = (p−1)/k вместо (p−1)/2)
-- ============================================================

/-- Цифра-идентичность (в ℤ): p·d'_i = b·r'_i − r'_{i+1} для всех i
(XAltHalfN.xah_n_digit_int — безусловна: шаг остатка мультипликативен). -/
lemma xkn_n_digit_int (p b n i : ℕ) :
    (p : ℤ) * ((XAltHalfN.xah_n_d p b n i : ℕ) : ℤ) =
      ((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ) - ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) :=
  XAltHalfN.xah_n_digit_int p b n i

/-- Терм-обёртка: sgn(i)·r'_{i+1} = −(sgn((i+1) mod T)·r'_{(i+1) mod T}) при i < T. -/
lemma xkn_n_term_wrap (k p b n : ℕ) [Fact p.Prime] (hT : Even (XAltKn.xkn_T p k))
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) {i : ℕ} (hi : i < XAltKn.xkn_T p k) :
    ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) =
      -(ConvS3Real.s3_sgn ((i + 1) % XAltKn.xkn_T p k) *
        ((OrbitLegendre.ol_r p b n ((i + 1) % XAltKn.xkn_T p k) : ℕ) : ℤ)) := by
  calc
    ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)
        = -(ConvS3Real.s3_sgn (i + 1) * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
          rw [XAltKn.xkn_sgn_succ]
          ring
    _ = -(ConvS3Real.s3_sgn ((i + 1) % XAltKn.xkn_T p k) *
          ((OrbitLegendre.ol_r p b n ((i + 1) % XAltKn.xkn_T p k) : ℕ) : ℤ)) := by
          rw [← XAltKn.xkn_sgn_wrap p k hT hi, ← xkn_n_r_wrap k p b n hord hi]

/-- Σ_{i<T} sgn(i)·r'_{i+1} = −S_H(n). -/
lemma xkn_n_shift_neg (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) :
    (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
        ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) = -xkn_n_SH k p b n := by
  calc
    (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
        ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            -(ConvS3Real.s3_sgn ((i + 1) % XAltKn.xkn_T p k) *
              ((OrbitLegendre.ol_r p b n ((i + 1) % XAltKn.xkn_T p k) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact xkn_n_term_wrap k p b n hT hord (Finset.mem_range.mp hi)
    _ = -(∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ConvS3Real.s3_sgn ((i + 1) % XAltKn.xkn_T p k) *
              ((OrbitLegendre.ol_r p b n ((i + 1) % XAltKn.xkn_T p k) : ℕ) : ℤ)) := by
          rw [Finset.sum_neg_distrib]
    _ = -(∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ)) := by
          congr 1
          exact XAltHalf.xah_shift_sum (XAltKn.xkn_T p k) (XAltKn.xkn_T_pos p k hk hkp)
            (fun i : ℕ => ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ))
    _ = -xkn_n_SH k p b n := rfl

/-- **(1) Целочисленная свёртка (n-версия, общий k)**: (p:ℤ)·X(n/P) =
((b+1:ℕ):ℤ)·S_H(n). Доказательство — порт xah_n_convolve_int (k=2) на
T = (p−1)/k: p·X = Σ sgn(i)·(b·r'_i − r'_{i+1}) [цифра-идентичность] =
b·S_H(n) − Σ sgn(i)·r'_{i+1} = b·S_H(n) + S_H(n) [xkn_n_shift_neg:
обёртка r'_T = r'_0 + чётность T + циклический сдвиг] = (b+1)·S_H(n). -/
theorem xkn_n_convolve_int (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (_hn1 : 1 ≤ n) (_hnp : n < p) :
    (p : ℤ) * xkn_n_X k p b n = ((b + 1 : ℕ) : ℤ) * xkn_n_SH k p b n := by
  unfold xkn_n_X
  calc
    (p : ℤ) * (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
        ConvS3Real.s3_sgn i * ((XAltHalfN.xah_n_d p b n i : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((XAltHalfN.xah_n_d p b n i : ℕ) : ℤ)) := by
          rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ConvS3Real.s3_sgn i *
              (((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ)
                - ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          have hd := xkn_n_digit_int p b n i
          calc
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((XAltHalfN.xah_n_d p b n i : ℕ) : ℤ))
                = ConvS3Real.s3_sgn i * ((p : ℤ) * ((XAltHalfN.xah_n_d p b n i : ℕ) : ℤ)) := by
                  ring
            _ = ConvS3Real.s3_sgn i *
                  (((b * OrbitLegendre.ol_r p b n i : ℕ) : ℤ)
                    - ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
                  rw [hd]
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ((b : ℤ) * (ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ))
              - ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [Nat.cast_mul]
          ring
    _ = (b : ℤ) * (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n i : ℕ) : ℤ))
        - ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ConvS3Real.s3_sgn i * ((OrbitLegendre.ol_r p b n (i + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
    _ = (b : ℤ) * xkn_n_SH k p b n - (-xkn_n_SH k p b n) := by
          rw [xkn_n_shift_neg k p b n hk hkp hT hord]
          rfl
    _ = ((b + 1 : ℕ) : ℤ) * xkn_n_SH k p b n := by
          have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by
            rw [Nat.cast_add]
            norm_num
          rw [hb1]
          ring

-- ============================================================
-- 4. СМЕЖНЫЙ КЛАСС nH = {r'_i : i < T}: равенство образу умножения на n̂
--    над Himg и инъективность i ↦ класс остатка
-- ============================================================

/-- nH = n̂·Himg (образ Himg = {r_i : i < T} под умножением на (n : ZMod p)). -/
lemma xkn_n_coset_eq_mul_image (k p b n : ℕ) :
    xkn_n_coset k p b n = (XAltKn.xkf_Himg k p b).image (fun a : ZMod p => (n : ZMod p) * a) := by
  classical
  unfold xkn_n_coset XAltKn.xkf_Himg
  calc
    (Finset.range (XAltKn.xkn_T p k)).image
        (fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
        = (Finset.range (XAltKn.xkn_T p k)).image
            (fun i : ℕ => (n : ZMod p) * (ConvS3Real.r3_r p b i : ZMod p)) := by
          apply congrArg (fun f : ℕ → ZMod p => (Finset.range (XAltKn.xkn_T p k)).image f)
          funext i
          calc
            ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) = (n : ZMod p) * (b : ZMod p) ^ i :=
              XAltHalfN.xah_n_class p b n i
            _ = (n : ZMod p) * ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := by
                  rw [XAltKn.xkn_r_class p b i]
    _ = ((Finset.range (XAltKn.xkn_T p k)).image
            (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))).image
            (fun a : ZMod p => (n : ZMod p) * a) := by
          rw [Finset.image_image]
          apply congrArg (fun f : ℕ → ZMod p =>
            (Finset.range (XAltKn.xkn_T p k)).image f)
          funext i
          rfl
    _ = ((Finset.range (XAltKn.xkn_T p k)).image
            (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))).image
            (fun a : ZMod p => (n : ZMod p) * a) := by
          rfl

/-- Инъективность i ↦ (r'_i : ZMod p) на range T (n̂ ≠ 0 ⟹ сокращение
степеней b: XAltKn.xkf_pow_inj из orderOf b = T). -/
lemma xkn_n_cast_injOn (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) (hnz : (n : ZMod p) ≠ 0) :
    Set.InjOn (fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
      (Finset.range (XAltKn.xkn_T p k) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < XAltKn.xkn_T p k := by simpa using hi
  have hj' : j < XAltKn.xkn_T p k := by simpa using hj
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    have hm : (n : ZMod p) * (b : ZMod p) ^ i = (n : ZMod p) * (b : ZMod p) ^ j := by
      simpa [XAltHalfN.xah_n_class p b n i, XAltHalfN.xah_n_class p b n j] using h
    exact mul_left_cancel₀ hnz hm
  exact XAltKn.xkf_pow_inj p b k hk hkp hord hi' hj' hpow

-- ============================================================
-- 5. (2) ψ-МОСТ НА КЛАССЕ: сумма по nH = ψ(n̂)·S_H(n)
--    (порт XAltHalfN.xah_n_coset_sum_eq_psi_mul_SH на T = (p−1)/k)
-- ============================================================

/-- **(мост)** Сумма по смежному классу nH: переиндексация i ↦ r'_i
(биекция xkn_n_cast_injOn) + ψ(r'_i) = ψ(n̂)·(−1)^i (xah_n_psi_class):

    Σ_{a∈nH} ψ(a)·(a.val) = ψ(n̂)·S_H(n)  (в ℂ). -/
theorem xkn_n_coset_sum_eq_psi_mul_SH (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hkp : k ∣ p - 1) (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (hnz : (n : ZMod p) ≠ 0) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    (∑ a ∈ xkn_n_coset k p b n, ψ a * (a.val : ℂ)) =
      ψ (n : ZMod p) * (xkn_n_SH k p b n : ℂ) := by
  calc
    (∑ a ∈ xkn_n_coset k p b n, ψ a * (a.val : ℂ))
        = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)
              * (((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p).val : ℂ) := by
          unfold xkn_n_coset
          exact (Finset.sum_image
            (f := fun a : ZMod p => ψ a * (a.val : ℂ))
            (g := fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
            (s := Finset.range (XAltKn.xkn_T p k))
            (xkn_n_cast_injOn k p b n hk hkp hord hnz))
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [XAltHalfN.xah_n_val p b n i (Fact.out : p.Prime).pos]
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            (ψ (n : ZMod p) * (-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [XAltHalfN.xah_n_psi_class p b n i ψ hψb]
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ (n : ZMod p) * (((-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [mul_assoc]
    _ = ψ (n : ZMod p) * (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ((-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
          rw [← Finset.mul_sum]
    _ = ψ (n : ZMod p) * (xkn_n_SH k p b n : ℂ) := by
          unfold xkn_n_SH
          rw [Int.cast_sum]
          apply congrArg (fun x : ℂ => ψ (n : ZMod p) * x)
          apply Finset.sum_congr rfl
          intro i _hi
          rw [← XAltHalf.xah_sgn_c_cast i]
          norm_num

/-- **(2) ψ-мост (индексная форма)**: S_H(n) = ψ(n̂)⁻¹·Σ_{i<T}ψ(r'_i)·r'_i (в ℂ):
Σ_{a∈nH}ψ(a)·a.val = ψ(n̂)·S_H(n) (xkn_n_coset_sum_eq_psi_mul_SH) + переиндексация
i ↦ r'_i (биекция на range T: xkn_n_cast_injOn) + val(r'_i-класса) = r'_i
(XAltHalfN.xah_n_val). -/
theorem xkn_n_SH_eq_psi_inv_sum (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hkp : k ∣ p - 1) (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (hnz : (n : ZMod p) ≠ 0) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    (xkn_n_SH k p b n : ℂ) = (ψ (n : ZMod p))⁻¹ *
      (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
        ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
  have hψnz : ψ (n : ZMod p) ≠ 0 := XAltHalfN.xah_n_psi_ne_zero p n hnz ψ
  have hbridge : (∑ a ∈ xkn_n_coset k p b n, ψ a * (a.val : ℂ)) =
      ψ (n : ZMod p) * (xkn_n_SH k p b n : ℂ) :=
    xkn_n_coset_sum_eq_psi_mul_SH k p b n hk hkp hord hnz ψ hψb
  have hre : (∑ a ∈ xkn_n_coset k p b n, ψ a * (a.val : ℂ)) =
      (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
        ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
    calc
      (∑ a ∈ xkn_n_coset k p b n, ψ a * (a.val : ℂ))
          = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
              ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)
                * (((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p).val : ℂ) := by
            unfold xkn_n_coset
            exact (Finset.sum_image
              (f := fun a : ZMod p => ψ a * (a.val : ℂ))
              (g := fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
              (s := Finset.range (XAltKn.xkn_T p k))
              (xkn_n_cast_injOn k p b n hk hkp hord hnz))
      _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
              ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)
                * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [XAltHalfN.xah_n_val p b n i (Fact.out : p.Prime).pos]
  calc
    (xkn_n_SH k p b n : ℂ)
        = (ψ (n : ZMod p))⁻¹ * (ψ (n : ZMod p) * (xkn_n_SH k p b n : ℂ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hψnz, one_mul]
    _ = (ψ (n : ZMod p))⁻¹ * (∑ a ∈ xkn_n_coset k p b n, ψ a * (a.val : ℂ)) := by
          rw [hbridge]
    _ = (ψ (n : ZMod p))⁻¹ *
          (∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
          rw [hre]

-- ============================================================
-- 6. (3) РАЗЛОЖЕНИЕ ПОЭЛЕМЕНТНО: Σ_{j<k} x_a^{1+2j} с x_a := ψ(n̂)⁻¹·ψ(a)
-- ============================================================

/-- **ψ^{2k} = 1 из orderOf ψ = 2k.** -/
lemma xkn_n_psi_pow_two_k (k p _b _n : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ)
    (hψord : orderOf ψ = 2 * k) : ψ ^ (2 * k) = 1 := by
  simpa [hψord] using (pow_orderOf_eq_one (x := ψ))

/-- Значение ψ^{2k} = 1 на ненулевом элементе: (ψ x)^{2k} = 1 для x ≠ 0
((ψ^{2k}) = тривиальный характер). -/
lemma xkn_n_psi_val_pow_two_k (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (ψ : MulChar (ZMod p) ℂ) (hψord : orderOf ψ = 2 * k) {x : ZMod p} (hx : x ≠ 0) :
    (ψ x) ^ (2 * k) = 1 := by
  calc
    (ψ x) ^ (2 * k) = (ψ ^ (2 * k)) x :=
      (MulChar.pow_apply' ψ (XAltKn.xkf_two_mul_ne_zero hk) x).symm
    _ = 1 := by
      rw [xkn_n_psi_pow_two_k k p b n ψ hψord]
      change MulChar.trivial (ZMod p) ℂ x = 1
      rw [MulChar.trivial_apply]
      simp [hx]

/-- Вне nH (a ≠ 0): (x_a)^{2k} = 1 для x_a = ψ(n̂)⁻¹·ψ(a). -/
lemma xkn_n_x_pow_two_k (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hnz : (n : ZMod p) ≠ 0) (ψ : MulChar (ZMod p) ℂ) (hψord : orderOf ψ = 2 * k)
    {a : ZMod p} (ha0 : a ≠ 0) :
    (((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2) ^ k = 1 := by
  have hpn : (ψ (n : ZMod p)) ^ (2 * k) = 1 :=
    xkn_n_psi_val_pow_two_k k p b n hk ψ hψord hnz
  have hpa : (ψ a) ^ (2 * k) = 1 :=
    xkn_n_psi_val_pow_two_k k p b n hk ψ hψord ha0
  calc
    (((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2) ^ k
        = ((ψ (n : ZMod p))⁻¹ * ψ a) ^ (2 * k) := by
          rw [pow_mul]
    _ = 1 := by
      calc
        ((ψ (n : ZMod p))⁻¹ * ψ a) ^ (2 * k)
            = ((ψ (n : ZMod p))⁻¹) ^ (2 * k) * (ψ a) ^ (2 * k) :=
              mul_pow (ψ (n : ZMod p))⁻¹ (ψ a) (2 * k)
        _ = ((ψ (n : ZMod p)) ^ (2 * k))⁻¹ * (ψ a) ^ (2 * k) := by rw [inv_pow]
        _ = 1 := by rw [hpn, hpa]; norm_num

/-- Вне nH: x_a² ≠ 1 для x_a = ψ(n̂)⁻¹·ψ(a) (a ≠ 0, a ∉ nH): x_a² = 1
⟹ (ψ²)(a) = (ψ²)(n̂) ⟹ (ψ²)(a·n̂⁻¹) = 1 ⟹ a·n̂⁻¹ ∈ H (XAltKn.kn_main_ker)
⟹ a ∈ nH — противоречие. -/
lemma xkn_n_x_sq_ne_one_out (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) (hnz : (n : ZMod p) ≠ 0)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) (hψord : orderOf ψ = 2 * k)
    {a : ZMod p} (_ha0 : a ≠ 0) (ha : a ∉ xkn_n_coset k p b n) :
    ¬ ((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2 = 1 := by
  intro hy2
  have hψnz : ψ (n : ZMod p) ≠ 0 := XAltHalfN.xah_n_psi_ne_zero p n hnz ψ
  have hw1 : (ψ (n : ZMod p))⁻¹ * ψ (n : ZMod p) = 1 := inv_mul_cancel₀ hψnz
  have hL : ((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2 * (ψ (n : ZMod p)) ^ 2 = (ψ a) ^ 2 := by
    calc
      ((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2 * (ψ (n : ZMod p)) ^ 2
          = (((ψ (n : ZMod p))⁻¹ * ψ a) * ψ (n : ZMod p)) ^ 2 := by
            rw [← mul_pow ((ψ (n : ZMod p))⁻¹ * ψ a) (ψ (n : ZMod p)) 2]
      _ = (ψ a) ^ 2 := by
            congr 1
            calc
              ((ψ (n : ZMod p))⁻¹ * ψ a) * ψ (n : ZMod p)
                  = (ψ (n : ZMod p))⁻¹ * ψ (n : ZMod p) * ψ a := by ring
              _ = ψ a := by rw [hw1, one_mul]
  have hpa : (ψ a) ^ 2 = (ψ (n : ZMod p)) ^ 2 := by
    calc
      (ψ a) ^ 2 = ((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2 * (ψ (n : ZMod p)) ^ 2 := hL.symm
      _ = (ψ (n : ZMod p)) ^ 2 := by rw [hy2, one_mul]
  have hpa2 : (ψ ^ 2) a = (ψ ^ 2) (n : ZMod p) := by
    calc
      (ψ ^ 2) a = (ψ a) ^ 2 := MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) a
      _ = (ψ (n : ZMod p)) ^ 2 := hpa
      _ = (ψ ^ 2) (n : ZMod p) :=
        (MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) (n : ZMod p)).symm
  have h2mul : (ψ ^ 2) (n : ZMod p) * (ψ ^ 2) ((n : ZMod p)⁻¹) = 1 := by
    calc
      (ψ ^ 2) (n : ZMod p) * (ψ ^ 2) ((n : ZMod p)⁻¹)
          = (ψ ^ 2) ((n : ZMod p) * (n : ZMod p)⁻¹) := by
            rw [← map_mul]
      _ = (ψ ^ 2) (1 : ZMod p) := by rw [mul_inv_cancel₀ hnz]
      _ = 1 := by rw [map_one]
  have hmain : (ψ ^ 2) (a * (n : ZMod p)⁻¹) = 1 := by
    calc
      (ψ ^ 2) (a * (n : ZMod p)⁻¹)
          = (ψ ^ 2) a * (ψ ^ 2) ((n : ZMod p)⁻¹) := by rw [map_mul]
      _ = (ψ ^ 2) (n : ZMod p) * (ψ ^ 2) ((n : ZMod p)⁻¹) := by rw [hpa2]
      _ = 1 := h2mul
  have hker : a * (n : ZMod p)⁻¹ ∈ XAltKn.xkf_Himg k p b := by
    exact (XAltKn.kn_main_ker k p b hk hkp hord ψ hψb hψord (a * (n : ZMod p)⁻¹)).mp hmain
  have hmem : a ∈ xkn_n_coset k p b n := by
    rw [xkn_n_coset_eq_mul_image k p b n]
    refine Finset.mem_image.mpr ⟨a * (n : ZMod p)⁻¹, hker, ?_⟩
    calc
      (n : ZMod p) * (a * (n : ZMod p)⁻¹)
          = ((n : ZMod p) * (n : ZMod p)⁻¹) * a := by ring
      _ = a := by rw [mul_inv_cancel₀ hnz, one_mul]
  exact ha hmem

/-- **(вне nH)** Σ_{j<k} x_a^{1+2j} = 0 для a ∉ nH (включая a = 0:
x_0 = 0, слагаемые нулевые). -/
lemma xkn_n_geom_out (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) (hnz : (n : ZMod p) ≠ 0)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) (hψord : orderOf ψ = 2 * k)
    {a : ZMod p} (ha : a ∉ xkn_n_coset k p b n) :
    (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) = 0 := by
  by_cases ha0 : a = 0
  · subst a
    have hψ0 : ψ (0 : ZMod p) = 0 :=
      MulChar.map_nonunit ψ (by simp : ¬ IsUnit (0 : ZMod p))
    rw [hψ0]
    rw [Finset.sum_eq_zero]
    intro j _hj
    have hne : 1 + 2 * j ≠ 0 := by omega
    rw [mul_zero, zero_pow hne]
  · have hq : ¬ ((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2 = 1 :=
      xkn_n_x_sq_ne_one_out k p b n hk hkp hord hnz ψ hψb hψord ha0 ha
    have hqk : (((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2) ^ k = 1 :=
      xkn_n_x_pow_two_k k p b n hk hnz ψ hψord ha0
    have hgeom := XAltKn.xkf_geom_sum_zero (k := k)
      (q := ((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2) hq hqk
    calc
      (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j)))
          = ∑ j ∈ Finset.range k,
              ((ψ (n : ZMod p))⁻¹ * ψ a) * (((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2) ^ j := by
            apply Finset.sum_congr rfl
            intro j _hj
            exact XAltKn.xkf_odd_pow_split ((ψ (n : ZMod p))⁻¹ * ψ a) j
      _ = ((ψ (n : ZMod p))⁻¹ * ψ a) *
            (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ 2) ^ j) := by
            rw [Finset.mul_sum]
      _ = 0 := by
            rw [hgeom]
            ring



-- ============================================================
-- 7. (3) СУММА ПО КЛАССУ = k·S_H(n) и ПОЛНОЕ ЯДРО Σ_a = k·S_H(n)
-- ============================================================

/-- **(сумма по классу nH)** Σ_{a∈nH}(Σ_j x_a^{1+2j})·a.val = k·S_H(n):
переиндексация i ↦ r'_i + x_{r'_i} = (−1)^i (xkf_odd_pow_eq_self, z² = 1)
⟹ вклад (k·(−1)^i)·r'_i = k·S_H(n). -/
theorem xkn_n_sum_coset_eq_k_mul_SH (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hkp : k ∣ p - 1) (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (hnz : (n : ZMod p) ≠ 0) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    (∑ a ∈ xkn_n_coset k p b n,
        (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
      = (k : ℂ) * (xkn_n_SH k p b n : ℂ) := by
  have hψnz : ψ (n : ZMod p) ≠ 0 := XAltHalfN.xah_n_psi_ne_zero p n hnz ψ
  calc
    (∑ a ∈ xkn_n_coset k p b n,
        (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
        = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            (∑ j ∈ Finset.range k,
              (((ψ (n : ZMod p))⁻¹ *
                ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)) ^ (1 + 2 * j)))
              * (((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p).val : ℂ) := by
          unfold xkn_n_coset
          exact (Finset.sum_image
            (f := fun a : ZMod p =>
              (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
            (g := fun i : ℕ => (OrbitLegendre.ol_r p b n i : ZMod p))
            (s := Finset.range (XAltKn.xkn_T p k))
            (xkn_n_cast_injOn k p b n hk hkp hord hnz))
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            (∑ j ∈ Finset.range k, (((-1 : ℂ) ^ i) ^ (1 + 2 * j)))
              * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hpsi := XAltHalfN.xah_n_psi_class p b n i ψ hψb
          have hbase : (ψ (n : ZMod p))⁻¹ *
                ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p) = (-1 : ℂ) ^ i := by
            calc
              (ψ (n : ZMod p))⁻¹ * ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)
                  = (ψ (n : ZMod p))⁻¹ * (ψ (n : ZMod p) * (-1 : ℂ) ^ i) := by rw [hpsi]
              _ = ((ψ (n : ZMod p))⁻¹ * ψ (n : ZMod p)) * (-1 : ℂ) ^ i := by ring
              _ = (-1 : ℂ) ^ i := by rw [inv_mul_cancel₀ hψnz, one_mul]
          have hsum : (∑ j ∈ Finset.range k,
                (((ψ (n : ZMod p))⁻¹ *
                  ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)) ^ (1 + 2 * j)))
              = ∑ j ∈ Finset.range k, (((-1 : ℂ) ^ i) ^ (1 + 2 * j)) := by
            apply Finset.sum_congr rfl
            intro j _hj
            exact congrArg (fun z : ℂ => z ^ (1 + 2 * j)) hbase
          calc
            (∑ j ∈ Finset.range k,
                  (((ψ (n : ZMod p))⁻¹ *
                    ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)) ^ (1 + 2 * j)))
                  * (((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p).val : ℂ)
                = (∑ j ∈ Finset.range k,
                    (((ψ (n : ZMod p))⁻¹ *
                      ψ ((OrbitLegendre.ol_r p b n i : ℕ) : ZMod p)) ^ (1 + 2 * j)))
                    * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
                  congr 1
                  rw [XAltHalfN.xah_n_val p b n i (Fact.out : p.Prime).pos]
            _ = (∑ j ∈ Finset.range k, (((-1 : ℂ) ^ i) ^ (1 + 2 * j)))
                  * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
                  rw [hsum]
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            (k : ℂ) * (((-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          let z : ℂ := (-1 : ℂ) ^ i
          have hz2 : z ^ 2 = 1 := by
            simpa [z] using (XAltKn.xkf_sgn_c_sq i)
          have hinner : (∑ j ∈ Finset.range k, z ^ (1 + 2 * j)) = (k : ℂ) * z := by
            calc
              (∑ j ∈ Finset.range k, z ^ (1 + 2 * j)) = ∑ j ∈ Finset.range k, z := by
                apply Finset.sum_congr rfl
                intro j _hj
                exact XAltKn.xkf_odd_pow_eq_self hz2 j
              _ = (k : ℂ) * z := by
                rw [Finset.sum_const, Finset.card_range]
                simp [nsmul_eq_mul]
          calc
            (∑ j ∈ Finset.range k, (((-1 : ℂ) ^ i) ^ (1 + 2 * j)))
                  * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)
                = (∑ j ∈ Finset.range k, z ^ (1 + 2 * j))
                    * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by
                  rfl
            _ = ((k : ℂ) * z) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ) := by rw [hinner]
            _ = (k : ℂ) * (((-1 : ℂ) ^ i) * ((OrbitLegendre.ol_r p b n i : ℕ) : ℂ)) := by
                  dsimp [z]
                  ring
    _ = (k : ℂ) * (xkn_n_SH k p b n : ℂ) := by
          rw [← Finset.mul_sum]
          apply congrArg (fun x : ℂ => (k : ℂ) * x)
          unfold xkn_n_SH
          rw [Int.cast_sum]
          apply Finset.sum_congr rfl
          intro i _hi
          rw [← XAltHalf.xah_sgn_c_cast i]
          norm_num

/-- **(дополнение)** Σ по a ∉ nH: все вклады (Σ_j x_a^{1+2j})·a.val = 0. -/
lemma xkn_n_comp_zero (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) (hnz : (n : ZMod p) ≠ 0)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) (hψord : orderOf ψ = 2 * k) :
    (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkn_n_coset k p b n)),
        (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ)) = 0 := by
  rw [Finset.sum_eq_zero]
  intro a ha
  have haC : a ∉ xkn_n_coset k p b n := (Finset.mem_filter.mp ha).2
  by_cases ha0 : a = 0
  · subst a
    simp
  · have hg := xkn_n_geom_out k p b n hk hkp hord hnz ψ hψb hψord haC
    rw [hg]
    ring

/-- **(3) ПОЛНОЕ ЯДРО**: Σ_a (Σ_{j<k} x_a^{1+2j})·a.val = k·S_H(n),
x_a = ψ(n̂)⁻¹·ψ(a): разбиение Σ_a = Σ_{nH} + Σ_{дополнение} (xah_sum_split):
вклад класса = k·S_H(n) (xkn_n_sum_coset_eq_k_mul_SH), дополнение = 0
(xkn_n_comp_zero: x_a² = 1 только на nH — ядро ψ² равно H). -/
theorem xkn_n_core (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k) (hnz : (n : ZMod p) ≠ 0)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) (hψord : orderOf ψ = 2 * k) :
    (∑ a : ZMod p, (∑ j ∈ Finset.range k,
        (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ)) =
      (k : ℂ) * (xkn_n_SH k p b n : ℂ) := by
  classical
  have hsplit :
      (∑ a : ZMod p, (∑ j ∈ Finset.range k,
            (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
        = (∑ a ∈ xkn_n_coset k p b n,
            (∑ j ∈ Finset.range k,
              (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkn_n_coset k p b n)),
              (∑ j ∈ Finset.range k,
                (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ) := by
        exact XAltHalf.xah_sum_split p (xkn_n_coset k p b n) (fun a : ZMod p =>
          (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
  have hC : (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkn_n_coset k p b n)),
        (∑ j ∈ Finset.range k, (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ)) = 0 :=
    xkn_n_comp_zero k p b n hk hkp hord hnz ψ hψb hψord
  calc
    (∑ a : ZMod p, (∑ j ∈ Finset.range k,
        (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
        = (∑ a ∈ xkn_n_coset k p b n,
            (∑ j ∈ Finset.range k,
              (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkn_n_coset k p b n)),
              (∑ j ∈ Finset.range k,
                (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ) := hsplit
    _ = (k : ℂ) * (xkn_n_SH k p b n : ℂ) + 0 := by
          rw [xkn_n_sum_coset_eq_k_mul_SH k p b n hk hkp hord hnz ψ hψb, hC]
    _ = (k : ℂ) * (xkn_n_SH k p b n : ℂ) := by ring

-- ============================================================
-- 8. (4) ФУБИНИ: Σ_a (Σ_j x_a^{1+2j})·a.val = p·Σ_j ψ(n)^{−(1+2j)}·B₁,ψ^{1+2j}
-- ============================================================

/-- **(4) Фубини** Σ_a Σ_j = Σ_j Σ_a с (w·ψa)^m = w^m·(ψa)^m (mul_pow),
(ψa)^m = (ψ^m)(a) (pow_apply'), Σ_a (ψ^m)(a)·a.val = S_all = p·B₁
(XAltKn.xkf_sall_eq_p_mul_B1). -/
theorem xkn_n_sum_all_eq_p_mul_Bsum (k p b n : ℕ) [Fact p.Prime]
    (ψ : MulChar (ZMod p) ℂ) :
    (∑ a : ZMod p, (∑ j ∈ Finset.range k,
        (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ)) =
      (p : ℂ) * xkn_n_Bsum k p b n ψ := by
  calc
    (∑ a : ZMod p, (∑ j ∈ Finset.range k,
        (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ))
        = ∑ a : ZMod p, ∑ j ∈ Finset.range k,
            ((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j) * (a.val : ℂ) := by
          apply Finset.sum_congr rfl
          intro a _ha
          rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range k, ∑ a : ZMod p,
            ((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j) * (a.val : ℂ) := by
          simpa using (Finset.sum_comm (s := (Finset.univ : Finset (ZMod p)))
            (t := Finset.range k)
            (f := fun a : ZMod p => fun j : ℕ =>
              ((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j) * (a.val : ℂ)))
    _ = ∑ j ∈ Finset.range k,
            (((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j)) *
              (∑ a : ZMod p, (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
          apply Finset.sum_congr rfl
          intro j _hj
          calc
            (∑ a : ZMod p, ((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j) * (a.val : ℂ))
                = ∑ a : ZMod p,
                    ((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j) *
                      ((ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
                  apply Finset.sum_congr rfl
                  intro a _ha
                  calc
                    ((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j) * (a.val : ℂ)
                        = ((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j) * (ψ a) ^ (1 + 2 * j)
                            * (a.val : ℂ) := by
                          rw [mul_pow]
                    _ = ((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j) *
                          ((ψ a) ^ (1 + 2 * j) * (a.val : ℂ)) := by ring
                    _ = ((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j) *
                          ((ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
                          rw [← MulChar.pow_apply' ψ (XAltKn.xkf_exp_ne_zero j) a]
                _ = ((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j) *
                      (∑ a : ZMod p, (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
                      rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range k,
            (((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j)) *
              XAltKn.xkn_Sall p (ψ ^ (1 + 2 * j)) := by
          apply Finset.sum_congr rfl
          intro j _hj
          rfl
    _ = ∑ j ∈ Finset.range k,
            (((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j)) *
              ((p : ℂ) * XAltKn.xkn_B1 p (ψ ^ (1 + 2 * j))) := by
          apply Finset.sum_congr rfl
          intro j _hj
          rw [XAltKn.xkf_sall_eq_p_mul_B1 p (ψ ^ (1 + 2 * j))]
    _ = ∑ j ∈ Finset.range k,
            (p : ℂ) *
              ((((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j)) * XAltKn.xkn_B1 p (ψ ^ (1 + 2 * j))) := by
          apply Finset.sum_congr rfl
          intro j _hj
          ring
    _ = (p : ℂ) * (∑ j ∈ Finset.range k,
            (((ψ (n : ZMod p))⁻¹) ^ (1 + 2 * j)) * XAltKn.xkn_B1 p (ψ ^ (1 + 2 * j))) := by
          rw [Finset.mul_sum]
    _ = (p : ℂ) * xkn_n_Bsum k p b n ψ := by
          unfold xkn_n_Bsum
          rfl

-- ============================================================
-- 9. (5) ФИНАЛ: X(n/P) = ((b+1)/k)·Σ_{j<k} ψ(n)^{−(1+2j)}·B₁,ψ^{1+2j}
-- ============================================================

/-- **(5) ФИНАЛ (закон (★) для произвольного k и числителя n)**: для k-го
рептенда 1/p (1 ≤ k, k | p−1, T = (p−1)/k чётно, ord_p(b) = T), 1 ≤ n < p
и комплексного характера ψ ПОРЯДКА 2k (hψord) с ψ(b) = −1 (hψb):

    X(n/P) = Σ_{i<T} (−1)^i·d'_i = ((b+1:ℕ):ℂ)·((k:ℂ)⁻¹)·
              Σ_{j<k} (ψ(n̂)⁻¹)^{1+2j}·B₁,ψ^{1+2j},
    B₁,χ = (1/p)·Σ_a χ(a)·a.val  (XAltKn.xkn_B1).

Цепочка: свёртка (1) (xkn_n_convolve_int: p·X = (b+1)·S_H(n)) + ядро (3)
(xkn_n_core: Σ_a Σ_j = k·S_H(n)) + Фубини (4)
(xkn_n_sum_all_eq_p_mul_Bsum: Σ_a Σ_j = p·Σ_j w^{1+2j}B₁) — сокращение p, k. -/
theorem xkn_n_main (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (hn1 : 1 ≤ n) (hnp : n < p) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψord : orderOf ψ = 2 * k) :
    (xkn_n_X k p b n : ℂ) = xkn_n_rhs k p b n ψ := by
  have hn0 : n ≠ 0 := by omega
  have hnz : (n : ZMod p) ≠ 0 := OrbitLegendre.ol_zmod_ne_zero_of_ne_zero_lt p n hn0 hnp
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hkz : (k : ℂ) ≠ 0 := by
    have hk0 : k ≠ 0 := by omega
    exact_mod_cast hk0
  have h1 : (p : ℂ) * (xkn_n_X k p b n : ℂ) =
      ((b + 1 : ℕ) : ℂ) * (xkn_n_SH k p b n : ℂ) := by
    exact_mod_cast (xkn_n_convolve_int k p b n hk hkp hT hord hn1 hnp)
  have hcore : (∑ a : ZMod p, (∑ j ∈ Finset.range k,
        (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ)) =
      (k : ℂ) * (xkn_n_SH k p b n : ℂ) :=
    xkn_n_core k p b n hk hkp hord hnz ψ hψb hψord
  have hFu : (∑ a : ZMod p, (∑ j ∈ Finset.range k,
        (((ψ (n : ZMod p))⁻¹ * ψ a) ^ (1 + 2 * j))) * (a.val : ℂ)) =
      (p : ℂ) * xkn_n_Bsum k p b n ψ :=
    xkn_n_sum_all_eq_p_mul_Bsum k p b n ψ
  have hkSHp : (k : ℂ) * (xkn_n_SH k p b n : ℂ) = (p : ℂ) * xkn_n_Bsum k p b n ψ := by
    rw [← hcore, hFu]
  have hSH : (xkn_n_SH k p b n : ℂ) =
      (k : ℂ)⁻¹ * ((p : ℂ) * xkn_n_Bsum k p b n ψ) := by
    calc
      (xkn_n_SH k p b n : ℂ)
          = (k : ℂ)⁻¹ * ((k : ℂ) * (xkn_n_SH k p b n : ℂ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hkz, one_mul]
      _ = (k : ℂ)⁻¹ * ((p : ℂ) * xkn_n_Bsum k p b n ψ) := by rw [hkSHp]
  have hM : (p : ℂ) * (xkn_n_X k p b n : ℂ) =
      (p : ℂ) * ((((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) * xkn_n_Bsum k p b n ψ) := by
    calc
      (p : ℂ) * (xkn_n_X k p b n : ℂ)
          = ((b + 1 : ℕ) : ℂ) * (xkn_n_SH k p b n : ℂ) := h1
      _ = ((b + 1 : ℕ) : ℂ) *
            ((k : ℂ)⁻¹ * ((p : ℂ) * xkn_n_Bsum k p b n ψ)) := by rw [hSH]
      _ = (p : ℂ) * ((((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) * xkn_n_Bsum k p b n ψ) := by
            ring
  have hX : (xkn_n_X k p b n : ℂ) =
      (((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) * xkn_n_Bsum k p b n ψ :=
    mul_left_cancel₀ hpz hM
  simpa [xkn_n_rhs, xkn_n_Bsum] using hX

-- ============================================================
-- 10. (6) БЕЗУСЛОВНЫЙ ФИНАЛ: xkn_n_exists (существование ψ порядка 2k)
-- ============================================================

/-- **(6) Безусловный финал (закон (★))**: 1 ≤ k, k | p−1, T = (p−1)/k чётно,
ord_p(b) = T, 1 ≤ n < p ⟹ существует характер ψ ПОРЯДКА 2k (автоматически
ψ(b) = −1: XAltKn.xk_psi_b_neg_one) с

    X(n/P) = ((b+1)/k)·Σ_{j<k} ψ(n)^{−(1+2j)}·B₁,ψ^{1+2j}.

Все гипотезы о ψ сняты (XAltKn.xk_exists + xkn_n_main). -/
theorem xkn_n_exists (k p b n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k)) (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (hn1 : 1 ≤ n) (hnp : n < p) :
    ∃ ψ : MulChar (ZMod p) ℂ,
      orderOf ψ = 2 * k ∧ (xkn_n_X k p b n : ℂ) = xkn_n_rhs k p b n ψ := by
  rcases XAltKn.xk_exists k p b hk hkp hT hord with ⟨ψ, hψord, hψb⟩
  refine ⟨ψ, hψord, ?_⟩
  exact xkn_n_main k p b n hk hkp hT hord hn1 hnp ψ hψb hψord

-- ============================================================
-- 11. ЧИСЛЕННЫЕ СВИДЕТЕЛИ (native_decide) И ПРИМЕНЕНИЯ xkn_n_exists
-- ============================================================

/-- Свидетель: X(2/13) (база 10, k = 2) = −11 (согласовано с XAltHalfN:
xah_n_X 13 10 2 = −11). -/
example : xkn_n_X 2 13 10 2 = -11 := by
  native_decide

/-- Согласование с k=2-файлом: xkn_n_X 2 13 10 n = XAltHalfN.xah_n_X 13 10 n
(тот же период T = 6 = (13−1)/2). -/
example : xkn_n_X 2 13 10 2 = XAltHalfN.xah_n_X 13 10 2 := by
  native_decide

/-- Свидетель: X(2/43) (база 2, k = 3) = 3; S_H(2) = 43 (свёртка: 43·3 = 3·43). -/
example : xkn_n_X 3 43 2 2 = 3 := by
  native_decide

example : xkn_n_SH 3 43 2 2 = 43 := by
  native_decide

example : (43 : ℤ) * xkn_n_X 3 43 2 2 = (3 : ℤ) * xkn_n_SH 3 43 2 2 := by
  native_decide

/-- Свидетель: X(2/11) (база 10, k = 5) = −7. -/
example : xkn_n_X 5 11 10 2 = -7 := by
  native_decide

/-- Свидетель: X(2/23) (база 5, k = 1) = −18 = X(1/23) ((2/23) = +1). -/
example : xkn_n_X 1 23 5 2 = -18 := by
  native_decide

/-- Свидетель (k = 2, p = 13, b = 10, n = 2 — невычет, |c₁| = 1): (★) с ψ
порядка 4: X(2/13) = −11. -/
example : ∃ ψ : MulChar (ZMod 13) ℂ,
    orderOf ψ = 4 ∧ (xkn_n_X 2 13 10 2 : ℂ) = xkn_n_rhs 2 13 10 2 ψ := by
  exact xkn_n_exists 2 13 10 2 (by norm_num : 1 ≤ 2) (by norm_num : 2 ∣ 12)
    XAltKn.xkn_Even_T_13_2 XAltKn.xkn_hord_13_10 (by norm_num : 1 ≤ 2) (by norm_num : 2 < 13)

/-- Свидетель (k = 3, p = 43, b = 2, n = 2): (★) с ψ порядка 6: X(2/43) = 3. -/
example : ∃ ψ : MulChar (ZMod 43) ℂ,
    orderOf ψ = 6 ∧ (xkn_n_X 3 43 2 2 : ℂ) = xkn_n_rhs 3 43 2 2 ψ := by
  exact xkn_n_exists 3 43 2 2 (by norm_num : 1 ≤ 3) (by norm_num : 3 ∣ 42)
    XAltKn.xkn_Even_T_43_3 XAltKn.xkn_hord_43_2 (by norm_num : 1 ≤ 2) (by norm_num : 2 < 43)

/-- Свидетель (k = 5, p = 11, b = 10, n = 2): (★) с ψ порядка 10: X(2/11) = −7. -/
example : ∃ ψ : MulChar (ZMod 11) ℂ,
    orderOf ψ = 10 ∧ (xkn_n_X 5 11 10 2 : ℂ) = xkn_n_rhs 5 11 10 2 ψ := by
  exact xkn_n_exists 5 11 10 2 (by norm_num : 1 ≤ 5) (by norm_num : 5 ∣ 10)
    XAltKn.xkf_Even_T_11_5 XAltKn.xkf_hord_11_10 (by norm_num : 1 ≤ 2) (by norm_num : 2 < 11)

/-- Свидетель (k = 1, p = 23, b = 5, n = 2): (★) с ψ порядка 2 (k=1-ветвь:
X(n/P) = (n/p)·X(1/P)); здесь (2/23) = +1: X(2/23) = X(1/23) = −18. -/
example : ∃ ψ : MulChar (ZMod 23) ℂ,
    orderOf ψ = 2 ∧ (xkn_n_X 1 23 5 2 : ℂ) = xkn_n_rhs 1 23 5 2 ψ := by
  exact xkn_n_exists 1 23 5 2 (by norm_num : 1 ≤ 1) (by norm_num : 1 ∣ 22)
    XAltKn.xkn_Even_T_23_1 XAltKn.xkn_hord_23_5 (by norm_num : 1 ≤ 2) (by norm_num : 2 < 23)

/-- Свидетель (k = 2, p = 5, b = 4, n = 2): X(2/5) = −1 ≠ X(1/5) = −3
(|c₁| = 1/3: ни (n/p)-правила, ни ±1 — формула (★) работает). -/
example (h5 : Fact (Nat.Prime 5)) (hord : orderOf (4 : ZMod 5) = 2) :
    ∃ ψ : MulChar (ZMod 5) ℂ,
      orderOf ψ = 4 ∧ (xkn_n_X 2 5 4 2 : ℂ) = xkn_n_rhs 2 5 4 2 ψ := by
  exact xkn_n_exists 2 5 4 2 (by norm_num : 1 ≤ 2) (by norm_num : 2 ∣ 4)
    (by unfold XAltKn.xkn_T; exact ⟨1, by norm_num⟩ : Even (XAltKn.xkn_T 5 2)) hord
    (by norm_num : 1 ≤ 2) (by norm_num : 2 < 5)

end XAltKnN
