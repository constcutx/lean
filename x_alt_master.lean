import x_alt_numerator
import x_alt_convolve

/-!
# x_alt_master.lean — МАСТЕР-ТЕОРЕМА X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p)  (res-B6)

СШИВКА двух готовых теорем (см. x_alt_map.md §1a, волны B5 и 6-C):

  • XAltNumerator.xn_main  (x_alt_numerator.lean, задача B5):  для полного
    периода T = p−1 числа 1/p при основании b (full-reptend: orderOf b = p−1),
    p ≡ 3 (mod 4), и ЛЮБОГО 1 ≤ n < p:
        X_{T/2}(n/P) = (n/p)·X_{T/2}(1/P),        (n/p) — символ Лежандра;

  • XAltConvolve.xac_main  (x_alt_convolve.lean, волна 6-C): для p ≥ 7,
    p ≡ 3 (mod 4), b — первообразный корень mod p (hord), b ⊥ p (hcop):
        X_{T/2}(1/P) = −(b+1)·h₋(p),
    где X = Σ_{i<p−1} (−1)^i·d_i (знакопеременная сумма цифр периода 1/p,
    d_i = (b·r_i)/p, r_i = b^i mod p), а h₋(p) — «сумма Дирихле» (целое
    число классов ℚ(√−p), XAltHminus.hminus p : ℤ).

Здесь:
  • §1 МОСТ xam_bridge1:  X(1) из XAltNumerator = s3_X из ConvS3Real
    (поточечное равенство цифр d_i(1): 1·b^i = b^i ⟹ xn_d p b 1 = r3_d;
    знаки xn_sgn = s3_sgn = (−1)^i — rfl);
  • §2 ГЛАВНАЯ xam_master:  calc-цепочка
        X(n/P) = (n/p)·X(1/P)            [xn_main]
               = (n/p)·s3_X               [xam_bridge1]
               = −(n/p)·(b+1)·h₋(p)       [xac_main, ring].

Правило имён: только ПОЛНЫЕ имена (без open). БЕЗ sorry.
-/

noncomputable section

open scoped BigOperators

namespace XAltMaster

-- ============================================================
-- §1. МОСТ: X(1/P) в XAltNumerator = X (s3_X) в ConvS3Real
-- ============================================================

/-- Знаки совпадают: xn_sgn i = s3_sgn i (обе стороны = (−1)^i по определению). -/
theorem xam_sgn_eq (i : ℕ) : XAltNumerator.xn_sgn i = ConvS3Real.s3_sgn i := by
  rfl

/-- Цифры совпадают: цифра d_i периода 1/p в XAltNumerator равна цифре r3_d
(остаток (1·b^i)%p = b^i%p, затем то же деление на p). -/
theorem xam_digit_eq (p b i : ℕ) : XAltNumerator.xn_d p b 1 i = ConvS3Real.r3_d p b i := by
  unfold XAltNumerator.xn_d XAltNumerator.xn_r ConvS3Real.r3_d ConvS3Real.r3_r
  rw [one_mul]

/-- МОСТ: X(1/P) из XAltNumerator (Σ_i sgn(i)·d_i(1)) равна X из ConvS3Real
(Σ_i s3_sgn(i)·r3_d(i)) — покомпонентно (знак + цифра). -/
theorem xam_bridge1 (p b : ℕ) : XAltNumerator.xn_X p b 1
    = ConvS3Real.s3_X p (ConvS3Real.r3_d p b) := by
  unfold XAltNumerator.xn_X ConvS3Real.s3_X
  apply Finset.sum_congr rfl
  intro i hi
  rw [xam_sgn_eq, xam_digit_eq]

-- ============================================================
-- §2. МАСТЕР-ТЕОРЕМА: X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p)
-- ============================================================

/-- МАСТЕР-ТЕОРЕМА: p простое, p ≡ 3 (mod 4), p ≥ 7; b — первообразный
корень по модулю p (полный период дроби 1/p: orderOf (b : ZMod p) = p−1,
b взаимно просто с p); 1 ≤ n < p. Тогда
    X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p),
т.е. знакопеременная сумма цифр полного периода дроби n/p равна знаку
Лежандра (n/p), умноженному на −(b+1)·h₋(p) (h₋ — «сумма Дирихле», число
классов ℚ(√−p)). Доказательство: xn_main (X(n) = (n/p)·X(1)) → xam_bridge1
(X(1) = s3_X) → xac_main (s3_X = −(b+1)·h₋) → ring. -/
theorem xam_master (p b n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1)
    (hn1 : 1 ≤ n) (hnp : n < p) :
    XAltNumerator.xn_X p b n
      = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := by
  calc
    XAltNumerator.xn_X p b n
        = legendreSym p (n : ℤ) * XAltNumerator.xn_X p b 1 :=
          XAltNumerator.xn_main p b n hp4 hord hn1 hnp
    _ = legendreSym p (n : ℤ) * ConvS3Real.s3_X p (ConvS3Real.r3_d p b) := by
          rw [xam_bridge1 p b]
    _ = legendreSym p (n : ℤ) * (-((b : ℤ) + 1) * XAltHminus.hminus p) := by
          rw [XAltConvolve.xac_main p b hp7 hp4 hcop hord]
    _ = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := by
          ring

end XAltMaster
