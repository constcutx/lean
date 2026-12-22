import x_alt_finset
import x_alt_hminus

-- ============================================================
-- x_alt_reduce.lean — ФАЗА 2-СБОРКА (07.09, чат in_math_we_trust)
-- Следствие: для full reptend p (b^{(p−1)/2} ≡ −1 mod p) знакопеременная сумма
-- X_{T/2} = Σ_{i<2m} d_i·(−1)^i (m = 2k+1, Миди-комплемент) сводится к сумме
-- с символом Лежандра:
--   X_{T/2} = Σ_{i<m} (b^i / p)·(2·d_i − (b−1))     (13z + midy_reduce_k1)
-- База: x_alt_finset.lean (midy_reduce_k1), x_alt_hminus.lean (13z).
-- ============================================================

noncomputable section

open scoped BigOperators
open Finset

namespace XAltReduce

open XAltHminus

/-- **Редукция со знаком Лежандра**: X_{T/2} = Σ_{i<m} (b^i/p)·(2·d_i − (b−1)).
    Гипотезы: m = 2k+1 (нечётная половина периода — p ≡ 3 mod 4, full reptend),
    Миди-комплемент hcomp, условие full reptend hb: b^{(p−1)/2} ≡ −1 (mod p). -/
theorem x_alt_reduce_legendre (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hb : (b : ZMod p) ^ ((p - 1) / 2) = -1)
    (d : ℕ → ℕ) (hd : ∀ i, d i ≤ b - 1)
    (hcomp : ∀ i, i < 2 * k + 1 → d (2 * k + 1 + i) = b - 1 - d i) :
    (∑ i ∈ Finset.range (2 * (2 * k + 1)), (d i : ℤ) * sgn i)
      = ∑ i ∈ Finset.range (2 * k + 1),
          ((2 : ℤ) * (d i : ℤ) - ((b - 1 : ℕ) : ℤ)) * legendreSym p ((b : ℤ) ^ i) := by
  rw [midy_reduce_k1 b k d hd hcomp]
  apply Finset.sum_congr rfl
  intro i hi
  -- (2d_i − B)·sgn i = (2d_i − B)·(b^i/p): заменяем sgn i = (−1)^i на легендр
  have hsgn : sgn i = legendreSym p ((b : ℤ) ^ i) := by
    unfold sgn
    exact (XAltHminus.legendre_eq_sgn hp2 hb).symm
  rw [hsgn]

end XAltReduce
