import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

-- ============================================================
-- conv_batch0.lean — БАТЧ-0 свёртки Эйзенштейна–Лерха (conv_plan.md §2, §5).
-- Задача (res-e1, волна 2): #check-прогон core-имён (план §3(v),(vii), §5.1) +
--   NL1 cb0_term_floor_mod_eq (ядро S4a), NL3 cb0_ls_mod_nat (+вспомогательные),
--   NL2-мост cb0_sum_Icc_eq_range (range p ↔ Icc 1 (p-1), F 0 = 0).
-- Самодостаточность: import Mathlib; namespace ConvBatch0; префиксы cb0_.
-- Занятые в других файлах имена (sgn, dirichletSum, hminus, z13, f7, ...) НЕ используются.
-- Компиляция: копия файла в корень lean_test + `lake env lean conv_batch0.lean`.
-- ============================================================

noncomputable section

namespace ConvBatch0

-- ------------------------------------------------------------
-- §0. #CHECK-ПРОГОН core-имён  (conv_plan.md §3(i),(v),(vii), §5.1)
-- Комментарий в каждой строке: «найдено»/«не найдено» (по итогам компиляции).
-- ------------------------------------------------------------

-- (i) Finset: суммы по range/Icc, кардинальности, перестановки (ядро)
#check Finset.sum_range_succ       -- найдено (форма: Σ range(n+1) = Σ range n + f n)
#check Finset.sum_range_add        -- найдено
#check Finset.sum_bij              -- найдено
#check Finset.sum_Icc_succ_top     -- найдено
-- #check Finset.card_Icc — НЕ НАЙДЕНО; кардинальность Icc над ℕ живёт в namespace Nat:
#check Nat.card_Icc                -- найдено (замена; @[simp] в Order/Interval/Finset/Nat.lean)
#check Finset.card_range           -- найдено
#check Finset.eq_of_subset_of_card_le -- найдено
#check Finset.sum_image            -- найдено
#check Finset.sum_congr            -- найдено
#check Finset.sum_add_distrib      -- найдено
#check Finset.mul_sum              -- найдено
#check Finset.sum_mul              -- найдено
#check Finset.sum_insert           -- найдено
#check Finset.mem_Icc              -- найдено
#check Finset.mem_range            -- найдено
#check Finset.mem_insert           -- найдено

-- (v) Nat/Int: деление, остатки, касты
#check Nat.div_add_mod             -- найдено (форма: n * (m / n) + m % n = m)
#check Nat.mod_eq_of_lt            -- найдено
#check Nat.mod_mod                 -- найдено
#check Nat.mul_mod                 -- найдено
-- #check Int.ediv_add_emod — НЕ НАЙДЕНО (подтверждено компиляцией; план §3(v))
-- #check Int.emod_add_ediv — НЕ НАЙДЕНО (подтверждено компиляцией; план §3(v))
-- В основном пути S4 Int.ediv НЕ нужен: NL1 работает целиком в ℕ + каст (Nat.div_add_mod ✓).
#check Int.ediv_mul_cancel         -- найдено (core Init/Data/Int/DivMod; пригодится для NL15)
#check Int.cast_natCast            -- найдено (каст (↑n : ℤ) в кольцо = ↑n; нужен в NL3)

-- (ii)/(vii) ZMod и порядок элемента
-- «проверить» из плана §3(ii): НАЙДЕН вопреки примечанию плана (Data/ZMod/Basic.lean:794):
#check ZMod.unitOfCoprime          -- найдено: {n} (x : ℕ) (h : x.Coprime n) : (ZMod n)ˣ
#check Units.mk0                   -- найдено (запасной путь построения юнита)
#check ZMod.val_natCast            -- найдено
#check ZMod.val_natCast_of_lt      -- найдено
#check ZMod.natCast_zmod_val       -- найдено ([NeZero n])
#check ZMod.intCast_zmod_eq_zero_iff_dvd -- найдено
#check ZMod.val_injective          -- найдено ([NeZero n])
#check ZMod.natCast_eq_natCast_iff -- найдено
#check ZMod.natCast_eq_natCast_iff' -- найдено
#check orderOf                     -- найдено
#check orderOf_dvd_iff_pow_eq_one  -- найдено ([Monoid G]; x ^ n = 1 ↔ orderOf x ∣ n)
#check pow_orderOf_eq_one          -- найдено

-- (iii) legendreSym (NumberTheory/LegendreSymbol/Basic.lean; p — явный аргумент)
#check legendreSym                 -- найдено
#check legendreSym.eq_pow          -- найдено
#check legendreSym.eq_one_or_neg_one -- найдено
#check legendreSym.eq_zero_iff     -- найдено
#check legendreSym.at_zero         -- найдено ((p : ℕ) [Fact p.Prime] — явный!)
#check legendreSym.at_one          -- найдено
#check legendreSym.mul             -- найдено
#check legendreSym.mod             -- найдено (legendreSym p a = legendreSym p (a % ↑p))
#check legendreSym.eq_one_iff      -- найдено
#check legendreSym.eq_neg_one_iff  -- найдено

-- (v) Bezout-существование c ≡ b⁻¹ (mod p) из Nat.Coprime (для NL11)
-- #check Nat.coprime_iff_exists_mul_emod_eq_one — НЕ НАЙДЕНО
-- #check Nat.Coprime.exists_mul_emod_eq_one     — НЕ НАЙДЕНО
-- (греп по Mathlib/Data/Nat: «mul_emod_eq_one/emod_eq_one» отсутствуют; практическая
--  замена для «c ≡ b⁻¹ (mod p)» — ZMod.unitOfCoprime ✓ выше, см. план §4 R3/обход A)
#check Nat.Coprime                 -- найдено (тип отношения)

-- ------------------------------------------------------------
-- Определения (обозначения conv_plan.md §0, с префиксом cb0_)
-- ------------------------------------------------------------

/-- ls(x) := χ(x) = legendreSym p (x : ℤ) на натуральных вычетах. -/
def cb0_ls (p : ℕ) [Fact p.Prime] (x : ℕ) : ℤ := legendreSym p (x : ℤ)

-- ------------------------------------------------------------
-- NL1 (план §2): p·⌊b·r/p⌋ = b·r − (b·r mod p) — точное равенство в ℤ,
-- из Nat.div_add_mod + каст. Ядро шага S4a (свёртка).
-- ------------------------------------------------------------
theorem cb0_term_floor_mod_eq (p b r : ℕ) :
    (p : ℤ) * ((b * r / p : ℕ) : ℤ) = (b * r : ℤ) - ((b * r % p : ℕ) : ℤ) := by
  have hnat := Nat.div_add_mod (b * r) p
  -- hnat : p * ((b*r)/p) + (b*r)%p = b*r  (по #check; приводим AC-симпом к нужной форме)
  have hnat' : (b * r) / p * p + (b * r) % p = b * r := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using hnat
  have hz : (((b * r) / p * p + (b * r) % p : ℕ) : ℤ) = (b * r : ℤ) := by
    exact_mod_cast hnat'
  rw [← hz]
  push_cast
  ring

-- ------------------------------------------------------------
-- NL3 (план §2): инвариантность символа Лежандра к остатку:
-- ls(x % p) = ls(x). Вспомогательное: χ(a) = χ(b), если a ≡ b (mod p) (в ZMod p).
-- ------------------------------------------------------------

/-- χ зависит только от класса по модулю p (a b : ℤ). -/
theorem cb0_legendreSym_eq_of_zmod_eq (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [h]

/-- NL3: legendreSym p (x % p) = legendreSym p x (x : ℕ). -/
theorem cb0_ls_mod_nat (p : ℕ) [Fact p.Prime] (x : ℕ) :
    legendreSym p ((x % p : ℕ) : ℤ) = legendreSym p (x : ℤ) := by
  apply cb0_legendreSym_eq_of_zmod_eq (p := p)
  rw [Int.cast_natCast, Int.cast_natCast]
  rw [ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod x p

/-- NL3 (форма с cb0_ls): ls (x % p) = ls x. -/
theorem cb0_ls_mod_nat_ls (p : ℕ) [Fact p.Prime] (x : ℕ) :
    cb0_ls p (x % p) = cb0_ls p x := by
  unfold cb0_ls
  exact cb0_ls_mod_nat p x

-- ------------------------------------------------------------
-- NL2 (план §2): мост Icc 1 (p-1) ↔ range p при F 0 = 0.
-- (a) ls 0 = 0; (б) сумма по Finset.Icc 1 (p-1) = сумма по Finset.range p.
-- ------------------------------------------------------------

/-- NL2a: χ(0) = 0 (следствие legendreSym.at_zero). -/
theorem cb0_ls_zero (p : ℕ) [Fact p.Prime] : legendreSym p (0 : ℤ) = 0 := by
  exact legendreSym.at_zero p

/-- NL2б (мост): при F 0 = 0 сумма по {1,…,p−1} равна сумме по {0,…,p−1}. -/
theorem cb0_sum_Icc_eq_range (p : ℕ) (hp : 1 ≤ p) (F : ℕ → ℤ) (h0 : F 0 = 0) :
    (∑ r ∈ Finset.Icc 1 (p - 1), F r) = ∑ r ∈ Finset.range p, F r := by
  have hset : (Finset.range p : Finset ℕ) = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext r
    constructor
    · intro hmem
      have hrp : r < p := (Finset.mem_range.mp hmem)
      by_cases hr : r = 0
      · subst r
        simp
      · simp [hr]
        constructor
        · have hpos : 0 < r := Nat.pos_of_ne_zero hr
          omega
        · omega
    · intro hmem
      rw [Finset.mem_range]
      rcases (Finset.mem_insert.mp hmem) with h0mem | hicc
      · subst r
        omega
      · rw [Finset.mem_Icc] at hicc
        omega
  rw [hset]
  rw [Finset.sum_insert (by simp)]
  rw [h0]
  simp

end ConvBatch0
