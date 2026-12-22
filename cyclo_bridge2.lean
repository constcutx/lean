import Mathlib
import cyclo_bridge

-- ============================================================
-- cyclo_bridge2.lean — CYCLO-CLOSE: ОБЩИЙ СЛУЧАЙ ЦИКЛОТОМИЧЕСКОГО МОСТА (№61).
-- namespace CycloBridge; БЕЗ sorry/axiom/native_decide.
--
-- ЗАКРЫВАЕТ ОТКРЫТЫЙ ПУНКТ §7 из cyclo_bridge.lean: тождество
--
--     G_q(X) = Φ_q'(X)·∏_{d | q, d < q} Φ_d(X)                (BRIDGE, все q ≥ 1)
--
-- доказано ДЛЯ ВСЕХ q (не только простых), плюс q = 0.
--
-- СХЕМА (ℂ-путь, как запланировано в отчёте cyclo_bridge_report.md §4):
--   (1) `sum_nthRoots_pow`: Σ_{ρ^m = 1} ρ^n = m·[m | n] (геометрическая сумма);
--   (2) `sum_nthRoots_eq_sum_primitiveRoots`:
--       Σ_{d | m} Σ_{ρ ∈ primitiveRoots d} ρ^n = Σ_{ρ^m = 1} ρ^n
--       (дизъюнктное объединение `nthRoots_one_eq_biUnion_primitiveRoots`);
--   (3) обращение Мёбиуса (`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`):
--       `sum_primitiveRoots_pow`: Σ_{ρ ∈ primitiveRoots q ℂ} ρ^n = c_q(n) —
--       отождествление суммы Рамануджана (форма Клюйвера) с суммой по примитивным
--       корням (это и есть шаг (b2), недоделанный в первой волне);
--   (4) `key_mul_ℂ` (в ℂ[X]): для `Lp q ρ = Σ_{k<q} C(ρ^{k+1})X^k` и
--       `Φ_q = ∏_{ρ ∈ primitiveRoots q ℂ}(X − C ρ)`:
--       Σ_ρ Lp q ρ · Φ_q = (X^q − 1)·Φ_q'  — через
--       (X − C ρ⁻¹)·Lp q ρ = X^q − 1 (геометрическая сумма) и
--       Φ_q' = Σ_ρ ∏_{τ ≠ ρ}(X − C τ) (`derivative_prod_finset`);
--   (5) перенос в ℤ[X]: `(rap q).map (Int.castRingHom ℂ) = Σ_ρ Lp q ρ`
--       (`sum_Lp_eq_map`, покоэффициентно из (3)), инъективность `Int.cast`,
--       `map_cyclotomic`, `derivative_map` ⇒ `MulStatement q`, и `bridge_iff_mul`
--       ⇒ `BridgeStatement q`.
-- ============================================================

open Polynomial Finset

namespace CycloBridge

noncomputable section

open scoped BigOperators

-- ============================================================
-- §1. СУММЫ СТЕПЕНЕЙ ПО КОРНЯМ ИЗ ЕДИНИЦЫ В ℂ
-- ============================================================

/-- Сумма `n`-х степеней всех `m`-х корней из единицы в ℂ равна `m`, если `m ∣ n`,
и `0` иначе. Доказательство: все корни суть `ζ^k` (ζ — примитивный m-й корень,
`Complex.isPrimitiveRoot_exp`), сумма `Σ_{k<m} (ζ^n)^k` — геометрическая. -/
theorem sum_nthRoots_pow (m n : ℕ) (hm : 0 < m) :
    (∑ ρ ∈ Polynomial.nthRootsFinset m (1 : ℂ), ρ ^ n) = if m ∣ n then (m : ℂ) else 0 := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  set Z : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) with hZdef
  have hζ : IsPrimitiveRoot Z m := by
    rw [hZdef]
    exact Complex.isPrimitiveRoot_exp m hm.ne'
  have hbij : (∑ k ∈ Finset.range m, (Z ^ k) ^ n)
      = ∑ ρ ∈ Polynomial.nthRootsFinset m (1 : ℂ), ρ ^ n := by
    refine Finset.sum_bij (fun k _ => Z ^ k) ?_ ?_ ?_ ?_
    · intro k _
      rw [Polynomial.mem_nthRootsFinset hm]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro k₁ hk₁ k₂ hk₂ h
      exact hζ.pow_inj (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₂) h
    · intro ξ hξ
      rw [Polynomial.mem_nthRootsFinset hm] at hξ
      obtain ⟨i, hi, hix⟩ := hζ.eq_pow_of_pow_eq_one hξ
      exact ⟨i, Finset.mem_range.mpr hi, hix⟩
    · intro k _
      rfl
  rw [← hbij]
  have hshift : (∑ k ∈ Finset.range m, (Z ^ k) ^ n)
      = ∑ k ∈ Finset.range m, (Z ^ n) ^ k :=
    Finset.sum_congr rfl (fun k _ => by rw [← pow_mul, mul_comm, ← pow_mul])
  rw [hshift]
  by_cases hdvd : m ∣ n
  · have hω : Z ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hdvd
    rw [if_pos hdvd, hω]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hω : Z ^ n ≠ 1 := fun h => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h)
    rw [if_neg hdvd]
    have h0 : (Z ^ n - 1) * ∑ k ∈ Finset.range m, (Z ^ n) ^ k = 0 := by
      rw [mul_geom_sum, show (Z ^ n) ^ m = 1 by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hω)

/-- Разложение суммы по всем `m`-м корням из единицы в сумму по делителям `d ∣ m`
сумм по примитивным `d`-м корням (дизъюнктное объединение,
`IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots` + попарная дизъюнктность). -/
theorem sum_nthRoots_eq_sum_primitiveRoots (m n : ℕ) :
    (∑ d ∈ m.divisors, ∑ ρ ∈ primitiveRoots d ℂ, ρ ^ n)
      = ∑ ρ ∈ Polynomial.nthRootsFinset m (1 : ℂ), ρ ^ n := by
  classical
  rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  exact (Finset.sum_biUnion (f := fun ρ : ℂ => ρ ^ n)
    (s := m.divisors) (t := fun d => primitiveRoots d ℂ)
    (fun a _ b _ hab => IsPrimitiveRoot.disjoint hab)).symm

/-- **Сумма Рамануджана через примитивные корни** (формальный аналог
классического `c_q(n) = Σ_{ρ ∈ primitiveRoots q} ρ^n`):
`Σ_{ρ} ρ^n = c_q(n)`, где `c_q` — форма Клюйвера `Σ_{d | gcd(q,n)} d·μ(q/d)`. -/
theorem sum_primitiveRoots_pow (q n : ℕ) (hq : 0 < q) :
    (∑ ρ ∈ primitiveRoots q ℂ, ρ ^ n) = (RamanujanDFT.cq q n : ℂ) := by
  classical
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun d => ∑ ρ ∈ primitiveRoots d ℂ, ρ ^ n)
      (g := fun m => if m ∣ n then (m : ℂ) else 0)).mp
    (fun m hm => by
      calc (∑ d ∈ m.divisors, ∑ ρ ∈ primitiveRoots d ℂ, ρ ^ n)
          = ∑ ρ ∈ Polynomial.nthRootsFinset m (1 : ℂ), ρ ^ n :=
            sum_nthRoots_eq_sum_primitiveRoots m n
        _ = if m ∣ n then (m : ℂ) else 0 := sum_nthRoots_pow m n hm)
  rw [← hmob q hq]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b =>
    (ArithmeticFunction.moebius a : ℂ) * (if b ∣ n then (b : ℂ) else 0))]
  -- цель: Σ_{d | q} ↑(μ (q/d))·(d·[d|n]) = ↑(cq q n)
  have hstep1 : (∑ d ∈ q.divisors,
        (ArithmeticFunction.moebius (q / d) : ℂ) * (if d ∣ n then (d : ℂ) else 0))
      = ((∑ d ∈ q.divisors,
            ArithmeticFunction.moebius (q / d) * (if d ∣ n then (d : ℤ) else 0) : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases hdn : d ∣ n
    · simp only [if_pos hdn]
      push_cast
      ring
    · simp only [if_neg hdn]
      push_cast
      ring
  rw [hstep1]
  have hZ : (∑ d ∈ q.divisors,
        ArithmeticFunction.moebius (q / d) * (if d ∣ n then (d : ℤ) else 0))
      = RamanujanDFT.cq q n := by
    have hsum : (∑ d ∈ q.divisors,
          ArithmeticFunction.moebius (q / d) * (if d ∣ n then (d : ℤ) else 0))
        = ∑ d ∈ q.divisors,
            (if d ∣ n then ArithmeticFunction.moebius (q / d) * (d : ℤ) else 0) :=
      Finset.sum_congr rfl (fun d _ => by by_cases hdn : d ∣ n <;> simp [hdn])
    rw [hsum, ← Finset.sum_filter, RamanujanDFT.divisors_filter_dvd_eq_gcd q n hq.ne']
    unfold RamanujanDFT.cq
    exact Finset.sum_congr rfl (fun d _ => by ring)
  rw [hZ]

-- ============================================================
-- §2. ПОЛИНОМ `Lp` И ЕГО КОЭФФИЦИЕНТЫ
-- ============================================================

/-- Перегруппировка `rap q` с коэффициентами — степенями корня `ρ`:
`Lp q ρ = Σ_{k<q} C(ρ^{k+1})·X^k` (равно `Σ_{n=1}^{q} C(ρ^n)X^{n-1}`). -/
def Lp (q : ℕ) (ρ : ℂ) : ℂ[X] :=
  Polynomial.C ρ * ∑ k ∈ Finset.range q, (Polynomial.C ρ * Polynomial.X) ^ k

/-- Разложение члена `C ρ·(C ρ·X)^k = C(ρ^{k+1})·X^k` (для `coeff_Lp`). -/
theorem C_mul_CX_pow (ρ : ℂ) (k : ℕ) :
    Polynomial.C ρ * (Polynomial.C ρ * Polynomial.X) ^ k
      = Polynomial.C (ρ ^ (k + 1)) * Polynomial.X ^ k := by
  rw [mul_pow, ← Polynomial.C_pow, pow_succ', Polynomial.C_mul]
  ring

/-- Коэффициент `Lp`: `(Lp q ρ).coeff j = ρ^{j+1}` при `j < q` и `0` иначе. -/
theorem coeff_Lp (q j : ℕ) (ρ : ℂ) :
    (Lp q ρ).coeff j = if j < q then ρ ^ (j + 1) else 0 := by
  unfold Lp
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range q,
      (Polynomial.C ρ * (Polynomial.C ρ * Polynomial.X) ^ k).coeff j
        = if k = j then ρ ^ (k + 1) else 0 := by
    intro k _
    rw [C_mul_CX_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkj : k = j
    · rw [if_pos (show j = k from hkj.symm), if_pos hkj, mul_one]
    · rw [if_neg (fun h : j = k => hkj h.symm), if_neg hkj, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hj : j < q
  · rw [if_pos (Finset.mem_range.mpr hj), if_pos hj]
  · rw [if_neg (fun h => hj (Finset.mem_range.mp h)), if_neg hj]

-- ============================================================
-- §3. ГЕОМЕТРИЧЕСКИЙ МНОЖИТЕЛЬ: (X − C ρ⁻¹)·Lp q ρ = X^q − 1
-- ============================================================

/-- Ключевая тождественность: `(X − C ρ⁻¹)·Lp q ρ = X^q − 1`
для примитивного `ρ` (свёртка в геометрическую сумму `Σ_{k<q}(C ρ·X)^k`). -/
theorem sub_inv_mul_Lp (q : ℕ) (ρ : ℂ) (hq : 0 < q) (hρ : IsPrimitiveRoot ρ q) :
    (Polynomial.X - Polynomial.C ρ⁻¹) * Lp q ρ = Polynomial.X ^ q - 1 := by
  have hρ0 : ρ ≠ 0 := hρ.ne_zero hq.ne'
  have hC : (Polynomial.X - Polynomial.C ρ⁻¹) * Polynomial.C ρ
      = Polynomial.C ρ * Polynomial.X - 1 := by
    rw [sub_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hρ0, Polynomial.C_1]
    ring
  calc (Polynomial.X - Polynomial.C ρ⁻¹) * Lp q ρ
      = ((Polynomial.X - Polynomial.C ρ⁻¹) * Polynomial.C ρ)
          * ∑ k ∈ Finset.range q, (Polynomial.C ρ * Polynomial.X) ^ k := by
        unfold Lp
        rw [← mul_assoc]
    _ = (Polynomial.C ρ * Polynomial.X - 1)
          * ∑ k ∈ Finset.range q, (Polynomial.C ρ * Polynomial.X) ^ k := by
        rw [hC]
    _ = (Polynomial.C ρ * Polynomial.X) ^ q - 1 := mul_geom_sum _ _
    _ = Polynomial.X ^ q - 1 := by
        rw [mul_pow, ← Polynomial.C_pow, hρ.pow_eq_one, Polynomial.C_1, one_mul]

-- ============================================================
-- §4. Σ Lp q ρ = rap q (перенос в ℂ[X]) — покоэффициентно из §1
-- ============================================================

/-- Покоэффициентное отождествление: `Σ_{ρ ∈ primitiveRoots q ℂ} Lp q ρ`
есть образ `rap q` при `Int.castRingHom ℂ` (коэффициент при `X^j` — сумма
степеней `ρ^{j+1}`, равная `c_q(j+1)` по `sum_primitiveRoots_pow`). -/
theorem sum_Lp_eq_map (q : ℕ) :
    (∑ ρ ∈ primitiveRoots q ℂ, Lp q ρ) = (rap q).map (Int.castRingHom ℂ) := by
  classical
  apply Polynomial.ext
  intro j
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_map, coeff_rap]
  by_cases hj : j + 1 ≤ q
  · have hjq : j < q := by omega
    rw [if_pos hj]
    have hb : ∀ ρ ∈ primitiveRoots q ℂ, (Lp q ρ).coeff j = ρ ^ (j + 1) := by
      intro ρ _
      rw [coeff_Lp, if_pos hjq]
    rw [Finset.sum_congr rfl hb]
    exact sum_primitiveRoots_pow q (j + 1) (by omega)
  · have hjq : ¬ j < q := by omega
    rw [if_neg hj]
    have hb : ∀ ρ ∈ primitiveRoots q ℂ, (Lp q ρ).coeff j = 0 := by
      intro ρ _
      rw [coeff_Lp, if_neg hjq]
    rw [Finset.sum_congr rfl hb, Finset.sum_const_zero]
    simp

-- ============================================================
-- §5. ГЛАВНОЕ ТОЖДЕСТВО В ℂ[X]
-- ============================================================

/-- **BRIDGE-mul в ℂ[X]** (все `q ≥ 1`):
`(Σ_ρ Lp q ρ)·Φ_q = Φ_q'·(X^q − 1)` в ℂ[X].
Φ_q = ∏_{ρ примитивный}(X − C ρ); производная произведения — сумма `E_ρ`;
свёртка `(X − C ρ⁻¹)·Lp q ρ = X^q − 1` даёт `Σ_ρ Lp ρ·Φ_q = (X^q−1)·Σ_ρ E_{ρ⁻¹}`,
и подстановка `ρ ↦ ρ⁻¹` отождествляет `Σ_ρ E_{ρ}` с `Φ_q'`. -/
theorem key_mul_C (q : ℕ) (hq : 0 < q) :
    (∑ ρ ∈ primitiveRoots q ℂ, Lp q ρ) * Polynomial.cyclotomic q ℂ
      = Polynomial.derivative (Polynomial.cyclotomic q ℂ) * (Polynomial.X ^ q - 1) := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp q hq.ne'
  have hΦ : Polynomial.cyclotomic q ℂ
      = ∏ ρ ∈ primitiveRoots q ℂ, (Polynomial.X - Polynomial.C ρ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hder : Polynomial.derivative (Polynomial.cyclotomic q ℂ)
      = ∑ ρ ∈ primitiveRoots q ℂ,
          ∏ τ ∈ (primitiveRoots q ℂ).erase ρ, (Polynomial.X - Polynomial.C τ) := by
    rw [hΦ, Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Polynomial.derivative_X_sub_C, mul_one]
  have hmove : (∑ ρ ∈ primitiveRoots q ℂ, Lp q ρ) * Polynomial.cyclotomic q ℂ
      = ∑ ρ ∈ primitiveRoots q ℂ, (Polynomial.X ^ q - 1)
          * ∏ τ ∈ (primitiveRoots q ℂ).erase ρ⁻¹, (Polynomial.X - Polynomial.C τ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    have hρprim : IsPrimitiveRoot ρ q := (mem_primitiveRoots hq).mp hρ
    have hinv : ρ⁻¹ ∈ primitiveRoots q ℂ := (mem_primitiveRoots hq).mpr hρprim.inv
    have hsplit : Polynomial.cyclotomic q ℂ
        = (Polynomial.X - Polynomial.C ρ⁻¹)
          * ∏ τ ∈ (primitiveRoots q ℂ).erase ρ⁻¹, (Polynomial.X - Polynomial.C τ) := by
      rw [hΦ]
      exact (Finset.mul_prod_erase (primitiveRoots q ℂ)
        (fun τ => Polynomial.X - Polynomial.C τ) hinv).symm
    rw [hsplit, ← mul_assoc, mul_comm (Lp q ρ) (Polynomial.X - Polynomial.C ρ⁻¹),
      sub_inv_mul_Lp q ρ hq hρprim]
  have hmain : (∑ ρ ∈ primitiveRoots q ℂ, Lp q ρ) * Polynomial.cyclotomic q ℂ
      = (Polynomial.X ^ q - 1) * Polynomial.derivative (Polynomial.cyclotomic q ℂ) := by
    rw [hmove, hder, Finset.mul_sum]
    refine Finset.sum_bij (fun ρ _ => ρ⁻¹) ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact (mem_primitiveRoots hq).mpr ((mem_primitiveRoots hq).mp hρ).inv
    · intro a _ b _ hab
      exact inv_inj.mp hab
    · intro σ hσ
      exact ⟨σ⁻¹, (mem_primitiveRoots hq).mpr ((mem_primitiveRoots hq).mp hσ).inv, inv_inv σ⟩
    · intro ρ _
      rfl
  exact hmain.trans (mul_comm (Polynomial.X ^ q - 1)
    (Polynomial.derivative (Polynomial.cyclotomic q ℂ)))

-- ============================================================
-- §6. ПЕРЕНОС В ℤ[X]: MUL И BRIDGE ДЛЯ ВСЕХ q
-- ============================================================

/-- **BRIDGE-mul для всех `q ≥ 1`** (бесделительная форма в ℤ[X]):
`G_q·Φ_q = Φ_q'·(X^q − 1)`. Перенос тождества `key_mul_C` вдоль инъективного
`Int.castRingHom ℂ`. -/
theorem mulStatement_general (q : ℕ) (hq : 0 < q) : MulStatement q := by
  rw [MulStatement]
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  have hC : (rap q).map (Int.castRingHom ℂ) * Polynomial.cyclotomic q ℂ
      = Polynomial.derivative (Polynomial.cyclotomic q ℂ) * (Polynomial.X ^ q - 1) := by
    rw [← sum_Lp_eq_map q]
    exact key_mul_C q hq
  simp only [Polynomial.map_mul, ← derivative_map, Polynomial.map_cyclotomic,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  exact hC

/-- **BRIDGE для всех `q ≥ 1`**: `G_q = Φ_q'·∏_{d | q, d < q} Φ_d`
(через `bridge_iff_mul`). -/
theorem bridge_general (q : ℕ) (hq : 0 < q) : BridgeStatement q :=
  (bridge_iff_mul q hq).2 (mulStatement_general q hq)

/-- Витрина `q = 0`: `G_0 = 0 = Φ_0'·∏_∅` (пустые сумма и произведение). -/
theorem bridge_zero : BridgeStatement 0 := by
  rw [BridgeStatement, show (0 : ℕ).properDivisors = ∅ by decide, Finset.prod_empty, mul_one,
    Polynomial.cyclotomic_zero, Polynomial.derivative_one]
  unfold rap
  rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]

/-- **ЦИКЛОТОМИЧЕСКИЙ МОСТ ДЛЯ ВСЕХ `q`** (главный результат CYCLO-CLOSE):
`Σ_{n=1}^{q} c_q(n)·X^{n−1} = Φ_q'(X)·∏_{d | q, d < q} Φ_d(X)`. -/
theorem bridge_all (q : ℕ) : BridgeStatement q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    exact bridge_zero
  · exact bridge_general q h

/-- Следствие: бесделительная форма для всех `q ≥ 1`. -/
theorem mul_all (q : ℕ) (hq : 0 < q) : MulStatement q :=
  (bridge_iff_mul q hq).1 (bridge_all q)

-- ============================================================
-- §7. ВИТРИНЫ МАЛЫХ СОСТАВНЫХ q (следствия общего случая)
-- ============================================================

/-- Витрина q = 4. -/
theorem showcase_4 : BridgeStatement 4 := bridge_all 4

/-- Витрина q = 6. -/
theorem showcase_6 : BridgeStatement 6 := bridge_all 6

/-- Витрина q = 8. -/
theorem showcase_8 : BridgeStatement 8 := bridge_all 8

/-- Витрина q = 9 (первый составной нечётный случай). -/
theorem showcase_9 : BridgeStatement 9 := bridge_all 9

/-- Витрина q = 10. -/
theorem showcase_10 : BridgeStatement 10 := bridge_all 10

/-- Витрина q = 15 (Φ_15 первой волной не разбиралась). -/
theorem showcase_15 : BridgeStatement 15 := bridge_all 15

end

end CycloBridge
