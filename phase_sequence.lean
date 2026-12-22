import Mathlib
import ramanujan_dft

-- ============================================================
-- phase_sequence.lean — «ПОЧТИ-СОВЕРШЕННАЯ ФАЗОВАЯ ПОСЛЕДОВАТЕЛЬНОСТЬ»
-- (статья 01 «On full reptend prime and cyclic numbers», §12;
--  план LEANIFY, namespace PhaseSequence; БЕЗ sorry/axiom/native_decide).
--
-- Пусть P — простое, b — первообразный корень mod P
-- (orderOf (b : ZMod P) = P − 1), ζ = e^{2πi/P} = ZMod.stdAddChar.
-- Фазовая последовательность: s_n = ζ^{k·b^n} = ZMod.stdAddChar (k * b^n),
-- n = 0,…,P−2. Тогда
--   * сумма по периоду равна сумме Рамануджана c_P(k) (sum_phase_eq_cU):
--       S(k) := Σ_{n=0}^{P−2} ζ^{k b^n} = c_P(k);
--   * S(0) = P − 1 (S_zero);
--   * S(k) = −1 при k ≠ 0 (S_ne_zero);
--   * следовательно |S(k)|² ∈ {1, (P−1)²} (S_abs_sq).
--
-- Ключевой факт: n ↦ b^n (n = 0…P−2) — биекция на (ZMod P)ˣ, так как
-- orderOf b = P−1 = |(ZMod P)ˣ|.  Через неё сумма по периоду переписывается
-- как сумма по единицам (cU из ramanujan_dft.lean).  Для k ≠ 0 сумма по
-- единицам вычисляется ортогональностью характеров (AddChar.sum_mulShift):
-- Σ_{x ∈ ZMod P} ζ^{xk} = 0, вычитание x = 0 даёт −1.
-- ============================================================

noncomputable section

open scoped BigOperators

namespace PhaseSequence

/-- Фазовая сумма §12 статьи 01:
`S(k) = Σ_{n=0}^{P−2} ZMod.stdAddChar (k * b^n)`
(примитивный корень `b` и простота `P` — в гипотезах теорем). -/
noncomputable def S (P : ℕ) [NeZero P] (b : ZMod P) (k : ZMod P) : ℂ :=
  ∑ n ∈ Finset.range (P - 1), ZMod.stdAddChar (k * b ^ n)

/-- Значение фазовой суммы (rfl-лемма). -/
theorem S_apply (P : ℕ) [NeZero P] (b : ZMod P) (k : ZMod P) :
    S P b k = ∑ n ∈ Finset.range (P - 1), ZMod.stdAddChar (k * b ^ n) := rfl

/-- Ключевая переиндексация: если `orderOf b = P − 1`, то показатели
`n = 0,…,P−2` дают все единицы `(ZMod P)ˣ` без повторений; следовательно
сумма по периоду равна сумме Рамануджана `c_P(k) = Σ_{u ∈ (ZMod P)ˣ} ζ^{uk}`. -/
theorem sum_phase_eq_cU {P : ℕ} [Fact P.Prime] (b : ZMod P)
    (hb : orderOf b = P - 1) (k : ZMod P) :
    ∑ n ∈ Finset.range (P - 1), ZMod.stdAddChar (k * b ^ n) = RamanujanDFT.cU P k := by
  have hp : P.Prime := Fact.out
  classical
  -- Шаг 1. b — единица кольца ZMod P: b^(P−1) = 1, значит b·b^(P−2) = 1.
  have hbpow : b ^ (P - 1) = 1 := by
    rw [← hb]
    exact pow_orderOf_eq_one b
  have hPsub : P - 1 = (P - 2) + 1 := by
    have h2 : 2 ≤ P := hp.two_le
    omega
  have hbmul : b * b ^ (P - 2) = 1 := by
    rw [← pow_succ', ← hPsub, hbpow]
  let bu : (ZMod P)ˣ := Units.mkOfMulEqOne b (b ^ (P - 2)) hbmul
  have hbu : (bu : ZMod P) = b := Units.val_mkOfMulEqOne hbmul
  -- Шаг 2. Порядок единицы bu равен P−1.
  have hord : orderOf bu = P - 1 := by
    have h1 : orderOf (bu : ZMod P) = orderOf bu :=
      orderOf_injective (Units.coeHom (ZMod P)) (fun a b h => Units.ext h) bu
    rw [hbu] at h1
    exact h1.symm.trans hb
  -- Шаг 3. Число единиц |(ZMod P)ˣ| = P−1, поэтому zpowers bu = ⊤.
  have hcard : Fintype.card (ZMod P)ˣ = P - 1 := ZMod.card_units P
  have htop : Subgroup.zpowers bu = ⊤ := by
    refine Subgroup.eq_top_of_card_eq (Subgroup.zpowers bu) ?_
    rw [Nat.card_zpowers, hord, ← hcard, Nat.card_eq_fintype_card]
  -- Шаг 4. Образ range(P−1) при n ↦ bu^n — всё (ZMod P)ˣ.
  have himg : Finset.image (fun i => bu ^ i) (Finset.range (orderOf bu)) = Finset.univ := by
    refine IsCyclic.image_range_orderOf (a := bu) (fun x => ?_)
    rw [htop]
    exact Subgroup.mem_top x
  have himg' : Finset.image (fun i => bu ^ i) (Finset.range (P - 1)) = Finset.univ := by
    simpa [hord] using himg
  -- Шаг 5. n ↦ bu^n инъективно на range(P−1).
  have hinj : Set.InjOn (fun i => bu ^ i) (↑(Finset.range (P - 1)) : Set ℕ) := by
    have h := pow_injOn_Iio_orderOf (x := bu)
    rw [hord] at h
    simpa [Nat.Iio_eq_range] using h
  -- Шаг 6. Переиндексация: сумма по единицам = сумма по range(P−1).
  rw [RamanujanDFT.cU, ← himg', Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  refine congrArg ZMod.stdAddChar ?_
  rw [← hbu, ← Units.val_pow_eq_pow_val bu n]
  exact mul_comm _ _

/-- Следствие 1: фазовая сумма равна `cU` (в обозначениях `S`). -/
theorem S_eq_cU {P : ℕ} [Fact P.Prime] (b : ZMod P)
    (hb : orderOf b = P - 1) (k : ZMod P) :
    S P b k = RamanujanDFT.cU P k := by
  rw [S_apply]
  exact sum_phase_eq_cU b hb k

/-- §12: значение фазовой суммы при `k = 0` равно `P − 1`
(все `s_n = 1`). -/
theorem S_zero {P : ℕ} [Fact P.Prime] (b : ZMod P)
    (_hb : orderOf b = P - 1) :
    S P b 0 = ((P - 1 : ℕ) : ℂ) := by
  simp [S]

/-- Значение суммы Рамануджана для простого `P`:
`c_P(k) = −1` при `k ≠ 0`.

Доказательство: `c_P(k) = Σ_{u ∈ (ZMod P)ˣ} ζ^{uk}`; индикатор единиц в поле
`ZMod P` — это индикатор `x ≠ 0`, поэтому сумма по единицам равна
`Σ_{x ∈ ZMod P, x ≠ 0} ζ^{xk}`.  Полная сумма `Σ_{x ∈ ZMod P} ζ^{xk}` равна
нулю при `k ≠ 0` (`AddChar.sum_mulShift`), а вклад `x = 0` равен `1`;
вычитание даёт `−1`. -/
theorem cU_prime_ne_zero {P : ℕ} [Fact P.Prime] (k : ZMod P) (hk : k ≠ 0) :
    RamanujanDFT.cU P k = -1 := by
  classical
  set χ : AddChar (ZMod P) ℂ := ZMod.stdAddChar (N := P) with hχ
  have hprim : χ.IsPrimitive := ZMod.isPrimitive_stdAddChar P
  -- Полная сумма по аддитивной группе ZMod P равна нулю.
  have htot : ∑ x : ZMod P, χ (x * k) = 0 := by
    have h := AddChar.sum_mulShift (ψ := χ) k hprim
    simpa [hk] using h
  -- Сумма по единицам = сумма по ненулевым элементам (поле).
  have hfilter : Finset.univ.filter (fun j : ZMod P => IsUnit j)
      = Finset.univ.erase (0 : ZMod P) := by
    ext j
    simp [isUnit_iff_ne_zero]
  -- Сумма по всем x, кроме нуля, равна −1.
  have hsum_erase : ∑ x ∈ Finset.univ.erase (0 : ZMod P), χ (x * k) = -1 := by
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset (ZMod P))
      (fun x : ZMod P => χ (x * k)) (Finset.mem_univ (0 : ZMod P))
    have h0 : χ ((0 : ZMod P) * k) = 1 := by simp
    rw [h0, htot] at hsplit
    rw [add_comm] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  -- Переход к cU и замена индикатора единиц на фильтр.
  rw [RamanujanDFT.cU, RamanujanDFT.sum_units_eq_sum_indicator P (fun j => χ (j * k))]
  rw [← Finset.sum_filter, hfilter]
  exact hsum_erase

/-- §12: значение фазовой суммы при `k ≠ 0` равно `−1`. -/
theorem S_ne_zero {P : ℕ} [Fact P.Prime] (b : ZMod P)
    (hb : orderOf b = P - 1) (k : ZMod P) (hk : k ≠ 0) :
    S P b k = -1 := by
  rw [S_eq_cU b hb k]
  exact cU_prime_ne_zero k hk

/-- §12: модуль фазовой суммы принимает только два значения:
`|S(k)|² = 1` (при `k ≠ 0`) или `|S(k)|² = (P−1)²` (при `k = 0`). -/
theorem S_abs_sq {P : ℕ} [Fact P.Prime] (b : ZMod P)
    (hb : orderOf b = P - 1) (k : ZMod P) :
    ‖S P b k‖ ^ 2 = 1 ∨ ‖S P b k‖ ^ 2 = ((P - 1 : ℕ) : ℝ) ^ 2 := by
  by_cases hk : k = 0
  · right
    subst k
    rw [S_zero b hb, Complex.norm_natCast]
  · left
    rw [S_ne_zero b hb k hk]
    norm_num

/-- То же в форме `Complex.normSq` (квадрат модуля). -/
theorem S_normSq {P : ℕ} [Fact P.Prime] (b : ZMod P)
    (hb : orderOf b = P - 1) (k : ZMod P) :
    Complex.normSq (S P b k) = 1 ∨ Complex.normSq (S P b k) = ((P - 1 : ℕ) : ℝ) ^ 2 := by
  have h := S_abs_sq b hb k
  simpa [Complex.normSq_eq_norm_sq] using h

end PhaseSequence
