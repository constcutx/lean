/-
# wn_ensemble.lean — ENSEMBLE-LEAN: точное ансамблевое тождество дисперсии спектра

Проект WMW; план LEANIFY §41 (агент A4 LFSR-WNW). Namespace `WnEnsemble`.
Источники: `ath/research/wnw_ensemble_stats.py` (E4), `wnw_ensemble_stats_report.md`,
`wnw_spectra_report.md` (модель: окно `w = 2x/(N−1) − 1`, `x` — равномерная
случайная перестановка `0..N−1`), `vis9_report.md` (`E|X_k|² = σ²N²/(N−1)`).

## Модель и точное тождество

Значения окна: `val N a = 2a/(N−1) − 1`, `a ∈ {0,…,N−1}`; окно-перестановка
`σ ∈ S_N`: `w_n = val N (σ n)`; спектр `X_k = Σ_{n<N} val(σ n)·ω^{k·n}`
(«плюсовая» конвенция; модули не зависят от знака в показателе).
Дисперсия значений: `σ² = (N+1)/(3(N−1))` (точное среднее квадратов `val`).

**Точное ансамблевое тождество** (E4, формула (1) отчёта):

    (1/N!)·Σ_{σ∈S_N} |X_k(σ)|² = N²σ²/(N−1),        k mod N ≠ 0,

эквивалентно `E|X_k|²/(Nσ²) = N/(N−1)`. Отклонение от `Nσ²` — ровно `1/(N−1)`:
1.59% при N = 64 и 0.20% при N = 512 (сходимость детерминированная: следствие
Парсеваля, а не статистики; ср. отчёт E4, вывод 1).

## Схема доказательства (элементарно, без теории вероятностей)

Среднее по всем `N!` перестановкам — детерминированная величина. Промежуточные
моменты окна: `E[val_i] = 0`, `E[val_i²] = σ²`, `E[val_i·val_j] = −σ²/(N−1)`
(i ≠ j), откуда

    E|X_k|² = Nσ² + (−σ²/(N−1))·Σ_{i≠j} ω^{k(i−j)},   Σ_{i≠j} ω^{k(i−j)} = −N.

Формально (без measure theory): суммы по `Equiv.Perm (Fin N)`; переиндексация
`σ ↦ σ*τ` (`Equiv.sum_comp (Equiv.mulRight τ)`) даёт независимость от позиции;
средние квадратов — через `Σa`, `Σa²`. Комплексная часть: `|X|² = conj X·X`,
`conj (ω^m) = ω^{(N−1)m}` при `ω^N = 1`.

## Что доказано (0 sorry, без axiom / native_decide / unsafe)

* `sum_val`, `sum_val_sq` — суммы `val`/`val²` по значениям (`0` и `Nσ²`);
* `sum_perm_val_sq`   : `Σ_σ val(σ i)² = N!·σ²`;
* `sum_perm_val_mul`  : `Σ_σ val(σ i)val(σ j) = −N!σ²/(N−1)`   (i ≠ j);
* `offdiag_omega_sum` : `Σ_i Σ_{j≠i} ω^{k((N−1)i+j)} = −N`      (ω^k ≠ 1);
* ⭐ `sum_normSq_spec` : `Σ_σ |X_k(σ)|² = N!·N²σ²/(N−1)`;
* ⭐ `ensemble_spectrum_identity` : `(1/N!)·Σ_σ |X_k(σ)|² = N²σ²/(N−1)`;
* `ensemble_ratio` : `E|X_k|²/(Nσ²) = N/(N−1)`;
* витрины `ensemble_N4` (ω = I, точное значение 80/27) и `ensemble_N8`
  (ω = exp(2πi/8), точное значение 192/49).

Конвенция знака: при «минусовой» конвенции `X_k = Σ w_n ω^{−kn}` (numpy) модули
те же (сопряжение всего спектра), тождество не меняется.
-/

import Mathlib

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate

namespace WnEnsemble

set_option maxHeartbeats 4000000

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ МОДЕЛИ
-- ============================================================

/-- Значение нормированного окна на «позиции значения» `a`:
`val N a = 2a/(N−1) − 1` (модель E4: значения — перестановка `0..N−1`). -/
def val (N : ℕ) (a : ℕ) : ℝ := 2 * (a : ℝ) / ((N : ℝ) - 1) - 1

/-- Ансамблевая дисперсия значений окна: `σ² = (N+1)/(3(N−1))`
(точное среднее квадратов `val` по значениям `0..N−1`, см. `sum_val_sq`). -/
def sig2 (N : ℕ) : ℝ := ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1))

/-- Спектр окна-перестановки `σ` в бине `k`: `X_k = Σ_n val(σ n)·ω^{k·n}`. -/
def spec (N : ℕ) (ω : ℂ) (σ : Equiv.Perm (Fin N)) (k : ℕ) : ℂ :=
  ∑ n : Fin N, ((val N (σ n : ℕ) : ℝ) : ℂ) * ω ^ (k * (n : ℕ))

-- ============================================================
-- §2. ВСПОМОГАТЕЛЬНАЯ АРИФМЕТИКА
-- ============================================================

lemma sub_one_ne_zero {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) - 1 ≠ 0 := by
  have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  linarith

lemma N_ne_zero_real {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) ≠ 0 := by
  have h : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact ne_of_gt h

/-- `2·Σ_{a<N} a = N(N−1)`. -/
lemma two_mul_sum_range (N : ℕ) :
    2 * (∑ a ∈ Finset.range N, (a : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [ih]

/-- `6·Σ_{a<N} a² = N(N−1)(2N−1)`. -/
lemma six_mul_sum_range_sq (N : ℕ) :
    6 * (∑ a ∈ Finset.range N, (a : ℝ) ^ 2)
      = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [ih]

/-- Сумма значений окна по всем значениям равна нулю (окно центрировано). -/
lemma sum_val (N : ℕ) (hN : 2 ≤ N) : (∑ a : Fin N, val N (a : ℕ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => val N a) N]
  have hsum2 : (∑ a ∈ Finset.range N, 2 * (a : ℝ) / ((N : ℝ) - 1)) = (N : ℝ) := by
    rw [← Finset.sum_div]
    have h2 : (∑ a ∈ Finset.range N, 2 * (a : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
      rw [← Finset.mul_sum]
      exact two_mul_sum_range N
    rw [h2, mul_comm (N : ℝ) ((N : ℝ) - 1),
      mul_div_cancel_left₀ (N : ℝ) (sub_one_ne_zero hN)]
  have hsum1 : (∑ _a ∈ Finset.range N, (1 : ℝ)) = (N : ℝ) := by simp
  unfold val
  rw [Finset.sum_sub_distrib, hsum2, hsum1, sub_self]

/-- Среднее квадратов значений окна: `Σ_a val² = N·σ²`. -/
lemma sum_val_sq_range (N : ℕ) (hN : 2 ≤ N) :
    (∑ a ∈ Finset.range N, (val N a) ^ 2) = (N : ℝ) * sig2 N := by
  have hm : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
  have h1 := two_mul_sum_range N
  have h2 := six_mul_sum_range_sq N
  have hpt : ∀ a : ℕ,
      (val N a) ^ 2 = 4 * (a : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2
        - 4 * (a : ℝ) / ((N : ℝ) - 1) + 1 := by
    intro a
    unfold val
    field_simp
    ring
  calc (∑ a ∈ Finset.range N, (val N a) ^ 2)
      = ∑ a ∈ Finset.range N, (4 * (a : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2
          - 4 * (a : ℝ) / ((N : ℝ) - 1) + 1) :=
        Finset.sum_congr rfl (fun a _ => hpt a)
    _ = 4 * (∑ a ∈ Finset.range N, (a : ℝ) ^ 2) / ((N : ℝ) - 1) ^ 2
          - 4 * (∑ a ∈ Finset.range N, (a : ℝ)) / ((N : ℝ) - 1) + (N : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
    _ = (N : ℝ) * sig2 N := by
        have h1' : (∑ a ∈ Finset.range N, (a : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
          linarith [h1]
        have h2' : (∑ a ∈ Finset.range N, (a : ℝ) ^ 2)
            = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
          linarith [h2]
        rw [h1', h2']
        unfold sig2
        field_simp
        ring

/-- Среднее квадратов значений окна по `Fin N`: `Σ_a val² = N·σ²`. -/
lemma sum_val_sq (N : ℕ) (hN : 2 ≤ N) :
    (∑ a : Fin N, (val N (a : ℕ)) ^ 2) = (N : ℝ) * sig2 N := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (val N a) ^ 2) N]
  exact sum_val_sq_range N hN

/-- Диагональный характер `ω^{k((N−1)i+i)} = ω^{kN·i} = 1`. -/
lemma pow_diag_eq_one (N : ℕ) (hN : 1 ≤ N) (ω : ℂ) (hω : ω ^ N = 1) (k i : ℕ) :
    ω ^ (k * ((N - 1) * i + i)) = 1 := by
  have h : (N - 1) * i + i = N * i := by
    calc (N - 1) * i + i = (N - 1) * i + 1 * i := by rw [Nat.one_mul]
      _ = ((N - 1) + 1) * i := (Nat.add_mul (N - 1) 1 i).symm
      _ = N * i := by rw [Nat.sub_add_cancel hN]
  have hkN : ω ^ (k * N) = 1 := by rw [mul_comm k N, pow_mul, hω, one_pow]
  rw [h, ← Nat.mul_assoc, pow_mul, hkN, one_pow]

-- ============================================================
-- §3. СУММЫ ПО ПЕРЕСТАНОВКАМ (СРЕДНИЕ МОМЕНТЫ ОКНА)
-- ============================================================

/-- Переиндексация `σ ↦ σ*τ`: сумма `Σ_σ f(σ (τ a))` не зависит от `τ`. -/
lemma sum_perm_apply_comp (N : ℕ) (f : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) (a : Fin N) :
    (∑ σ : Equiv.Perm (Fin N), f (σ (τ a))) = ∑ σ : Equiv.Perm (Fin N), f (σ a) := by
  have h : (∑ σ : Equiv.Perm (Fin N), f (σ (τ a)))
      = ∑ σ : Equiv.Perm (Fin N), f ((σ * τ) a) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [Equiv.Perm.mul_apply]
  rw [h]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (σ a))

/-- Сумма `Σ_σ f(σ a)` одинакова для всех позиций `a` (действие `S_N`
транзитивно; формально — `τ = swap a b`). -/
lemma sum_perm_apply_eq (N : ℕ) (f : Fin N → ℝ) (a b : Fin N) :
    (∑ σ : Equiv.Perm (Fin N), f (σ a)) = ∑ σ : Equiv.Perm (Fin N), f (σ b) := by
  have h := sum_perm_apply_comp N f (Equiv.swap a b) a
  rw [Equiv.swap_apply_left] at h
  exact h.symm

/-- Парная переиндексация: `Σ_σ f(σ (τ a))·f(σ (τ b)) = Σ_σ f(σ a)·f(σ b)`. -/
lemma sum_perm_pair_comp (N : ℕ) (f : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) (a b : Fin N) :
    (∑ σ : Equiv.Perm (Fin N), f (σ (τ a)) * f (σ (τ b)))
      = ∑ σ : Equiv.Perm (Fin N), f (σ a) * f (σ b) := by
  have h : (∑ σ : Equiv.Perm (Fin N), f (σ (τ a)) * f (σ (τ b)))
      = ∑ σ : Equiv.Perm (Fin N), f ((σ * τ) a) * f ((σ * τ) b) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [h]
  exact Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ : Equiv.Perm (Fin N) => f (σ a) * f (σ b))

/-- `P(i,j) = Σ_σ f(σ i)f(σ j)` симметрична по `(i,j)`. -/
lemma sum_perm_pair_comm (N : ℕ) (f : Fin N → ℝ) (i j : Fin N) :
    (∑ σ : Equiv.Perm (Fin N), f (σ i) * f (σ j))
      = ∑ σ : Equiv.Perm (Fin N), f (σ j) * f (σ i) := by
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_comm]

/-- Замена второго индекса (`j → j'`) при фиксированном первом. -/
lemma sum_perm_pair_swap_right (N : ℕ) (f : Fin N → ℝ) (i j j' : Fin N)
    (hij : j ≠ i) (hij' : j' ≠ i) :
    (∑ σ : Equiv.Perm (Fin N), f (σ i) * f (σ j))
      = ∑ σ : Equiv.Perm (Fin N), f (σ i) * f (σ j') := by
  have h := sum_perm_pair_comp N f (Equiv.swap j j') i j
  rw [Equiv.swap_apply_of_ne_of_ne hij.symm hij'.symm, Equiv.swap_apply_left] at h
  exact h.symm

/-- Замена первого индекса (`i → i'`) при фиксированном втором. -/
lemma sum_perm_pair_swap_left (N : ℕ) (f : Fin N → ℝ) (i i' j : Fin N)
    (hji : j ≠ i) (hji' : j ≠ i') :
    (∑ σ : Equiv.Perm (Fin N), f (σ i) * f (σ j))
      = ∑ σ : Equiv.Perm (Fin N), f (σ i') * f (σ j) := by
  have h := sum_perm_pair_comp N f (Equiv.swap i i') i j
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hji hji'] at h
  exact h.symm

/-- `P(i,j)` не зависит от пары `(i,j)`, `i ≠ j` (транзитивность на парах;
формально — цепочка транспозиций). -/
lemma sum_perm_pair_eq (N : ℕ) (f : Fin N → ℝ) {i j i' j' : Fin N}
    (hij : i ≠ j) (hij' : i' ≠ j') :
    (∑ σ : Equiv.Perm (Fin N), f (σ i) * f (σ j))
      = ∑ σ : Equiv.Perm (Fin N), f (σ i') * f (σ j') := by
  rcases eq_or_ne i i' with hii | hii'
  · rw [hii]
    exact sum_perm_pair_swap_right N f i' j j'
      (by intro h; exact hij (hii.trans h.symm)) hij'.symm
  · rcases eq_or_ne j i' with hji' | hji'
    · rw [hji']
      calc (∑ σ : Equiv.Perm (Fin N), f (σ i) * f (σ i'))
          = ∑ σ : Equiv.Perm (Fin N), f (σ i') * f (σ i) := sum_perm_pair_comm N f i i'
        _ = ∑ σ : Equiv.Perm (Fin N), f (σ i') * f (σ j') :=
            sum_perm_pair_swap_right N f i' i j' hii' hij'.symm
    · have h1 : (∑ σ : Equiv.Perm (Fin N), f (σ i) * f (σ j))
          = ∑ σ : Equiv.Perm (Fin N), f (σ i') * f (σ j) :=
        sum_perm_pair_swap_left N f i i' j hij.symm hji'
      have h2 : (∑ σ : Equiv.Perm (Fin N), f (σ i') * f (σ j))
          = ∑ σ : Equiv.Perm (Fin N), f (σ i') * f (σ j') :=
        sum_perm_pair_swap_right N f i' j j' hji' hij'.symm
      exact h1.trans h2

/-- **Средний квадрат**: `Σ_σ val(σ i)² = N!·σ²` — не зависит от позиции `i`. -/
theorem sum_perm_val_sq (N : ℕ) (hN : 2 ≤ N) (i : Fin N) :
    (∑ σ : Equiv.Perm (Fin N), (val N (σ i : ℕ)) ^ 2) = (N.factorial : ℝ) * sig2 N := by
  have hconst : ∀ i' : Fin N,
      (∑ σ : Equiv.Perm (Fin N), (val N (σ i' : ℕ)) ^ 2)
        = ∑ σ : Equiv.Perm (Fin N), (val N (σ i : ℕ)) ^ 2 :=
    fun i' => sum_perm_apply_eq N (fun a : Fin N => (val N (a : ℕ)) ^ 2) i' i
  have hN0 : (N : ℝ) ≠ 0 := N_ne_zero_real hN
  have htotal1 : (∑ σ : Equiv.Perm (Fin N), ∑ i' : Fin N, (val N (σ i' : ℕ)) ^ 2)
      = ∑ i' : Fin N, ∑ σ : Equiv.Perm (Fin N), (val N (σ i' : ℕ)) ^ 2 :=
    Finset.sum_comm
  have htotal2 : (∑ i' : Fin N, ∑ σ : Equiv.Perm (Fin N), (val N (σ i' : ℕ)) ^ 2)
      = (N : ℝ) * (∑ σ : Equiv.Perm (Fin N), (val N (σ i : ℕ)) ^ 2) := by
    calc (∑ i' : Fin N, ∑ σ : Equiv.Perm (Fin N), (val N (σ i' : ℕ)) ^ 2)
        = ∑ _i' : Fin N, (∑ σ : Equiv.Perm (Fin N), (val N (σ i : ℕ)) ^ 2) :=
          Finset.sum_congr rfl (fun i' _ => hconst i')
      _ = (N : ℝ) * (∑ σ : Equiv.Perm (Fin N), (val N (σ i : ℕ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htotal3 : (∑ σ : Equiv.Perm (Fin N), ∑ i' : Fin N, (val N (σ i' : ℕ)) ^ 2)
      = (N.factorial : ℝ) * ((N : ℝ) * sig2 N) := by
    calc (∑ σ : Equiv.Perm (Fin N), ∑ i' : Fin N, (val N (σ i' : ℕ)) ^ 2)
        = ∑ _σ : Equiv.Perm (Fin N), (∑ a : Fin N, (val N (a : ℕ)) ^ 2) :=
          Finset.sum_congr rfl
            (fun σ _ => Equiv.sum_comp σ (fun a : Fin N => (val N (a : ℕ)) ^ 2))
      _ = (N.factorial : ℝ) * ((N : ℝ) * sig2 N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, sum_val_sq N hN]
  have hEq : (N : ℝ) * (∑ σ : Equiv.Perm (Fin N), (val N (σ i : ℕ)) ^ 2)
      = (N : ℝ) * ((N.factorial : ℝ) * sig2 N) := by
    rw [← htotal2, ← htotal1, htotal3]
    ring
  exact mul_left_cancel₀ hN0 hEq

/-- **Средний смешанный момент**: `Σ_σ val(σ i)·val(σ j) = −N!σ²/(N−1)` (i ≠ j). -/
theorem sum_perm_val_mul (N : ℕ) (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    (∑ σ : Equiv.Perm (Fin N), val N (σ i : ℕ) * val N (σ j : ℕ))
      = (-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) := by
  set P : ℝ := ∑ σ : Equiv.Perm (Fin N), val N (σ i : ℕ) * val N (σ j : ℕ) with hP
  have hconst : ∀ i' j' : Fin N, i' ≠ j' →
      (∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ j' : ℕ)) = P := by
    intro i' j' h
    rw [hP]
    exact sum_perm_pair_eq N (fun a : Fin N => val N (a : ℕ)) h hij
  have hN0 : (N : ℝ) ≠ 0 := N_ne_zero_real hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
  -- полный квадрат: Σ_σ (Σ_i val(σ i))² = 0 (сумма любого окна равна нулю)
  have hcross : (∑ σ : Equiv.Perm (Fin N), (∑ i' : Fin N, val N (σ i' : ℕ)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    rw [Equiv.sum_comp σ (fun a : Fin N => val N (a : ℕ)), sum_val N hN]
    ring
  -- T = Σ_i Σ_j Σ_σ val(σ i)val(σ j) = 0 (перестановка сумм)
  have hT0 : (∑ i' : Fin N, ∑ j' : Fin N, ∑ σ : Equiv.Perm (Fin N),
        val N (σ i' : ℕ) * val N (σ j' : ℕ)) = 0 := by
    have hswap1 : (∑ i' : Fin N, ∑ j' : Fin N, ∑ σ : Equiv.Perm (Fin N),
          val N (σ i' : ℕ) * val N (σ j' : ℕ))
        = ∑ σ : Equiv.Perm (Fin N), ∑ i' : Fin N, ∑ j' : Fin N,
            val N (σ i' : ℕ) * val N (σ j' : ℕ) := by
      calc (∑ i' : Fin N, ∑ j' : Fin N, ∑ σ : Equiv.Perm (Fin N),
              val N (σ i' : ℕ) * val N (σ j' : ℕ))
          = ∑ i' : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ j' : Fin N,
              val N (σ i' : ℕ) * val N (σ j' : ℕ) :=
            Finset.sum_congr rfl (fun i' _ => Finset.sum_comm)
        _ = ∑ σ : Equiv.Perm (Fin N), ∑ i' : Fin N, ∑ j' : Fin N,
              val N (σ i' : ℕ) * val N (σ j' : ℕ) := Finset.sum_comm
    rw [hswap1]
    calc (∑ σ : Equiv.Perm (Fin N), ∑ i' : Fin N, ∑ j' : Fin N,
            val N (σ i' : ℕ) * val N (σ j' : ℕ))
        = ∑ σ : Equiv.Perm (Fin N), (∑ i' : Fin N, val N (σ i' : ℕ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [sq, Finset.sum_mul_sum]
      _ = 0 := hcross
  -- T = Σ_i (P(i,i) + (N−1)·P) — разложение по диагонали
  have hsplit : ∀ i' : Fin N,
      (∑ j' : Fin N, (∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ j' : ℕ)))
        = (∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ i' : ℕ))
          + ((N : ℝ) - 1) * P := by
    intro i'
    rw [← Finset.add_sum_erase Finset.univ
      (fun j' : Fin N => ∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ j' : ℕ))
      (Finset.mem_univ i')]
    congr 1
    calc (∑ j' ∈ Finset.univ.erase i',
            ∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ j' : ℕ))
        = ∑ _j' ∈ Finset.univ.erase i', P :=
          Finset.sum_congr rfl
            (fun j' hj' => hconst i' j' (Finset.mem_erase.mp hj').1.symm)
      _ = ((N : ℝ) - 1) * P := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i'),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          simpa using Nat.cast_sub (show 1 ≤ N by omega)
  have hT1 : (∑ i' : Fin N, ∑ j' : Fin N, ∑ σ : Equiv.Perm (Fin N),
        val N (σ i' : ℕ) * val N (σ j' : ℕ))
      = (N : ℝ) * ((N.factorial : ℝ) * sig2 N) + (N : ℝ) * ((N : ℝ) - 1) * P := by
    calc (∑ i' : Fin N, ∑ j' : Fin N, ∑ σ : Equiv.Perm (Fin N),
            val N (σ i' : ℕ) * val N (σ j' : ℕ))
        = ∑ i' : Fin N, ((∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ i' : ℕ))
            + ((N : ℝ) - 1) * P) := Finset.sum_congr rfl (fun i' _ => hsplit i')
      _ = (∑ i' : Fin N, ∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ i' : ℕ))
            + (N : ℝ) * ((N : ℝ) - 1) * P := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
      _ = (N : ℝ) * ((N.factorial : ℝ) * sig2 N) + (N : ℝ) * ((N : ℝ) - 1) * P := by
          congr 1
          calc (∑ i' : Fin N, ∑ σ : Equiv.Perm (Fin N), val N (σ i' : ℕ) * val N (σ i' : ℕ))
              = ∑ _i' : Fin N, (N.factorial : ℝ) * sig2 N :=
                Finset.sum_congr rfl
                  (fun i' _ => by simpa [pow_two] using sum_perm_val_sq N hN i')
            _ = (N : ℝ) * ((N.factorial : ℝ) * sig2 N) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmain : (N : ℝ) * ((N.factorial : ℝ) * sig2 N)
      + (N : ℝ) * ((N : ℝ) - 1) * P = 0 := by
    rw [← hT1, hT0]
  have hres : (N : ℝ) * (((N : ℝ) - 1) * P) = (N : ℝ) * (-((N.factorial : ℝ) * sig2 N)) := by
    nlinarith [hmain]
  have hP2 : ((N : ℝ) - 1) * P = -((N.factorial : ℝ) * sig2 N) :=
    mul_left_cancel₀ hN0 hres
  have hP3 : P * ((N : ℝ) - 1) = -((N.factorial : ℝ) * sig2 N) := by
    rw [mul_comm]
    exact hP2
  rw [eq_div_iff hN1]
  exact hP3

-- ============================================================
-- §4. КОМПЛЕКСНАЯ ЧАСТЬ: |X_k|² И ХАРАКТЕРНАЯ СУММА
-- ============================================================

lemma pow_eq_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) :
    a = 1 := by
  have h1 : a ^ n = (1 : ℝ) ^ n := by rw [h, one_pow]
  exact (pow_left_inj₀ (a := a) (b := 1) ha zero_le_one hn).mp h1

/-- `‖ω‖ = 1` для корня из единицы. -/
lemma norm_eq_one_of_pow_eq_one {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) :
    ‖ω‖ = 1 := by
  have h1 : ‖ω‖ ^ N = 1 := by rw [← norm_pow, h, norm_one]
  exact pow_eq_one_of_nonneg (norm_nonneg ω) (Nat.pos_iff_ne_zero.mp hN) h1

/-- `conj ω = ω⁻¹` для корня из единицы (`ω^N = 1`, `N > 0`). -/
lemma conj_eq_inv_of_pow_eq_one {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) :
    conj ω = ω⁻¹ := by
  have hnorm : Complex.normSq ω = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_eq_one_of_pow_eq_one hN h]
    norm_num
  have hmul : conj ω * ω = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_left hmul

lemma pow_sub_one_eq_inv {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) :
    ω ^ (N - 1) = ω⁻¹ := by
  have h1 : ω * ω ^ (N - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ N by omega), h]
  exact eq_inv_of_mul_eq_one_right h1

/-- `conj ω = ω^{N−1}` для корня из единицы (унитарность). -/
lemma conj_eq_pow_sub_one {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) :
    conj ω = ω ^ (N - 1) :=
  (conj_eq_inv_of_pow_eq_one hN h).trans (pow_sub_one_eq_inv hN h).symm

/-- **Разложение `|X_k|²`**: `conj X·X = Σ_{i,j} w_i w_j·ω^{k((N−1)i+j)}`
(из `conj (ω^{ki}) = ω^{(N−1)ki}`). -/
lemma normSq_spec_cast (N : ℕ) (hN : 0 < N) (ω : ℂ) (hω : ω ^ N = 1)
    (σ : Equiv.Perm (Fin N)) (k : ℕ) :
    ((Complex.normSq (spec N ω σ k) : ℝ) : ℂ)
      = ∑ i : Fin N, ∑ j : Fin N,
          ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
            * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := by
  rw [Complex.normSq_eq_conj_mul_self]
  have hconj : conj (spec N ω σ k)
      = ∑ i : Fin N, ((val N (σ i : ℕ) : ℝ) : ℂ)
          * ω ^ ((N - 1) * (k * (i : ℕ))) := by
    unfold spec
    rw [map_sum (starRingEnd ℂ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, map_pow (starRingEnd ℂ),
      conj_eq_pow_sub_one hN hω, ← pow_mul]
  rw [hconj]
  unfold spec
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hexp : (N - 1) * (k * (i : ℕ)) + k * (j : ℕ)
      = k * ((N - 1) * (i : ℕ) + (j : ℕ)) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (N - 1) k, Nat.mul_assoc]
  rw [show ((val N (σ i : ℕ) : ℝ) : ℂ) * ω ^ ((N - 1) * (k * (i : ℕ)))
        * (((val N (σ j : ℕ) : ℝ) : ℂ) * ω ^ (k * (j : ℕ)))
      = (((val N (σ i : ℕ) : ℝ) : ℂ) * ((val N (σ j : ℕ) : ℝ) : ℂ))
        * (ω ^ ((N - 1) * (k * (i : ℕ))) * ω ^ (k * (j : ℕ))) by ring,
    ← Complex.ofReal_mul, ← pow_add, hexp]

/-- **Характерная сумма по недиагональным парам**:
`Σ_i Σ_{j≠i} ω^{k((N−1)i+j)} = −N` при `ω^N = 1`, `ω^k ≠ 1`. -/
lemma offdiag_omega_sum (N : ℕ) (hN : 2 ≤ N) (ω : ℂ) (hω : ω ^ N = 1) (k : ℕ)
    (hk : ω ^ k ≠ 1) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))) = -(N : ℂ) := by
  have hfull : ∀ i : Fin N,
      (∑ j : Fin N, ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))) = 0 := by
    intro i
    have hgeom : (∑ j : Fin N, (ω ^ k) ^ (j : ℕ)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hpow : (ω ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm k N, pow_mul, hω, one_pow]
      rw [geom_sum_eq hk, hpow, sub_self, zero_div]
    calc (∑ j : Fin N, ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
        = ∑ j : Fin N, ω ^ (k * ((N - 1) * (i : ℕ))) * (ω ^ k) ^ (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← pow_mul, ← pow_add, Nat.mul_add]
      _ = ω ^ (k * ((N - 1) * (i : ℕ))) * (∑ j : Fin N, (ω ^ k) ^ (j : ℕ)) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hgeom, mul_zero]
  calc (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
      = ∑ i : Fin N, ((∑ j : Fin N, ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
          - ω ^ (k * ((N - 1) * (i : ℕ) + (i : ℕ)))) := by
        apply Finset.sum_congr rfl
        intro i _
        have h := Finset.sum_erase_add Finset.univ
          (fun j : Fin N => ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))) (Finset.mem_univ i)
        exact eq_sub_iff_add_eq.mpr h
    _ = ∑ _i : Fin N, (-1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hfull i, pow_diag_eq_one N (by omega : 1 ≤ N) ω hω k (i : ℕ)]
        ring
    _ = -(N : ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

-- ============================================================
-- §5. ГЛАВНАЯ СБОРКА
-- ============================================================

/-- ⭐ **Сумма по ансамблю**: `Σ_{σ∈S_N} |X_k(σ)|² = N!·N²σ²/(N−1)` (k ≠ 0 mod N). -/
theorem sum_normSq_spec (N : ℕ) (hN : 2 ≤ N) (ω : ℂ) (hω : ω ^ N = 1)
    (k : ℕ) (hk : ω ^ k ≠ 1) :
    (∑ σ : Equiv.Perm (Fin N), Complex.normSq (spec N ω σ k))
      = (N.factorial : ℝ) * (((N : ℝ) ^ 2 * sig2 N) / ((N : ℝ) - 1)) := by
  have hN1 : 0 < N := by omega
  set W : Fin N → Fin N → ℝ :=
    fun i j => ∑ σ : Equiv.Perm (Fin N), val N (σ i : ℕ) * val N (σ j : ℕ) with hWdef
  have hWself : ∀ i : Fin N, W i i = (N.factorial : ℝ) * sig2 N := by
    intro i
    simp only [hWdef]
    simpa [pow_two] using sum_perm_val_sq N hN i
  have hWoff : ∀ i j : Fin N, i ≠ j →
      W i j = (-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) := by
    intro i j hij
    simp only [hWdef]
    exact sum_perm_val_mul N hN hij
  -- (i) разложение норм и обмен сумм σ ↔ (i,j)
  have hkey1 : (∑ σ : Equiv.Perm (Fin N), ((Complex.normSq (spec N ω σ k) : ℝ) : ℂ))
      = ∑ i : Fin N, ∑ j : Fin N, ((W i j : ℝ) : ℂ)
          * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := by
    have hG : (∑ σ : Equiv.Perm (Fin N), ((Complex.normSq (spec N ω σ k) : ℝ) : ℂ))
        = ∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, ∑ j : Fin N,
            ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
              * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) :=
      Finset.sum_congr rfl (fun σ _ => normSq_spec_cast N hN1 ω hω σ k)
    have hswap : (∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, ∑ j : Fin N,
          ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
            * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
        = ∑ i : Fin N, ∑ j : Fin N, ∑ σ : Equiv.Perm (Fin N),
            ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
              * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := by
      calc (∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, ∑ j : Fin N,
              ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
                * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
          = ∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N,
              ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
                * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ σ : Equiv.Perm (Fin N),
              ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
                * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
    have hfac : (∑ i : Fin N, ∑ j : Fin N, ∑ σ : Equiv.Perm (Fin N),
          ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ)
            * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
        = ∑ i : Fin N, ∑ j : Fin N,
            (∑ σ : Equiv.Perm (Fin N), ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ))
              * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.sum_mul Finset.univ
        (fun σ : Equiv.Perm (Fin N) =>
          ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ))
        (ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))).symm
    have hW : (∑ i : Fin N, ∑ j : Fin N,
          (∑ σ : Equiv.Perm (Fin N), ((val N (σ i : ℕ) * val N (σ j : ℕ) : ℝ) : ℂ))
            * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
        = ∑ i : Fin N, ∑ j : Fin N, ((W i j : ℝ) : ℂ)
            * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [← Complex.ofReal_sum]
    exact hG.trans (hswap.trans (hfac.trans hW))
  -- (ii) разложение по диагонали и недиагонали
  have hdiag : (∑ i : Fin N, ∑ j : Fin N, ((W i j : ℝ) : ℂ)
        * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
      = ∑ i : Fin N, ((((N.factorial : ℝ) * sig2 N : ℝ) : ℂ)
          + ∑ j ∈ Finset.univ.erase i,
              (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
                * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin N => ((W i j : ℝ) : ℂ)
        * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))) (Finset.mem_univ i)]
    have hdiagterm : ((W i i : ℝ) : ℂ) * ω ^ (k * ((N - 1) * (i : ℕ) + (i : ℕ)))
        = (((N.factorial : ℝ) * sig2 N : ℝ) : ℂ) := by
      rw [pow_diag_eq_one N (show 1 ≤ N by omega) ω hω k (i : ℕ), mul_one, hWself i]
    have hoffterm : (∑ j ∈ Finset.univ.erase i, ((W i j : ℝ) : ℂ)
          * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
        = ∑ j ∈ Finset.univ.erase i,
            (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
              * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) :=
      Finset.sum_congr rfl
        (fun j hj => by rw [hWoff i j (Finset.mem_erase.mp hj).1.symm])
    rw [hdiagterm, hoffterm]
  have hvalue : (∑ i : Fin N, ((((N.factorial : ℝ) * sig2 N : ℝ) : ℂ)
          + ∑ j ∈ Finset.univ.erase i,
              (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
                * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))))
      = ((((N.factorial : ℝ) * (((N : ℝ) ^ 2 * sig2 N) / ((N : ℝ) - 1)) : ℝ)) : ℂ) := by
    have hoff := offdiag_omega_sum N hN ω hω k hk
    have hcard : (Fintype.card (Fin N) : ℂ) = (N : ℂ) := by rw [Fintype.card_fin]
    have hm : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
    have harith : (N : ℝ) * ((N.factorial : ℝ) * sig2 N)
        + ((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1)) * (-(N : ℝ))
        = (N.factorial : ℝ) * (((N : ℝ) ^ 2 * sig2 N) / ((N : ℝ) - 1)) := by
      field_simp
      ring
    have hcast : ((N : ℂ)) * (((N.factorial : ℝ) * sig2 N : ℝ) : ℂ)
          + (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ) * (-(N : ℂ))
        = (((N : ℝ) * ((N.factorial : ℝ) * sig2 N)
            + ((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1)) * (-(N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    calc (∑ i : Fin N, ((((N.factorial : ℝ) * sig2 N : ℝ) : ℂ)
            + ∑ j ∈ Finset.univ.erase i,
                (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
                  * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))))
        = (∑ _i : Fin N, (((N.factorial : ℝ) * sig2 N : ℝ) : ℂ))
            + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
                (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
                  * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))) := by
          rw [Finset.sum_add_distrib]
      _ = (N : ℂ) * (((N.factorial : ℝ) * sig2 N : ℝ) : ℂ)
            + (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
                * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
                    ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))) := by
          have hfirst : (∑ _i : Fin N, (((N.factorial : ℝ) * sig2 N : ℝ) : ℂ))
              = (N : ℂ) * (((N.factorial : ℝ) * sig2 N : ℝ) : ℂ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsecond : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
                (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
                  * ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ))))
              = (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ)
                  * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
                      ω ^ (k * ((N - 1) * (i : ℕ) + (j : ℕ)))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
          rw [hfirst, hsecond]
      _ = (N : ℂ) * (((N.factorial : ℝ) * sig2 N : ℝ) : ℂ)
            + (((-((N.factorial : ℝ) * sig2 N)) / ((N : ℝ) - 1) : ℝ) : ℂ) * (-(N : ℂ)) := by
          rw [hoff]
      _ = ((((N.factorial : ℝ) * (((N : ℝ) ^ 2 * sig2 N) / ((N : ℝ) - 1)) : ℝ)) : ℂ) := by
          rw [hcast]
          exact congrArg (fun x : ℝ => (x : ℂ)) harith
  -- (iii) итог по ℝ
  have hcastsum : (((∑ σ : Equiv.Perm (Fin N), Complex.normSq (spec N ω σ k)) : ℝ) : ℂ)
      = ((((N.factorial : ℝ) * (((N : ℝ) ^ 2 * sig2 N) / ((N : ℝ) - 1)) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact hkey1.trans (hdiag.trans hvalue)
  exact Complex.ofReal_injective hcastsum

/-- ⭐ **ТОЧНОЕ АНСАМБЛЕВОЕ ТОЖДЕСТВО** (LEANIFY §41): для равномерной случайной
перестановки `σ ∈ S_N` при `k ≢ 0 (mod N)`
        `E|X_k|² = N²σ²/(N−1)`,   `σ² = (N+1)/(3(N−1))`.
Среднее — по всем `N!` перестановкам (детерминированное; эквивалент ожиданию). -/
theorem ensemble_spectrum_identity (N : ℕ) (hN : 2 ≤ N) (ω : ℂ) (hω : ω ^ N = 1)
    (k : ℕ) (hk : ω ^ k ≠ 1) :
    (N.factorial : ℝ)⁻¹ * (∑ σ : Equiv.Perm (Fin N), Complex.normSq (spec N ω σ k))
      = ((N : ℝ) ^ 2 * sig2 N) / ((N : ℝ) - 1) := by
  rw [sum_normSq_spec N hN ω hω k hk]
  have hF : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  rw [inv_mul_cancel_left₀ hF]

/-- Эквивалентная форма отношения: `E|X_k|²/(Nσ²) = N/(N−1)`.
Отклонение от `Nσ²` равно `1/(N−1)` (детерминированная сходимость:
1.59% при N = 64, 0.20% при N = 512). -/
theorem ensemble_ratio (N : ℕ) (hN : 2 ≤ N) (ω : ℂ) (hω : ω ^ N = 1)
    (k : ℕ) (hk : ω ^ k ≠ 1) :
    (N.factorial : ℝ)⁻¹ * (∑ σ : Equiv.Perm (Fin N), Complex.normSq (spec N ω σ k))
        / ((N : ℝ) * sig2 N) = (N : ℝ) / ((N : ℝ) - 1) := by
  rw [ensemble_spectrum_identity N hN ω hω k hk]
  have hN0 : (N : ℝ) ≠ 0 := N_ne_zero_real hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
  have hs : sig2 N ≠ 0 := by
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 3 * ((N : ℝ) - 1) := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      nlinarith
    exact div_ne_zero (ne_of_gt h1) (ne_of_gt h2)
  field_simp

-- ============================================================
-- §6. ВИТРИНЫ: N = 4, 8 (точные значения)
-- ============================================================

/-- Витрина `N = 4`, `ω = I` (первообразный корень 4-й степени), `k = 1`:
точное среднее `= 16·(5/9)/3 = 80/27`. -/
theorem ensemble_N4 :
    (Nat.factorial 4 : ℝ)⁻¹
        * (∑ σ : Equiv.Perm (Fin 4), Complex.normSq (spec 4 Complex.I σ 1))
      = 80 / 27 := by
  have hω : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (Complex.I : ℂ) ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]
    norm_num
  have hζ : IsPrimitiveRoot (Complex.I : ℂ) 4 := Complex.isPrimitiveRoot_I
  have hk : (Complex.I : ℂ) ^ 1 ≠ 1 := by
    intro h
    have hdvd : (4 : ℕ) ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp h
    norm_num at hdvd
  rw [ensemble_spectrum_identity 4 (by norm_num) Complex.I hω 1 hk]
  norm_num [sig2]

/-- Витрина `N = 8`, `ω = exp(2πi/8)` (первообразный корень), `k = 1`:
точное среднее `= 64·(3/7)/7 = 192/49`. -/
theorem ensemble_N8 :
    (Nat.factorial 8 : ℝ)⁻¹ *
        (∑ σ : Equiv.Perm (Fin 8),
          Complex.normSq (spec 8 (Complex.exp (2 * Real.pi * Complex.I / 8)) σ 1))
      = 192 / 49 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 :=
    Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have hω : (Complex.exp (2 * Real.pi * Complex.I / 8)) ^ 8 = 1 := hζ.pow_eq_one
  have hk : (Complex.exp (2 * Real.pi * Complex.I / 8)) ^ 1 ≠ 1 := by
    intro h
    have hdvd : (8 : ℕ) ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp h
    norm_num at hdvd
  rw [ensemble_spectrum_identity 8 (by norm_num) _ hω 1 hk]
  norm_num [sig2]

end WnEnsemble

-- ядровой сертификат: зависимость ключевых теорем только от базовых аксиом
#print axioms WnEnsemble.sum_normSq_spec
#print axioms WnEnsemble.ensemble_spectrum_identity
#print axioms WnEnsemble.ensemble_N4
#print axioms WnEnsemble.ensemble_N8
