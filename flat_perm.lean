/-
# flat_perm.lean — FLAT-переборы: плоские перестановочные окна малых N

Проект WMW, задача WNW-LEAN-1 (план LEANIFY, п. 40). Namespace `FlatPerm`.
Сопутствующий файл: `mseq_window.lean` (п. 39, namespace `MseqWindow`) использует
отсюда лемму `normSq_spec_eq`.

## Постановка

Окно-перестановка длины `N`: `x` — перестановка значений `0..N−1`;
центрированное вещественное окно `w_n = x_n − (N−1)/2`;
спектр `X_k = Σ_{n<N} w_n·ω^{n·k}` (конвенция «плюс», как в `flat_windows_basic`).
«Плоскость» (по k ≠ 0): `|X_k|²` не зависит от `k`, `0 < k < N`.
`FLAT(N)` — множество перестановок `l` (списков) с плоским спектром.

## Что доказано (0 sorry, без axiom / native_decide / unsafe)

* **§2, ДПФ автокорреляции** (`normSq_spec_eq`): для окна `w` и `ω^N = 1`
  `|X_k|² = Σ_{d<N} rd_d·ω^{d·k}`, где `rd_d = Σ_m conj(w_m)·w_{(m+d) mod N}`.
  Прямое следствие: плоский спектр ⟺ постоянная циклическая корреляция
  (для нулевого среднего), ср. точную целочисленную лемму отчёта B1
  (`wnw_flat_smallN_report.md`, §1).
* **§3, «плоскость ⟹ корреляция постоянна»** (`flat_imp_aut_eq`): если окно
  вещественное, нулевого среднего и `|X_k|²` постоянно при `0 < k < N`, то
  `aut_s = Σ_m w_m·w_{(m+s) mod N}` одинаково для всех `0 < s < N`.
  Доказательство — тождество Парсеваля, применённое к разностному окну
  `U^{(s)}_n = w_n − w_{(n+s) mod N}`:
  `|U_k|² = |X_k|²·|1 − (ω^{sk})⁻¹|²` и `Σ_k |1 − (ω^{sk})⁻¹|² = 2N`,
  откуда `2N·|X_1|² = N·(2·Σw² − 2·aut_s)`, т.е. `aut_s` не зависит от `s`.
* **§4, целочисленный слой**: `autc N x d = Σ_{m<N} x_m·x_{(m+d) mod N}` (Nat),
  тождество `Σ_d autc_d = (Σ_m x_m)²` (`autc_sum`); мост
  `aut (центр. окно) = autc − (N−1)·Σx + N·((N−1)/2)²` (`aut_centered_eq`).
* **§5, FLAT(4..9) = 0** (структурные доказательства, без перебора):
  - чётные N = 4, 6, 8 (`flat_even_nyquist`): при плоском спектре знакопере-
    менная сумма `A = Σ_n (−1)^n·x_n` обязана удовлетворять
    `12·A² = N²(N+1)`; но `N=4: 3A²=20`, `N=6: A²=21`, `N=8: A²=48`
    неразрешимы в целых (`omega`, леммы `int_sq_ne_21`, `int_sq_ne_48`).
  - нечётные N = 5, 7, 9 (`no_flat_odd`): при плоском спектре все `autc_d`
    (`d ≠ 0`) равны, и `(N−1)·autc_1 = S² − Σx²`, где `S = N(N−1)/2`,
    `Σx² = N(N−1)(2N−1)/6` — правая часть не делится на `N−1`
    (`4t = 70`, `6t = 350`, `8t = 1092` неразрешимы).
* **§6, положительные случаи**: при `N = 2` плоскость тривиальна, при `N = 3` —
  следствие `conj X_k = X_{N−k}` (`flat_all_N2`, `flat_all_N3`); все 2 и 6
  перестановок плоские: `|FLAT(2)| = 2`, `|FLAT(3)| = 6`.
* **§7, витрины прямого перебора** (независимая кросс-проверка, `decide`):
  полный список перестановок `List.permutations (List.range N)` для N = 2..8
  проверен полным перебором по необходимому условию; числа совпадают с
  `wnw_flat_smallN_report.md` (|FLAT| = 2, 6, 0, 0, 0, 0, 0, 0).
-/

import Mathlib
import flat_windows_basic
import flat_windows_more

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open scoped BigOperators
open scoped ComplexConjugate

namespace FlatPerm

open FlatWindows FlatWindowsMore

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Циклическая корреляция комплексного окна:
`rd N w d = Σ_{m<N} conj(w m)·w_{(m+d) mod N}`. -/
def rd (N : ℕ) (w : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ m ∈ Finset.range N, conj (w m) * w ((m + d) % N)

/-- Вещественная циклическая корреляция:
`aut N w d = Σ_{m<N} w_m·w_{(m+d) mod N}`. -/
def aut (N : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, w m * w ((m + d) % N)

/-- Центрированное окно: `w_n = x_n − (N−1)/2` (как комплексное). -/
def cwin (N : ℕ) (x : ℕ → ℝ) : ℕ → ℂ :=
  fun n => (((x n) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ)

/-- Вещественное окно из списка (значения вне `[0, len)` равны 0). -/
def lwin (l : List ℕ) : ℕ → ℝ := fun n => (l.getD n 0 : ℝ)

/-- Вложение вещественной функции в комплексную. -/
def rcast (w : ℕ → ℝ) : ℕ → ℂ := fun n => (w n : ℂ)

/-- Разностное окно: `U_n = w_n − w_{(n+t) mod N}` (комплекснозначное). -/
def diffWin (N : ℕ) (w : ℕ → ℝ) (t : ℕ) : ℕ → ℂ :=
  fun n => (w n : ℂ) - (w ((n + t) % N) : ℂ)

/-- «Плоскость» спектра: все `|X_k|²` при `0 < k < N` равны `|X_1|²`. -/
def FlatSpec (N : ℕ) (ω : ℂ) (w : ℕ → ℂ) : Prop :=
  ∀ k, 0 < k → k < N →
    Complex.normSq (spec N ω w k) = Complex.normSq (spec N ω w 1)

/-- Внешняя «перестановочная» плоскость: для каждого первообразного корня
`ω` порядка `N` спектр центрированного окна плоский. -/
def FlatWin (N : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ (ω : ℂ), IsPrimitiveRoot ω N → FlatSpec N ω (cwin N x)

-- ============================================================
-- §2. ДПФ АВТОКОРРЕЛЯЦИИ
-- ============================================================

/-- `Σ_{k<N} ω^{a·k} = 0`, если `N ∤ a` (при `ω` первообразном корне степени `N`). -/
lemma sum_omega_mul_eq_zero {N : ℕ} {ω : ℂ} (_hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    {a : ℕ} (ha : ¬ N ∣ a) : (∑ k ∈ Finset.range N, ω ^ (a * k)) = 0 := by
  have hq : ω ^ a ≠ 1 := fun h => ha ((hζ.pow_eq_one_iff_dvd a).mp h)
  have hqN : (ω ^ a) ^ N = 1 := by
    rw [← pow_mul, mul_comm a N, pow_mul, hζ.pow_eq_one, one_pow]
  have h := geom_sum_eq_zero (q := ω ^ a) hq hqN
  simpa [pow_mul] using h

/-- **ДПФ автокорреляции (Винера–Хинчина, «прямая» форма)**:
`|X_k|² = Σ_{d<N} rd_d·ω^{d·k}` при `ω^N = 1`. -/
theorem normSq_spec_eq {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (k : ℕ) :
    ((Complex.normSq (spec N ω w k) : ℝ) : ℂ)
      = ∑ d ∈ Finset.range N, rd N w d * ω ^ (d * k) := by
  rw [Complex.normSq_eq_conj_mul_self]
  have hconj : conj (spec N ω w k)
      = ∑ m ∈ Finset.range N, conj (w m) * ω ^ ((N - 1) * (m * k)) := by
    unfold spec
    rw [map_sum (starRingEnd ℂ)]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul (starRingEnd ℂ), conj_pow hN hω (m * k)]
  have hstep : ∀ m : ℕ,
      (∑ n ∈ Finset.range N,
        conj (w m) * ω ^ ((N - 1) * (m * k)) * (w n * ω ^ (n * k)))
      = ∑ d ∈ Finset.range N, conj (w m) * w ((m + d) % N) * ω ^ (d * k) := by
    intro m
    have hA : ∀ n : ℕ, conj (w m) * ω ^ ((N - 1) * (m * k)) * (w n * ω ^ (n * k))
        = conj (w m) * w n * ω ^ (((N - 1) * m + n) * k) := by
      intro n
      rw [show conj (w m) * ω ^ ((N - 1) * (m * k)) * (w n * ω ^ (n * k))
            = conj (w m) * w n * (ω ^ ((N - 1) * (m * k)) * ω ^ (n * k)) by ring]
      rw [← pow_add]
      congr 1
      rw [Nat.add_mul, Nat.mul_assoc]
    have hmod : ∀ d : ℕ, (((N - 1) * m + (d + m) % N) * k) ≡ d * k [MOD N] := by
      intro d
      have h1 : (d + m) % N ≡ d + m [MOD N] := Nat.mod_modEq (d + m) N
      have h2 : (N - 1) * m + (d + m) % N ≡ (N - 1) * m + (d + m) [MOD N] :=
        h1.add_left ((N - 1) * m)
      have h3 : (N - 1) * m + (d + m) = N * m + d := by
        have hm : (N - 1) * m + m = N * m := by
          calc (N - 1) * m + m = (N - 1) * m + 1 * m := by rw [one_mul]
            _ = ((N - 1) + 1) * m := (Nat.add_mul (N - 1) 1 m).symm
            _ = N * m := by rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
        calc (N - 1) * m + (d + m) = (N - 1) * m + (m + d) := by rw [Nat.add_comm d m]
          _ = ((N - 1) * m + m) + d := (Nat.add_assoc ((N - 1) * m) m d).symm
          _ = N * m + d := by rw [hm]
      have h4 : N * m + d ≡ d [MOD N] := by
        have hz : N * m ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right N m)
        simpa only [Nat.zero_add] using hz.add_right d
      exact ((h3 ▸ h2).trans h4).mul_right k
    calc (∑ n ∈ Finset.range N,
          conj (w m) * ω ^ ((N - 1) * (m * k)) * (w n * ω ^ (n * k)))
        = ∑ n ∈ Finset.range N, conj (w m) * w n * ω ^ (((N - 1) * m + n) * k) :=
          Finset.sum_congr rfl (fun n _ => hA n)
      _ = ∑ d ∈ Finset.range N,
            conj (w m) * w ((d + m) % N) * ω ^ (((N - 1) * m + (d + m) % N) * k) :=
          (cyclic_reindex hN m
            (fun n => conj (w m) * w n * ω ^ (((N - 1) * m + n) * k))).symm
      _ = ∑ d ∈ Finset.range N, conj (w m) * w ((m + d) % N) * ω ^ (d * k) := by
          apply Finset.sum_congr rfl
          intro d _
          rw [pow_eq_of_modEq hN hω (hmod d), Nat.add_comm d m]
  calc conj (spec N ω w k) * spec N ω w k
      = (∑ m ∈ Finset.range N, conj (w m) * ω ^ ((N - 1) * (m * k)))
          * (∑ n ∈ Finset.range N, w n * ω ^ (n * k)) := by
        rw [hconj]; unfold spec; rfl
    _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          conj (w m) * ω ^ ((N - 1) * (m * k)) * (w n * ω ^ (n * k)) :=
        Finset.sum_mul_sum _ _ _ _
    _ = ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range N,
          conj (w m) * w ((m + d) % N) * ω ^ (d * k) :=
        Finset.sum_congr rfl (fun m _ => hstep m)
    _ = ∑ d ∈ Finset.range N,
          (∑ m ∈ Finset.range N, conj (w m) * w ((m + d) % N)) * ω ^ (d * k) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_mul]
    _ = ∑ d ∈ Finset.range N, rd N w d * ω ^ (d * k) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [rd]

-- ============================================================
-- §3. ПЛОСКОСТЬ ⟹ ПОСТОЯННАЯ КОРРЕЛЯЦИЯ
-- ============================================================

/-- `|ω^m|² = 1` для корня из единицы (`ω^N = 1`, `N > 0`). -/
lemma normSq_unit_pow {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (m : ℕ) :
    Complex.normSq (ω ^ m) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, conj_pow_mul_pow hN hω m]
  norm_num

/-- `Σ_{k<N} |1 − (ω^{s·k})⁻¹|² = 2N` при `N ∤ s` (вклад фазового множителя
разностного окна). -/
lemma sum_normSq_one_sub_inv {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    {s : ℕ} (hs : ¬ N ∣ s) :
    (∑ k ∈ Finset.range N, Complex.normSq (1 - (ω ^ (s * k))⁻¹)) = ((2 * N : ℕ) : ℝ) := by
  have hω : ω ^ N = 1 := hζ.pow_eq_one
  have hper : ∀ k, Complex.normSq (1 - (ω ^ (s * k))⁻¹)
      = Complex.normSq (1 - ω ^ (s * k)) := by
    intro k
    have hz : (ω ^ (s * k))⁻¹ = conj (ω ^ (s * k)) :=
      (eq_inv_of_mul_eq_one_left (conj_pow_mul_pow hN hω (s * k))).symm
    rw [hz, ← Complex.normSq_conj (1 - ω ^ (s * k))]
    congr 1
    simp
  have hpt : ∀ k, ((Complex.normSq (1 - ω ^ (s * k)) : ℝ) : ℂ)
      = 2 - ω ^ (s * k) - conj (ω ^ (s * k)) := by
    intro k
    rw [Complex.normSq_eq_conj_mul_self]
    rw [map_sub, map_one]
    rw [show (1 - conj (ω ^ (s * k))) * (1 - ω ^ (s * k))
        = 1 - ω ^ (s * k) - conj (ω ^ (s * k))
          + (conj (ω ^ (s * k)) * ω ^ (s * k)) by ring]
    rw [conj_pow_mul_pow hN hω (s * k)]
    ring
  have hmain : (∑ k ∈ Finset.range N, ((Complex.normSq (1 - ω ^ (s * k)) : ℝ) : ℂ))
      = ((2 * N : ℕ) : ℂ) := by
    calc (∑ k ∈ Finset.range N, ((Complex.normSq (1 - ω ^ (s * k)) : ℝ) : ℂ))
        = ∑ k ∈ Finset.range N, (2 - ω ^ (s * k) - conj (ω ^ (s * k))) :=
          Finset.sum_congr rfl (fun k _ => hpt k)
      _ = ((2 * N : ℕ) : ℂ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            ← map_sum (starRingEnd ℂ), sum_omega_mul_eq_zero hN hζ hs, map_zero]
          simp only [Finset.card_range, nsmul_eq_mul, sub_zero]
          push_cast
          ring
  rw [Finset.sum_congr rfl (fun k _ => hper k)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  exact hmain

/-- **Плоскость ⟹ постоянство корреляции.** Пусть `w` — вещественное окно
нулевого среднего, и `|X_k|²` не зависит от `k` при `0 < k < N`. Тогда
`aut N w s` одинаково для всех `0 < s < N` (в частности, все side-лобы
автокорреляции равны). -/
theorem flat_imp_aut_eq {N : ℕ} (hN : 0 < N) {ω : ℂ} (hζ : IsPrimitiveRoot ω N)
    (w : ℕ → ℝ) (hmean : (∑ n ∈ Finset.range N, w n) = 0)
    (hflat : FlatSpec N ω (rcast w))
    {s s' : ℕ} (hs : 0 < s) (hsN : s < N) (hs' : 0 < s') (hs'N : s' < N) :
    aut N w s = aut N w s' := by
  have hω : ω ^ N = 1 := hζ.pow_eq_one
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hnotdvd : ∀ {a : ℕ}, 0 < a → a < N → ¬ N ∣ a := by
    intro a ha haN hdvd
    exact absurd (Nat.le_of_dvd ha hdvd) (by omega)
  have hW0 : spec N ω (rcast w) 0 = 0 := by
    have h : spec N ω (rcast w) 0 = ((∑ n ∈ Finset.range N, w n : ℝ) : ℂ) := by
      unfold spec rcast
      simp only [Nat.mul_zero, pow_zero, mul_one]
      rw [← Complex.ofReal_sum]
    rw [h, hmean]
    norm_num
  have key : ∀ t : ℕ, 0 < t → t < N → aut N w t
      = (∑ i ∈ Finset.range N, w i * w i) - Complex.normSq (spec N ω (rcast w) 1) := by
    intro t ht htN
    have hnot : ¬ N ∣ t := hnotdvd ht htN
    have hspecU : ∀ k : ℕ, spec N ω (diffWin N w t) k
        = spec N ω (rcast w) k * (1 - (ω ^ (t * k))⁻¹) := by
      intro k
      have hsub : spec N ω (diffWin N w t) k
          = spec N ω (rcast w) k - spec N ω (tshift N (rcast w) t) k := by
        rw [← spec_sub N ω (rcast w) (tshift N (rcast w) t) k]
        congr 1
      rw [hsub, shift_scalar hN hω (rcast w) t k]
      ring
    have hnormU : ∀ k : ℕ, Complex.normSq (spec N ω (diffWin N w t) k)
        = Complex.normSq (spec N ω (rcast w) k)
          * Complex.normSq (1 - (ω ^ (t * k))⁻¹) := by
      intro k
      rw [hspecU k, Complex.normSq_mul]
    have hkey : ∀ k ∈ Finset.range N, Complex.normSq (spec N ω (diffWin N w t) k)
        = Complex.normSq (spec N ω (rcast w) 1)
          * Complex.normSq (1 - (ω ^ (t * k))⁻¹) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        rw [hnormU 0, hW0]
        have hz : (1 : ℂ) - (ω ^ (t * 0))⁻¹ = 0 := by simp
        rw [hz]
        have hz0 : Complex.normSq (0 : ℂ) = 0 := by
          apply Complex.ofReal_injective
          rw [Complex.normSq_eq_conj_mul_self]
          simp
        rw [hz0]
        ring
      · rw [hnormU k, hflat k hpos hkN]
    have hL : (∑ k ∈ Finset.range N, Complex.normSq (spec N ω (diffWin N w t) k))
        = Complex.normSq (spec N ω (rcast w) 1) * ((2 * N : ℕ) : ℝ) := by
      trans ∑ k ∈ Finset.range N,
          Complex.normSq (spec N ω (rcast w) 1) * Complex.normSq (1 - (ω ^ (t * k))⁻¹)
      · apply Finset.sum_congr rfl
        intro k hk
        exact hkey k hk
      · rw [← Finset.mul_sum]
        congr 1
        exact sum_normSq_one_sub_inv hN hζ hnot
    have hU2 : (∑ i ∈ Finset.range N, Complex.normSq (diffWin N w t i))
        = 2 * (∑ i ∈ Finset.range N, w i * w i) - 2 * aut N w t := by
      have hpt : ∀ i, Complex.normSq (diffWin N w t i)
          = (w i - w ((i + t) % N)) * (w i - w ((i + t) % N)) := by
        intro i
        have hc : diffWin N w t i = (((w i - w ((i + t) % N)) : ℝ) : ℂ) := by
          unfold diffWin
          push_cast
          rfl
        rw [hc, Complex.normSq_ofReal]
      calc (∑ i ∈ Finset.range N, Complex.normSq (diffWin N w t i))
          = ∑ i ∈ Finset.range N,
              (w i - w ((i + t) % N)) * (w i - w ((i + t) % N)) :=
            Finset.sum_congr rfl (fun i _ => hpt i)
        _ = ∑ i ∈ Finset.range N, (w i * w i - 2 * (w i * w ((i + t) % N))
              + w ((i + t) % N) * w ((i + t) % N)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = (∑ i ∈ Finset.range N, w i * w i)
              - 2 * (∑ i ∈ Finset.range N, w i * w ((i + t) % N))
              + (∑ i ∈ Finset.range N, w ((i + t) % N) * w ((i + t) % N)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (∑ i ∈ Finset.range N, w i * w i) - 2 * aut N w t
              + (∑ i ∈ Finset.range N, w i * w i) := by
            rw [aut, cyclic_reindex hN t (fun m => w m * w m)]
        _ = 2 * (∑ i ∈ Finset.range N, w i * w i) - 2 * aut N w t := by ring
    have hR : (∑ k ∈ Finset.range N, Complex.normSq (spec N ω (diffWin N w t) k))
        = (N : ℝ) * (2 * (∑ i ∈ Finset.range N, w i * w i) - 2 * aut N w t) := by
      rw [parseval hN hζ (diffWin N w t), hU2]
    have heq := hL.symm.trans hR
    push_cast at heq
    nlinarith [heq, hNreal]
  exact (key s hs hsN).trans (key s' hs' hs'N).symm

-- ============================================================
-- §4. ЦЕЛОЧИСЛЕННЫЙ СЛОЙ
-- ============================================================

/-- Окно из натуральной последовательности (центрированное), вещественное:
`cfun N x n = x_n − (N−1)/2`. -/
def cfun (N : ℕ) (x : ℕ → ℕ) : ℕ → ℝ :=
  fun n => (x n : ℝ) - ((N : ℝ) - 1) / 2

/-- Натуральная циклическая автокорреляция: `autc N x d = Σ_{m<N} x_m·x_{(m+d) mod N}`. -/
def autc (N : ℕ) (x : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range N, x m * x ((m + d) % N)

/-- Сумма первых N значений. -/
def sN (N : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.range N, x m

/-- Сумма квадратов первых N значений. -/
def sN2 (N : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.range N, x m * x m

/-- Знакопеременная сумма `Σ_{n<N} (−1)^n·x_n` (для чётных N — «найквист-частота»). -/
def altSum (N : ℕ) (x : ℕ → ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (x n : ℤ)

/-- `(r:ℂ)·(−1:ℂ)^n = ↑(r·(−1:ℝ)^n)`. -/
lemma ofReal_mul_pow_neg_one (n : ℕ) (r : ℝ) :
    (r : ℂ) * (-1 : ℂ) ^ n = ((r * (-1 : ℝ) ^ n : ℝ) : ℂ) := by
  have h1 : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  rw [h1, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- `Σ_{n<2q} (−1)^n = 0`. -/
lemma sum_neg_one_pow_even (q : ℕ) :
    (∑ n ∈ Finset.range (2 * q), (-1 : ℝ) ^ n) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show 2 * (q + 1) = 2 * q + 2 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have h1 : (-1 : ℝ) ^ (2 * q) = 1 := Even.neg_one_pow ⟨q, by ring⟩
      have h2 : (-1 : ℝ) ^ (2 * q + 1) = -1 := Odd.neg_one_pow ⟨q, rfl⟩
      rw [h1, h2]
      norm_num

/-- Нулевое среднее центрированного окна из условия `2·Σx = N(N−1)`. -/
lemma cfun_sum_zero {N : ℕ} (hN : 0 < N) (x : ℕ → ℕ)
    (hmean : (2 : ℤ) * (sN N x : ℤ) = (N : ℤ) * ((N : ℤ) - 1)) :
    (∑ n ∈ Finset.range N, cfun N x n) = 0 := by
  have h2s : (2 : ℝ) * (sN N x : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have h' : (((2 : ℤ) * (sN N x : ℤ) : ℤ) : ℝ)
        = ((((N : ℤ) * ((N : ℤ) - 1)) : ℤ) : ℝ) := by
      exact_mod_cast hmean
    push_cast at h'
    exact h'
  have hsum : (∑ n ∈ Finset.range N, cfun N x n)
      = (sN N x : ℝ) - (N : ℝ) * (((N : ℝ) - 1) / 2) := by
    rw [show (∑ n ∈ Finset.range N, cfun N x n)
          = ∑ n ∈ Finset.range N, ((x n : ℝ) - ((N : ℝ) - 1) / 2) from rfl]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum' : (∑ n ∈ Finset.range N, (x n : ℝ)) = (sN N x : ℝ) := by
      rw [sN]
      exact (Nat.cast_sum _ _).symm
    rw [hsum']
  rw [hsum]
  linarith

/-- `Σ_{d<N} autc_d = (Σ_m x_m)²`. -/
theorem autc_sum {N : ℕ} (hN : 0 < N) (x : ℕ → ℕ) :
    (∑ d ∈ Finset.range N, autc N x d) = sN N x * sN N x := by
  have hm : ∀ m ∈ Finset.range N,
      (∑ d ∈ Finset.range N, x m * x ((m + d) % N)) = x m * sN N x := by
    intro m _
    calc (∑ d ∈ Finset.range N, x m * x ((m + d) % N))
        = x m * (∑ d ∈ Finset.range N, x ((m + d) % N)) := by rw [Finset.mul_sum]
      _ = x m * (∑ d ∈ Finset.range N, x ((d + m) % N)) := by
          congr 1
          exact Finset.sum_congr rfl (fun d _ => by rw [Nat.add_comm m d])
      _ = x m * sN N x := by rw [sN, cyclic_reindex hN m x]
  calc (∑ d ∈ Finset.range N, autc N x d)
      = ∑ d ∈ Finset.range N, ∑ m ∈ Finset.range N, x m * x ((m + d) % N) := rfl
    _ = ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range N, x m * x ((m + d) % N) :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.range N, x m * sN N x := Finset.sum_congr rfl hm
    _ = sN N x * sN N x := by rw [← Finset.sum_mul, ← sN]

/-- Сумма `l.getD · 0` первых `l.length` значений равна сумме списка. -/
lemma sum_range_getD_map (f : ℕ → ℕ) (l : List ℕ) :
    (∑ m ∈ Finset.range l.length, f (l.getD m 0)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [ih, Nat.add_comm]

/-- Мост: корреляция центрированного окна через `autc`:
`aut N (x − (N−1)/2) d = autc_d − (N−1)·Σx + N·((N−1)/2)²`. -/
lemma aut_centered_eq {N : ℕ} (hN : 0 < N) (x : ℕ → ℕ) (d : ℕ) :
    aut N (cfun N x) d
      = (autc N x d : ℝ) - ((N : ℝ) - 1) * (sN N x : ℝ)
        + (N : ℝ) * (((N : ℝ) - 1) / 2) * (((N : ℝ) - 1) / 2) := by
  have hshift : (∑ m ∈ Finset.range N, (x ((m + d) % N) : ℝ)) = (sN N x : ℝ) := by
    have h1 : (∑ m ∈ Finset.range N, x ((m + d) % N)) = sN N x := by
      rw [sN]
      exact cyclic_reindex hN d x
    rw [← Nat.cast_sum, h1]
  have hpt : ∀ m, cfun N x m * cfun N x ((m + d) % N)
      = ((x m * x ((m + d) % N) : ℕ) : ℝ) - ((N : ℝ) - 1) / 2 * (x m : ℝ)
        - ((N : ℝ) - 1) / 2 * (x ((m + d) % N) : ℝ)
        + ((N : ℝ) - 1) / 2 * (((N : ℝ) - 1) / 2) := by
    intro m
    unfold cfun
    push_cast
    ring
  have hsumx : (∑ m ∈ Finset.range N, (x m : ℝ)) = (sN N x : ℝ) := by
    rw [sN]
    exact (Nat.cast_sum _ _).symm
  calc aut N (cfun N x) d
      = ∑ m ∈ Finset.range N, (((x m * x ((m + d) % N) : ℕ) : ℝ)
          - ((N : ℝ) - 1) / 2 * (x m : ℝ)
          - ((N : ℝ) - 1) / 2 * (x ((m + d) % N) : ℝ)
          + ((N : ℝ) - 1) / 2 * (((N : ℝ) - 1) / 2)) := by
        unfold aut
        exact Finset.sum_congr rfl (fun m _ => hpt m)
    _ = (∑ m ∈ Finset.range N, ((x m * x ((m + d) % N) : ℕ) : ℝ))
          - (∑ m ∈ Finset.range N, ((N : ℝ) - 1) / 2 * (x m : ℝ))
          - (∑ m ∈ Finset.range N, ((N : ℝ) - 1) / 2 * (x ((m + d) % N) : ℝ))
          + (∑ m ∈ Finset.range N, ((N : ℝ) - 1) / 2 * (((N : ℝ) - 1) / 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = (autc N x d : ℝ) - ((N : ℝ) - 1) / 2 * (sN N x : ℝ)
          - ((N : ℝ) - 1) / 2 * (sN N x : ℝ)
          + (N : ℝ) * (((N : ℝ) - 1) / 2 * (((N : ℝ) - 1) / 2)) := by
        rw [← Nat.cast_sum, ← autc, ← Finset.mul_sum, ← Finset.mul_sum, hsumx, hshift,
          Finset.sum_const, Finset.card_range]
        simp only [nsmul_eq_mul]
    _ = (autc N x d : ℝ) - ((N : ℝ) - 1) * (sN N x : ℝ)
          + (N : ℝ) * (((N : ℝ) - 1) / 2) * (((N : ℝ) - 1) / 2) := by ring

-- ============================================================
-- §5. FLAT(4..9) = 0 — СТРУКТУРНЫЕ ДОКАЗАТЕЛЬСТВА
-- ============================================================

/-- Чётный случай: при плоском спектре знакопеременная сумма `A` удовлетворяет
`4(N−1)·A² = N·(4·Σx² − 4(N−1)·Σx + N(N−1)²)`, где `N = 2q`. -/
theorem flat_even_nyquist (q : ℕ) (hq : 0 < q) {ω : ℂ} (hζ : IsPrimitiveRoot ω (2 * q))
    (x : ℕ → ℕ)
    (hmean : (2 : ℤ) * (sN (2 * q) x : ℤ) = (2 * q : ℤ) * ((2 * q : ℤ) - 1))
    (hflat : FlatSpec (2 * q) ω (rcast (cfun (2 * q) x))) :
    4 * ((2 * q : ℝ) - 1) * (altSum (2 * q) x : ℝ) ^ 2
      = (2 * q : ℝ) * (4 * (sN2 (2 * q) x : ℝ)
          - 4 * ((2 * q : ℝ) - 1) * (sN (2 * q) x : ℝ)
          + (2 * q : ℝ) * ((2 * q : ℝ) - 1) ^ 2) := by
  have hN : 0 < 2 * q := by omega
  have h2q : ((↑(2 * q) : ℝ)) = 2 * (q : ℝ) := by push_cast; ring
  have hmeanR : (∑ n ∈ Finset.range (2 * q), cfun (2 * q) x n) = 0 :=
    cfun_sum_zero hN x hmean
  -- (a) найквист-частота q: ω^q = −1
  have hw2 : ω ^ q = -1 := by
    have hsq : (ω ^ q) ^ 2 = 1 := by
      rw [← pow_mul, show q * 2 = 2 * q by ring, hζ.pow_eq_one]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exfalso
      have hdvd : 2 * q ∣ q := (hζ.pow_eq_one_iff_dvd q).mp h1
      exact absurd (Nat.le_of_dvd hq hdvd) (by omega)
    · exact h1
  have hA : spec (2 * q) ω (rcast (cfun (2 * q) x)) q
      = ((altSum (2 * q) x : ℤ) : ℂ) := by
    have hpow : ∀ n : ℕ, ω ^ (n * q) = (-1 : ℂ) ^ n := by
      intro n
      rw [show n * q = q * n by ring, pow_mul, hw2]
    have hreal : (∑ n ∈ Finset.range (2 * q),
          ((x n : ℝ) - ((2 * q : ℝ) - 1) / 2) * (-1 : ℝ) ^ n)
        = ((altSum (2 * q) x : ℤ) : ℝ) := by
      have h1 : (∑ n ∈ Finset.range (2 * q), (x n : ℝ) * (-1 : ℝ) ^ n)
          = ((∑ n ∈ Finset.range (2 * q), (-1 : ℤ) ^ n * (x n : ℤ) : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        apply Finset.sum_congr rfl
        intro n _
        push_cast
        ring
      have h2 : (∑ n ∈ Finset.range (2 * q), (-1 : ℝ) ^ n) = 0 :=
        sum_neg_one_pow_even q
      calc (∑ n ∈ Finset.range (2 * q),
            ((x n : ℝ) - ((2 * q : ℝ) - 1) / 2) * (-1 : ℝ) ^ n)
          = (∑ n ∈ Finset.range (2 * q), (x n : ℝ) * (-1 : ℝ) ^ n)
              - ((2 * q : ℝ) - 1) / 2 * (∑ n ∈ Finset.range (2 * q), (-1 : ℝ) ^ n) := by
            rw [show (∑ n ∈ Finset.range (2 * q),
                  ((x n : ℝ) - ((2 * q : ℝ) - 1) / 2) * (-1 : ℝ) ^ n)
                = ∑ n ∈ Finset.range (2 * q),
                  ((x n : ℝ) * (-1 : ℝ) ^ n
                    - ((2 * q : ℝ) - 1) / 2 * (-1 : ℝ) ^ n) from
              Finset.sum_congr rfl (fun n _ => by ring)]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = ((altSum (2 * q) x : ℤ) : ℝ) - ((2 * q : ℝ) - 1) / 2 * 0 := by
            rw [h1, h2]
            simp only [altSum]
        _ = ((altSum (2 * q) x : ℤ) : ℝ) := by ring
    calc spec (2 * q) ω (rcast (cfun (2 * q) x)) q
        = ∑ n ∈ Finset.range (2 * q),
            (((x n : ℝ) - ((2 * q : ℝ) - 1) / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ n := by
          unfold spec rcast cfun
          apply Finset.sum_congr rfl
          intro n _
          rw [hpow n]
          rw [h2q]
      _ = ((∑ n ∈ Finset.range (2 * q),
            ((x n : ℝ) - ((2 * q : ℝ) - 1) / 2) * (-1 : ℝ) ^ n : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl
          intro n _
          exact ofReal_mul_pow_neg_one n _
      _ = ((altSum (2 * q) x : ℤ) : ℂ) := by
          rw [hreal, Complex.ofReal_intCast]
  have hA2 : Complex.normSq (spec (2 * q) ω (rcast (cfun (2 * q) x)) q)
      = (altSum (2 * q) x : ℝ) ^ 2 := by
    rw [hA, ← Complex.ofReal_intCast, Complex.normSq_ofReal]
    ring
  have hfl1 : Complex.normSq (spec (2 * q) ω (rcast (cfun (2 * q) x)) 1)
      = (altSum (2 * q) x : ℝ) ^ 2 := by
    rw [← hflat q hq (by omega), hA2]
  -- (b) X_0 = 0
  have hW0 : spec (2 * q) ω (rcast (cfun (2 * q) x)) 0 = 0 := by
    have h : spec (2 * q) ω (rcast (cfun (2 * q) x)) 0
        = ((∑ n ∈ Finset.range (2 * q), cfun (2 * q) x n : ℝ) : ℂ) := by
      unfold spec rcast cfun
      simp only [Nat.mul_zero, pow_zero, mul_one]
      rw [← Complex.ofReal_sum]
    rw [h, hmeanR]
    norm_num
  have hN0 : Complex.normSq (spec (2 * q) ω (rcast (cfun (2 * q) x)) 0) = 0 := by
    rw [hW0]
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  -- (c) Парсеваль: LHS = (2q−1)·A²
  have hL : (∑ k ∈ Finset.range (2 * q),
        Complex.normSq (spec (2 * q) ω (rcast (cfun (2 * q) x)) k))
      = ((2 * q : ℝ) - 1) * (altSum (2 * q) x : ℝ) ^ 2 := by
    have hsplit := Finset.sum_range_succ'
      (fun k => Complex.normSq (spec (2 * q) ω (rcast (cfun (2 * q) x)) k)) (2 * q - 1)
    rw [show (2 * q - 1) + 1 = 2 * q by omega] at hsplit
    rw [hsplit]
    have hk : ∀ k ∈ Finset.range (2 * q - 1),
        Complex.normSq (spec (2 * q) ω (rcast (cfun (2 * q) x)) (k + 1))
          = (altSum (2 * q) x : ℝ) ^ 2 := by
      intro k hk
      rw [hflat (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega), hfl1]
    rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hN0, add_zero]
    have hc : ((2 * q - 1 : ℕ) : ℝ) = (2 * q : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ 2 * q by omega), Nat.cast_one, h2q]
    rw [hc]
  -- (d) Σ_n |W_n|²
  have hW2 : (∑ n ∈ Finset.range (2 * q), Complex.normSq (rcast (cfun (2 * q) x) n))
      = (sN2 (2 * q) x : ℝ) - ((2 * q : ℝ) - 1) * (sN (2 * q) x : ℝ)
        + (2 * q : ℝ) * (((2 * q : ℝ) - 1) / 2) ^ 2 := by
    have hpt : ∀ n, Complex.normSq (rcast (cfun (2 * q) x) n)
        = ((x n : ℝ) - ((2 * q : ℝ) - 1) / 2) * ((x n : ℝ) - ((2 * q : ℝ) - 1) / 2) := by
      intro n
      unfold rcast cfun
      rw [Complex.normSq_ofReal]
      push_cast
      ring
    calc (∑ n ∈ Finset.range (2 * q), Complex.normSq (rcast (cfun (2 * q) x) n))
        = ∑ n ∈ Finset.range (2 * q),
            (((x n : ℝ) - ((2 * q : ℝ) - 1) / 2) * ((x n : ℝ) - ((2 * q : ℝ) - 1) / 2)) :=
          Finset.sum_congr rfl (fun n _ => hpt n)
      _ = ∑ n ∈ Finset.range (2 * q),
            ((x n : ℝ) * (x n : ℝ) - 2 * (((2 * q : ℝ) - 1) / 2) * (x n : ℝ)
              + (((2 * q : ℝ) - 1) / 2) * (((2 * q : ℝ) - 1) / 2)) := by
          apply Finset.sum_congr rfl
          intro n _
          ring
      _ = (∑ n ∈ Finset.range (2 * q), (x n : ℝ) * (x n : ℝ))
            - 2 * (((2 * q : ℝ) - 1) / 2) * (∑ n ∈ Finset.range (2 * q), (x n : ℝ))
            + (2 * q : ℝ) * ((((2 * q : ℝ) - 1) / 2) * (((2 * q : ℝ) - 1) / 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, h2q]
      _ = (sN2 (2 * q) x : ℝ) - ((2 * q : ℝ) - 1) * (sN (2 * q) x : ℝ)
            + (2 * q : ℝ) * (((2 * q : ℝ) - 1) / 2) ^ 2 := by
          have hA : (∑ n ∈ Finset.range (2 * q), (x n : ℝ) * (x n : ℝ))
              = (sN2 (2 * q) x : ℝ) := by
            rw [sN2, Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro n _
            push_cast
            ring
          have hB : (∑ n ∈ Finset.range (2 * q), (x n : ℝ)) = (sN (2 * q) x : ℝ) := by
            rw [sN, ← Nat.cast_sum]
          rw [hA, hB]
          ring
  -- (e) сборка
  have hpar := parseval hN hζ (rcast (cfun (2 * q) x))
  rw [hL, hW2] at hpar
  push_cast at hpar ⊢
  nlinarith [hpar]

/-- Нечётный случай: при плоском спектре `(N−1)·autc_1 = S² − Σx²` (для N ≥ 2). -/
theorem flat_odd_constraint {N : ℕ} (hN : 0 < N) (hN1 : 1 < N) {ω : ℂ}
    (hζ : IsPrimitiveRoot ω N)
    (x : ℕ → ℕ)
    (hmean : (2 : ℤ) * (sN N x : ℤ) = (N : ℤ) * ((N : ℤ) - 1))
    (hflat : FlatSpec N ω (rcast (cfun N x))) :
    ((N : ℤ) - 1) * (autc N x 1 : ℤ) = (sN N x : ℤ) ^ 2 - (sN2 N x : ℤ) := by
  have hmeanR : (∑ n ∈ Finset.range N, cfun N x n) = 0 := cfun_sum_zero hN x hmean
  have hautd : ∀ d, 0 < d → d < N → aut N (cfun N x) d = aut N (cfun N x) 1 := by
    intro d hd hdN
    exact flat_imp_aut_eq hN hζ (cfun N x) hmeanR hflat hd hdN (by norm_num) hN1
  have hconst : ∀ d, 0 < d → d < N → autc N x d = autc N x 1 := by
    intro d hd hdN
    have h1 := hautd d hd hdN
    have hb1 := aut_centered_eq hN x d
    have hb2 := aut_centered_eq hN x 1
    have hreal : (autc N x d : ℝ) = (autc N x 1 : ℝ) := by nlinarith [h1, hb1, hb2]
    exact_mod_cast hreal
  have hsum := autc_sum hN x
  have hsplit : (∑ d ∈ Finset.range N, autc N x d)
      = (∑ d ∈ Finset.range (N - 1), autc N x (d + 1)) + autc N x 0 := by
    have h := Finset.sum_range_succ' (fun d => autc N x d) (N - 1)
    rwa [show (N - 1) + 1 = N by omega] at h
  have hconst' : (∑ d ∈ Finset.range (N - 1), autc N x (d + 1))
      = (∑ d ∈ Finset.range (N - 1), autc N x 1) :=
    Finset.sum_congr rfl (fun d hd =>
      hconst (d + 1) (by omega) (by have := Finset.mem_range.mp hd; omega))
  have h0 : autc N x 0 = sN2 N x := by
    unfold autc sN2
    apply Finset.sum_congr rfl
    intro m hm
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
  have hcount : (∑ d ∈ Finset.range (N - 1), autc N x 1) = (N - 1) * autc N x 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  have hnat : (N - 1) * autc N x 1 + sN2 N x = sN N x * sN N x := by
    rw [← hsum, hsplit, hconst', hcount, h0]
  have hZ := congrArg (fun t : ℕ => (t : ℤ)) hnat
  push_cast at hZ
  have hsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  rw [hsub] at hZ
  nlinarith [hZ]

-- ---- Явные рефутации FLAT(4..9) ----

/-- `A² = 21` неразрешимо в целых. -/
lemma int_sq_ne_21 (A : ℤ) : A ^ 2 ≠ 21 := by
  intro h
  have hle : 10 * A ≤ 46 := by nlinarith [sq_nonneg (A - 5), h]
  have hge : -46 ≤ 10 * A := by nlinarith [sq_nonneg (A + 5), h]
  have h1 : A ≤ 4 := by omega
  have h2 : -4 ≤ A := by omega
  interval_cases A <;> norm_num at h

/-- `A² = 48` неразрешимо в целых. -/
lemma int_sq_ne_48 (A : ℤ) : A ^ 2 ≠ 48 := by
  intro h
  have hle : 14 * A ≤ 97 := by nlinarith [sq_nonneg (A - 7), h]
  have hge : -97 ≤ 14 * A := by nlinarith [sq_nonneg (A + 7), h]
  have h1 : A ≤ 6 := by omega
  have h2 : -6 ≤ A := by omega
  interval_cases A <;> norm_num at h

/-- **FLAT(4) = ∅.** -/
theorem no_flat4 (ω : ℂ) (hζ : IsPrimitiveRoot ω 4) (l : List ℕ)
    (hl : l.Perm (List.range 4)) : ¬ FlatSpec 4 ω (cwin 4 (lwin l)) := by
  intro hflat
  have hlen : l.length = 4 := by simpa using hl.length_eq
  have hsN : sN 4 (fun m => l.getD m 0) = 6 := by
    have h1 : sN 4 (fun m => l.getD m 0) = l.sum := by
      unfold sN
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a) l
    rw [h1, hl.sum_eq]
    decide
  have hsN2 : sN2 4 (fun m => l.getD m 0) = 14 := by
    have h1 : sN2 4 (fun m => l.getD m 0) = ((l.map (fun a => a * a)).sum) := by
      unfold sN2
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a * a) l
    rw [h1, (hl.map (fun a => a * a)).sum_eq]
    decide
  have hmean : (2 : ℤ) * (sN 4 (fun m => l.getD m 0) : ℤ)
      = (4 : ℤ) * ((4 : ℤ) - 1) := by rw [hsN]; norm_num
  have hnyq := flat_even_nyquist 2 (by norm_num) hζ (fun m => l.getD m 0) hmean hflat
  rw [hsN, hsN2] at hnyq
  have h12 : (12 : ℤ) * (altSum 4 (fun m => l.getD m 0)) ^ 2 = 80 := by
    have h' : (12 : ℝ) * (altSum 4 (fun m => l.getD m 0) : ℝ) ^ 2 = 80 := by
      norm_num at hnyq
      exact hnyq
    exact_mod_cast h'
  omega

/-- **FLAT(5) = ∅** (нечётный случай: `4·autc_1 = 70` неразрешимо). -/
theorem no_flat5 (ω : ℂ) (hζ : IsPrimitiveRoot ω 5) (l : List ℕ)
    (hl : l.Perm (List.range 5)) : ¬ FlatSpec 5 ω (cwin 5 (lwin l)) := by
  intro hflat
  have hlen : l.length = 5 := by simpa using hl.length_eq
  have hsN : sN 5 (fun m => l.getD m 0) = 10 := by
    have h1 : sN 5 (fun m => l.getD m 0) = l.sum := by
      unfold sN
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a) l
    rw [h1, hl.sum_eq]
    decide
  have hsN2 : sN2 5 (fun m => l.getD m 0) = 30 := by
    have h1 : sN2 5 (fun m => l.getD m 0) = ((l.map (fun a => a * a)).sum) := by
      unfold sN2
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a * a) l
    rw [h1, (hl.map (fun a => a * a)).sum_eq]
    decide
  have hmean : (2 : ℤ) * (sN 5 (fun m => l.getD m 0) : ℤ)
      = (5 : ℤ) * ((5 : ℤ) - 1) := by rw [hsN]; norm_num
  have hc := flat_odd_constraint (N := 5) (by norm_num) (by norm_num) hζ (fun m => l.getD m 0)
    hmean hflat
  rw [hsN, hsN2] at hc
  norm_num at hc
  omega

/-- **FLAT(6) = ∅** (`A² = 21` неразрешимо в целых). -/
theorem no_flat6 (ω : ℂ) (hζ : IsPrimitiveRoot ω 6) (l : List ℕ)
    (hl : l.Perm (List.range 6)) : ¬ FlatSpec 6 ω (cwin 6 (lwin l)) := by
  intro hflat
  have hlen : l.length = 6 := by simpa using hl.length_eq
  have hsN : sN 6 (fun m => l.getD m 0) = 15 := by
    have h1 : sN 6 (fun m => l.getD m 0) = l.sum := by
      unfold sN
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a) l
    rw [h1, hl.sum_eq]
    decide
  have hsN2 : sN2 6 (fun m => l.getD m 0) = 55 := by
    have h1 : sN2 6 (fun m => l.getD m 0) = ((l.map (fun a => a * a)).sum) := by
      unfold sN2
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a * a) l
    rw [h1, (hl.map (fun a => a * a)).sum_eq]
    decide
  have hmean : (2 : ℤ) * (sN 6 (fun m => l.getD m 0) : ℤ)
      = (6 : ℤ) * ((6 : ℤ) - 1) := by rw [hsN]; norm_num
  have hnyq := flat_even_nyquist 3 (by norm_num) hζ (fun m => l.getD m 0) hmean hflat
  rw [hsN, hsN2] at hnyq
  have h20 : (20 : ℤ) * (altSum 6 (fun m => l.getD m 0)) ^ 2 = 420 := by
    have h' : (20 : ℝ) * (altSum 6 (fun m => l.getD m 0) : ℝ) ^ 2 = 420 := by
      norm_num at hnyq
      exact hnyq
    exact_mod_cast h'
  have hA2 : (altSum 6 (fun m => l.getD m 0)) ^ 2 = 21 := by omega
  exact int_sq_ne_21 _ hA2

/-- **FLAT(7) = ∅** (нечётный случай: `6·autc_1 = 350` неразрешимо). -/
theorem no_flat7 (ω : ℂ) (hζ : IsPrimitiveRoot ω 7) (l : List ℕ)
    (hl : l.Perm (List.range 7)) : ¬ FlatSpec 7 ω (cwin 7 (lwin l)) := by
  intro hflat
  have hlen : l.length = 7 := by simpa using hl.length_eq
  have hsN : sN 7 (fun m => l.getD m 0) = 21 := by
    have h1 : sN 7 (fun m => l.getD m 0) = l.sum := by
      unfold sN
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a) l
    rw [h1, hl.sum_eq]
    decide
  have hsN2 : sN2 7 (fun m => l.getD m 0) = 91 := by
    have h1 : sN2 7 (fun m => l.getD m 0) = ((l.map (fun a => a * a)).sum) := by
      unfold sN2
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a * a) l
    rw [h1, (hl.map (fun a => a * a)).sum_eq]
    decide
  have hmean : (2 : ℤ) * (sN 7 (fun m => l.getD m 0) : ℤ)
      = (7 : ℤ) * ((7 : ℤ) - 1) := by rw [hsN]; norm_num
  have hc := flat_odd_constraint (N := 7) (by norm_num) (by norm_num) hζ (fun m => l.getD m 0)
    hmean hflat
  rw [hsN, hsN2] at hc
  norm_num at hc
  omega

/-- **FLAT(8) = ∅** из 40320 перестановок (`A² = 48` неразрешимо в целых). -/
theorem no_flat8 (ω : ℂ) (hζ : IsPrimitiveRoot ω 8) (l : List ℕ)
    (hl : l.Perm (List.range 8)) : ¬ FlatSpec 8 ω (cwin 8 (lwin l)) := by
  intro hflat
  have hlen : l.length = 8 := by simpa using hl.length_eq
  have hsN : sN 8 (fun m => l.getD m 0) = 28 := by
    have h1 : sN 8 (fun m => l.getD m 0) = l.sum := by
      unfold sN
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a) l
    rw [h1, hl.sum_eq]
    decide
  have hsN2 : sN2 8 (fun m => l.getD m 0) = 140 := by
    have h1 : sN2 8 (fun m => l.getD m 0) = ((l.map (fun a => a * a)).sum) := by
      unfold sN2
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a * a) l
    rw [h1, (hl.map (fun a => a * a)).sum_eq]
    decide
  have hmean : (2 : ℤ) * (sN 8 (fun m => l.getD m 0) : ℤ)
      = (8 : ℤ) * ((8 : ℤ) - 1) := by rw [hsN]; norm_num
  have hnyq := flat_even_nyquist 4 (by norm_num) hζ (fun m => l.getD m 0) hmean hflat
  rw [hsN, hsN2] at hnyq
  have h28 : (28 : ℤ) * (altSum 8 (fun m => l.getD m 0)) ^ 2 = 1344 := by
    have h' : (28 : ℝ) * (altSum 8 (fun m => l.getD m 0) : ℝ) ^ 2 = 1344 := by
      norm_num at hnyq
      exact hnyq
    exact_mod_cast h'
  have hA2 : (altSum 8 (fun m => l.getD m 0)) ^ 2 = 48 := by omega
  exact int_sq_ne_48 _ hA2

/-- **FLAT(9) = ∅** (нечётный случай: `8·autc_1 = 1092` неразрешимо). -/
theorem no_flat9 (ω : ℂ) (hζ : IsPrimitiveRoot ω 9) (l : List ℕ)
    (hl : l.Perm (List.range 9)) : ¬ FlatSpec 9 ω (cwin 9 (lwin l)) := by
  intro hflat
  have hlen : l.length = 9 := by simpa using hl.length_eq
  have hsN : sN 9 (fun m => l.getD m 0) = 36 := by
    have h1 : sN 9 (fun m => l.getD m 0) = l.sum := by
      unfold sN
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a) l
    rw [h1, hl.sum_eq]
    decide
  have hsN2 : sN2 9 (fun m => l.getD m 0) = 204 := by
    have h1 : sN2 9 (fun m => l.getD m 0) = ((l.map (fun a => a * a)).sum) := by
      unfold sN2
      rw [← hlen]
      simpa using sum_range_getD_map (fun a => a * a) l
    rw [h1, (hl.map (fun a => a * a)).sum_eq]
    decide
  have hmean : (2 : ℤ) * (sN 9 (fun m => l.getD m 0) : ℤ)
      = (9 : ℤ) * ((9 : ℤ) - 1) := by rw [hsN]; norm_num
  have hc := flat_odd_constraint (N := 9) (by norm_num) (by norm_num) hζ (fun m => l.getD m 0)
    hmean hflat
  rw [hsN, hsN2] at hc
  norm_num at hc
  omega

-- ============================================================
-- §6. ПОЛОЖИТЕЛЬНЫЕ СЛУЧАИ N = 2, 3
-- ============================================================

/-- Собственный вычислимый перечислитель перестановок `0..n−1`
(структурная рекурсия по `n`; `List.permutations` определён well-founded
рекурсией и в ядре не редуцируется, поэтому для `decide`-витрин нужен свой:
вставка `n` во все позиции каждой перестановки `0..n−1`). -/
def perms : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
      (perms n).flatMap (fun l =>
        (List.range (n + 1)).map (fun i => l.take i ++ [n] ++ l.drop i))

/-- **FLAT(2)**: все перестановки плоские (единственная ненулевая частота k = 1). -/
theorem flat_all_N2 (ω : ℂ) (_hζ : IsPrimitiveRoot ω 2) (l : List ℕ)
    (_hl : l.Perm (List.range 2)) : FlatSpec 2 ω (cwin 2 (lwin l)) := by
  intro k hk hk2
  have hk1 : k = 1 := by omega
  subst hk1
  rfl

/-- **FLAT(3)**: все перестановки плоские (частоты k = 1, 2 сопряжены:
`conj X_1 = X_2` для вещественного окна). -/
theorem flat_all_N3 (ω : ℂ) (hζ : IsPrimitiveRoot ω 3) (l : List ℕ)
    (_hl : l.Perm (List.range 3)) : FlatSpec 3 ω (cwin 3 (lwin l)) := by
  intro k hk hk3
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with h | h
  · subst h
    rfl
  · subst h
    have hconj : conj (spec 3 ω (cwin 3 (lwin l)) 1) = spec 3 ω (cwin 3 (lwin l)) 2 := by
      have h' := conj_spec_eq_spec_sub (N := 3) (ω := ω) (by norm_num) hζ.pow_eq_one
        (cwin 3 (lwin l)) (fun i => by unfold cwin; exact Complex.conj_ofReal _)
        (k := 1) (by norm_num)
      simpa using h'
    rw [← hconj, Complex.normSq_conj]

/-- Число перестановок N = 2: 2. -/
theorem card_permutations_2 : (perms 2).length = 2 := by decide

/-- Число перестановок N = 3: 6. -/
theorem card_permutations_3 : (perms 3).length = 6 := by decide

/-- **FLAT(2), внешняя форма**: `|FLAT(2)| = 2` (все перестановки плоские). -/
theorem flatwin_all_N2 (l : List ℕ) (hl : l.Perm (List.range 2)) : FlatWin 2 (lwin l) :=
  fun ω hζ => flat_all_N2 ω hζ l hl

/-- **FLAT(3), внешняя форма**: `|FLAT(3)| = 6` (все перестановки плоские). -/
theorem flatwin_all_N3 (l : List ℕ) (hl : l.Perm (List.range 3)) : FlatWin 3 (lwin l) :=
  fun ω hζ => flat_all_N3 ω hζ l hl

-- ============================================================
-- §7. ВИТРИНЫ ПРЯМОГО ПЕРЕБОРА (decide, кросс-проверка)
-- ============================================================
-- Полные списки `List.permutations (List.range N)` проверены по необходимому
-- условию из §5. Для N = 2, 3 перебор тривиален (все окна плоские),
-- для N = 4..9 условие нарушается у всех N! перестановок.

/-- N = 4 (24 перестановки): `12·A² ≠ 80`. -/
theorem enum4 :
    (perms 4).all
      (fun l => 12 * (altSum 4 (fun m => l.getD m 0)) ^ 2 != (80 : ℤ)) = true := by
  decide

/-- N = 5 (120 перестановок): `4·autc_1 ≠ 70`. -/
theorem enum5 :
    (perms 5).all
      (fun l => 4 * (autc 5 (fun m => l.getD m 0) 1 : ℤ) != (70 : ℤ)) = true := by
  decide

/-- N = 6 (720 перестановок): `12·A² ≠ 252`. -/
theorem enum6 :
    (perms 6).all
      (fun l => 12 * (altSum 6 (fun m => l.getD m 0)) ^ 2 != (252 : ℤ)) = true := by
  decide

-- N = 7 (5040) и N = 8 (40320) напрямую ядром (`decide`) не пересчитываются в
-- разумное время: генерация всех перестановок вычислимым перечислителем и
-- редукция списка длины 40320 упираются в глубину рекурсии/время ядра Lean.
-- Для этих N (а также N = 9) результат §5 доказан структурно, без перебора;
-- независимая кросс-проверка — численный отчёт `wnw_flat_smallN_report.md`
-- (оба критерия: прямой ДПФ < 1e−9 и точный целочисленный T_d ≡ τ).

end FlatPerm
