/-
# wn_f4_structure.lean — WN-F4: точные тождества структуры почти-плоских окон (план LEANIFY §45)

Файл агента A4 (LEANIFY wave): формализация точных утверждений вычислительного
отчёта `ath/research/wn_f4_n16_32.md`. Namespace `WnF4Structure`.
0 sorry, без `axiom` / `native_decide` / `unsafe`.

## Содержание

* **§1. Энергопол.** Окно-перестановка `w_n = 2·x_n/(N−1) − 1` (`x` — перестановка `0..N−1`)
  имеет `Σ w_n = 0` (DC-бин `X_0 = 0`) и энергию `E = Σ w_n² = N(N+1)/(3(N−1))`.
  Средний аргумент даёт энергопол `max_{k≠0}|X_k| ≥ L(N)`, `L(N) = N/(N−1)·√((N+1)/3)`
  (равенство ⇔ плоскость: если пол достигается, то все бины `k ≠ 0` равны).
* **§2. Инвариант τ.** `τ(N) = N(3N²−7N+2)/12`; `τ(16) = 2632/3 ∉ ℤ` (плоскость при
  `N = 16` невозможна: корреляции `T_d = Σ x_n x_{n+d}` целые); `τ(32) = 7600 ∈ ℤ`.
  Свидетели: окна из отчёта с посчитанными `T_d`.
* **§3. Zadoff–Chu.** Чирп `w_n = ω^{q n²}` (`ω` — примитивный корень степени `2N`).
  При `gcd(q,N) = 1` спектр плоский (`|X_k|² = N`); при `gcd(q,N) = g > 1` — «гребёнка»
  (нулей `N − N/g`, ненулевые `|X_k|² = N·g`); даны точные витрины `N = 16`.
* **§4. Винера–Хинчина и perfect-CAZAC-витрины** (Лежандр-17, m-seq-15).

## Конвенции
Спектр — как в `flat_windows_basic` (`X_k = Σ w_i·ω^{i·k}`, «плюс»); при `gcd(q,N)=1`
ядро ДПФ чирпа — `ω²` (примитивный корень `N`-й степени). Все метрики отчёта
воспроизводятся с точностью до `Real.sqrt` (`normSq` вместо `|·|²`).
-/

import Mathlib
import flat_windows_basic

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace WnF4Structure

open FlatWindows

-- ============================================================
-- §1. ОКНО-ПЕРЕСТАНОВКА: DC-НУЛЬ, ЭНЕРГИЯ, ЭНЕРГОПОЛ
-- ============================================================

/-- Вещественное окно перестановки `x` значений `0..N−1`: `w_n = 2·x_n/(N−1) − 1`. -/
def winR (N : ℕ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  2 * (x n : ℝ) / ((N : ℝ) - 1) - 1

/-- То же окно как комплексная последовательность (для ДПФ). -/
def winC (N : ℕ) (x : ℕ → ℕ) : ℕ → ℂ := fun n => (winR N x n : ℂ)

/-- **DC-нуль окна перестановки**: `Σ w_n = 0` (достаточно знания `Σ x_n = N(N−1)/2`). -/
theorem sum_winR_eq_zero {N : ℕ} (hN : 1 < N) {x : ℕ → ℕ}
    (hx : (∑ n ∈ Finset.range N, (x n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2) :
    (∑ n ∈ Finset.range N, winR N x n) = 0 := by
  have hden : (N : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have h1 : (∑ n ∈ Finset.range N, winR N x n)
      = 2 / ((N : ℝ) - 1) * (∑ n ∈ Finset.range N, (x n : ℝ)) - (N : ℝ) := by
    calc (∑ n ∈ Finset.range N, winR N x n)
        = ∑ n ∈ Finset.range N, (2 / ((N : ℝ) - 1) * (x n : ℝ) - 1) := by
          apply Finset.sum_congr rfl
          intro n _
          unfold winR
          ring
      _ = 2 / ((N : ℝ) - 1) * (∑ n ∈ Finset.range N, (x n : ℝ)) - (N : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
  rw [h1, hx]
  have : 2 / ((N : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1) / 2) = (N : ℝ) := by
    field_simp [hden]
  linarith

/-- **Энергия окна перестановки**: `Σ w_n² = N(N+1)/(3(N−1))`.
(Точная формула отчёта: `E = 6.044444…` при `N = 16`, `E = 11.354839…` при `N = 32`.) -/
theorem winR_sum_sq {N : ℕ} (hN : 1 < N) {x : ℕ → ℕ}
    (h1 : (∑ n ∈ Finset.range N, (x n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2)
    (h2 : (∑ n ∈ Finset.range N, (x n : ℝ) ^ 2)
      = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6) :
    (∑ n ∈ Finset.range N, winR N x n ^ 2)
      = (N : ℝ) * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1)) := by
  have hden : (N : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hterm : ∀ n : ℕ, winR N x n ^ 2
      = 4 / ((N : ℝ) - 1) ^ 2 * (x n : ℝ) ^ 2 - 4 / ((N : ℝ) - 1) * (x n : ℝ) + 1 := by
    intro n
    unfold winR
    field_simp
    ring
  calc (∑ n ∈ Finset.range N, winR N x n ^ 2)
      = ∑ n ∈ Finset.range N, (4 / ((N : ℝ) - 1) ^ 2 * (x n : ℝ) ^ 2
            - 4 / ((N : ℝ) - 1) * (x n : ℝ) + 1) :=
        Finset.sum_congr rfl (fun n _ => hterm n)
    _ = 4 / ((N : ℝ) - 1) ^ 2 * (∑ n ∈ Finset.range N, (x n : ℝ) ^ 2)
          - 4 / ((N : ℝ) - 1) * (∑ n ∈ Finset.range N, (x n : ℝ)) + (N : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    _ = (N : ℝ) * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1)) := by
        rw [h1, h2]
        field_simp
        ring

/-- **`X_0 = 0`** для окна перестановки: спектральный бин нулевой частоты обращается в нуль. -/
theorem spec_zero_winC {N : ℕ} (hN : 1 < N) {ζ : ℂ} {x : ℕ → ℕ}
    (hx : (∑ n ∈ Finset.range N, (x n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2) :
    spec N ζ (winC N x) 0 = 0 := by
  have h0 := sum_winR_eq_zero hN hx
  unfold spec winC
  simp only [mul_zero, pow_zero, mul_one]
  rw [← Complex.ofReal_sum, h0, Complex.ofReal_zero]

/-- **Ядро энергопола**: если `A_0 = 0` и полная энергия `Σ_{k<N} A_k = N·E`, то найдётся
бин `k ≠ 0` с `A_k ≥ N·E/(N−1)` (среднее по `N−1` ненулевым бинам). -/
theorem exists_ge_average {N : ℕ} (hN : 1 < N) {A : ℕ → ℝ} {E : ℝ}
    (h0 : A 0 = 0) (hsum : (∑ k ∈ Finset.range N, A k) = (N : ℝ) * E) :
    ∃ k ∈ Finset.range N, k ≠ 0 ∧ (N : ℝ) * E / ((N : ℝ) - 1) ≤ A k := by
  by_contra h
  have hlt_all : ∀ k ∈ Finset.range N, k ≠ 0 → A k < (N : ℝ) * E / ((N : ℝ) - 1) := by
    intro k hk hk0
    exact lt_of_not_ge (fun hge => h ⟨k, hk, hk0, hge⟩)
  have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hs : (∑ k ∈ (Finset.range N).erase 0, A k) = (N : ℝ) * E := by
    have hsa := Finset.sum_erase_add (Finset.range N) A hmem
    rw [h0, add_zero] at hsa
    exact hsa.trans hsum
  have hlt : (∑ k ∈ (Finset.range N).erase 0, A k)
      < ∑ _k ∈ (Finset.range N).erase 0, ((N : ℝ) * E / ((N : ℝ) - 1)) :=
    Finset.sum_lt_sum
      (fun k hk => le_of_lt (hlt_all k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)))
      ⟨1, by rw [Finset.mem_erase, Finset.mem_range]; omega,
        hlt_all 1 (Finset.mem_range.mpr (by omega)) (by norm_num)⟩
  rw [hs, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ N)] at hlt
  have hE : ((N : ℝ) - 1) * ((N : ℝ) * E / ((N : ℝ) - 1)) = (N : ℝ) * E := by
    field_simp
  linarith

/-- **Энергопол (квадратичная форма)**: для любого окна-перестановки
`∃ k ≠ 0: L(N)² ≤ |X_k|²`, где `L(N)² = N²(N+1)/(3(N−1)²)`. -/
theorem energy_floor {N : ℕ} (hN : 1 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {x : ℕ → ℕ}
    (h1 : (∑ n ∈ Finset.range N, (x n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2)
    (h2 : (∑ n ∈ Finset.range N, (x n : ℝ) ^ 2)
      = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6) :
    ∃ k ∈ Finset.range N, k ≠ 0 ∧
      (N : ℝ) ^ 2 * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1) ^ 2)
        ≤ Complex.normSq (spec N ζ (winC N x) k) := by
  have hNpos : 0 < N := by omega
  have hE := winR_sum_sq hN h1 h2
  have hP := FlatWindows.parseval (N := N) (ω := ζ) hNpos hζ (winC N x)
  have hw : (∑ n ∈ Finset.range N, Complex.normSq (winC N x n))
      = ∑ n ∈ Finset.range N, winR N x n ^ 2 := by
    apply Finset.sum_congr rfl
    intro n _
    change Complex.normSq ((winR N x n : ℝ) : ℂ) = winR N x n ^ 2
    rw [Complex.normSq_ofReal]
    ring
  have hsum : (∑ k ∈ Finset.range N, Complex.normSq (spec N ζ (winC N x) k))
      = (N : ℝ) * ((N : ℝ) * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1))) := by
    rw [hP, hw, hE]
  obtain ⟨k, hk, hk0, hle⟩ := exists_ge_average (N := N) hN
    (A := fun k => Complex.normSq (spec N ζ (winC N x) k))
    (E := (N : ℝ) * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1)))
    (h0 := by rw [spec_zero_winC hN h1, Complex.normSq_zero]) hsum
  refine ⟨k, hk, hk0, ?_⟩
  have htarget : (N : ℝ) * ((N : ℝ) * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1))) / ((N : ℝ) - 1)
      = (N : ℝ) ^ 2 * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1) ^ 2) := by
    field_simp
  rw [← htarget]
  exact hle

/-- **Энергопол (значение `L(N)`)**: `L(N) = N/(N−1)·√((N+1)/3)` — тот же пол,
что и `energy_floor`, в виде нижней границы для нормы `‖X_k‖`. -/
theorem energy_floor_sqrt {N : ℕ} (hN : 1 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {x : ℕ → ℕ}
    (h1 : (∑ n ∈ Finset.range N, (x n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2)
    (h2 : (∑ n ∈ Finset.range N, (x n : ℝ) ^ 2)
      = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6) :
    ∃ k ∈ Finset.range N, k ≠ 0 ∧
      (N : ℝ) / ((N : ℝ) - 1) * Real.sqrt (((N : ℝ) + 1) / 3)
        ≤ ‖spec N ζ (winC N x) k‖ := by
  obtain ⟨k, hk, hk0, hle⟩ := energy_floor hN hζ h1 h2
  refine ⟨k, hk, hk0, ?_⟩
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hLpos : (0 : ℝ) ≤ (N : ℝ) / ((N : ℝ) - 1) * Real.sqrt (((N : ℝ) + 1) / 3) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) hden.le) (Real.sqrt_nonneg _)
  have hsq : ((N : ℝ) / ((N : ℝ) - 1) * Real.sqrt (((N : ℝ) + 1) / 3)) ^ 2
      = (N : ℝ) ^ 2 * ((N : ℝ) + 1) / (3 * ((N : ℝ) - 1) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hle' : ((N : ℝ) / ((N : ℝ) - 1) * Real.sqrt (((N : ℝ) + 1) / 3)) ^ 2
      ≤ ‖spec N ζ (winC N x) k‖ ^ 2 := by
    rw [hsq]
    rw [Complex.normSq_eq_norm_sq] at hle
    exact hle
  have hs := Real.sqrt_le_sqrt hle'
  rwa [Real.sqrt_sq hLpos, Real.sqrt_sq (norm_nonneg _)] at hs

/-- **Равенство в энергополе ⇔ плоскость**: если все бины `k ≠ 0` не превосходят пол,
то все они равны полу (`|X_k|² ≡ L(N)²`) — сумма энергий не оставляет выбора. -/
theorem flat_of_floor_attained {N : ℕ} (hN : 1 < N) {A : ℕ → ℝ} {E : ℝ}
    (h0 : A 0 = 0) (hsum : (∑ k ∈ Finset.range N, A k) = (N : ℝ) * E)
    (hle : ∀ k ∈ Finset.range N, k ≠ 0 → A k ≤ (N : ℝ) * E / ((N : ℝ) - 1)) :
    ∀ k ∈ Finset.range N, k ≠ 0 → A k = (N : ℝ) * E / ((N : ℝ) - 1) := by
  intro k0 hk0 hk0ne
  by_contra hne
  have hk0lt : A k0 < (N : ℝ) * E / ((N : ℝ) - 1) :=
    lt_of_le_of_ne (hle k0 hk0 hk0ne) hne
  have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hs : (∑ k ∈ (Finset.range N).erase 0, A k) = (N : ℝ) * E := by
    have hsa := Finset.sum_erase_add (Finset.range N) A hmem
    rw [h0, add_zero] at hsa
    exact hsa.trans hsum
  have hlt : (∑ k ∈ (Finset.range N).erase 0, A k)
      < ∑ _k ∈ (Finset.range N).erase 0, ((N : ℝ) * E / ((N : ℝ) - 1)) :=
    Finset.sum_lt_sum
      (fun k hk => hle k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
      ⟨k0, by rw [Finset.mem_erase]; exact ⟨hk0ne, hk0⟩, hk0lt⟩
  rw [hs, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ N)] at hlt
  have hE : ((N : ℝ) - 1) * ((N : ℝ) * E / ((N : ℝ) - 1)) = (N : ℝ) * E := by
    have hpos : ((N : ℝ) - 1) ≠ 0 := by
      have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp
  linarith

/-- Точный энергопол при `N = 16`: `L(16)² = 4352/675` (отчёт: `L(16) = 2.539175…`). -/
theorem floor_sq_16 : ((16 : ℝ) / ((16 : ℝ) - 1) * Real.sqrt (((16 : ℝ) + 1) / 3)) ^ 2
    = 4352 / 675 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Точный энергопол при `N = 32`: `L(32)² = 11264/961` (отчёт: `L(32) = 3.423613…`). -/
theorem floor_sq_32 : ((32 : ℝ) / ((32 : ℝ) - 1) * Real.sqrt (((32 : ℝ) + 1) / 3)) ^ 2
    = 11264 / 961 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

-- ============================================================
-- §2. ИНВАРИАНТ τ (ТОЧНЫЙ КРИТЕРИЙ ПЛОСКОСТИ B1)
-- ============================================================

/-- Инвариант `τ(N) = N(3N²−7N+2)/12` (критерий B1: плоскость ⇔ все корреляции
`T_d = Σ_n x_n x_{n+d}`, `d ≠ 0`, равны `τ`). Для окна-перестановки `T_d ∈ ℤ`. -/
def tau (N : ℚ) : ℚ := N * (3 * N ^ 2 - 7 * N + 2) / 12

/-- Точное значение `τ(16) = 2632/3`. -/
theorem tau_16 : tau 16 = 2632 / 3 := by
  norm_num [tau]

/-- `τ(16) ∉ ℤ` — арифметический запрет плоскости при `N = 16`. -/
theorem tau_16_not_int : ¬ ∃ z : ℤ, tau 16 = (z : ℚ) := by
  rintro ⟨z, hz⟩
  rw [tau_16] at hz
  have hz3 : (3 : ℚ) * (z : ℚ) = 2632 := by linarith
  have hz3' : ((3 * z : ℤ) : ℚ) = (2632 : ℚ) := by push_cast; linarith
  have hz4 : 3 * z = 2632 := by exact_mod_cast hz3'
  have hdiv : (3 : ℤ) ∣ 2632 := ⟨z, by linarith⟩
  norm_num at hdiv

/-- Точное значение `τ(32) = 7600` (целое — арифметического запрета нет). -/
theorem tau_32 : tau 32 = 7600 := by
  norm_num [tau]

/-- `τ(32) ∈ ℤ`: явный целочисленный свидетель. -/
theorem tau_32_int : ∃ z : ℤ, tau 32 = (z : ℚ) :=
  ⟨7600, by rw [tau_32]; norm_num⟩

/-- **Необходимое условие плоскости** (критерий B1): если все корреляции `T_d`, `d ≠ 0`,
равны `τ`, то `τ` целое (ибо `T_d ∈ ℤ`). -/
theorem flat_requires_int_tau {N : ℕ} (hN : 2 ≤ N) {x : ℕ → ℤ} {t : ℚ}
    (hT : ∀ d, d ≠ 0 → d < N →
      ((∑ n ∈ Finset.range N, x n * x ((n + d) % N) : ℤ) : ℚ) = t) :
    ∃ z : ℤ, t = (z : ℚ) :=
  ⟨_, (hT 1 (by norm_num) (by omega)).symm⟩

/-- **Плоскость при `N = 16` невозможна**: не существует целочисленного окна, у которого
все корреляции `T_d` (`d ≠ 0`, `d < 16`) равны `τ(16) = 2632/3`. -/
theorem no_flat_16 (x : ℕ → ℤ) :
    ¬ (∀ d, d ≠ 0 → d < 16 →
      ((∑ n ∈ Finset.range 16, x n * x ((n + d) % 16) : ℤ) : ℚ) = tau 16) := by
  intro hT
  obtain ⟨z, hz⟩ := flat_requires_int_tau (N := 16) (by norm_num) hT
  exact tau_16_not_int ⟨z, hz⟩

section Witnesses16

/-- Окно-витрина `N = 16` (SFM-рекорд отчёта §5.2):
`[12,2,13,5,8,1,6,11,7,3,9,4,0,14,15,10]`. -/
def x16sfm : ℕ → ℤ
  | 0 => 12 | 1 => 2 | 2 => 13 | 3 => 5 | 4 => 8 | 5 => 1 | 6 => 6 | 7 => 11
  | 8 => 7 | 9 => 3 | 10 => 9 | 11 => 4 | 12 => 0 | 13 => 14 | 14 => 15 | 15 => 10
  | _ => 0

/-- Окно-витрина `N = 16` (peak-рекорд отчёта §5.2):
`[13,6,1,14,10,11,3,12,7,4,2,8,0,5,15,9]`. -/
def x16peak : ℕ → ℤ
  | 0 => 13 | 1 => 6 | 2 => 1 | 3 => 14 | 4 => 10 | 5 => 11 | 6 => 3 | 7 => 12
  | 8 => 7 | 9 => 4 | 10 => 2 | 11 => 8 | 12 => 0 | 13 => 5 | 14 => 15 | 15 => 9
  | _ => 0

/-- Корреляция `T_d = Σ_n x_n x_{n+d}` (циклическая по модулю `16`). -/
def corr16 (x : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ n ∈ Finset.range 16, x n * x ((n + d) % 16)

/-- Свидетель: `T_8 = 882` для SFM-окна; дефицит `T_8 − τ(16) = 14/3` (в единицах
отчёта `D = 12·14/3 = 56`). -/
theorem x16sfm_T8 : corr16 x16sfm 8 = 882 := by decide

/-- Свидетель: дефицит SFM-окна при `d = 8`: `|T_8 − τ(16)| = 14/3`. -/
theorem x16sfm_deficit : (882 : ℚ) - tau 16 = 14 / 3 := by
  rw [tau_16]; norm_num

/-- Свидетель: `T_2 = 872` для peak-окна; дефицит `τ(16) − T_2 = 16/3`
(в единицах отчёта `D = 12·16/3 = 64`). -/
theorem x16peak_T2 : corr16 x16peak 2 = 872 := by decide

/-- Свидетель: дефицит peak-окна при `d = 2`: `τ(16) − T_2 = 16/3`. -/
theorem x16peak_deficit : tau 16 - (872 : ℚ) = 16 / 3 := by
  rw [tau_16]; norm_num

end Witnesses16

-- ============================================================
-- §3. ZADOFF–CHU: ЧИРП, ПЛОСКОСТЬ И ГРЕБЁНКИ
-- ============================================================

/-- **ZC-окно (чирп)**: `w_n = ω^{q n²}`; `ω` предполагается примитивным корнем степени `2N`
(тогда «полуугловой» множитель `e^{iπ q n²/N}`: `exp(iπ/N) = ω`). -/
def zc (ω : ℂ) (q : ℕ) : ℕ → ℂ := fun n => ω ^ (q * n ^ 2)

/-- **Периодичность чирпа** (при чётном `N`): `w_{n+N} = w_n`, ибо `ω^{qN²} = 1`
(добавка `q(2nN + N²)` кратна `2N`). -/
theorem zc_period {N : ℕ} (hN : 0 < N) (h2 : 2 ∣ N) {ω : ℂ} (hω : ω ^ (2 * N) = 1)
    (q : ℕ) : ∀ n, zc ω q (n + N) = zc ω q n := by
  intro n
  unfold zc
  have hdvd : 2 * N ∣ q * N ^ 2 := by
    obtain ⟨m, rfl⟩ := h2
    exact ⟨q * m, by ring⟩
  have hsplit : q * (n + N) ^ 2 = q * n ^ 2 + (2 * N * (n * q) + q * N ^ 2) := by ring
  rw [hsplit, pow_add, pow_add]
  rw [show ω ^ (2 * N * (n * q)) = 1 by rw [pow_mul, hω, one_pow],
    show ω ^ (q * N ^ 2) = 1 by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, hω, one_pow],
    mul_one, mul_one]

/-- Итерация периодичности: `f (a + N·t) = f a`. -/
lemma period_iter {f : ℕ → ℂ} {N : ℕ} (hper : ∀ n, f (n + N) = f n) (a : ℕ) :
    ∀ t : ℕ, f (a + N * t) = f a := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      have h : a + N * (t + 1) = (a + N * t) + N := by ring
      rw [h, hper, ih]

/-- **Сдвиг блока для `N`-периодической последовательности**:
`Σ_{n<N} f(n+m) = Σ_{n<N} f(n)`. -/
lemma sum_range_shift {f : ℕ → ℂ} {N : ℕ} (hN : 0 < N) (hper : ∀ n, f (n + N) = f n)
    (m : ℕ) : (∑ n ∈ Finset.range N, f (n + m)) = ∑ n ∈ Finset.range N, f n := by
  calc (∑ n ∈ Finset.range N, f (n + m))
      = ∑ n ∈ Finset.range N, f ((n + m) % N) := by
        apply Finset.sum_congr rfl
        intro n _
        conv_lhs => rw [← Nat.mod_add_div (n + m) N]
        exact period_iter hper ((n + m) % N) ((n + m) / N)
    _ = ∑ n ∈ Finset.range N, f n := FlatWindows.cyclic_reindex hN m f

/-- Приведение показателя: из `a ≡ b [MOD n]` и `ω^n = 1` следует `ω^a = ω^b`. -/
lemma pow_eq_of_modEq {ω : ℂ} {n : ℕ} (hn : 0 < n) (hω : ω ^ n = 1) {a b : ℕ}
    (h : a ≡ b [MOD n]) : ω ^ a = ω ^ b := by
  rw [FlatWindows.pow_mod hn hω a, FlatWindows.pow_mod hn hω b, h]

/-- **Фазовое тождество чирпа** (случай `gcd(q,N)=1` через `q·m ≡ k (MOD N)`):
`ω^{q m²}·X_k = X_0`. Идея — сдвиг суммирования `n ↦ n + m` (полный квадрат):
`q n² + 2nk + qm² = q(n+m)² + 2n(k − qm)`, а `ω^{2n(k−qm)} = 1`. -/
lemma zc_phase {N q k m : ℕ} {ω : ℂ} (hN : 0 < N) (h2 : 2 ∣ N) (hω : ω ^ (2 * N) = 1)
    (hm : q * m ≡ k [MOD N]) :
    ω ^ (q * m ^ 2) * spec N (ω ^ 2) (zc ω q) k = spec N (ω ^ 2) (zc ω q) 0 := by
  have h2Npos : 0 < 2 * N := by omega
  have hX0 : spec N (ω ^ 2) (zc ω q) 0 = ∑ n ∈ Finset.range N, zc ω q n := by
    unfold spec zc
    apply Finset.sum_congr rfl
    intro n _
    rw [show n * 0 = 0 by ring, pow_zero, mul_one]
  have hL : ω ^ (q * m ^ 2) * spec N (ω ^ 2) (zc ω q) k
      = ∑ n ∈ Finset.range N, zc ω q (n + m) := by
    unfold spec zc
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    -- сравнение показателей по модулю 2N: 2n(qm) ≡ 2n·k
    have hmul : 2 * n * (q * m) ≡ 2 * n * k [MOD 2 * N] := by
      have h1 : (2 * n) * (q * m) ≡ (2 * n) * k [MOD (2 * n) * N] :=
        Nat.ModEq.mul_left' (2 * n) hm
      exact Nat.ModEq.of_dvd ⟨n, by ring⟩ h1
    have h2b : q * (n + m) ^ 2 ≡ q * n ^ 2 + q * m ^ 2 + 2 * n * k [MOD 2 * N] := by
      have hthis := hmul.add_left (q * n ^ 2 + q * m ^ 2)
      simpa only [show q * n ^ 2 + q * m ^ 2 + 2 * n * (q * m) = q * (n + m) ^ 2 by ring]
        using hthis
    have h3 : q * m ^ 2 + (q * n ^ 2 + 2 * (n * k)) ≡ q * (n + m) ^ 2 [MOD 2 * N] := by
      have heq1 : q * m ^ 2 + (q * n ^ 2 + 2 * (n * k)) = q * n ^ 2 + q * m ^ 2 + 2 * n * k := by
        ring
      rw [heq1]
      exact h2b.symm
    have hone : ω ^ (q * m ^ 2) * (ω ^ (q * n ^ 2) * (ω ^ 2) ^ (n * k)) = ω ^ (q * (n + m) ^ 2) := by
      rw [show (ω ^ 2) ^ (n * k) = ω ^ (2 * (n * k)) by rw [← pow_mul]]
      rw [← pow_add, ← pow_add]
      exact pow_eq_of_modEq h2Npos hω h3
    rw [hone]
  rw [hL, hX0]
  exact sum_range_shift hN (zc_period hN h2 hω q) m

/-- **Разрешимость сравнения `q·m ≡ k`** при `Coprime q N`: умножение на `q` обратимо
по модулю `N` (обратный элемент в `ZMod N`). -/
theorem exists_mul_modEq_of_coprime {N q k : ℕ} (hN : 0 < N) (hq : Nat.Coprime q N) :
    ∃ m : ℕ, q * m ≡ k [MOD N] := by
  haveI : NeZero N := ⟨by omega⟩
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime q hq
  let m : ℕ := (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (k : ZMod N)).val
  refine ⟨m, ?_⟩
  have hu : (u : ZMod N) = (q : ZMod N) := ZMod.coe_unitOfCoprime q hq
  have hm : ((q * m : ℕ) : ZMod N) = (k : ZMod N) := by
    calc ((q * m : ℕ) : ZMod N) = (q : ZMod N) * (m : ZMod N) := by push_cast; ring
      _ = (q : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (k : ZMod N)) := by
            simp only [m, ZMod.natCast_zmod_val]
      _ = (k : ZMod N) := by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  exact (ZMod.natCast_eq_natCast_iff _ k N).mp hm

/-- **Плоскость ZC при `gcd(q,N) = 1`**: все бины `k ≠ 0` имеют `|X_k|² = N`
(чирп — perfect sequence). Точная форма отчёта: `|X_k| = √N`, `SFM = 1` при `gcd(q,N)=1`. -/
theorem zc_flat {N : ℕ} (hN : 1 < N) (h2 : 2 ∣ N) {ω : ℂ} (hω : IsPrimitiveRoot ω (2 * N))
    {q : ℕ} (hq : Nat.Coprime q N) {k : ℕ} (hk : k < N) :
    Complex.normSq (spec N (ω ^ 2) (zc ω q) k) = N := by
  have hNpos : 0 < N := by omega
  have h2Npos : 0 < 2 * N := by omega
  have hω2N : ω ^ (2 * N) = 1 := hω.pow_eq_one
  have hζ : IsPrimitiveRoot (ω ^ 2) N := hω.pow h2Npos (by ring)
  have hconst : ∀ k, k < N → Complex.normSq (spec N (ω ^ 2) (zc ω q) k)
      = Complex.normSq (spec N (ω ^ 2) (zc ω q) 0) := by
    intro k hk
    obtain ⟨m, hm⟩ := exists_mul_modEq_of_coprime hNpos hq
    have hphase := congrArg Complex.normSq (zc_phase hNpos h2 hω2N hm)
    rw [Complex.normSq_mul] at hphase
    have hunit : Complex.normSq (ω ^ (q * m ^ 2)) = 1 := by
      have hmul : ‖ω ^ (q * m ^ 2)‖ = 1 := by
        rw [norm_pow, FlatWindows.norm_eq_one_of_pow_eq_one h2Npos hω2N, one_pow]
      rw [Complex.normSq_eq_norm_sq, hmul]
      norm_num
    rw [hunit, one_mul] at hphase
    exact hphase
  have hP := FlatWindows.parseval (N := N) (ω := ω ^ 2) hNpos hζ (zc ω q)
  have hw0 : (∑ n ∈ Finset.range N, Complex.normSq (zc ω q n)) = (N : ℝ) := by
    calc (∑ n ∈ Finset.range N, Complex.normSq (zc ω q n))
        = ∑ _n ∈ Finset.range N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro n _
          have hmul : ‖ω ^ (q * n ^ 2)‖ = 1 := by
            rw [norm_pow, FlatWindows.norm_eq_one_of_pow_eq_one h2Npos hω2N, one_pow]
          unfold zc
          rw [Complex.normSq_eq_norm_sq, hmul]
          norm_num
      _ = (N : ℝ) := by simp
  have hsum0 : (∑ k ∈ Finset.range N, Complex.normSq (spec N (ω ^ 2) (zc ω q) k))
      = (N : ℝ) * Complex.normSq (spec N (ω ^ 2) (zc ω q) 0) := by
    calc (∑ k ∈ Finset.range N, Complex.normSq (spec N (ω ^ 2) (zc ω q) k))
        = ∑ _k ∈ Finset.range N, Complex.normSq (spec N (ω ^ 2) (zc ω q) 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hconst k (Finset.mem_range.mp hk)
      _ = (N : ℝ) * Complex.normSq (spec N (ω ^ 2) (zc ω q) 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hX0 : Complex.normSq (spec N (ω ^ 2) (zc ω q) 0) = (N : ℝ) := by
    have hNN : (N : ℝ) * Complex.normSq (spec N (ω ^ 2) (zc ω q) 0)
        = (N : ℝ) * (N : ℝ) := by
      rw [← hsum0, hP, hw0]
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact mul_left_cancel₀ hNne hNN
  exact (hconst k hk).trans hX0

-- ============================================================
-- §4. ГРЕБЁНКИ ZADOFF–CHU (gcd(q,N) = g > 1)
-- ============================================================

/-- Реиндексация «блоками»: `Σ_{n<g·M} f n = Σ_{b<g} Σ_{a<M} f (a + M·b)`. -/
lemma sum_range_mul_factor {M g : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (g * M), f n)
      = ∑ b ∈ Finset.range g, ∑ a ∈ Finset.range M, f (a + M * b) := by
  induction g with
  | zero => simp
  | succ g ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [show g * M + a = a + M * g by ring]

/-- **`ε^{b²} = ε^b` при `ε² = 1`** (нужно для блочного разложения чирпа). -/
lemma pow_sq_of_sq_eq_one {ε : ℂ} (hε : ε ^ 2 = 1) (b : ℕ) : ε ^ (b ^ 2) = ε ^ b := by
  have h1 : ε ^ (b ^ 2) = ε ^ (b ^ 2 % 2) := FlatWindows.pow_mod (by norm_num : 0 < 2) hε (b ^ 2)
  have h2 : ε ^ b = ε ^ (b % 2) := FlatWindows.pow_mod (by norm_num : 0 < 2) hε b
  have hmod : b ^ 2 % 2 = b % 2 := by
    rw [pow_two, Nat.mul_mod]
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with h | h <;> simp [h]
  rw [h1, h2, hmod]

/-- **Разложение чирпа по `g` блокам длины `M`** (`N = g·M`, `q = g·q₁`):
`X_k = Y_k · Σ_{b<g} (ω^{qM²}·ω^{2Mk})^b`. -/
lemma zc_spec_decomp {N g M q₁ q : ℕ} {ω : ℂ} (hN : 0 < N) (hgM : g * M = N)
    (hq : q = g * q₁) (hω : ω ^ (2 * N) = 1) (k : ℕ) :
    spec N (ω ^ 2) (zc ω q) k
      = (∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * k)))
          * ∑ b ∈ Finset.range g, (ω ^ (q * M ^ 2) * ω ^ (2 * M * k)) ^ b := by
  have hstep : spec N (ω ^ 2) (zc ω q) k
      = ∑ n ∈ Finset.range N, ω ^ (q * n ^ 2 + 2 * (n * k)) := by
    unfold spec zc
    apply Finset.sum_congr rfl
    intro n _
    rw [show (ω ^ 2) ^ (n * k) = ω ^ (2 * (n * k)) by rw [← pow_mul], ← pow_add]
  have hqM : q * M = q₁ * N := by
    rw [hq]
    calc g * q₁ * M = q₁ * (g * M) := by ring
      _ = q₁ * N := by rw [hgM]
  have hqM2 : q * M ^ 2 = N * (q₁ * M) := by
    calc q * M ^ 2 = q * M * M := by ring
      _ = q₁ * N * M := by rw [hqM]
      _ = N * (q₁ * M) := by ring
  have hε : (ω ^ (q * M ^ 2)) ^ 2 = 1 := by
    rw [← pow_mul, show q * M ^ 2 * 2 = 2 * N * (q₁ * M) by rw [hqM2]; ring,
      pow_mul, hω, one_pow]
  have hεsq : ∀ b : ℕ, ω ^ (q * M ^ 2 * b ^ 2) = ω ^ (q * M ^ 2 * b) := by
    intro b
    have h := pow_sq_of_sq_eq_one hε b
    have h1 : ω ^ (q * M ^ 2 * b ^ 2) = (ω ^ (q * M ^ 2)) ^ (b ^ 2) :=
      pow_mul ω (q * M ^ 2) (b ^ 2)
    have h2 : ω ^ (q * M ^ 2 * b) = (ω ^ (q * M ^ 2)) ^ b :=
      pow_mul ω (q * M ^ 2) b
    rw [h1, h2, h]
  have hcross : ∀ a b : ℕ, ω ^ (2 * q * a * M * b) = 1 := by
    intro a b
    have h2qaMb : 2 * q * a * M * b = 2 * N * (q₁ * a * b) := by
      calc 2 * q * a * M * b = 2 * a * b * (q * M) := by ring
        _ = 2 * a * b * (q₁ * N) := by rw [hqM]
        _ = 2 * N * (q₁ * a * b) := by ring
    rw [h2qaMb, pow_mul, hω, one_pow]
  have hterm : ∀ a b : ℕ, ω ^ (q * (a + M * b) ^ 2 + 2 * ((a + M * b) * k))
      = ω ^ (q * a ^ 2 + 2 * (a * k)) * (ω ^ (q * M ^ 2) * ω ^ (2 * M * k)) ^ b := by
    intro a b
    have hexp : q * (a + M * b) ^ 2 + 2 * ((a + M * b) * k)
        = (q * a ^ 2 + 2 * (a * k))
          + (2 * q * a * M * b + q * M ^ 2 * b ^ 2 + 2 * M * b * k) := by ring
    rw [hexp]
    rw [pow_add ω (q * a ^ 2 + 2 * (a * k))
      (2 * q * a * M * b + q * M ^ 2 * b ^ 2 + 2 * M * b * k)]
    rw [pow_add ω (2 * q * a * M * b + q * M ^ 2 * b ^ 2) (2 * M * b * k)]
    rw [pow_add ω (2 * q * a * M * b) (q * M ^ 2 * b ^ 2)]
    rw [hcross a b, hεsq b]
    rw [show ω ^ (q * M ^ 2 * b) = (ω ^ (q * M ^ 2)) ^ b by rw [pow_mul]]
    rw [show ω ^ (2 * M * b * k) = (ω ^ (2 * M * k)) ^ b by
      rw [show 2 * M * b * k = 2 * M * k * b by ring, pow_mul]]
    simp only [one_mul]
    rw [mul_assoc, ← mul_pow]
  have hinner : ∀ b : ℕ, (∑ a ∈ Finset.range M,
        ω ^ (q * (a + M * b) ^ 2 + 2 * ((a + M * b) * k)))
      = ∑ a ∈ Finset.range M,
          ω ^ (q * a ^ 2 + 2 * (a * k)) * (ω ^ (q * M ^ 2) * ω ^ (2 * M * k)) ^ b :=
    fun b => Finset.sum_congr rfl (fun a _ => hterm a b)
  have hprod : (∑ b ∈ Finset.range g, ∑ a ∈ Finset.range M,
        ω ^ (q * a ^ 2 + 2 * (a * k)) * (ω ^ (q * M ^ 2) * ω ^ (2 * M * k)) ^ b)
      = (∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * k)))
        * ∑ b ∈ Finset.range g, (ω ^ (q * M ^ 2) * ω ^ (2 * M * k)) ^ b := by
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  rw [hstep, ← hgM, sum_range_mul_factor,
    Finset.sum_congr rfl (fun b _ => hinner b), hprod]

/-- Носитель гребёнки: `ρ_k = ω^{qM²}·ω^{2Mk} = 1`. -/
def combCarrier (ω : ℂ) (q M k : ℕ) : Prop := ω ^ (q * M ^ 2) * ω ^ (2 * M * k) = 1

/-- `ρ_k^g = 1` (при чётном `N`): носитель — «циклическая» структура. -/
lemma comb_rho_pow_g {N g M q₁ q k : ℕ} {ω : ℂ} (h2 : 2 ∣ N) (hgM : g * M = N)
    (hq : q = g * q₁) (hω : ω ^ (2 * N) = 1) :
    (ω ^ (q * M ^ 2) * ω ^ (2 * M * k)) ^ g = 1 := by
  have hqM : q * M = q₁ * N := by
    rw [hq]
    calc g * q₁ * M = q₁ * (g * M) := by ring
      _ = q₁ * N := by rw [hgM]
  obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left h2 q₁
  rw [mul_pow]
  have h1 : (ω ^ (q * M ^ 2)) ^ g = 1 := by
    rw [← pow_mul]
    have hexp : q * M ^ 2 * g = 2 * N * t := by
      calc q * M ^ 2 * g = q * M * (M * g) := by ring
        _ = q * M * N := by rw [mul_comm M g, hgM]
        _ = q₁ * N * N := by rw [hqM]
        _ = (2 * t) * N := by rw [show q₁ * N = 2 * t by rw [mul_comm, ht]]
        _ = 2 * N * t := by ring
    rw [hexp, pow_mul, hω, one_pow]
  have h2' : (ω ^ (2 * M * k)) ^ g = 1 := by
    rw [← pow_mul, show 2 * M * k * g = 2 * N * k by rw [← hgM]; ring, pow_mul, hω, one_pow]
  rw [h1, h2', mul_one]

/-- **Классификация носителя**: `ρ_k = 1 ⇔ k ≡ k₀ (MOD g)` для носителя `k₀ < g`. -/
lemma combCarrier_iff {N g M q₁ q k₀ : ℕ} {ω : ℂ} (hN : 0 < N) (h2 : 2 ∣ N)
    (hgM : g * M = N) (hq : q = g * q₁) (hω : IsPrimitiveRoot ω (2 * N)) (hk₀ : k₀ < g)
    (hcarr : combCarrier ω q M k₀) (k : ℕ) (hk : k < N) :
    combCarrier ω q M k ↔ k ≡ k₀ [MOD g] := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; rw [mul_zero] at hgM; omega
    · exact h
  unfold combCarrier at hcarr ⊢
  constructor
  · intro hk1
    have hωne : ω ^ (q * M ^ 2) ≠ 0 :=
      pow_ne_zero _ (FlatWindows.omega_ne_zero (by omega : 0 < 2 * N) hω.pow_eq_one)
    have hpow : ω ^ (2 * M * k) = ω ^ (2 * M * k₀) :=
      mul_left_cancel₀ hωne (by rw [hk1, hcarr])
    have hfin : IsOfFinOrder ω :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * N, by omega, hω.pow_eq_one⟩
    have hmodeq : 2 * M * k ≡ 2 * M * k₀ [MOD 2 * N] := by
      have h := (IsOfFinOrder.pow_eq_pow_iff_modEq hfin).mp hpow
      rwa [← hω.eq_orderOf] at h
    have hgcd : (2 * N).gcd (2 * M) = 2 * M := by
      rw [show 2 * N = (2 * g) * M by rw [← hgM]; ring]
      rw [Nat.gcd_mul_right, Nat.gcd_eq_right (dvd_mul_right 2 g)]
    have hres := Nat.ModEq.cancel_left_div_gcd (show 0 < 2 * N by omega) hmodeq
    rwa [hgcd, show 2 * N / (2 * M) = g by
      rw [← hgM, show 2 * (g * M) = g * (2 * M) by ring,
        Nat.mul_comm g (2 * M), Nat.mul_div_right g (by omega : 0 < 2 * M)]] at hres
  · intro hkmod
    have hmul : 2 * M * k ≡ 2 * M * k₀ [MOD 2 * N] := by
      have h1 := Nat.ModEq.mul_left' (2 * M) hkmod
      rwa [show (2 * M) * g = 2 * N by rw [← hgM]; ring] at h1
    have hpow : ω ^ (2 * M * k) = ω ^ (2 * M * k₀) := by
      have hfin : IsOfFinOrder ω :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * N, by omega, hω.pow_eq_one⟩
      rw [IsOfFinOrder.pow_eq_pow_iff_modEq hfin, ← hω.eq_orderOf]
      exact hmul
    rw [hpow, hcarr]

/-- **Сдвиг по носителю**: `|Y(j)| = |Y(j')|`, где `Y(j) = Σ_{a<M} ω^{qa²+2ak₀}·(ω^{2g})^{aj}`
(сдвиг `a ↦ a+m` с `q₁·m ≡ j − j' (MOD M)`). -/
lemma comb_shift {N g M q₁ q : ℕ} {ω : ℂ} {k₀ : ℕ}
    (hN : 0 < N) (h2 : 2 ∣ N) (hgM : g * M = N) (hq : q = g * q₁)
    (hcop : Nat.Coprime q₁ M) (hω : IsPrimitiveRoot ω (2 * N)) (hk₀ : k₀ < g)
    (hcarr : combCarrier ω q M k₀) (j j' : ℕ) (hj : j < M) (hj' : j' < M) :
    Complex.normSq (∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j))
      = Complex.normSq (∑ a ∈ Finset.range M,
          ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j')) := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; rw [mul_zero] at hgM; omega
    · exact h
  have hω2N : ω ^ (2 * N) = 1 := hω.pow_eq_one
  obtain ⟨m, hm⟩ := exists_mul_modEq_of_coprime hMpos hcop (k := j + M - j')
  have hjmod : q₁ * m + j' ≡ j [MOD M] := by
    have h1 : q₁ * m + j' ≡ (j + M - j') + j' [MOD M] := Nat.ModEq.add_right j' hm
    have h2 : (j + M - j') + j' = j + M := by omega
    rw [h2] at h1
    have h4 : (j + M) ≡ j [MOD M] := by
      show (j + M) % M = j % M
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    exact h1.trans h4
  have hτM : (ω ^ (2 * g)) ^ M = 1 := by
    rw [← pow_mul, show 2 * g * M = 2 * N by rw [← hgM]; ring, hω2N]
  have hωnorm : ∀ e : ℕ, Complex.normSq (ω ^ e) = 1 := by
    intro e
    rw [Complex.normSq_eq_norm_sq, norm_pow,
      FlatWindows.norm_eq_one_of_pow_eq_one (by omega : 0 < 2 * N) hω2N, one_pow]
    norm_num
  have hqM : q * M = q₁ * N := by
    rw [hq]
    calc g * q₁ * M = q₁ * (g * M) := by ring
      _ = q₁ * N := by rw [hgM]
  have hunitpow : ∀ e : ℕ, Complex.normSq ((ω ^ (2 * g)) ^ e) = 1 := by
    intro e
    rw [← pow_mul]
    exact hωnorm (2 * g * e)
  have hper : ∀ a : ℕ,
      ω ^ (q * (a + M) ^ 2 + 2 * ((a + M) * k₀)) * (ω ^ (2 * g)) ^ ((a + M) * j')
        = ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j') := by
    intro a
    have hc1 : ω ^ (2 * q * a * M) = 1 := by
      have h2q : 2 * q * a * M = 2 * N * (q₁ * a) := by
        calc 2 * q * a * M = 2 * a * (q * M) := by ring
          _ = 2 * a * (q₁ * N) := by rw [hqM]
          _ = 2 * N * (q₁ * a) := by ring
      rw [h2q, pow_mul, hω2N, one_pow]
    have hc3 : (ω ^ (2 * g)) ^ (M * j') = 1 := by
      rw [← pow_mul, show 2 * g * (M * j') = 2 * N * j' by rw [← hgM]; ring, pow_mul, hω2N, one_pow]
    have hexp : q * (a + M) ^ 2 + 2 * ((a + M) * k₀)
        = (q * a ^ 2 + 2 * (a * k₀)) + 2 * q * a * M + (q * M ^ 2 + 2 * M * k₀) := by
      ring
    rw [hexp]
    rw [show (ω ^ (2 * g)) ^ ((a + M) * j')
        = (ω ^ (2 * g)) ^ (a * j') * (ω ^ (2 * g)) ^ (M * j') by
        rw [show (a + M) * j' = a * j' + M * j' by ring, pow_add]]
    rw [pow_add ω ((q * a ^ 2 + 2 * (a * k₀)) + 2 * q * a * M) (q * M ^ 2 + 2 * M * k₀)]
    rw [pow_add ω (q * a ^ 2 + 2 * (a * k₀)) (2 * q * a * M)]
    rw [pow_add ω (q * M ^ 2) (2 * M * k₀)]
    rw [hc1, hcarr, hc3]
    simp only [mul_one, one_mul]
  have hshift : (∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j'))
      = ∑ a ∈ Finset.range M,
          ω ^ (q * (a + m) ^ 2 + 2 * ((a + m) * k₀)) * (ω ^ (2 * g)) ^ ((a + m) * j') :=
    (sum_range_shift hMpos hper m).symm
  have hqm : q * m + g * j' ≡ g * j [MOD N] := by
    have h1 : g * (q₁ * m + j') ≡ g * j [MOD g * M] := Nat.ModEq.mul_left' g hjmod
    rw [show g * M = N by rw [hgM],
      show g * (q₁ * m + j') = q * m + g * j' by rw [hq]; ring] at h1
    exact h1
  have hexp : ∀ a : ℕ, (q * (a + m) ^ 2 + 2 * ((a + m) * k₀)) + 2 * g * ((a + m) * j')
      ≡ ((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
        + ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)) [MOD 2 * N] := by
    intro a
    have hq2 : 2 * a * (q * m + g * j') ≡ 2 * a * (g * j) [MOD 2 * a * N] :=
      Nat.ModEq.mul_left' (2 * a) hqm
    have hq3 : 2 * a * (q * m + g * j') ≡ 2 * a * (g * j) [MOD 2 * N] :=
      Nat.ModEq.of_dvd ⟨a, by ring⟩ hq2
    have e1 : (q * (a + m) ^ 2 + 2 * ((a + m) * k₀)) + 2 * g * ((a + m) * j')
            + 2 * g * (a * j)
        = ((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
            + ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)) + 2 * a * (q * m + g * j') := by
      ring
    have e2 : 2 * a * (g * j) = 2 * g * (a * j) := by ring
    have h4 : (q * (a + m) ^ 2 + 2 * ((a + m) * k₀)) + 2 * g * ((a + m) * j')
            + 2 * g * (a * j)
        ≡ ((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
            + ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)) + 2 * a * (q * m + g * j')
          [MOD 2 * N] := by
      rw [e1]
    have h5 : ((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
            + ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)) + 2 * a * (q * m + g * j')
        ≡ ((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
            + ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)) + 2 * g * (a * j) [MOD 2 * N] := by
      have hh := hq3.add_left (((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
        + ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)))
      rwa [e2] at hh
    have h6 : (q * (a + m) ^ 2 + 2 * ((a + m) * k₀)) + 2 * g * ((a + m) * j')
            + 2 * g * (a * j)
        ≡ ((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
            + ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)) + 2 * g * (a * j) [MOD 2 * N] :=
      h4.trans h5
    exact Nat.ModEq.add_right_cancel' (2 * g * (a * j)) h6
  have hone : ∀ a : ℕ,
      ω ^ (q * (a + m) ^ 2 + 2 * ((a + m) * k₀)) * (ω ^ (2 * g)) ^ ((a + m) * j')
        = (ω ^ (q * m ^ 2 + 2 * (m * k₀)) * (ω ^ (2 * g)) ^ (m * j'))
            * (ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j)) := by
    intro a
    rw [show (ω ^ (2 * g)) ^ ((a + m) * j') = ω ^ (2 * g * ((a + m) * j')) by rw [← pow_mul],
      show (ω ^ (2 * g)) ^ (m * j') = ω ^ (2 * g * (m * j')) by rw [← pow_mul],
      show (ω ^ (2 * g)) ^ (a * j) = ω ^ (2 * g * (a * j)) by rw [← pow_mul]]
    rw [← pow_add ω (q * m ^ 2 + 2 * (m * k₀)) (2 * g * (m * j'))]
    rw [← pow_add ω (q * a ^ 2 + 2 * (a * k₀)) (2 * g * (a * j))]
    rw [← pow_add ω (q * (a + m) ^ 2 + 2 * ((a + m) * k₀)) (2 * g * ((a + m) * j'))]
    rw [← pow_add ω ((q * m ^ 2 + 2 * (m * k₀)) + 2 * g * (m * j'))
      ((q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j))]
    exact pow_eq_of_modEq (by omega : 0 < 2 * N) hω2N (hexp a)
  have hphase : (ω ^ (q * m ^ 2 + 2 * (m * k₀)) * (ω ^ (2 * g)) ^ (m * j'))
      = (ω ^ (q * m ^ 2) * ω ^ (2 * (m * k₀))) * (ω ^ (2 * g)) ^ (m * j') := by
    rw [pow_add]
  have hfinal : (∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j'))
      = (ω ^ (q * m ^ 2 + 2 * (m * k₀)) * (ω ^ (2 * g)) ^ (m * j'))
          * ∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j) := by
    rw [hshift]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => hone a)
  rw [hfinal, Complex.normSq_mul]
  have hph : Complex.normSq (ω ^ (q * m ^ 2 + 2 * (m * k₀)) * (ω ^ (2 * g)) ^ (m * j')) = 1 := by
    rw [Complex.normSq_mul]
    rw [show Complex.normSq (ω ^ (q * m ^ 2 + 2 * (m * k₀))) = 1 by
      rw [show ω ^ (q * m ^ 2 + 2 * (m * k₀)) = ω ^ (q * m ^ 2) * ω ^ (2 * (m * k₀)) by rw [pow_add]]
      rw [Complex.normSq_mul, hωnorm, hωnorm, mul_one]]
    rw [hunitpow, mul_one]
  rw [hph, one_mul]

/-- **Гребёнка ZC** (`gcd(q,N) = g`, чётное `N`): нули вне класса `k ≡ k₀ (MOD g)`;
на классе `|X_k|² = N·g` (`|X_k| = √(N·g)` — «гребёнка» отчёта §4.1). -/
theorem zc_comb {N g M q₁ q : ℕ} {ω : ℂ} {k₀ : ℕ}
    (hN : 0 < N) (h2 : 2 ∣ N) (hgM : g * M = N) (hq : q = g * q₁)
    (hcop : Nat.Coprime q₁ M) (hω : IsPrimitiveRoot ω (2 * N))
    (hk₀ : k₀ < g) (hcarr : combCarrier ω q M k₀) :
    (∀ k, k < N → ¬ k ≡ k₀ [MOD g] → spec N (ω ^ 2) (zc ω q) k = 0) ∧
    (∀ k, k < N → k ≡ k₀ [MOD g] →
      Complex.normSq (spec N (ω ^ 2) (zc ω q) k) = ((N * g : ℕ) : ℝ)) := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; rw [mul_zero] at hgM; omega
    · exact h
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h; rw [zero_mul] at hgM; omega
    · exact h
  have hω2N : ω ^ (2 * N) = 1 := hω.pow_eq_one
  have hτ : IsPrimitiveRoot (ω ^ (2 * g)) M := by
    have hω2 : IsPrimitiveRoot (ω ^ 2) N := hω.pow (by omega : 0 < 2 * N) (by ring)
    have hg : N.gcd g = g := Nat.gcd_eq_right ⟨M, by rw [← hgM]⟩
    have hprim : IsPrimitiveRoot ((ω ^ 2) ^ g) (N / g) := by
      have := hω2.pow_div_gcd g (by rw [hg]; omega)
      rwa [hg] at this
    rw [show N / g = M by rw [← hgM, Nat.mul_div_right M (by omega : 0 < g)]] at hprim
    simpa only [← pow_mul] using hprim
  have hωnorm : ∀ e : ℕ, Complex.normSq (ω ^ e) = 1 := by
    intro e
    rw [Complex.normSq_eq_norm_sq, norm_pow,
      FlatWindows.norm_eq_one_of_pow_eq_one (by omega : 0 < 2 * N) hω2N, one_pow]
    norm_num
  have hunitpow : ∀ e : ℕ, Complex.normSq ((ω ^ (2 * g)) ^ e) = 1 := by
    intro e
    rw [← pow_mul]
    exact hωnorm (2 * g * e)
  constructor
  · intro k hk hkmod
    have hiff := combCarrier_iff hN h2 hgM hq hω hk₀ hcarr k hk
    have hρ : ω ^ (q * M ^ 2) * ω ^ (2 * M * k) ≠ 1 := fun hc => hkmod (hiff.mp hc)
    rw [zc_spec_decomp hN hgM hq hω2N k]
    have hb : (∑ b ∈ Finset.range g, (ω ^ (q * M ^ 2) * ω ^ (2 * M * k)) ^ b) = 0 :=
      FlatWindows.geom_sum_eq_zero hρ (comb_rho_pow_g h2 hgM hq hω2N)
    rw [hb, mul_zero]
  · intro k hk hkmod
    have hiff := combCarrier_iff hN h2 hgM hq hω hk₀ hcarr k hk
    have hρ : ω ^ (q * M ^ 2) * ω ^ (2 * M * k) = 1 := hiff.mpr hkmod
    have hkmod' : k % g = k₀ := by
      have h : k % g = k₀ % g := hkmod
      rwa [Nat.mod_eq_of_lt hk₀] at h
    have hex : ∃ j : ℕ, k = k₀ + g * j := by
      have hdecomp := Nat.div_add_mod k g
      rw [hkmod'] at hdecomp
      exact ⟨k / g, by
        conv_lhs => rw [← hdecomp]
        exact Nat.add_comm _ _⟩
    obtain ⟨j, rfl⟩ := hex
    have hj : j < M := by
      have hk' : k₀ + g * j < g * M := by
        rw [← hgM] at hk
        exact hk
      have hle : g * j < g * M := by omega
      exact Nat.lt_of_mul_lt_mul_left hle
    rw [zc_spec_decomp hN hgM hq hω2N (k₀ + g * j)]
    have hb : (∑ b ∈ Finset.range g, (ω ^ (q * M ^ 2) * ω ^ (2 * M * (k₀ + g * j))) ^ b)
        = (g : ℂ) := by
      rw [Finset.sum_congr rfl (fun b _ => by rw [hρ, one_pow]), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hb]
    have hY : (∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * (k₀ + g * j))))
        = ∑ a ∈ Finset.range M,
            ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show q * a ^ 2 + 2 * (a * (k₀ + g * j)) = (q * a ^ 2 + 2 * (a * k₀)) + 2 * g * (a * j)
            by ring, pow_add,
        show (ω ^ (2 * g)) ^ (a * j) = ω ^ (2 * g * (a * j)) by rw [← pow_mul]]
    rw [hY]
    have hsum := FlatWindows.parseval (N := M) (ω := ω ^ (2 * g)) hMpos hτ
      (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀)))
    have hsum' : (∑ j' ∈ Finset.range M,
          Complex.normSq (spec M (ω ^ (2 * g)) (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j'))
        = (M : ℝ) * (M : ℝ) := by
      calc (∑ j' ∈ Finset.range M,
            Complex.normSq (spec M (ω ^ (2 * g)) (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j'))
          = (M : ℝ) * (∑ a ∈ Finset.range M,
              Complex.normSq (ω ^ (q * a ^ 2 + 2 * (a * k₀)))) := hsum
        _ = (M : ℝ) * (M : ℝ) := by
            rw [Finset.sum_congr rfl (fun a _ => hωnorm _), Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one]
    have hall : (∑ j' ∈ Finset.range M,
          Complex.normSq (spec M (ω ^ (2 * g)) (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j'))
        = (M : ℝ) * Complex.normSq (spec M (ω ^ (2 * g))
            (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j) := by
      calc (∑ j' ∈ Finset.range M,
            Complex.normSq (spec M (ω ^ (2 * g)) (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j'))
          = ∑ _j' ∈ Finset.range M, Complex.normSq (spec M (ω ^ (2 * g))
              (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j) :=
            Finset.sum_congr rfl (fun j' hj' =>
              (comb_shift hN h2 hgM hq hcop hω hk₀ hcarr j j' hj
                (Finset.mem_range.mp hj')).symm)
        _ = (M : ℝ) * Complex.normSq (spec M (ω ^ (2 * g))
              (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hYval : Complex.normSq (spec M (ω ^ (2 * g))
        (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j) = (M : ℝ) := by
      have hMM : (M : ℝ) * Complex.normSq (spec M (ω ^ (2 * g))
            (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j) = (M : ℝ) * (M : ℝ) := by
        rw [← hall, hsum']
      exact mul_left_cancel₀ (by exact_mod_cast (show M ≠ 0 by omega) : (M : ℝ) ≠ 0) hMM
    have hspec_eq : spec M (ω ^ (2 * g)) (fun a => ω ^ (q * a ^ 2 + 2 * (a * k₀))) j
        = ∑ a ∈ Finset.range M, ω ^ (q * a ^ 2 + 2 * (a * k₀)) * (ω ^ (2 * g)) ^ (a * j) := rfl
    rw [hspec_eq] at hYval
    rw [Complex.normSq_mul, hYval, Complex.normSq_natCast]
    have hcast : ((N * g : ℕ) : ℝ) = (M : ℝ) * ((g : ℝ) * (g : ℝ)) := by
      have hNM : (N : ℝ) = (M : ℝ) * (g : ℝ) := by
        rw [← hgM]; push_cast; ring
      rw [Nat.cast_mul, hNM]
      ring
    rw [hcast]

-- ============================================================
-- §5. ВИНЕРА–ХИНЧИНА И ВИТРИНЫ PERFECT-CAZAC (Лежандр-17, m-seq-15)
-- ============================================================

/-- **Винара–Хинчина (конечная форма)**: для вещественного окна
`|X_k|² = Σ_d r_d·ζ^{k·d}`, где `r_d = Σ_n w_n·w_{(n+d) mod N}` — циклическая
автокорреляция. (Ключ к perfect-CAZAC: плоская автокорреляция ⇔ плоский спектр.) -/
theorem normSq_spec_eq_correlation {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (w : ℕ → ℂ) (hw : ∀ n, conj (w n) = w n) (k : ℕ) :
    ((Complex.normSq (spec N ζ w k) : ℝ) : ℂ)
      = ∑ d ∈ Finset.range N, (∑ n ∈ Finset.range N, w n * w ((n + d) % N)) * ζ ^ (k * d) := by
  have hω : ζ ^ N = 1 := hζ.pow_eq_one
  have hconj : conj (spec N ζ w k)
      = ∑ m ∈ Finset.range N, w m * ζ ^ ((N - 1) * (m * k)) := by
    unfold spec
    rw [map_sum (starRingEnd ℂ)]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul (starRingEnd ℂ), hw m, FlatWindows.conj_pow hN hω (m * k)]
  have hX : spec N ζ w k = ∑ n ∈ Finset.range N, w n * ζ ^ (k * n) := by
    unfold spec
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_comm n k]
  have hcongr : ∀ m d : ℕ, (N - 1) * (m * k) + k * ((d + m) % N) ≡ k * d [MOD N] := by
    intro m d
    have h1 : k * ((d + m) % N) ≡ k * (d + m) [MOD N] := (Nat.mod_modEq (d + m) N).mul_left k
    have h2 : N * (m * k) + k * ((d + m) % N) ≡ 0 + k * (d + m) [MOD N] :=
      (dvd_mul_right N (m * k)).modEq_zero_nat.add h1
    rw [zero_add, Nat.mul_add, Nat.mul_comm k m] at h2
    have hL : N * (m * k) = (N - 1) * (m * k) + m * k := by
      calc N * (m * k) = ((N - 1) + 1) * (m * k) := by rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
        _ = (N - 1) * (m * k) + 1 * (m * k) := by rw [add_mul]
        _ = (N - 1) * (m * k) + m * k := by rw [one_mul]
    have h3 : (N - 1) * (m * k) + k * ((d + m) % N) + m * k ≡ k * d + m * k [MOD N] := by
      have h2' : ((N - 1) * (m * k) + m * k) + k * ((d + m) % N) ≡ k * d + m * k [MOD N] := by
        rwa [← hL]
      rwa [show ((N - 1) * (m * k) + m * k) + k * ((d + m) % N)
            = (N - 1) * (m * k) + k * ((d + m) % N) + m * k by ring] at h2'
    exact Nat.ModEq.add_right_cancel' (m * k) h3
  have hpair : ∀ m : ℕ, (∑ n ∈ Finset.range N, (w m * w n) * ζ ^ ((N - 1) * (m * k) + k * n))
      = ∑ d ∈ Finset.range N, (w m * w ((d + m) % N)) * ζ ^ (k * d) := by
    intro m
    have hcyc : (∑ d ∈ Finset.range N,
          (w m * w ((d + m) % N)) * ζ ^ ((N - 1) * (m * k) + k * ((d + m) % N)))
        = ∑ n ∈ Finset.range N, (w m * w n) * ζ ^ ((N - 1) * (m * k) + k * n) :=
      FlatWindows.cyclic_reindex hN m
        (fun n => (w m * w n) * ζ ^ ((N - 1) * (m * k) + k * n))
    rw [← hcyc]
    apply Finset.sum_congr rfl
    intro d _
    rw [show (w m * w ((d + m) % N)) * ζ ^ ((N - 1) * (m * k) + k * ((d + m) % N))
          = (w m * w ((d + m) % N)) * ζ ^ (k * d) by
      rw [pow_eq_of_modEq hN hω (hcongr m d)]]
  calc ((Complex.normSq (spec N ζ w k) : ℝ) : ℂ)
      = conj (spec N ζ w k) * spec N ζ w k := Complex.normSq_eq_conj_mul_self
    _ = (∑ m ∈ Finset.range N, w m * ζ ^ ((N - 1) * (m * k)))
          * ∑ n ∈ Finset.range N, w n * ζ ^ (k * n) := by rw [hconj, hX]
    _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (w m * w n) * ζ ^ ((N - 1) * (m * k) + k * n) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        rw [show (w m * ζ ^ ((N - 1) * (m * k))) * (w n * ζ ^ (k * n))
              = w m * w n * (ζ ^ ((N - 1) * (m * k)) * ζ ^ (k * n)) by ring, ← pow_add]
    _ = ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range N,
          (w m * w ((d + m) % N)) * ζ ^ (k * d) :=
        Finset.sum_congr rfl (fun m _ => hpair m)
    _ = ∑ d ∈ Finset.range N, (∑ m ∈ Finset.range N, w m * w ((m + d) % N)) * ζ ^ (k * d) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [show (d + m) % N = (m + d) % N by rw [Nat.add_comm]]

/-- **Perfect-CAZAC из плоской автокорреляции**: если `r_0 = N₁` и `r_d = −1` при `d ≠ 0`,
то `|X_k|² = N₁ + 1` при `k ≠ 0` (m-seq: `N₁ = N`; Лежандр χ_p: `N₁ = p − 1`). -/
theorem normSq_spec_of_perfect_corr {N N₁ : ℕ} (hN : 1 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (w : ℕ → ℂ) (hw : ∀ n, conj (w n) = w n) {k : ℕ} (hk0 : k ≠ 0) (hkN : k < N)
    (hr0 : (∑ n ∈ Finset.range N, w n * w n) = (N₁ : ℂ))
    (hcorr : ∀ d ∈ Finset.range N, d ≠ 0 →
      (∑ n ∈ Finset.range N, w n * w ((n + d) % N)) = -1) :
    Complex.normSq (spec N ζ w k) = ((N₁ + 1 : ℕ) : ℝ) := by
  have hNpos : 0 < N := by omega
  have hWK := normSq_spec_eq_correlation hNpos hζ w hw k
  have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr hNpos
  have herase1 : (∑ d ∈ (Finset.range N).erase 0,
        (∑ n ∈ Finset.range N, w n * w ((n + d) % N)) * ζ ^ (k * d))
      = -∑ d ∈ (Finset.range N).erase 0, ζ ^ (k * d) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hcorr d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)]
    ring
  have herase2 : (∑ d ∈ (Finset.range N).erase 0, ζ ^ (k * d)) = -1 := by
    have hgeo : (∑ d ∈ Finset.range N, ζ ^ (k * d)) = 0 :=
      FlatWindows.geom_sum_omega hNpos hζ.pow_eq_one k (by
        intro h
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) ((hζ.pow_eq_one_iff_dvd k).mp h))
          (by omega))
    have hsa := Finset.sum_erase_add (Finset.range N) (fun d => ζ ^ (k * d)) hmem
    rw [mul_zero, pow_zero] at hsa
    rw [hgeo] at hsa
    linear_combination hsa
  have hf0 : (∑ n ∈ Finset.range N, w n * w ((n + 0) % N)) * ζ ^ (k * 0) = (N₁ : ℂ) := by
    rw [mul_zero, pow_zero, mul_one]
    rw [← hr0]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
  have hrest : (∑ d ∈ (Finset.range N).erase 0,
        (∑ n ∈ Finset.range N, w n * w ((n + d) % N)) * ζ ^ (k * d)) = 1 := by
    rw [herase1, herase2]
    ring
  have hS : (∑ d ∈ Finset.range N, (∑ n ∈ Finset.range N, w n * w ((n + d) % N)) * ζ ^ (k * d))
      = (N₁ : ℂ) + 1 := by
    have hsa := Finset.sum_erase_add (Finset.range N)
      (fun d => (∑ n ∈ Finset.range N, w n * w ((n + d) % N)) * ζ ^ (k * d)) hmem
    rw [hrest, hf0] at hsa
    rw [← hsa]
    ring
  have hmain : Complex.normSq (spec N ζ w k) = (N₁ : ℝ) + 1 := by
    apply Complex.ofReal_inj.mp
    rw [hWK, hS]
    push_cast
    ring
  rwa [Nat.cast_add, Nat.cast_one]

/-- Окно Лежандра `χ₁₇` (значения `0..16`): perfect real-CAZAC периода 17. -/
def leg17 : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => -1 | 7 => -1
  | 8 => 1 | 9 => 1 | 10 => -1 | 11 => -1 | 12 => -1 | 13 => 1 | 14 => -1 | 15 => 1
  | 16 => 1
  | _ => 0

/-- Комплексная форма окна Лежандра-17. -/
def leg17C : ℕ → ℂ := fun n => (leg17 n : ℂ)

/-- Автокорреляция Лежандра-17 (точная, решёткой `decide`): `r_0 = 16`, `r_d = −1`. -/
theorem leg17_corr :
    (∀ d : Fin 17, d ≠ 0 → (∑ n ∈ Finset.range 17, leg17 n * leg17 ((n + d.val) % 17)) = -1)
      ∧ (∑ n ∈ Finset.range 17, leg17 n * leg17 n) = 16 := by
  constructor <;> decide

/-- Автокорреляция Лежандра-17 в `ℂ`. -/
theorem leg17_corrC :
    (∀ d ∈ Finset.range 17, d ≠ 0 →
      (∑ n ∈ Finset.range 17, leg17C n * leg17C ((n + d) % 17)) = (-1 : ℂ))
      ∧ (∑ n ∈ Finset.range 17, leg17C n * leg17C n) = (16 : ℂ) := by
  constructor
  · intro d hd hd0
    have h := leg17_corr.1 ⟨d, Finset.mem_range.mp hd⟩ (by simpa using hd0)
    have hcast : (∑ n ∈ Finset.range 17, leg17C n * leg17C ((n + d) % 17))
        = (((∑ n ∈ Finset.range 17, leg17 n * leg17 ((n + d) % 17)) : ℤ) : ℂ) := by
      simp only [leg17C, Int.cast_sum, Int.cast_mul]
    rw [hcast, h]
    norm_num
  · have h := leg17_corr.2
    have hcast : (∑ n ∈ Finset.range 17, leg17C n * leg17C n)
        = (((∑ n ∈ Finset.range 17, leg17 n * leg17 n) : ℤ) : ℂ) := by
      simp only [leg17C, Int.cast_sum, Int.cast_mul]
    rw [hcast, h]
    norm_num

/-- **Лежандр-17 — perfect real-CAZAC** (отчёт §4.2): `|X_k| = √17` при `k ≠ 0`. -/
theorem leg17_flat {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 17) {k : ℕ} (hk : k ≠ 0) (hk17 : k < 17) :
    Complex.normSq (spec 17 ζ leg17C k) = 17 := by
  have h := normSq_spec_of_perfect_corr (N := 17) (N₁ := 16) (by norm_num) hζ leg17C
    (fun n => by simp [leg17C]) hk hk17 leg17_corrC.2 leg17_corrC.1
  simpa using h

/-- m-seq периода 15 (полином `x⁴+x+1`, сдвиг `1000`) в ±1-форме. -/
def mseq15 : ℕ → ℤ
  | 0 => 1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => -1 | 7 => 1
  | 8 => 1 | 9 => -1 | 10 => 1 | 11 => -1 | 12 => 1 | 13 => 1 | 14 => 1
  | _ => 0

/-- Комплексная форма m-seq-15. -/
def mseq15C : ℕ → ℂ := fun n => (mseq15 n : ℂ)

/-- Автокорреляция m-seq-15 (решёткой `decide`): `r_0 = 15`, `r_d = −1`. -/
theorem mseq15_corr :
    (∀ d : Fin 15, d ≠ 0 → (∑ n ∈ Finset.range 15, mseq15 n * mseq15 ((n + d.val) % 15)) = -1)
      ∧ (∑ n ∈ Finset.range 15, mseq15 n * mseq15 n) = 15 := by
  constructor <;> decide

/-- Автокорреляция m-seq-15 в `ℂ`. -/
theorem mseq15_corrC :
    (∀ d ∈ Finset.range 15, d ≠ 0 →
      (∑ n ∈ Finset.range 15, mseq15C n * mseq15C ((n + d) % 15)) = (-1 : ℂ))
      ∧ (∑ n ∈ Finset.range 15, mseq15C n * mseq15C n) = (15 : ℂ) := by
  constructor
  · intro d hd hd0
    have h := mseq15_corr.1 ⟨d, Finset.mem_range.mp hd⟩ (by simpa using hd0)
    have hcast : (∑ n ∈ Finset.range 15, mseq15C n * mseq15C ((n + d) % 15))
        = (((∑ n ∈ Finset.range 15, mseq15 n * mseq15 ((n + d) % 15)) : ℤ) : ℂ) := by
      simp only [mseq15C, Int.cast_sum, Int.cast_mul]
    rw [hcast, h]
    norm_num
  · have h := mseq15_corr.2
    have hcast : (∑ n ∈ Finset.range 15, mseq15C n * mseq15C n)
        = (((∑ n ∈ Finset.range 15, mseq15 n * mseq15 n) : ℤ) : ℂ) := by
      simp only [mseq15C, Int.cast_sum, Int.cast_mul]
    rw [hcast, h]
    norm_num

/-- **m-seq-15 — perfect real-CAZAC** (отчёт §4.2): `|X_k| = √16 = 4` при `k ≠ 0`. -/
theorem mseq15_flat {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 15) {k : ℕ} (hk : k ≠ 0) (hk15 : k < 15) :
    Complex.normSq (spec 15 ζ mseq15C k) = 16 := by
  have h := normSq_spec_of_perfect_corr (N := 15) (N₁ := 15) (by norm_num) hζ mseq15C
    (fun n => by simp [mseq15C]) hk hk15 mseq15_corrC.2 mseq15_corrC.1
  simpa using h

-- ============================================================
-- §6. ВИТРИНЫ N = 16: ZC ПРИ РАЗНЫХ g = gcd(q,16) (отчёт §4.1)
-- ============================================================

section W16

/-- Примитивный корень 32-й степени из единицы `e^{2πi/32} = e^{iπ/16}` (для витрин `N = 16`,
「полуугловой」 корень ZC-чирпа). -/
noncomputable def omega32 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 32)

lemma omega32_prim : IsPrimitiveRoot omega32 32 := Complex.isPrimitiveRoot_exp 32 (by norm_num)

/-- `q = 1` (`g = 1`): плоскость — `|X_k|² = 16` при всех `k < 16`. -/
theorem zc16_q1 (k : ℕ) (hk : k < 16) :
    Complex.normSq (spec 16 (omega32 ^ 2) (zc omega32 1) k) = 16 :=
  zc_flat (N := 16) (by norm_num) (by norm_num) omega32_prim (q := 1) (by decide) hk

/-- `q = 2` (`g = 2`, `M = 8`): нули на нечётных `k`, `|X_k|² = 32` на чётных. -/
theorem zc16_q2 :
    (∀ k, k < 16 → ¬ k ≡ 0 [MOD 2] → spec 16 (omega32 ^ 2) (zc omega32 2) k = 0) ∧
    (∀ k, k < 16 → k ≡ 0 [MOD 2] →
      Complex.normSq (spec 16 (omega32 ^ 2) (zc omega32 2) k) = 32) :=
  zc_comb (N := 16) (g := 2) (M := 8) (q₁ := 1) (q := 2) (ω := omega32) (k₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) omega32_prim
    (by norm_num)
    (by unfold combCarrier
        rw [mul_zero, pow_zero, mul_one, show 2 * 8 ^ 2 = 128 by norm_num,
          show (128 : ℕ) = 32 * 4 by norm_num, pow_mul, omega32_prim.pow_eq_one, one_pow])

/-- `q = 4` (`g = 4`, `M = 4`): нули вне `k ≡ 0 (mod 4)`, `|X_k|² = 64`. -/
theorem zc16_q4 :
    (∀ k, k < 16 → ¬ k ≡ 0 [MOD 4] → spec 16 (omega32 ^ 2) (zc omega32 4) k = 0) ∧
    (∀ k, k < 16 → k ≡ 0 [MOD 4] →
      Complex.normSq (spec 16 (omega32 ^ 2) (zc omega32 4) k) = 64) :=
  zc_comb (N := 16) (g := 4) (M := 4) (q₁ := 1) (q := 4) (ω := omega32) (k₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) omega32_prim
    (by norm_num)
    (by unfold combCarrier
        rw [mul_zero, pow_zero, mul_one, show 4 * 4 ^ 2 = 64 by norm_num,
          show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, omega32_prim.pow_eq_one, one_pow])

/-- `q = 8` (`g = 8`, `M = 2`): нули вне `k ≡ 0 (mod 8)`, `|X_k|² = 128`. -/
theorem zc16_q8 :
    (∀ k, k < 16 → ¬ k ≡ 0 [MOD 8] → spec 16 (omega32 ^ 2) (zc omega32 8) k = 0) ∧
    (∀ k, k < 16 → k ≡ 0 [MOD 8] →
      Complex.normSq (spec 16 (omega32 ^ 2) (zc omega32 8) k) = 128) :=
  zc_comb (N := 16) (g := 8) (M := 2) (q₁ := 1) (q := 8) (ω := omega32) (k₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) omega32_prim
    (by norm_num)
    (by unfold combCarrier
        rw [mul_zero, pow_zero, mul_one, show 8 * 2 ^ 2 = 32 by norm_num,
          omega32_prim.pow_eq_one])

/-- `q = 16` (`g = 16`, `M = 1`, носитель `k ≡ 8 (mod 16)`): `|X_8|² = 256`, остальные нули. -/
theorem zc16_q16 :
    (∀ k, k < 16 → ¬ k ≡ 8 [MOD 16] → spec 16 (omega32 ^ 2) (zc omega32 16) k = 0) ∧
    (∀ k, k < 16 → k ≡ 8 [MOD 16] →
      Complex.normSq (spec 16 (omega32 ^ 2) (zc omega32 16) k) = 256) :=
  zc_comb (N := 16) (g := 16) (M := 1) (q₁ := 1) (q := 16) (ω := omega32) (k₀ := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) omega32_prim
    (by norm_num)
    (by unfold combCarrier
        rw [show 16 * 1 ^ 2 = 16 by norm_num, show 2 * 1 * 8 = 16 by norm_num, ← pow_add,
          show (16 : ℕ) + 16 = 32 by norm_num, omega32_prim.pow_eq_one])

end W16

end WnF4Structure
