/-
# mseq_window.lean — m-последовательности: витрины баланса и спектра

Проект WMW, задача WNW-LEAN-1 (план LEANIFY, п. 39). Namespace `MseqWindow`.
Опирается на `flat_perm.lean` (namespace `FlatPerm`): мост
«автокорреляция → спектр» `normSq_spec_eq`.

## Постановка

m-последовательность (MLS) — ±1-последовательность максимального периода
`N = 2^m − 1`, порождённая LFSR с примитивным характеристическим многочленом.
Классические точные свойства (E5/каталог семейств, `wnw_families_catalog.md`):

* **баланс:** `#(+1) = 2^{m−1}`, `#(−1) = 2^{m−1} − 1` (для N = 15, 31, 63 — 8/7, 16/15, 32/31);
* **автокорреляция:** `r(0) = N`, `r(τ) = −1` при `τ ≠ 0` — отсюда **PSLR = 1/N**;
* **спектр:** `|X_0| = 1`, `|X_k|² = N + 1` при `k ≠ 0` (задача п. 39:
  «баланс |X_k|² = N+1»); при нормировке E5 `w = 1 − 2b` имеем `X_0 = −1`.

## Конвенция

Последовательности заданы как явные списки `List ℤ` значений ±1
(нормировка E5: бит `b ↦ w = 1 − 2b`; при `X_k = Σ_n w_n·ω^{n·k}`).
Полиномы LFSR: `x⁴+x+1` (N=15), `x⁵+x²+1` (N=31), `x⁶+x+1` (N=63).

## Что доказано (0 sorry, без axiom / native_decide / unsafe)

* `mseq_spec_eq` — **общая теорема о спектре m-последовательности**: если
  `Σ s = 1`, `rd s 0 = N` и `rd s d = −1` при `0 < d < N`, то
  `|X_k|² = N + 1` для `0 < k < N` (следствие `normSq_spec_eq`: DFT
  автокорреляции + гибель геометрической суммы `Σ_{d<N} ω^{d·k} = 0`).
* Для **N = 15, 31, 63**: баланс, `r(0) = N`, `r(τ) = −1` — вычисления `decide`
  (полные таблицы автокорреляции); спектральные витрины
  `|X_k|² = N + 1` (k ≠ 0), `|X_0|² = 1`, `PSLR = 1/N` — следствия общей леммы
  и `decide`-проверок (без численных приближений: всё точно).
-/

import Mathlib
import flat_windows_basic
import flat_perm

noncomputable section

set_option maxRecDepth 10000

open scoped BigOperators

namespace MseqWindow

open FlatWindows FlatPerm

-- ============================================================
-- §1. ПОСЛЕДОВАТЕЛЬНОСТИ (LFSR: x⁴+x+1, x⁵+x²+1, x⁶+x+1)
-- ============================================================

/-- m-последовательность периода 15 (x⁴+x+1), нормировка E5 `w = 1 − 2b`. -/
def m15 : List ℤ :=
  [1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1]

/-- m-последовательность периода 31 (x⁵+x²+1). -/
def m31 : List ℤ :=
  [1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1,
    1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1]

/-- m-последовательность периода 63 (x⁶+x+1). -/
def m63 : List ℤ :=
  [1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1,
    1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1,
    -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1]

/-- Последовательность как комплекснозначное окно (значения ±1). -/
def zfun (l : List ℤ) : ℕ → ℂ := fun n => (l.getD n 0 : ℂ)

/-- Целочисленная циклическая автокорреляция списка длины N. -/
def zcorr (N : ℕ) (l : List ℤ) (d : ℕ) : ℤ :=
  ∑ m ∈ Finset.range N, l.getD m 0 * l.getD ((m + d) % N) 0

/-- Мост: корреляция `rd` комплексного окна = приведение целочисленной. -/
lemma rd_zfun (N : ℕ) (l : List ℤ) (d : ℕ) :
    rd N (zfun l) d = ((zcorr N l d : ℤ) : ℂ) := by
  unfold rd zfun zcorr
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Int.cast_mul]
  congr 1
  simp

/-- Сумма комплексного окна = приведение целочисленной суммы. -/
lemma sum_zfun (N : ℕ) (l : List ℤ) :
    (∑ m ∈ Finset.range N, zfun l m)
      = ((∑ m ∈ Finset.range N, l.getD m 0 : ℤ) : ℂ) := by
  unfold zfun
  rw [← Int.cast_sum]

-- ============================================================
-- §2. ОБЩАЯ ТЕОРЕМА О СПЕКТРЕ m-ПОСЛЕДОВАТЕЛЬНОСТИ
-- ============================================================

/-- **Спектр m-последовательности.** Если `Σ s = 1` (т.е. `X_0 = 1`),
`rd s 0 = N` и `rd s d = −1` при `0 < d < N`, то `|X_k|² = N + 1`
при `0 < k < N`. Доказательство: `normSq_spec_eq` выражает `|X_k|²` через
корреляции, а `rd s 0 = N` и `rd s d = −1` дают
`|X_k|² = N − Σ_{d≠0} ω^{d·k} = N + 1` (геометрическая сумма гибнет). -/
theorem mseq_spec_eq {N : ℕ} (hN : 0 < N) {ω : ℂ} (hζ : IsPrimitiveRoot ω N)
    (s : ℕ → ℂ)
    (haut0 : rd N s 0 = (N : ℂ))
    (haut : ∀ d, 0 < d → d < N → rd N s d = -1)
    {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    Complex.normSq (spec N ω s k) = (N : ℝ) + 1 := by
  have hω : ω ^ N = 1 := hζ.pow_eq_one
  have hsum := normSq_spec_eq hN hω s k
  have hnd : ¬ N ∣ k := by
    intro hd
    exact absurd (Nat.le_of_dvd hk hd) (by omega)
  have hgeom : (∑ d ∈ Finset.range N, ω ^ (d * k)) = 0 := by
    rw [show (∑ d ∈ Finset.range N, ω ^ (d * k))
          = ∑ d ∈ Finset.range N, ω ^ (k * d) from
      Finset.sum_congr rfl (fun d _ => by rw [Nat.mul_comm d k])]
    exact sum_omega_mul_eq_zero hN hζ hnd
  have hsplit : (∑ d ∈ Finset.range N, rd N s d * ω ^ (d * k))
      = rd N s 0
        + ∑ d ∈ Finset.range (N - 1), rd N s (d + 1) * ω ^ ((d + 1) * k) := by
    have h := Finset.sum_range_succ' (fun d => rd N s d * ω ^ (d * k)) (N - 1)
    rw [show (N - 1) + 1 = N by omega] at h
    rw [h]
    simp only [Nat.zero_mul, pow_zero, mul_one]
    ring
  have hterm : ∀ d ∈ Finset.range (N - 1),
      rd N s (d + 1) * ω ^ ((d + 1) * k) = - ω ^ ((d + 1) * k) := by
    intro d hd
    rw [haut (d + 1) (by omega) (by have := Finset.mem_range.mp hd; omega)]
    ring
  have htail : (∑ d ∈ Finset.range (N - 1), ω ^ ((d + 1) * k))
      = (∑ d ∈ Finset.range N, ω ^ (d * k)) - 1 := by
    have h := Finset.sum_range_succ' (fun d => ω ^ (d * k)) (N - 1)
    rw [show (N - 1) + 1 = N by omega] at h
    rw [h]
    ring
  have hmain : ((Complex.normSq (spec N ω s k) : ℝ) : ℂ) = ((N : ℝ) + 1 : ℝ) := by
    rw [hsum, hsplit, haut0, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
      htail, hgeom]
    push_cast
    ring
  apply Complex.ofReal_injective
  exact hmain

-- ============================================================
-- §3. N = 15
-- ============================================================

/-- Баланс: `#(+1) = 8`, `#(−1) = 7`. -/
theorem m15_balance :
    (m15.filter (fun x => x = 1)).length = 7
      ∧ (m15.filter (fun x => x = -1)).length = 8 := by
  decide

/-- Полная таблица автокорреляции (N = 15): `r(0) = 15`, `r(τ) = −1`. -/
theorem m15_corr_check :
    (List.range 15).all
      (fun d => zcorr 15 m15 d == if d = 0 then (15 : ℤ) else -1) = true := by
  decide

/-- `r(0) = 15`. -/
theorem m15_corr0 : zcorr 15 m15 0 = 15 := by
  have h := List.all_eq_true.mp m15_corr_check 0 (List.mem_range.mpr (by norm_num))
  simpa using beq_iff_eq.mp h

/-- `r(τ) = −1` при `τ ≠ 0`. -/
theorem m15_corr (d : ℕ) (hd : 0 < d) (hdN : d < 15) : zcorr 15 m15 d = -1 := by
  have h := List.all_eq_true.mp m15_corr_check d (List.mem_range.mpr hdN)
  rw [if_neg (by omega)] at h
  exact beq_iff_eq.mp h

/-- `Σ s = −1` (нормировка E5: `X_0 = −1`; баланс 7/8). -/
theorem m15_sum : (∑ m ∈ Finset.range 15, zfun m15 m) = -1 := by
  rw [sum_zfun]
  have h : (∑ m ∈ Finset.range 15, m15.getD m 0 : ℤ) = -1 := by decide
  rw [h]
  norm_num

/-- `rd 0 = 15`. -/
theorem m15_rd0 : rd 15 (zfun m15) 0 = (15 : ℂ) := by
  rw [rd_zfun, m15_corr0]
  norm_num

/-- `rd d = −1` при `d ≠ 0`. -/
theorem m15_rd (d : ℕ) (hd : 0 < d) (hdN : d < 15) : rd 15 (zfun m15) d = -1 := by
  rw [rd_zfun, m15_corr d hd hdN]
  norm_num

/-- **Витрина N = 15: `|X_k|² = N + 1 = 16` при `k ≠ 0`.** -/
theorem m15_spectrum (ω : ℂ) (hζ : IsPrimitiveRoot ω 15) {k : ℕ}
    (hk : 0 < k) (hkN : k < 15) :
    Complex.normSq (spec 15 ω (zfun m15) k) = 16 := by
  have h := mseq_spec_eq (N := 15) (by norm_num) hζ (zfun m15) m15_rd0
    (fun d hd hdN => m15_rd d hd hdN) hk hkN
  norm_num at h
  exact h

/-- `X_0 = −1` (`|X_0|² = 1`; DC не входит в «плоскость», нормировка E5). -/
theorem m15_dc (ω : ℂ) (_hζ : IsPrimitiveRoot ω 15) :
    spec 15 ω (zfun m15) 0 = -1 := by
  rw [show spec 15 ω (zfun m15) 0 = ∑ m ∈ Finset.range 15, zfun m15 m from by
    unfold spec
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.mul_zero, pow_zero, mul_one]]
  exact m15_sum

/-- **PSLR = 1/N = 1/15**: max_{τ≠0}|r(τ)|/r(0) = 1/15. -/
theorem m15_pslr (d : ℕ) (hd : 0 < d) (hdN : d < 15) :
    ((zcorr 15 m15 d).natAbs : ℚ) / (zcorr 15 m15 0 : ℚ) = 1 / 15 := by
  rw [m15_corr d hd hdN, m15_corr0]
  norm_num

-- ============================================================
-- §4. N = 31
-- ============================================================

/-- Баланс: `#(+1) = 16`, `#(−1) = 15`. -/
theorem m31_balance :
    (m31.filter (fun x => x = 1)).length = 15
      ∧ (m31.filter (fun x => x = -1)).length = 16 := by
  decide

/-- Полная таблица автокорреляции (N = 31). -/
theorem m31_corr_check :
    (List.range 31).all
      (fun d => zcorr 31 m31 d == if d = 0 then (31 : ℤ) else -1) = true := by
  decide

/-- `r(0) = 31`. -/
theorem m31_corr0 : zcorr 31 m31 0 = 31 := by
  have h := List.all_eq_true.mp m31_corr_check 0 (List.mem_range.mpr (by norm_num))
  simpa using beq_iff_eq.mp h

/-- `r(τ) = −1` при `τ ≠ 0`. -/
theorem m31_corr (d : ℕ) (hd : 0 < d) (hdN : d < 31) : zcorr 31 m31 d = -1 := by
  have h := List.all_eq_true.mp m31_corr_check d (List.mem_range.mpr hdN)
  rw [if_neg (by omega)] at h
  exact beq_iff_eq.mp h

/-- `Σ s = −1` (нормировка E5, баланс 15/16). -/
theorem m31_sum : (∑ m ∈ Finset.range 31, zfun m31 m) = -1 := by
  rw [sum_zfun]
  have h : (∑ m ∈ Finset.range 31, m31.getD m 0 : ℤ) = -1 := by decide
  rw [h]
  norm_num

/-- `rd 0 = 31`. -/
theorem m31_rd0 : rd 31 (zfun m31) 0 = (31 : ℂ) := by
  rw [rd_zfun, m31_corr0]
  norm_num

/-- `rd d = −1` при `d ≠ 0`. -/
theorem m31_rd (d : ℕ) (hd : 0 < d) (hdN : d < 31) : rd 31 (zfun m31) d = -1 := by
  rw [rd_zfun, m31_corr d hd hdN]
  norm_num

/-- **Витрина N = 31: `|X_k|² = N + 1 = 32` при `k ≠ 0`.** -/
theorem m31_spectrum (ω : ℂ) (hζ : IsPrimitiveRoot ω 31) {k : ℕ}
    (hk : 0 < k) (hkN : k < 31) :
    Complex.normSq (spec 31 ω (zfun m31) k) = 32 := by
  have h := mseq_spec_eq (N := 31) (by norm_num) hζ (zfun m31) m31_rd0
    (fun d hd hdN => m31_rd d hd hdN) hk hkN
  norm_num at h
  exact h

/-- `X_0 = −1`. -/
theorem m31_dc (ω : ℂ) (_hζ : IsPrimitiveRoot ω 31) :
    spec 31 ω (zfun m31) 0 = -1 := by
  rw [show spec 31 ω (zfun m31) 0 = ∑ m ∈ Finset.range 31, zfun m31 m from by
    unfold spec
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.mul_zero, pow_zero, mul_one]]
  exact m31_sum

/-- **PSLR = 1/31.** -/
theorem m31_pslr (d : ℕ) (hd : 0 < d) (hdN : d < 31) :
    ((zcorr 31 m31 d).natAbs : ℚ) / (zcorr 31 m31 0 : ℚ) = 1 / 31 := by
  rw [m31_corr d hd hdN, m31_corr0]
  norm_num

-- ============================================================
-- §5. N = 63
-- ============================================================

/-- Баланс: `#(+1) = 32`, `#(−1) = 31`. -/
theorem m63_balance :
    (m63.filter (fun x => x = 1)).length = 31
      ∧ (m63.filter (fun x => x = -1)).length = 32 := by
  decide

/-- Полная таблица автокорреляции (N = 63). -/
theorem m63_corr_check :
    (List.range 63).all
      (fun d => zcorr 63 m63 d == if d = 0 then (63 : ℤ) else -1) = true := by
  decide

/-- `r(0) = 63`. -/
theorem m63_corr0 : zcorr 63 m63 0 = 63 := by
  have h := List.all_eq_true.mp m63_corr_check 0 (List.mem_range.mpr (by norm_num))
  simpa using beq_iff_eq.mp h

/-- `r(τ) = −1` при `τ ≠ 0`. -/
theorem m63_corr (d : ℕ) (hd : 0 < d) (hdN : d < 63) : zcorr 63 m63 d = -1 := by
  have h := List.all_eq_true.mp m63_corr_check d (List.mem_range.mpr hdN)
  rw [if_neg (by omega)] at h
  exact beq_iff_eq.mp h

/-- `Σ s = −1` (нормировка E5, баланс 31/32). -/
theorem m63_sum : (∑ m ∈ Finset.range 63, zfun m63 m) = -1 := by
  rw [sum_zfun]
  have h : (∑ m ∈ Finset.range 63, m63.getD m 0 : ℤ) = -1 := by decide
  rw [h]
  norm_num

/-- `rd 0 = 63`. -/
theorem m63_rd0 : rd 63 (zfun m63) 0 = (63 : ℂ) := by
  rw [rd_zfun, m63_corr0]
  norm_num

/-- `rd d = −1` при `d ≠ 0`. -/
theorem m63_rd (d : ℕ) (hd : 0 < d) (hdN : d < 63) : rd 63 (zfun m63) d = -1 := by
  rw [rd_zfun, m63_corr d hd hdN]
  norm_num

/-- **Витрина N = 63: `|X_k|² = N + 1 = 64` при `k ≠ 0`** (п. 39 плана:
численный отчёт E5 давал отклонение ≤ 1.4e−14; здесь — точное равенство). -/
theorem m63_spectrum (ω : ℂ) (hζ : IsPrimitiveRoot ω 63) {k : ℕ}
    (hk : 0 < k) (hkN : k < 63) :
    Complex.normSq (spec 63 ω (zfun m63) k) = 64 := by
  have h := mseq_spec_eq (N := 63) (by norm_num) hζ (zfun m63) m63_rd0
    (fun d hd hdN => m63_rd d hd hdN) hk hkN
  norm_num at h
  exact h

/-- `X_0 = −1`. -/
theorem m63_dc (ω : ℂ) (_hζ : IsPrimitiveRoot ω 63) :
    spec 63 ω (zfun m63) 0 = -1 := by
  rw [show spec 63 ω (zfun m63) 0 = ∑ m ∈ Finset.range 63, zfun m63 m from by
    unfold spec
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.mul_zero, pow_zero, mul_one]]
  exact m63_sum

/-- **PSLR = 1/63.** -/
theorem m63_pslr (d : ℕ) (hd : 0 < d) (hdN : d < 63) :
    ((zcorr 63 m63 d).natAbs : ℚ) / (zcorr 63 m63 0 : ℚ) = 1 / 63 := by
  rw [m63_corr d hd hdN, m63_corr0]
  norm_num

end MseqWindow
