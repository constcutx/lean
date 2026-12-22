/-
# flat_windows_more.lean — продолжение инвариантов спектра конечных окон

Продолжение `flat_windows_basic.lean` (namespace `FlatWindows`): новые леммы о
спектре `X_k = spec N ω w k = Σ_{i<N} w_i·ω^{i·k}` («плюс» в показателе,
`ω^N = 1`). Соглашение о знаке — как в шапке базового файла: при конвенции
задачи (минус в показателе, `X_k = Σ_i w_i·e^{−2πi·i·k/N}`) все формулы
получаются заменой `ω ↦ conj ω`; в «плюсовой» конвенции сдвиги индекса
меняют знак (см. M1 ниже).

## Что доказано (0 sorry, без axiom / native_decide / unsafe)

* **M1 — модуляция ↔ сдвиг спектра**: для модулированного окна
  `w'_i = (tmod N ω w s)_i = w_i·ω^{i·s}` имеем `X'_k = X_{(s+k) mod N}`
  (`tmod_spec`) и, как следствие, равенство модулей (`tmod_normSq`).
  В конвенции «плюс» индекс сдвигается на `+s`; при конвенции «минус»
  (замена `ω ↦ conj ω`) это в точности формула задачи `X'_k = X_{k−s}`.
  Плюс структурная лемма `tmod_tmod`: композиция модуляций складывает `s`.
* **M2 — линейность ДПФ**: `spec_add` (сумма окон → сумма спектров),
  `spec_sub`, `spec_smul` (однородность) и линейная комбинация
  `spec_linear`: `F(a·u + b·v) = a·F(u) + b·F(v)`.
* **M3 — свёрточная теорема**: для циклической свёртки
  `(cconv N u v) n = Σ_{m<N} u_m·v_{(n+(N−m)) mod N}` доказано
  `F(u ∗ v) = F(u)·F(v)` (`cconv_spec`). Нужно лишь `ω^N = 1`
  (примитивность не требуется). Ядро доказательства — переиндексация
  `cyclic_reindex` из базового файла и новые леммы `pow_eq_of_modEq`,
  `pow_mod_index_mul`. План из задачи реализован полностью.
* **M4 — итерации обращения**: `trev` — инволюция на индексах `[0, N)`
  (`trev_invol`); двойное обращение не меняет спектр
  (`trev_trev_spec`) и сохраняет `|X|` (`trev_trev_normSq`).
* **M5 — выбор знака экспоненты (conj-симметрия)**: общая формула
  `conj X_k = spec N (conj ω) (conj ∘ w) k` (`conj_spec`, без гипотез);
  для вещественных окон `spec N (conj ω) w k = conj (spec N ω w k)`
  (`conj_spec_real`) и равенство модулей
  `normSq (spec N ω w k) = normSq (spec N (conj ω) w k)`
  (`normSq_conj_spec`). Итог: «плюсовая» и «минусовая» конвенции дают
  одинаковые `|X_k|`.
* Свидетели (§6): явные вычисления при `N = 2`, `ω = −1`, окно `(3,5)`:
  `X'_0 = X_1` (`tmod_witness_N2`) и численно `X'_0 = −2`
  (`tmod_witness_N2_value`).

## Связь с базовым файлом

`reverse_spec` / `reverse_normSq` / `conj_spec_eq_spec_sub` (§6 базового
файла) — родственные формулы; здесь добавлены: инволюция обращения (без
фазового множителя), модуляционный аналог сдвига спектра и свёрточная
теорема.

-/

import Mathlib
import flat_windows_basic

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate

namespace FlatWindowsMore

open FlatWindows

-- ============================================================
-- §1. M1: МОДУЛЯЦИЯ ↔ СДВИГ СПЕКТРА
-- ============================================================

/-- Модуляция окна `w` частотой `s`: `(tmod N ω w s) i = w_i·ω^{i·s}`. -/
def tmod (_N : ℕ) (ω : ℂ) (w : ℕ → ℂ) (s : ℕ) : ℕ → ℂ :=
  fun i => w i * ω ^ (i * s)

/-- **M1 (модуляция ↔ сдвиг спектра)**. Для модулированного окна
`w'_i = w_i·ω^{i·s}` (и `ω^N = 1`): `X'_k = X_{(s+k) mod N}`. В «плюсовой»
конвенции сдвиг идёт в сторону `+s`; при конвенции «минус» (`ω ↦ conj ω`)
это формула задачи `X'_k = X_{k−s}`. -/
theorem tmod_spec {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s k : ℕ) :
    spec N ω (tmod N ω w s) k = spec N ω w ((s + k) % N) := by
  unfold spec tmod
  apply Finset.sum_congr rfl
  intro i _
  have h1 : ω ^ (i * s) * ω ^ (i * k) = ω ^ (i * ((s + k) % N)) := by
    rw [← pow_add, ← Nat.mul_add]
    exact FlatWindows.pow_mul_mod hN hω (s + k) i
  calc w i * ω ^ (i * s) * ω ^ (i * k)
      = w i * (ω ^ (i * s) * ω ^ (i * k)) := by ring
    _ = w i * ω ^ (i * ((s + k) % N)) := by rw [h1]

/-- **M1, модуль-версия**: модуляция не меняет `|X_k|`, лишь переставляет
индексы: `|X'_k|² = |X_{(s+k) mod N}|²`. -/
theorem tmod_normSq {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s k : ℕ) :
    Complex.normSq (spec N ω (tmod N ω w s) k)
      = Complex.normSq (spec N ω w ((s + k) % N)) := by
  rw [tmod_spec hN hω w s k]

/-- Композиция модуляций складывает частоты:
`tmod N ω (tmod N ω w s) t = tmod N ω w (s + t)` (верно для любого `ω`). -/
theorem tmod_tmod (N : ℕ) (ω : ℂ) (w : ℕ → ℂ) (s t : ℕ) :
    tmod N ω (tmod N ω w s) t = tmod N ω w (s + t) := by
  funext i
  simp only [tmod]
  rw [mul_assoc, ← pow_add, ← Nat.mul_add]

-- ============================================================
-- §2. M2: ЛИНЕЙНОСТЬ ДПФ
-- ============================================================

/-- **M2 (аддитивность)**: спектр суммы окон равен сумме спектров. -/
theorem spec_add (N : ℕ) (ω : ℂ) (u v : ℕ → ℂ) (k : ℕ) :
    spec N ω (fun i => u i + v i) k = spec N ω u k + spec N ω v k := by
  unfold spec
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **M2 (вычитание окон)**. -/
theorem spec_sub (N : ℕ) (ω : ℂ) (u v : ℕ → ℂ) (k : ℕ) :
    spec N ω (fun i => u i - v i) k = spec N ω u k - spec N ω v k := by
  unfold spec
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **M2 (однородность)**: умножение окна на скаляр. -/
theorem spec_smul (N : ℕ) (ω : ℂ) (a : ℂ) (u : ℕ → ℂ) (k : ℕ) :
    spec N ω (fun i => a * u i) k = a * spec N ω u k := by
  unfold spec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **M2 (линейная комбинация окон)**: `F(a·u + b·v) = a·F(u) + b·F(v)`. -/
theorem spec_linear (N : ℕ) (ω : ℂ) (a b : ℂ) (u v : ℕ → ℂ) (k : ℕ) :
    spec N ω (fun i => a * u i + b * v i) k
      = a * spec N ω u k + b * spec N ω v k := by
  have h1 : spec N ω (fun i => a * u i + b * v i) k
      = spec N ω (fun i => a * u i) k + spec N ω (fun i => b * v i) k :=
    spec_add N ω (fun i => a * u i) (fun i => b * v i) k
  rw [h1, spec_smul N ω a u k, spec_smul N ω b v k]

-- ============================================================
-- §3. M3: СВЁРТОЧНАЯ ТЕОРЕМА (ЦИКЛИЧЕСКАЯ СВЁРТКА)
-- ============================================================

/-- Циклическая свёртка окон длины `N`:
`(cconv N u v) n = Σ_{m<N} u_m·v_{(n+(N−m)) mod N}`. -/
def cconv (N : ℕ) (u v : ℕ → ℂ) : ℕ → ℂ :=
  fun n => ∑ m ∈ Finset.range N, u m * v ((n + (N - m)) % N)

/-- Перенос по модулю: если `a ≡ b (mod N)`, то `ω^a = ω^b` (при `ω^N = 1`). -/
lemma pow_eq_of_modEq {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) {a b : ℕ}
    (h : a ≡ b [MOD N]) : ω ^ a = ω ^ b := by
  have h' : a % N = b % N := h
  rw [FlatWindows.pow_mod hN hω a, FlatWindows.pow_mod hN hω b, h']

/-- **Ключевая переиндексация свёртки**: если `j = (n + (N−m)) mod N` и `m ≤ N`,
то `ω^{j·k}·ω^{m·k} = ω^{n·k}`. Доказательство: `j + m ≡ n (mod N)`
(ибо `j ≡ n + (N−m)`, далее `+m` и `N ≡ 0`), затем подъём в степени. -/
lemma pow_mod_index_mul {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1)
    (n m k : ℕ) (hm : m ≤ N) :
    ω ^ (((n + (N - m)) % N) * k) * ω ^ (m * k) = ω ^ (n * k) := by
  have hbase : ω ^ (((n + (N - m)) % N) + m) = ω ^ n := by
    have h1 : (n + (N - m)) % N ≡ n + (N - m) [MOD N] :=
      Nat.mod_modEq (n + (N - m)) N
    have h2 : ((n + (N - m)) % N) + m ≡ (n + (N - m)) + m [MOD N] :=
      h1.add_right m
    have h3 : (n + (N - m)) + m = n + N := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hm]
    have h4 : n + N ≡ n [MOD N] := by
      have hz : N ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)
      simpa using (Nat.ModEq.refl n).add hz
    exact pow_eq_of_modEq hN hω ((h3 ▸ h2).trans h4)
  calc ω ^ (((n + (N - m)) % N) * k) * ω ^ (m * k)
      = ω ^ (((n + (N - m)) % N) * k + m * k) :=
        (pow_add ω (((n + (N - m)) % N) * k) (m * k)).symm
    _ = ω ^ ((((n + (N - m)) % N) + m) * k) := by rw [Nat.add_mul]
    _ = (ω ^ (((n + (N - m)) % N) + m)) ^ k :=
        (pow_mul ω (((n + (N - m)) % N) + m) k)
    _ = (ω ^ n) ^ k := by rw [hbase]
    _ = ω ^ (n * k) := (pow_mul ω n k).symm

/-- **M3 (свёрточная теорема)**: `F(u ∗ v) = F(u)·F(v)` для циклической
свёртки `cconv` (достаточно `ω^N = 1`). -/
theorem cconv_spec {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (u v : ℕ → ℂ)
    (k : ℕ) :
    spec N ω (cconv N u v) k = spec N ω u k * spec N ω v k := by
  have hstep : ∀ m ∈ Finset.range N,
      (∑ n ∈ Finset.range N, (u m * v ((n + (N - m)) % N)) * ω ^ (n * k))
        = (u m * ω ^ (m * k)) * spec N ω v k := by
    intro m hm
    have hmle : m ≤ N := le_of_lt (Finset.mem_range.mp hm)
    calc (∑ n ∈ Finset.range N, (u m * v ((n + (N - m)) % N)) * ω ^ (n * k))
        = u m * (∑ n ∈ Finset.range N, v ((n + (N - m)) % N) * ω ^ (n * k)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
      _ = u m * (∑ j ∈ Finset.range N, v j * (ω ^ (j * k) * ω ^ (m * k))) := by
          congr 1
          rw [← cyclic_reindex hN (N - m)
            (fun j => v j * (ω ^ (j * k) * ω ^ (m * k)))]
          apply Finset.sum_congr rfl
          intro n _
          rw [← pow_mod_index_mul hN hω n m k hmle]
      _ = u m * ((∑ j ∈ Finset.range N, v j * ω ^ (j * k)) * ω ^ (m * k)) := by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (u m * ω ^ (m * k)) * spec N ω v k := by
          unfold spec
          ring
  have hmain : spec N ω (cconv N u v) k
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (u m * v ((n + (N - m)) % N)) * ω ^ (n * k) := by
    unfold spec cconv
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_mul]
  rw [hmain]
  calc ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (u m * v ((n + (N - m)) % N)) * ω ^ (n * k)
      = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (u m * v ((n + (N - m)) % N)) * ω ^ (n * k) := Finset.sum_comm
    _ = ∑ m ∈ Finset.range N, (u m * ω ^ (m * k)) * spec N ω v k :=
        Finset.sum_congr rfl (fun m hm => hstep m hm)
    _ = (∑ m ∈ Finset.range N, u m * ω ^ (m * k)) * spec N ω v k := by
        rw [Finset.sum_mul]
    _ = spec N ω u k * spec N ω v k := by
        simp only [spec]

-- ============================================================
-- §4. M4: ИТЕРАЦИИ ОБРАЩЕНИЯ (ИНВОЛЮЦИЯ И ИНВАРИАНТ НОРМЫ)
-- ============================================================

/-- **M4 (инволюция обращения)**: `trev ∘ trev = id` на индексах `[0, N)`:
`trev N (trev N w) i = w i` при `i < N`. -/
theorem trev_invol {N : ℕ} (w : ℕ → ℂ) {i : ℕ} (hi : i < N) :
    trev N (trev N w) i = w i := by
  simp only [trev]
  have h : N - 1 - (N - 1 - i) = i := by omega
  rw [h]

/-- **M4**: двойное обращение не меняет спектр: `F(trev(trev w)) = F(w)`. -/
theorem trev_trev_spec (N : ℕ) (ω : ℂ) (w : ℕ → ℂ) (k : ℕ) :
    spec N ω (trev N (trev N w)) k = spec N ω w k := by
  unfold spec
  apply Finset.sum_congr rfl
  intro i hi
  rw [trev_invol w (Finset.mem_range.mp hi)]

/-- **M4, инвариант нормы**: `|F(trev(trev w))_k|² = |F(w)_k|²`. -/
theorem trev_trev_normSq (N : ℕ) (ω : ℂ) (w : ℕ → ℂ) (k : ℕ) :
    Complex.normSq (spec N ω (trev N (trev N w)) k) = Complex.normSq (spec N ω w k) := by
  rw [trev_trev_spec N ω w k]

-- ============================================================
-- §5. M5: ВЫБОР ЗНАКА ЭКСПОНЕНТЫ (CONJ-СИММЕТРИЯ)
-- ============================================================

/-- **M5 (общая conj-формула)**: `conj X_k = spec N (conj ω) (conj ∘ w) k`.
Верно без гипотез (для любого `ω`). -/
theorem conj_spec (N : ℕ) (ω : ℂ) (w : ℕ → ℂ) (k : ℕ) :
    conj (spec N ω w k) = spec N (conj ω) (fun i => conj (w i)) k := by
  unfold spec
  rw [map_sum (starRingEnd ℂ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul (starRingEnd ℂ), map_pow (starRingEnd ℂ)]

/-- **M5 для вещественных окон**: `spec N (conj ω) w k = conj (spec N ω w k)`,
т.е. смена знака в показателе сопрягает спектр. -/
theorem conj_spec_real {N : ℕ} {ω : ℂ} (w : ℕ → ℂ) (hw : ∀ i, conj (w i) = w i)
    (k : ℕ) : spec N (conj ω) w k = conj (spec N ω w k) := by
  rw [conj_spec N ω w k, show (fun i => conj (w i)) = w from funext hw]

/-- **M5 (независимость от знака экспоненты)**: для вещественного окна
`|X_k|` не зависит от того, взят ли в показателе `ω` или `conj ω`:
`normSq (spec N ω w k) = normSq (spec N (conj ω) w k)`. -/
theorem normSq_conj_spec {N : ℕ} {ω : ℂ} (w : ℕ → ℂ) (hw : ∀ i, conj (w i) = w i)
    (k : ℕ) :
    Complex.normSq (spec N ω w k) = Complex.normSq (spec N (conj ω) w k) := by
  rw [conj_spec_real w hw k]
  exact (Complex.normSq_conj _).symm

-- ============================================================
-- §6. СВИДЕТЕЛИ
-- ============================================================

/-- **Свидетель M1** (`N = 2`, `ω = −1`, окно `w2 = (3, 5)`, `s = 1`):
`X'_0 = X_1` для модулированного окна `w'_i = w_i·(−1)^i = (3, −5)`. -/
theorem tmod_witness_N2 :
    spec 2 (-1 : ℂ) (tmod 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) 1) 0
      = spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) 1 := by
  have h := tmod_spec (N := 2) (ω := -1) (by norm_num) (by norm_num)
    (fun i => (w2 i : ℂ)) 1 0
  have h' : (1 + 0) % 2 = 1 := by norm_num
  rw [h, h']

/-- **Свидетель M1 (численный)**: `X'_0 = −2` для `N = 2`, `ω = −1`,
модулированного окна `(3, −5)`. -/
theorem tmod_witness_N2_value :
    spec 2 (-1 : ℂ) (tmod 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) 1) 0 = -2 := by
  have h0 : w2 0 = 3 := by norm_num [w2]
  have h1 : w2 1 = 5 := by norm_num [w2]
  simp only [spec, tmod, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, mul_one, one_mul]
  norm_num [h0, h1]

end FlatWindowsMore
