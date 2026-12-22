/-
# flat_windows_energy.lean — энергетические леммы спектра конечных окон (L3)

Продолжение `flat_windows_basic.lean` (L1–L5) и `flat_windows_more.lean` (M1–M5):
новый namespace `FlatWindowsEnergy`, 0 sorry, без `axiom` / `native_decide` / `unsafe`.

Конвенция — как в базовом файле: `X_k = spec N ω w k = Σ_{i<N} w_i·ω^{i·k}`,
`ω^N = 1` («плюс» в показателе). Введены две «энергии»:
* `winEnergy N w   = Σ_{i<N} |w_i|²`      — энергия окна;
* `specEnergy N ω w = Σ_{k<N} |X_k|²`     — энергия спектра.

## Что доказано (нового относительно L1–L5 и M1–M5)

* **E1' (усиленный Парсеваль — форма Планшереля)**: `plancherel`:
  `Σ_k conj(X_k(u))·X_k(v) = N·Σ_i conj(u_i)·v_i` для любых ДВУХ окон. Это строго
  сильнее `parseval_c` базового файла (случай `v = u`), поэтому L1 не дублируется.
  `specEnergy_eq` — упаковка Парсеваля в терминах двух энергий: `specEnergy = N·winEnergy`.
* **E2 (сохранение энергии)**: сдвиг и модуляция сохраняют энергию и в окне, и в спектре:
  `winEnergy_tshift`, `winEnergy_tmod`, `specEnergy_tshift`, `specEnergy_tmod`
  (примитивность не требуется — достаточно `ω^N = 1`; для модуляции `tmod` из M1
  нужна лишь переиндексация `cyclic_reindex`), плюс комбинированные
  `winEnergy_tshift_tmod`, `specEnergy_tshift_tmod` (совместный «время-частотный» сдвиг
  сохраняет полную энергию).
* **E3 (симметрия |X| для вещественных окон)**: `normSq_spec_sub`: при `conj (w i) = w i`
  и `k ≤ N` имеем `|X_k|² = |X_{N−k}|²`; `norm_spec_sub` — версия для норм
  `‖X_k‖ = ‖X_{N−k}‖`; `conj_spec_zero_of_real` — `X_0` вещественно. Всё — следствия
  `conj_spec_eq_spec_sub` из L5 (дополнительно используются только `normSq_conj` и
  `normSq_eq_norm_sq`).
* **E4 (энергия свёртки)**: `cconv_normSq`: `|F(u∗v)_k|² = |F(u)_k|²·|F(v)_k|²`
  (почасто́тное произведение энергий — честная форма «энергия свёртки = произведение
  энергий»); `cconv_specEnergy` — то же на уровне спектральной энергии; `cconv_energy`:
  `Σ_n |(u∗v)_n|² = (1/N)·Σ_k |X_k(u)|²·|X_k(v)|²` (Парсеваль для свёртки + M3).
  Утверждение `Σ_n |u∗v|² = (Σ|u|²)·(Σ|v|²)` при `N > 1` неверно (см. ниже).
* **E5 (скалярные следствия)**: `spec_const` — скалярное окно `w ≡ c`: `X_k = N·c` при
  `N ∣ k` и `0` иначе; энергетическая однородность: `normSq_spec_smul`,
  `winEnergy_smul`, `specEnergy_smul` (`|F(c·w)_k|² = |c|²·|F(w)_k|²` и аналоги для сумм).
  ⚠ Буквальная формула задачи «`X_{c·k} = c·X_k`» неверна уже при `N = 2`
  (контрпример: `ω = −1`, `w = (3,5)`, `c = 2`, `k = 0`: `X_0 = 8`, а `2·X_0 = 16`).
  Новые «скалярные» факты — перечисленные выше однородность и `spec_const`.
* **Свидетели** (§7): `plancherel_witness_N2` и численное `plancherel_witness_N2_value`
  (`= −14`), `normSq_spec_sub_witness_N3` (вещественное окно `(0,1,2)`, `N = 3`:
  `|X_1|² = |X_2|²`), `spec_const_witness_N3`.

## Импорты
`Mathlib`, `flat_windows_basic` (L1–L5: `spec`, `tshift`, `cyclic_reindex`, `parseval`, …),
`flat_windows_more` (M1–M5: `tmod`, `cconv`, `spec_smul`, …).
-/

import Mathlib
import flat_windows_basic
import flat_windows_more

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate

namespace FlatWindowsEnergy

open FlatWindows

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ ЭНЕРГИЙ
-- ============================================================

/-- Энергия окна: `Σ_{i<N} |w_i|²`. -/
def winEnergy (N : ℕ) (w : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range N, Complex.normSq (w i)

/-- Спектральная энергия: `Σ_{k<N} |X_k|²`. -/
def specEnergy (N : ℕ) (ω : ℂ) (w : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range N, Complex.normSq (spec N ω w k)

-- ============================================================
-- §2. E1': УСИЛЕННЫЙ ПАРСЕВАЛЬ (ФОРМА ПЛАНШЕРЕЛЯ)
-- ============================================================

/-- **E1' (усиленный Парсеваль, форма Планшереля)**: скалярное произведение спектров
равно `N`, умноженному на скалярное произведение окон:
`Σ_k conj(X_k(u))·X_k(v) = N·Σ_i conj(u_i)·v_i`.
При `v = u` даёт `parseval_c` базового файла, но справедливо для любых двух окон
(антилинейно по первому аргументу, линейно по второму). -/
theorem plancherel {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (u v : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, conj (spec N ω u k) * spec N ω v k)
      = (N : ℂ) * ∑ i ∈ Finset.range N, conj (u i) * v i := by
  have hω : ω ^ N = 1 := hζ.pow_eq_one
  have hexp : ∀ k : ℕ, conj (spec N ω u k) * spec N ω v k
      = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          conj (u j) * ω ^ ((N - 1) * (j * k)) * (v i * ω ^ (i * k)) := by
    intro k
    unfold spec
    rw [map_sum (starRingEnd ℂ)]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul (starRingEnd ℂ), FlatWindows.conj_pow hN hω (j * k)]
  have hsum_ij : ∀ j ∈ Finset.range N, ∀ i ∈ Finset.range N,
      (∑ k ∈ Finset.range N, conj (u j) * ω ^ ((N - 1) * (j * k)) * (v i * ω ^ (i * k)))
        = (conj (u j) * v i) * (if i = j then (N : ℂ) else 0) := by
    intro j hj i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hj' : j < N := Finset.mem_range.mp hj
    have hterm : ∀ k : ℕ, conj (u j) * ω ^ ((N - 1) * (j * k)) * (v i * ω ^ (i * k))
        = (conj (u j) * v i) * ω ^ ((i + (N - 1) * j) * k) := by
      intro k
      rw [show conj (u j) * ω ^ ((N - 1) * (j * k)) * (v i * ω ^ (i * k))
            = (conj (u j) * v i) * (ω ^ ((N - 1) * (j * k)) * ω ^ (i * k)) by ring]
      rw [← pow_add]
      congr 1
      rw [show (N - 1) * (j * k) + i * k = (i + (N - 1) * j) * k by ring]
    have hgeom : (∑ k ∈ Finset.range N, ω ^ ((i + (N - 1) * j) * k))
        = if i = j then (N : ℂ) else 0 := by
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact FlatWindows.sum_omega_eq_card hN hω
          (FlatWindows.omega_exp_eq_one hN hω hij)
      · rw [ite_eq_right hij]
        exact FlatWindows.geom_sum_omega hN hω _
          (fun h => FlatWindows.not_dvd_exp hN hi' hj' hij
            ((hζ.pow_eq_one_iff_dvd _).mp h))
    calc (∑ k ∈ Finset.range N,
            conj (u j) * ω ^ ((N - 1) * (j * k)) * (v i * ω ^ (i * k)))
        = ∑ k ∈ Finset.range N, (conj (u j) * v i) * ω ^ ((i + (N - 1) * j) * k) :=
          Finset.sum_congr rfl (fun k _ => hterm k)
      _ = (conj (u j) * v i) * ∑ k ∈ Finset.range N, ω ^ ((i + (N - 1) * j) * k) :=
          (Finset.mul_sum _ _ _).symm
      _ = (conj (u j) * v i) * (if i = j then (N : ℂ) else 0) := by rw [hgeom]
  calc (∑ k ∈ Finset.range N, conj (spec N ω u k) * spec N ω v k)
      = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          conj (u j) * ω ^ ((N - 1) * (j * k)) * (v i * ω ^ (i * k)) :=
        Finset.sum_congr rfl (fun k _ => hexp k)
    _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
          conj (u j) * ω ^ ((N - 1) * (j * k)) * (v i * ω ^ (i * k)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          (conj (u j) * v i) * (if i = j then (N : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        exact hsum_ij j hj i hi
    _ = ∑ j ∈ Finset.range N, (N : ℂ) * (conj (u j) * v j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]; ring
        · intro i _ hij
          rw [ite_eq_right hij]
          ring
        · intro hjn
          exact absurd hj hjn
    _ = (N : ℂ) * ∑ i ∈ Finset.range N, conj (u i) * v i := by
        rw [Finset.mul_sum]

/-- **E1 (упаковка Парсеваля)**: `specEnergy N ω w = N · winEnergy N w` — тот же
факт L1, но в терминах двух энергий из §1 (используется в E2/E4/E5). -/
theorem specEnergy_eq {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (w : ℕ → ℂ) : specEnergy N ω w = (N : ℝ) * winEnergy N w := by
  unfold specEnergy winEnergy
  exact FlatWindows.parseval hN hζ w

-- ============================================================
-- §3. E2: СОХРАНЕНИЕ ЭНЕРГИИ ПОД СДВИГОМ И МОДУЛЯЦИЕЙ
-- ============================================================

/-- **E2 (энергия окна инвариантна при циклическом сдвиге)**:
`Σ_i |w'_{i}|² = Σ_i |w_i|²` для `w'_i = w_{(i+s) mod N}` — сдвиг лишь переставляет
слагаемые (`cyclic_reindex`). -/
theorem winEnergy_tshift {N : ℕ} (hN : 0 < N) (w : ℕ → ℂ) (s : ℕ) :
    winEnergy N (tshift N w s) = winEnergy N w := by
  unfold winEnergy tshift
  exact FlatWindows.cyclic_reindex hN s (fun m => Complex.normSq (w m))

/-- **E2 (энергия окна инвариантна при модуляции)**: для `w'_i = w_i·ω^{i·s}` и
`ω^N = 1` имеем `Σ_i |w'_i|² = Σ_i |w_i|²`: модуляция умножает каждое слагаемое на
унимодулярный множитель (`|ω^{i·s}| = 1`). -/
theorem winEnergy_tmod {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s : ℕ) : winEnergy N (FlatWindowsMore.tmod N ω w s) = winEnergy N w := by
  have hpow : ∀ m : ℕ, Complex.normSq (ω ^ m) = 1 := by
    intro m
    rw [Complex.normSq_eq_norm_sq, norm_pow, FlatWindows.norm_eq_one_of_pow_eq_one hN hω]
    norm_num
  unfold winEnergy FlatWindowsMore.tmod
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_mul, hpow, mul_one]

/-- **E2 (спектральная энергия инвариантна при сдвиге)**: `Σ_k |X'_k|² = Σ_k |X_k|²`
для `w'_i = w_{(i+s) mod N}` — поточечное следствие `shift_normSq` из L2
(примитивность не требуется). -/
theorem specEnergy_tshift {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s : ℕ) : specEnergy N ω (tshift N w s) = specEnergy N ω w := by
  unfold specEnergy
  apply Finset.sum_congr rfl
  intro k _
  exact FlatWindows.shift_normSq (N := N) (ω := ω) hN hω w s k

/-- **E2 (спектральная энергия инвариантна при модуляции)**: `Σ_k |X'_k|² = Σ_k |X_k|²`
для `w'_i = w_i·ω^{i·s}` (`ω^N = 1`): `tmod_normSq` из M1 переставляет бины,
а сумма переиндексируется (`cyclic_reindex`); примитивность не требуется. -/
theorem specEnergy_tmod {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s : ℕ) : specEnergy N ω (FlatWindowsMore.tmod N ω w s) = specEnergy N ω w := by
  unfold specEnergy
  calc (∑ k ∈ Finset.range N,
          Complex.normSq (spec N ω (FlatWindowsMore.tmod N ω w s) k))
      = ∑ k ∈ Finset.range N,
          Complex.normSq (spec N ω w ((s + k) % N)) :=
        Finset.sum_congr rfl (fun k _ => FlatWindowsMore.tmod_normSq hN hω w s k)
    _ = ∑ k ∈ Finset.range N, Complex.normSq (spec N ω w ((k + s) % N)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Nat.add_comm s k]
    _ = ∑ j ∈ Finset.range N, Complex.normSq (spec N ω w j) :=
        FlatWindows.cyclic_reindex hN s (fun j => Complex.normSq (spec N ω w j))

/-- **E2 (комбинированное следствие, окно)**: совместное действие сдвига и модуляции
сохраняет энергию окна. -/
theorem winEnergy_tshift_tmod {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1)
    (w : ℕ → ℂ) (s t : ℕ) :
    winEnergy N (FlatWindowsMore.tmod N ω (tshift N w s) t) = winEnergy N w := by
  rw [winEnergy_tmod hN hω (tshift N w s) t, winEnergy_tshift hN w s]

/-- **E2 (комбинированное следствие, спектр)**: совместный «время-частотный» сдвиг
сохраняет полную спектральную энергию. -/
theorem specEnergy_tshift_tmod {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1)
    (w : ℕ → ℂ) (s t : ℕ) :
    specEnergy N ω (FlatWindowsMore.tmod N ω (tshift N w s) t) = specEnergy N ω w := by
  rw [specEnergy_tmod hN hω (tshift N w s) t, specEnergy_tshift hN hω w s]

-- ============================================================
-- §4. E3: СИММЕТРИЯ МОДУЛЯ СПЕКТРА ВЕЩЕСТВЕННОГО ОКНА
-- ============================================================

/-- **E3 (симметрия |X| для вещественных окон)**: если `conj (w i) = w i` и `k ≤ N`,
то `|X_k|² = |X_{N−k}|²` — следствие `conj_spec_eq_spec_sub` (L5) и
`normSq (conj z) = normSq z`. -/
theorem normSq_spec_sub {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (hw : ∀ i, conj (w i) = w i) {k : ℕ} (hk : k ≤ N) :
    Complex.normSq (spec N ω w k) = Complex.normSq (spec N ω w (N - k)) := by
  have h := FlatWindows.conj_spec_eq_spec_sub hN hω w hw hk
  calc Complex.normSq (spec N ω w k)
      = Complex.normSq (conj (spec N ω w k)) := (Complex.normSq_conj _).symm
    _ = Complex.normSq (spec N ω w (N - k)) := by rw [h]

/-- **E3 (версия для норм)**: для вещественного окна `‖X_k‖ = ‖X_{N−k}‖` при `k ≤ N`. -/
theorem norm_spec_sub {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (hw : ∀ i, conj (w i) = w i) {k : ℕ} (hk : k ≤ N) :
    ‖spec N ω w k‖ = ‖spec N ω w (N - k)‖ := by
  have h := normSq_spec_sub hN hω w hw hk
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact (pow_left_inj₀ (a := ‖spec N ω w k‖) (b := ‖spec N ω w (N - k)‖)
    (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp h

/-- **E3 (бонус, нулевой бин)**: у вещественного окна `X_0` вещественно:
`conj X_0 = X_0`. -/
theorem conj_spec_zero_of_real {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1)
    (w : ℕ → ℂ) (hw : ∀ i, conj (w i) = w i) :
    conj (spec N ω w 0) = spec N ω w 0 := by
  have hN_eq : spec N ω w N = spec N ω w 0 := by
    unfold spec
    apply Finset.sum_congr rfl
    intro i _
    rw [show ω ^ (i * N) = 1 by rw [mul_comm, pow_mul, hω, one_pow],
      show ω ^ (i * 0) = 1 by rw [mul_zero, pow_zero]]
  have h := FlatWindows.conj_spec_eq_spec_sub hN hω w hw (Nat.zero_le N)
  rw [h, Nat.sub_zero]
  exact hN_eq

-- ============================================================
-- §5. E4: ЭНЕРГИЯ СВЁРТКИ (СЛЕДСТВИЯ СВЁРТОЧНОЙ ТЕОРЕМЫ M3)
-- ============================================================

/-- **E4 (почасто́тное умножение энергий)**: спектр свёртки имеет энергию, равную
произведению энергий сомножителей в каждой частоте:
`|F(u∗v)_k|² = |F(u)_k|²·|F(v)_k|²` (свёрточная теорема M3 + `normSq_mul`). -/
theorem cconv_normSq {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (u v : ℕ → ℂ)
    (k : ℕ) :
    Complex.normSq (spec N ω (FlatWindowsMore.cconv N u v) k)
      = Complex.normSq (spec N ω u k) * Complex.normSq (spec N ω v k) := by
  rw [FlatWindowsMore.cconv_spec hN hω u v k, Complex.normSq_mul]

/-- **E4 (спектральная энергия свёртки)**: то же равенство, суммированное по всем
частотам: `specEnergy (u∗v) = Σ_k |F(u)_k|²·|F(v)_k|²`. -/
theorem cconv_specEnergy {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (u v : ℕ → ℂ) :
    specEnergy N ω (FlatWindowsMore.cconv N u v)
      = ∑ k ∈ Finset.range N,
          Complex.normSq (spec N ω u k) * Complex.normSq (spec N ω v k) := by
  unfold specEnergy
  exact Finset.sum_congr rfl (fun k _ => cconv_normSq hN hω u v k)

/-- **E4 (энергия свёртки в терминах окон)**: `Σ_n |(u∗v)_n|² =
(1/N)·Σ_k |X_k(u)|²·|X_k(v)|²` — Парсеваль для окна `u∗v` плюс M3. Это честная форма
«энергия свёртки = произведение энергий»: произведение энергий берётся почасто́тно;
равенство полных энергий `Σ|u∗v|² = (Σ|u|²)(Σ|v|²)` при `N > 1` неверно. -/
theorem cconv_energy {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (u v : ℕ → ℂ) :
    winEnergy N (FlatWindowsMore.cconv N u v)
      = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          Complex.normSq (spec N ω u k) * Complex.normSq (spec N ω v k) := by
  have hω : ω ^ N = 1 := hζ.pow_eq_one
  have hspec : (∑ k ∈ Finset.range N,
        Complex.normSq (spec N ω (FlatWindowsMore.cconv N u v) k))
      = ∑ k ∈ Finset.range N,
          Complex.normSq (spec N ω u k) * Complex.normSq (spec N ω v k) :=
    Finset.sum_congr rfl (fun k _ => cconv_normSq hN hω u v k)
  have h := FlatWindows.parseval hN hζ (FlatWindowsMore.cconv N u v)
  rw [hspec] at h
  unfold winEnergy
  rw [h]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN))]

-- ============================================================
-- §6. E5: СКАЛЯРНЫЕ СЛЕДСТВИЯ И СКАЛЯРНОЕ ОКНО
-- ============================================================

/-- **E5 (скалярное окно)**: для `w ≡ c` спектр равен `N·c` на частотах, кратных `N`,
и нулю в остальных: `X_k = [N ∣ k]·N·c`. (Буквальная формула «`X_{c·k} = c·X_k`» из
постановки неверна при `N > 1`; см. шапку файла.) -/
theorem spec_const {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N) (c : ℂ)
    (k : ℕ) : spec N ω (fun _ => c) k = if N ∣ k then (N : ℂ) * c else 0 := by
  by_cases hk : N ∣ k
  · rw [ite_eq_left hk]
    have hk1 : ω ^ k = 1 := (hζ.pow_eq_one_iff_dvd k).mpr hk
    unfold spec
    calc (∑ i ∈ Finset.range N, c * ω ^ (i * k)) = ∑ i ∈ Finset.range N, c :=
          Finset.sum_congr rfl (fun i _ => by
            rw [mul_comm i k, pow_mul, hk1, one_pow, mul_one])
      _ = (N : ℂ) * c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [ite_eq_right hk]
    have hk1 : ω ^ k ≠ 1 := fun h => hk ((hζ.pow_eq_one_iff_dvd k).mp h)
    unfold spec
    calc (∑ i ∈ Finset.range N, c * ω ^ (i * k))
        = c * ∑ i ∈ Finset.range N, ω ^ (k * i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_comm i k]
      _ = c * 0 := by rw [FlatWindows.geom_sum_omega hN hζ.pow_eq_one k hk1]
      _ = 0 := mul_zero c

/-- **E5 (однородность спектра)**: `|F(c·w)_k|² = |c|²·|F(w)_k|²`
(следствие `spec_smul` из M2 и `normSq_mul`). -/
theorem normSq_spec_smul {N : ℕ} {ω : ℂ} (c : ℂ) (w : ℕ → ℂ) (k : ℕ) :
    Complex.normSq (spec N ω (fun i => c * w i) k)
      = Complex.normSq c * Complex.normSq (spec N ω w k) := by
  rw [FlatWindowsMore.spec_smul N ω c w k, Complex.normSq_mul]

/-- **E5 (однородность энергии окна)**: `winEnergy (c·w) = |c|²·winEnergy w`. -/
theorem winEnergy_smul (N : ℕ) (c : ℂ) (w : ℕ → ℂ) :
    winEnergy N (fun i => c * w i) = Complex.normSq c * winEnergy N w := by
  unfold winEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_mul]

/-- **E5 (однородность спектральной энергии)**: `specEnergy (c·w) = |c|²·specEnergy w`. -/
theorem specEnergy_smul {N : ℕ} {ω : ℂ} (c : ℂ) (w : ℕ → ℂ) :
    specEnergy N ω (fun i => c * w i) = Complex.normSq c * specEnergy N ω w := by
  unfold specEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact normSq_spec_smul c w k

-- ============================================================
-- §7. СВИДЕТЕЛИ
-- ============================================================

/-- `−1` — примитивный корень 2-й степени из единицы (для свидетелей при `N = 2`). -/
lemma isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℂ) 2 := by
  refine IsPrimitiveRoot.mk_of_lt (-1 : ℂ) (by norm_num) (by norm_num) ?_
  intro l hl0 hl2
  interval_cases l
  norm_num

/-- Второе вещественное окно-свидетель: `w2b = (1, −2)` (периодически). -/
def w2b : ℕ → ℝ := fun i => 1 - 3 * ((i % 2 : ℕ) : ℝ)

/-- **Свидетель E1' (Планшерель, `N = 2`, `ω = −1`, `u = (3,5)`, `v = (1,−2)`)**. -/
theorem plancherel_witness_N2 :
    (∑ k ∈ Finset.range 2, conj (spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k)
        * spec 2 (-1 : ℂ) (fun i => (w2b i : ℂ)) k)
      = (2 : ℂ) * ∑ i ∈ Finset.range 2, conj ((w2 i : ℂ)) * ((w2b i : ℂ)) :=
  plancherel (N := 2) (ω := -1) (by norm_num) isPrimitiveRoot_neg_one_two
    (fun i => (w2 i : ℂ)) (fun i => (w2b i : ℂ))

/-- **Численный свидетель E1'**: обе части равны `−14`
(`conj X_0(u)·X_0(v) + conj X_1(u)·X_1(v) = −8 − 6 = 2·(3 − 10)`). -/
theorem plancherel_witness_N2_value :
    (∑ k ∈ Finset.range 2, conj (spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k)
        * spec 2 (-1 : ℂ) (fun i => (w2b i : ℂ)) k) = -14 := by
  have h0 : w2 0 = 3 := by norm_num [w2]
  have h1 : w2 1 = 5 := by norm_num [w2]
  have hb0 : w2b 0 = 1 := by norm_num [w2b]
  have hb1 : w2b 1 = -2 := by norm_num [w2b]
  have hkey : ∀ k : ℕ,
      conj (spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k)
        * spec 2 (-1 : ℂ) (fun i => (w2b i : ℂ)) k
      = (((3 + (-1 : ℝ) ^ k * 5) * (1 + (-1 : ℝ) ^ k * (-2)) : ℝ) : ℂ) := by
    intro k
    have ha : spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k
        = (((3 + (-1 : ℝ) ^ k * 5 : ℝ)) : ℂ) := by
      rw [FlatWindows.spec_two_neg_one w2 k, h0, h1]
      push_cast
      ring
    have hb : spec 2 (-1 : ℂ) (fun i => (w2b i : ℂ)) k
        = (((1 + (-1 : ℝ) ^ k * (-2) : ℝ)) : ℂ) := by
      rw [FlatWindows.spec_two_neg_one w2b k, hb0, hb1]
      push_cast
      ring
    rw [ha, hb, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hL : (∑ k ∈ Finset.range 2, conj (spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k)
        * spec 2 (-1 : ℂ) (fun i => (w2b i : ℂ)) k)
      = ∑ k ∈ Finset.range 2,
          (((3 + (-1 : ℝ) ^ k * 5) * (1 + (-1 : ℝ) ^ k * (-2)) : ℝ) : ℂ) :=
    Finset.sum_congr rfl (fun k _ => hkey k)
  rw [hL]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

/-- **Свидетель E3**: для любого примитивного корня 3-й степени и вещественного окна
`w = (0,1,2)` выполняется `|X_1|² = |X_2|²` (`N − 1 = 2`). -/
theorem normSq_spec_sub_witness_N3 (ω : ℂ) (hζ : IsPrimitiveRoot ω 3) :
    Complex.normSq (spec 3 ω (fun i => (i : ℂ)) 1)
      = Complex.normSq (spec 3 ω (fun i => (i : ℂ)) 2) := by
  have hω : ω ^ 3 = 1 := hζ.pow_eq_one
  have hw : ∀ i : ℕ, conj ((i : ℂ)) = (i : ℂ) := fun i => Complex.conj_natCast i
  exact normSq_spec_sub (N := 3) (ω := ω) (by norm_num : 0 < 3) hω _
    hw (by norm_num : 1 ≤ 3)

/-- **Свидетель E5 (скалярное окно)**: при `N = 3`, `w ≡ 2`, `k = 1` (и `3 ∤ 1`)
спектр равен нулю. -/
theorem spec_const_witness_N3 {ω : ℂ} (hζ : IsPrimitiveRoot ω 3) :
    spec 3 ω (fun _ => (2 : ℂ)) 1 = 0 := by
  rw [spec_const (N := 3) (ω := ω) (by norm_num) hζ 2 1,
    ite_eq_right (by decide : ¬ (3 : ℕ) ∣ 1)]

end FlatWindowsEnergy
