import Mathlib

/-!
# flat_windows_basic.lean — базовые инварианты спектра конечных окон

Минимум лемм об инвариантах спектра конечных окон (заготовка для статьи про
«flat-spectrum windows»). Проект WMW; новый файл, namespace `FlatWindows`.

## КОНВЕНЦИЯ ЗНАКА (важно)

Спектр N-окна `w : ℕ → ℂ` определяется как
  `X_k = spec N ω w k = Σ_{i<N} w_i · ω^{i·k}`      (**«плюс»** в показателе),
где `ω : ℂ` — примитивный корень N-й степени из единицы
(`IsPrimitiveRoot ω N`, напр. `Complex.exp (2πi/N)`).
При конвенции задачи `X_k = Σ_i w_i·e^{−2πi·i·k/N}` (минус в показателе) все
формулы получаются заменой `ω ↦ ω̄ = conj ω`; в частности L2 (сдвиг) тогда
читается как `X'_k = ω^{−s·k}·X_k` (модуль сохраняется — `shift_normSq`).
Окно — ℕ-последовательность; значения вне `[0,N)` используются только в
операции сдвига с заворотом по модулю N (`tshift`).

## Что доказано (0 sorry, без axiom / native_decide / unsafe)

* **L1 Парсеваль**: `Σ_{k<N} |X_k|² = N·Σ_{i<N} |w_i|²`
  (`parseval_c` — комплексная форма, `parseval` — вещественная;
  ядро — ортогональность характеров `Σ_k ω^{α·k} = 0` при `N ∤ α`).
* **L2 Сдвиг**: `ω^{s·k}·X'_k = X_k` для `w'_i = w_{(i+s) mod N}` (`shift_spec`),
  скалярная форма `shift_scalar` (`X'_k = (ω^{s·k})⁻¹·X_k`), инвариант нормы
  `shift_normSq` (`|X'_k|² = |X_k|²`).
* **L3 add-c**: `w'_i = w_i + c` ⟹ `X'_k = X_k` при `N ∤ k` (`add_const_spec`).
* **L4 complement**: `w'_i = c − w_i` ⟹ `X'_k = −X_k` при `N ∤ k`
  (`complement_spec`).
* **L5 reverse**: `w'_i = w_{N−1−i}` ⟹ `ω^k·X'_k = X_{N−k}` при `k ≤ N`
  (`reverse_spec`); следствия `reverse_normSq` (инвариант нормы) и
  `conj_spec_eq_spec_sub` (для вещественных окон `conj X_k = X_{N−k}`).
* Формы законов для окон `w : Fin N → ℂ` (§9) и свидетели конкретных
  вычислений (§10).

## Честное уточнение к L5 (фазовый множитель)

Формула задачи `X'_k = X_{−k}` для обращения `w'_i = w_{N−1−i}` верна лишь с
точностью до фазы: обращение `i ↦ N−1−i` — композиция «чистого» отражения
`i ↦ (−i) mod N` и сдвига, что даёт множитель `ω^{−k}`. В «плюсовой»
конвенции точная формула — `ω^k·X'_k = X_{N−k}` (при конвенции со минусом —
`X'_k = ω^{−k}·X_{−k}`, где `X_{−k} := X_{N−k}`). Поэтому доказаны и
инвариантные следствия: `reverse_normSq` и `conj_spec_eq_spec_sub`.
-/

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate

namespace FlatWindows

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Спектр (ДПФ) N-окна `w`: `X_k = Σ_{i<N} w_i·ω^{i·k}` (знак «плюс»). -/
def spec (N : ℕ) (ω : ℂ) (w : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, w i * ω ^ (i * k)

/-- Циклический сдвиг окна влево на `s`: `(tshift N w s) i = w ((i+s) mod N)`. -/
def tshift (N : ℕ) (w : ℕ → ℂ) (s : ℕ) : ℕ → ℂ :=
  fun i => w ((i + s) % N)

/-- Обращение окна: `(trev N w) i = w (N−1−i)`. -/
def trev (N : ℕ) (w : ℕ → ℂ) : ℕ → ℂ :=
  fun i => w (N - 1 - i)

/-- Расширение окна `w : Fin N → ℂ` до ℕ-последовательности (циклически). -/
def ofFin (N : ℕ) (hN : 0 < N) (w : Fin N → ℂ) : ℕ → ℂ :=
  fun i => w ⟨i % N, Nat.mod_lt i hN⟩

-- ============================================================
-- §2. ГЕОМЕТРИЧЕСКАЯ СУММА И ПЕРЕИНДЕКСАЦИЯ
-- ============================================================

/-- `(Σ_{j<n} q^j)·(1−q) = 1−q^n`. -/
lemma geom_sum_mul (q : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ j) * (1 - q) = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ, add_mul, ih]
      ring

/-- `q ≠ 1`, `q^n = 1` ⟹ `Σ_{j<n} q^j = 0`. -/
lemma geom_sum_eq_zero {q : ℂ} {n : ℕ} (hq : q ≠ 1) (hqn : q ^ n = 1) :
    (∑ j ∈ Finset.range n, q ^ j) = 0 := by
  have hm := geom_sum_mul q n
  have hfac : 1 - q ≠ 0 := by
    intro h0
    exact hq (sub_eq_zero.mp h0).symm
  have hz : (∑ j ∈ Finset.range n, q ^ j) * (1 - q) = 0 := by
    rw [hm, hqn]
    ring
  exact (mul_eq_zero.mp hz).resolve_right hfac

/-- `Σ_{i<N} ω^{a·i} = 0`, если `ω^a ≠ 1` и `ω^N = 1`. -/
lemma geom_sum_omega {ω : ℂ} {N : ℕ} (_hN : 0 < N) (hω : ω ^ N = 1) (a : ℕ)
    (ha : ω ^ a ≠ 1) : (∑ i ∈ Finset.range N, ω ^ (a * i)) = 0 := by
  have hqN : (ω ^ a) ^ N = 1 := by
    rw [← pow_mul, mul_comm a N, pow_mul, hω, one_pow]
  have h := geom_sum_eq_zero (q := ω ^ a) ha hqN
  have h3 : (∑ i ∈ Finset.range N, (ω ^ a) ^ i) = ∑ i ∈ Finset.range N, ω ^ (a * i) :=
    Finset.sum_congr rfl (fun i _ => (pow_mul ω a i).symm)
  rwa [h3] at h

/-- `Σ_{i<N} c·ω^{i·k} = 0`, если `ω^k ≠ 1` (следствие `geom_sum_omega`). -/
lemma sum_mul_const_omega {ω : ℂ} {N : ℕ} (hN : 0 < N) (hω : ω ^ N = 1) (c : ℂ)
    {k : ℕ} (hk : ω ^ k ≠ 1) :
    (∑ i ∈ Finset.range N, c * ω ^ (i * k)) = 0 := by
  have h0 : (∑ i ∈ Finset.range N, ω ^ (k * i)) = 0 := geom_sum_omega hN hω k hk
  have h1 : (∑ i ∈ Finset.range N, c * ω ^ (i * k))
      = c * ∑ i ∈ Finset.range N, ω ^ (k * i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm i k]
  rw [h1, h0, mul_zero]

/-- `Σ_{k<N} ω^{α·k} = N`, если `ω^α = 1`. -/
lemma sum_omega_eq_card {ω : ℂ} {N : ℕ} (_hN : 0 < N) (_hω : ω ^ N = 1) {α : ℕ}
    (hα : ω ^ α = 1) : (∑ k ∈ Finset.range N, ω ^ (α * k)) = (N : ℂ) := by
  have h1 : ∀ k, ω ^ (α * k) = 1 := by
    intro k
    rw [pow_mul, hα, one_pow]
  calc (∑ k ∈ Finset.range N, ω ^ (α * k)) = ∑ k ∈ Finset.range N, (1 : ℂ) :=
        Finset.sum_congr rfl (fun k _ => h1 k)
    _ = (N : ℂ) := by simp

/-- Редукция показателя: `ω^a = ω^{a mod N}` при `ω^N = 1`. -/
lemma pow_mod {ω : ℂ} {N : ℕ} (_hN : 0 < N) (hω : ω ^ N = 1) (a : ℕ) :
    ω ^ a = ω ^ (a % N) := by
  conv_lhs => rw [← Nat.div_add_mod a N]
  rw [pow_add, pow_mul, hω, one_pow, one_mul]

/-- Редукция показателя в произведении: `ω^{k·a} = ω^{k·(a mod N)}`. -/
lemma pow_mul_mod {ω : ℂ} {N : ℕ} (_hN : 0 < N) (hω : ω ^ N = 1) (a k : ℕ) :
    ω ^ (k * a) = ω ^ (k * (a % N)) := by
  have hdecomp : k * a = k * (N * (a / N)) + k * (a % N) := by
    rw [← mul_add, Nat.div_add_mod]
  rw [hdecomp, pow_add, show k * (N * (a / N)) = N * (k * (a / N)) by ring,
    pow_mul, hω, one_pow, one_mul]

/-- Приведение класса `(a mod N)` в `ZMod N`. -/
lemma zmod_mod_natCast (N a : ℕ) : (((a % N : ℕ)) : ZMod N) = (a : ZMod N) :=
  (ZMod.natCast_eq_natCast_iff (a % N) a N).mpr (Nat.mod_modEq a N)

/-- Инъективность сдвига с заворотом: `(i+s) mod N = (j+s) mod N` и `i,j<N`
влечёт `i = j`. -/
lemma add_mod_inj (N s : ℕ) {i j : ℕ} (hi : i < N) (hj : j < N)
    (h : (i + s) % N = (j + s) % N) : i = j := by
  have hcast : (((i + s) % N : ℕ) : ZMod N) = (((j + s) % N : ℕ) : ZMod N) :=
    congrArg (fun x : ℕ => (x : ZMod N)) h
  have h1 : (((i + s) : ℕ) : ZMod N) = (((j + s) : ℕ) : ZMod N) := by
    simpa [zmod_mod_natCast] using hcast
  have h1' : (i : ZMod N) + (s : ZMod N) = (j : ZMod N) + (s : ZMod N) := by
    simpa [Nat.cast_add] using h1
  have h2 : (i : ZMod N) = (j : ZMod N) := add_right_cancel h1'
  have hmod : i ≡ j [MOD N] := (ZMod.natCast_eq_natCast_iff i j N).mp h2
  exact Nat.ModEq.eq_of_lt_of_lt hmod hi hj

/-- Переиндексация сдвига с заворотом: `Σ_{i<N} g((i+s) mod N) = Σ_{m<N} g m`. -/
lemma cyclic_reindex {N : ℕ} {M : Type*} [AddCommMonoid M] (hN : 0 < N) (s : ℕ)
    (g : ℕ → M) : (∑ i ∈ Finset.range N, g ((i + s) % N)) = ∑ m ∈ Finset.range N, g m := by
  classical
  exact Finset.sum_bij (s := Finset.range N) (t := Finset.range N)
    (f := fun i : ℕ => g ((i + s) % N)) (g := g) (fun i _ => (i + s) % N)
    (by
      intro i _
      exact Finset.mem_range.mpr (Nat.mod_lt (i + s) hN))
    (by
      intro i hi j hj h
      exact add_mod_inj N s (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
    (by
      intro j hj
      let T : Finset ℕ := (Finset.range N).image (fun a : ℕ => (a + s) % N)
      have hTsub : T ⊆ Finset.range N := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨a, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt (a + s) hN)
      have hInj : Set.InjOn (fun a : ℕ => (a + s) % N) (Finset.range N : Set ℕ) := by
        intro a ha b hb h
        exact add_mod_inj N s (by simpa using ha) (by simpa using hb) h
      have hcardT : T.card = N := by
        unfold T
        exact (Finset.card_image_of_injOn hInj).trans (Finset.card_range N)
      have hEq : T = Finset.range N :=
        Finset.eq_of_subset_of_card_le hTsub (by rw [Finset.card_range, hcardT])
      have hjT : j ∈ T := by simpa [hEq] using hj
      rw [Finset.mem_image] at hjT
      rcases hjT with ⟨a, ha, hja⟩
      exact ⟨a, ha, hja⟩)
    (by
      intro i _
      rfl)

-- ============================================================
-- §3. СОПРЯЖЕНИЕ И НОРМА КОРНЯ ИЗ ЕДИНИЦЫ
-- ============================================================

/-- `a ≥ 0`, `a^n = 1`, `n ≠ 0` ⟹ `a = 1` (в ℝ). -/
lemma pow_eq_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n = 1) : a = 1 := by
  have h1 : a ^ n = (1 : ℝ) ^ n := by rw [h, one_pow]
  exact (pow_left_inj₀ (a := a) (b := 1) ha zero_le_one hn).mp h1

/-- `‖ω‖ = 1` для корня из единицы (`ω^N = 1`, `N > 0`). -/
lemma norm_eq_one_of_pow_eq_one {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) :
    ‖ω‖ = 1 := by
  have h1 : ‖ω‖ ^ N = 1 := by rw [← norm_pow, h, norm_one]
  exact pow_eq_one_of_nonneg (norm_nonneg ω) (Nat.pos_iff_ne_zero.mp hN) h1

/-- `ω ≠ 0`, если `ω^N = 1` и `N > 0`. -/
lemma omega_ne_zero {ω : ℂ} {N : ℕ} (hN : 0 < N) (hω : ω ^ N = 1) : ω ≠ 0 := by
  intro h0
  have h1 : (0 : ℂ) = 1 := by rw [← hω, h0, zero_pow (Nat.pos_iff_ne_zero.mp hN)]
  exact zero_ne_one h1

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

/-- `ω^{N−1} = ω⁻¹` (`ω^N = 1`, `N > 0`). -/
lemma pow_sub_one_eq_inv {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) :
    ω ^ (N - 1) = ω⁻¹ := by
  have h1 : ω * ω ^ (N - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ N by omega), h]
  exact eq_inv_of_mul_eq_one_right h1

/-- `conj ω = ω^{N−1}` (`ω^N = 1`, `N > 0`). -/
lemma conj_eq_pow_sub_one {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) :
    conj ω = ω ^ (N - 1) :=
  (conj_eq_inv_of_pow_eq_one hN h).trans (pow_sub_one_eq_inv hN h).symm

/-- `conj (ω^m) = ω^{(N−1)·m}` (`ω^N = 1`, `N > 0`). -/
lemma conj_pow {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) (m : ℕ) :
    conj (ω ^ m) = ω ^ ((N - 1) * m) := by
  rw [map_pow (starRingEnd ℂ), conj_eq_pow_sub_one hN h, ← pow_mul]

/-- `conj (ω^m)·ω^m = 1` (корень из единицы унитарен). -/
lemma conj_pow_mul_pow {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) (m : ℕ) :
    conj (ω ^ m) * ω ^ m = 1 := by
  rw [conj_pow hN h m, ← pow_add]
  have e : (N - 1) * m + m = N * m := by
    calc (N - 1) * m + m = (N - 1) * m + 1 * m := by rw [one_mul]
      _ = ((N - 1) + 1) * m := (Nat.add_mul (N - 1) 1 m).symm
      _ = N * m := by rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
  rw [e, pow_mul, h, one_pow]

/-- Фазовое сокращение: если `ω^a·ω^c = 1` и `ω^b·ω^c = 1`, то `ω^a = ω^b`. -/
lemma pow_eq_of_mul_pow_eq_one {ω : ℂ} {N : ℕ} {a b c : ℕ} (hN : 0 < N) (hω : ω ^ N = 1)
    (h1 : ω ^ a * ω ^ c = 1) (h2 : ω ^ b * ω ^ c = 1) : ω ^ a = ω ^ b :=
  mul_right_cancel₀ (pow_ne_zero c (omega_ne_zero hN hω)) (h1.trans h2.symm)

-- ============================================================
-- §4. L2: СДВИГ ОКНА УМНОЖАЕТ СПЕКТР НА ФАЗУ ω^{s·k}
-- ============================================================

/-- **L2 (сдвиг)**. Для сдвинутого окна `w'_i = w_{(i+s) mod N}`:
`ω^{s·k}·X'_k = X_k` (эквивалентно `X'_k = (ω^{s·k})⁻¹·X_k`, ср. `shift_scalar`). -/
theorem shift_spec {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s k : ℕ) : ω ^ (s * k) * spec N ω (tshift N w s) k = spec N ω w k := by
  have h1 : ∀ i : ℕ, ω ^ (s * k) * (w ((i + s) % N) * ω ^ (i * k))
      = w ((i + s) % N) * ω ^ (k * ((i + s) % N)) := by
    intro i
    rw [show ω ^ (s * k) * (w ((i + s) % N) * ω ^ (i * k))
          = w ((i + s) % N) * (ω ^ (s * k) * ω ^ (i * k)) by ring]
    rw [← pow_add]
    congr 1
    rw [show s * k + i * k = k * (i + s) by ring]
    exact pow_mul_mod hN hω (i + s) k
  have hmain : (∑ i ∈ Finset.range N, ω ^ (s * k) * (w ((i + s) % N) * ω ^ (i * k)))
      = ∑ m ∈ Finset.range N, w m * ω ^ (k * m) := by
    calc (∑ i ∈ Finset.range N, ω ^ (s * k) * (w ((i + s) % N) * ω ^ (i * k)))
        = ∑ i ∈ Finset.range N, w ((i + s) % N) * ω ^ (k * ((i + s) % N)) :=
          Finset.sum_congr rfl (fun i _ => h1 i)
      _ = ∑ m ∈ Finset.range N, w m * ω ^ (k * m) :=
          cyclic_reindex hN s (fun m => w m * ω ^ (k * m))
  unfold spec tshift
  rw [Finset.mul_sum]
  refine hmain.trans ?_
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm k m]

/-- Скалярная форма L2: `X'_k = (ω^{s·k})⁻¹·X_k`. -/
theorem shift_scalar {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s k : ℕ) :
    spec N ω (tshift N w s) k = (ω ^ (s * k))⁻¹ * spec N ω w k := by
  have h := shift_spec hN hω w s k
  rw [← h, inv_mul_cancel_left₀ (pow_ne_zero (s * k) (omega_ne_zero hN hω))]

/-- **L2, инвариант нормы**: `|X'_k|² = |X_k|²` (и в частности `|X'_k| = |X_k|`). -/
theorem shift_normSq {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    (s k : ℕ) :
    Complex.normSq (spec N ω (tshift N w s) k) = Complex.normSq (spec N ω w k) := by
  have hX : ω ^ (s * k) * spec N ω (tshift N w s) k = spec N ω w k :=
    shift_spec hN hω w s k
  have hc : conj (ω ^ (s * k)) * ω ^ (s * k) = 1 := conj_pow_mul_pow hN hω (s * k)
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  calc conj (spec N ω (tshift N w s) k) * spec N ω (tshift N w s) k
      = conj (ω ^ (s * k)) * ω ^ (s * k)
          * (conj (spec N ω (tshift N w s) k) * spec N ω (tshift N w s) k) := by
        rw [hc, one_mul]
    _ = (conj (ω ^ (s * k)) * conj (spec N ω (tshift N w s) k))
          * (ω ^ (s * k) * spec N ω (tshift N w s) k) := by ring
    _ = conj (ω ^ (s * k) * spec N ω (tshift N w s) k)
          * (ω ^ (s * k) * spec N ω (tshift N w s) k) := by
        rw [map_mul (starRingEnd ℂ)]
    _ = conj (spec N ω w k) * spec N ω w k := by rw [hX]

-- ============================================================
-- §5. L3 (add-c) И L4 (complement): ГИБЕЛЬ НУЛЕВОЙ ЧАСТОТЫ
-- ============================================================

/-- **L3 (add-c)**. Прибавление константы к окну не меняет спектр при `N ∤ k`:
`Σ_i ω^{i·k} = 0`. -/
theorem add_const_spec {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (w : ℕ → ℂ) (c : ℂ) {k : ℕ} (hk : ¬ N ∣ k) :
    spec N ω (fun i => w i + c) k = spec N ω w k := by
  have hk1 : ω ^ k ≠ 1 := fun h => hk ((hζ.pow_eq_one_iff_dvd k).mp h)
  have h0 : (∑ i ∈ Finset.range N, c * ω ^ (i * k)) = 0 :=
    sum_mul_const_omega hN hζ.pow_eq_one c hk1
  unfold spec
  calc (∑ i ∈ Finset.range N, (w i + c) * ω ^ (i * k))
      = ∑ i ∈ Finset.range N, (w i * ω ^ (i * k) + c * ω ^ (i * k)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ i ∈ Finset.range N, w i * ω ^ (i * k))
          + ∑ i ∈ Finset.range N, c * ω ^ (i * k) := Finset.sum_add_distrib
    _ = ∑ i ∈ Finset.range N, w i * ω ^ (i * k) := by rw [h0, add_zero]

/-- **L4 (complement)**. Комплемент окна `w'_i = c − w_i` меняет знак спектра
при `N ∤ k`: `X'_k = −X_k`. -/
theorem complement_spec {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (w : ℕ → ℂ) (c : ℂ) {k : ℕ} (hk : ¬ N ∣ k) :
    spec N ω (fun i => c - w i) k = - spec N ω w k := by
  have hk1 : ω ^ k ≠ 1 := fun h => hk ((hζ.pow_eq_one_iff_dvd k).mp h)
  have h0 : (∑ i ∈ Finset.range N, c * ω ^ (i * k)) = 0 :=
    sum_mul_const_omega hN hζ.pow_eq_one c hk1
  unfold spec
  calc (∑ i ∈ Finset.range N, (c - w i) * ω ^ (i * k))
      = ∑ i ∈ Finset.range N, (c * ω ^ (i * k) - w i * ω ^ (i * k)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ i ∈ Finset.range N, c * ω ^ (i * k))
          - ∑ i ∈ Finset.range N, w i * ω ^ (i * k) :=
        Finset.sum_sub_distrib (f := fun i => c * ω ^ (i * k))
          (g := fun i => w i * ω ^ (i * k))
    _ = - ∑ i ∈ Finset.range N, w i * ω ^ (i * k) := by rw [h0, zero_sub]

-- ============================================================
-- §6. L5: ОБРАЩЕНИЕ ОКНА (ФАЗОВАЯ ФОРМА + ИНВАРИАНТ НОРМЫ)
-- ============================================================

/-- **L5 (reverse)**, фазовая форма: для `w'_i = w_{N−1−i}` и `k ≤ N`
`ω^k·X'_k = X_{N−k}`, т.е. `X'_k = ω^{−k}·X_{N−k}` (см. шапку файла). -/
theorem reverse_spec {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    {k : ℕ} (hk : k ≤ N) :
    ω ^ k * spec N ω (trev N w) k = spec N ω w (N - k) := by
  have hne : ω ≠ 0 := omega_ne_zero hN hω
  have hkey : ∀ j, j < N → ω ^ k * ω ^ ((N - 1 - j) * k) = ω ^ (j * (N - k)) := by
    intro j hj
    have e1 : k + (N - 1 - j) * k + j * k = N * k := by
      have hjle : j ≤ N - 1 := by omega
      calc k + (N - 1 - j) * k + j * k
          = ((N - 1 - j) + j) * k + k * 1 := by ring
        _ = (N - 1) * k + k * 1 := by rw [Nat.sub_add_cancel hjle]
        _ = ((N - 1) + 1) * k := by ring
        _ = N * k := by rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
    have e2 : j * (N - k) + j * k = N * j := by
      calc j * (N - k) + j * k = j * ((N - k) + k) := (Nat.mul_add j (N - k) k).symm
        _ = j * N := by rw [Nat.sub_add_cancel hk]
        _ = N * j := by ring
    have hL : (ω ^ k * ω ^ ((N - 1 - j) * k)) * ω ^ (j * k) = 1 := by
      rw [← pow_add, ← pow_add, e1, pow_mul, hω, one_pow]
    have hR : ω ^ (j * (N - k)) * ω ^ (j * k) = 1 := by
      rw [← pow_add, e2, pow_mul, hω, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero (j * k) hne) (hL.trans hR.symm)
  have hrev : spec N ω (trev N w) k = ∑ j ∈ Finset.range N, w j * ω ^ ((N - 1 - j) * k) := by
    unfold spec trev
    rw [← Finset.sum_range_reflect (f := fun j => w j * ω ^ ((N - 1 - j) * k)) N]
    apply Finset.sum_congr rfl
    intro j hj
    have h1 : N - 1 - (N - 1 - j) = j := by
      have := Finset.mem_range.mp hj
      omega
    rw [h1]
  have hmain : ω ^ k * (∑ j ∈ Finset.range N, w j * ω ^ ((N - 1 - j) * k))
      = ∑ j ∈ Finset.range N, w j * ω ^ (j * (N - k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show ω ^ k * (w j * ω ^ ((N - 1 - j) * k))
          = w j * (ω ^ k * ω ^ ((N - 1 - j) * k)) by ring]
    rw [hkey j (Finset.mem_range.mp hj)]
  rw [hrev, hmain]
  rfl

/-- **L5, инвариант нормы**: `|X'_k|² = |X_{N−k}|²` для `w'_i = w_{N−1−i}`, `k ≤ N`. -/
theorem reverse_normSq {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : ℕ → ℂ)
    {k : ℕ} (hk : k ≤ N) :
    Complex.normSq (spec N ω (trev N w) k) = Complex.normSq (spec N ω w (N - k)) := by
  have hX : ω ^ k * spec N ω (trev N w) k = spec N ω w (N - k) :=
    reverse_spec hN hω w hk
  have hc : conj (ω ^ k) * ω ^ k = 1 := conj_pow_mul_pow hN hω k
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  calc conj (spec N ω (trev N w) k) * spec N ω (trev N w) k
      = conj (ω ^ k) * ω ^ k * (conj (spec N ω (trev N w) k) * spec N ω (trev N w) k) := by
        rw [hc, one_mul]
    _ = (conj (ω ^ k) * conj (spec N ω (trev N w) k))
          * (ω ^ k * spec N ω (trev N w) k) := by ring
    _ = conj (ω ^ k * spec N ω (trev N w) k) * (ω ^ k * spec N ω (trev N w) k) := by
        rw [map_mul (starRingEnd ℂ)]
    _ = conj (spec N ω w (N - k)) * spec N ω w (N - k) := by rw [hX]

/-- **Сопряжение спектра** (вещественное окно): если `conj (w i) = w i`, то
`conj X_k = X_{N−k}` (`k ≤ N`). Это «X_{−k}»-симметрия спектра. -/
theorem conj_spec_eq_spec_sub {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1)
    (w : ℕ → ℂ) (hw : ∀ i, conj (w i) = w i) {k : ℕ} (hk : k ≤ N) :
    conj (spec N ω w k) = spec N ω w (N - k) := by
  have hkey : ∀ i, ω ^ ((N - 1) * (i * k)) = ω ^ (i * (N - k)) := by
    intro i
    refine pow_eq_of_mul_pow_eq_one (c := i * k) hN hω ?_ ?_
    · rw [← pow_add]
      have e1 : (N - 1) * (i * k) + i * k = N * (i * k) := by
        calc (N - 1) * (i * k) + i * k = (N - 1) * (i * k) + 1 * (i * k) := by rw [one_mul]
          _ = ((N - 1) + 1) * (i * k) := (Nat.add_mul (N - 1) 1 (i * k)).symm
          _ = N * (i * k) := by rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
      rw [e1, pow_mul, hω, one_pow]
    · rw [← pow_add]
      have e2 : i * (N - k) + i * k = N * i := by
        calc i * (N - k) + i * k = i * ((N - k) + k) := (Nat.mul_add i (N - k) k).symm
          _ = i * N := by rw [Nat.sub_add_cancel hk]
          _ = N * i := by ring
      rw [e2, pow_mul, hω, one_pow]
  have hmain : (∑ i ∈ Finset.range N, conj (w i * ω ^ (i * k)))
      = ∑ i ∈ Finset.range N, w i * ω ^ (i * (N - k)) := by
    calc (∑ i ∈ Finset.range N, conj (w i * ω ^ (i * k)))
        = ∑ i ∈ Finset.range N, conj (w i) * ω ^ ((N - 1) * (i * k)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul (starRingEnd ℂ), conj_pow hN hω (i * k)]
      _ = ∑ i ∈ Finset.range N, w i * ω ^ (i * (N - k)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hw i, hkey i]
  unfold spec
  rw [map_sum (starRingEnd ℂ)]
  exact hmain

-- ============================================================
-- §7. L1: ПАРСЕВАЛЬ (ОРТОГОНАЛЬНОСТЬ ХАРАКТЕРОВ)
-- ============================================================

/-- Комбинаторное ядро L1: `N ∤ (i + (N−1)·j) ⟺ i ≠ j` для `i,j < N`. -/
lemma not_dvd_exp (hN : 0 < N) {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    ¬ N ∣ i + (N - 1) * j := by
  intro hdvd
  have h0 : ((i + (N - 1) * j : ℕ) : ZMod N) = 0 := by
    rcases hdvd with ⟨t, ht⟩
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hsub1 : (((N - 1 : ℕ)) : ZMod N) = -1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hcast : ((i + (N - 1) * j : ℕ) : ZMod N) = (i : ZMod N) - (j : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_mul, hsub1]
    ring
  have hz : (i : ZMod N) - (j : ZMod N) = 0 := hcast ▸ h0
  have heq : (i : ZMod N) = (j : ZMod N) := sub_eq_zero.mp hz
  have hmod : i ≡ j [MOD N] := (ZMod.natCast_eq_natCast_iff i j N).mp heq
  exact hij (Nat.ModEq.eq_of_lt_of_lt hmod hi hj)

/-- `ω^{i + (N−1)·j} = 1` при `i = j` (показатель кратен N: `= N·i`). -/
lemma omega_exp_eq_one {ω : ℂ} {N : ℕ} (hN : 0 < N) (hω : ω ^ N = 1) {i j : ℕ}
    (hij : i = j) : ω ^ (i + (N - 1) * j) = 1 := by
  subst hij
  have e : i + (N - 1) * i = N * i := by
    calc i + (N - 1) * i = 1 * i + (N - 1) * i := by rw [one_mul]
      _ = (1 + (N - 1)) * i := (Nat.add_mul 1 (N - 1) i).symm
      _ = N * i := by
          have h : 1 + (N - 1) = N := by omega
          rw [h]
  rw [e, pow_mul, hω, one_pow]

/-- **L1 (Парсеваль), комплексная форма**:
`Σ_{k<N} |X_k|² = N·Σ_{i<N} |w_i|²` (обе части — как комплексные числа,
`|z|² = conj z·z`). Доказательство: разложение `X_k = Σ_i w_i ω^{ik}` и
`conj X_k = Σ_j conj w_j ω^{(N−1)·j·k}` (ибо `conj ω = ω^{N−1}`), затем
двойная сумма и ортогональность `Σ_k ω^{(i+(N−1)j)·k} = N·[i=j]`
(гибель при `N ∤ i + (N−1)j`, т.е. при `i ≠ j`, — `not_dvd_exp`). -/
theorem parseval_c {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N) (w : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, ((Complex.normSq (spec N ω w k) : ℝ) : ℂ))
      = (N : ℂ) * ∑ i ∈ Finset.range N, ((Complex.normSq (w i) : ℝ) : ℂ) := by
  have hω : ω ^ N = 1 := hζ.pow_eq_one
  have hnorm : (∑ k ∈ Finset.range N, ((Complex.normSq (spec N ω w k) : ℝ) : ℂ))
      = ∑ k ∈ Finset.range N, conj (spec N ω w k) * spec N ω w k :=
    Finset.sum_congr rfl (fun k _ => Complex.normSq_eq_conj_mul_self)
  rw [hnorm]
  have hexp : ∀ k : ℕ, conj (spec N ω w k) * spec N ω w k
      = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          conj (w j) * ω ^ ((N - 1) * (j * k)) * (w i * ω ^ (i * k)) := by
    intro k
    unfold spec
    rw [map_sum (starRingEnd ℂ)]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul (starRingEnd ℂ), conj_pow hN hω (j * k)]
  have hsum_ij : ∀ j ∈ Finset.range N, ∀ i ∈ Finset.range N,
      (∑ k ∈ Finset.range N, conj (w j) * ω ^ ((N - 1) * (j * k)) * (w i * ω ^ (i * k)))
        = (conj (w j) * w i) * (if i = j then (N : ℂ) else 0) := by
    intro j hj i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hj' : j < N := Finset.mem_range.mp hj
    have hterm : ∀ k : ℕ, conj (w j) * ω ^ ((N - 1) * (j * k)) * (w i * ω ^ (i * k))
        = (conj (w j) * w i) * ω ^ ((i + (N - 1) * j) * k) := by
      intro k
      rw [show conj (w j) * ω ^ ((N - 1) * (j * k)) * (w i * ω ^ (i * k))
            = (conj (w j) * w i) * (ω ^ ((N - 1) * (j * k)) * ω ^ (i * k)) by ring]
      rw [← pow_add]
      congr 1
      rw [show (N - 1) * (j * k) + i * k = (i + (N - 1) * j) * k by ring]
    have hgeom : (∑ k ∈ Finset.range N, ω ^ ((i + (N - 1) * j) * k))
        = if i = j then (N : ℂ) else 0 := by
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact sum_omega_eq_card hN hω (omega_exp_eq_one hN hω hij)
      · rw [ite_eq_right hij]
        exact geom_sum_omega hN hω _ (fun h => not_dvd_exp hN hi' hj' hij
          ((hζ.pow_eq_one_iff_dvd _).mp h))
    calc (∑ k ∈ Finset.range N, conj (w j) * ω ^ ((N - 1) * (j * k)) * (w i * ω ^ (i * k)))
        = ∑ k ∈ Finset.range N, (conj (w j) * w i) * ω ^ ((i + (N - 1) * j) * k) :=
          Finset.sum_congr rfl (fun k _ => hterm k)
      _ = (conj (w j) * w i) * ∑ k ∈ Finset.range N, ω ^ ((i + (N - 1) * j) * k) :=
          (Finset.mul_sum _ _ _).symm
      _ = (conj (w j) * w i) * (if i = j then (N : ℂ) else 0) := by rw [hgeom]
  calc (∑ k ∈ Finset.range N, conj (spec N ω w k) * spec N ω w k)
      = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          conj (w j) * ω ^ ((N - 1) * (j * k)) * (w i * ω ^ (i * k)) :=
        Finset.sum_congr rfl (fun k _ => hexp k)
    _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
          conj (w j) * ω ^ ((N - 1) * (j * k)) * (w i * ω ^ (i * k)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          (conj (w j) * w i) * (if i = j then (N : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        exact hsum_ij j hj i hi
    _ = ∑ j ∈ Finset.range N, (N : ℂ) * (conj (w j) * w j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]; ring
        · intro i _ hij
          rw [ite_eq_right hij]
          ring
        · intro hjn
          exact absurd hj hjn
    _ = (N : ℂ) * ∑ i ∈ Finset.range N, ((Complex.normSq (w i) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.normSq_eq_conj_mul_self]

/-- **L1 (Парсеваль), вещественная форма**: `Σ_{k<N} |X_k|² = N·Σ_{i<N} |w_i|²`. -/
theorem parseval {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N) (w : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, Complex.normSq (spec N ω w k))
      = (N : ℝ) * ∑ i ∈ Finset.range N, Complex.normSq (w i) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  exact parseval_c hN hζ w

-- ============================================================
-- §8. ОКНА НА Fin N: МОСТ К ℕ-ОКНАМ
-- ============================================================

/-- Спектр Fin-окна выражен через ℕ-спектр его циклического расширения:
`spec N ω (ofFin N hN w) k = Σ_{i : Fin N} w_i·ω^{i·k}`. -/
lemma spec_ofFin {N : ℕ} {ω : ℂ} (hN : 0 < N) (w : Fin N → ℂ) (k : ℕ) :
    spec N ω (ofFin N hN w) k = ∑ i : Fin N, w i * ω ^ ((i : ℕ) * k) := by
  unfold spec ofFin
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => w ⟨i % N, Nat.mod_lt i hN⟩ * ω ^ (i * k)) N]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

-- ============================================================
-- §9. СЛЕДСТВИЯ ДЛЯ ОКОН `w : Fin N → ℂ`
-- ============================================================

/-- **L1 (Парсеваль) для окон `w : Fin N → ℂ`**:
`Σ_{k : Fin N} |X_k|² = N·Σ_{i : Fin N} |w_i|²`, где `X_k = Σ_{i : Fin N} w_i·ω^{i·k}`. -/
theorem parseval_fin {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (w : Fin N → ℂ) :
    (∑ k : Fin N, Complex.normSq (∑ i : Fin N, w i * ω ^ ((i : ℕ) * (k : ℕ))))
      = (N : ℝ) * ∑ i : Fin N, Complex.normSq (w i) := by
  have h := parseval hN hζ (ofFin N hN w)
  have hL : (∑ k : Fin N, Complex.normSq (∑ i : Fin N, w i * ω ^ ((i : ℕ) * (k : ℕ))))
      = ∑ k ∈ Finset.range N, Complex.normSq (spec N ω (ofFin N hN w) k) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ => Complex.normSq (∑ i : Fin N, w i * ω ^ ((i : ℕ) * k))) N]
    apply Finset.sum_congr rfl
    intro k _
    rw [spec_ofFin hN w k]
  have hR : (∑ i : Fin N, Complex.normSq (w i))
      = ∑ i ∈ Finset.range N, Complex.normSq (ofFin N hN w i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => Complex.normSq (ofFin N hN w i)) N]
    apply Finset.sum_congr rfl
    intro i _
    have hfin : (⟨(i : ℕ) % N, Nat.mod_lt (i : ℕ) hN⟩ : Fin N) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    unfold ofFin
    rw [hfin]
  rw [hL, hR]
  exact h

/-- **L2 (сдвиг) для окон `Fin N → ℂ`**: `w'_i = w_{(i+s) mod N}` ⟹
`ω^{s·k}·X'_k = Σ_{i : Fin N} w_i·ω^{i·k}`. -/
theorem shift_spec_fin {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : Fin N → ℂ)
    (s k : ℕ) :
    ω ^ (s * k) * spec N ω (tshift N (ofFin N hN w) s) k
      = ∑ i : Fin N, w i * ω ^ ((i : ℕ) * k) := by
  rw [shift_spec hN hω (ofFin N hN w) s k, spec_ofFin hN w k]

/-- **L3 (add-c) для окон `Fin N → ℂ`**: при `N ∤ k` прибавление `c` не меняет
спектр. -/
theorem add_const_spec_fin {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (w : Fin N → ℂ) (c : ℂ) {k : ℕ} (hk : ¬ N ∣ k) :
    spec N ω (fun i => ofFin N hN w i + c) k = ∑ i : Fin N, w i * ω ^ ((i : ℕ) * k) := by
  rw [add_const_spec hN hζ (ofFin N hN w) c hk, spec_ofFin hN w k]

/-- **L4 (complement) для окон `Fin N → ℂ`**: при `N ∤ k` комплемент окна
`w'_i = c − w_i` меняет знак спектра. -/
theorem complement_spec_fin {N : ℕ} {ω : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ω N)
    (w : Fin N → ℂ) (c : ℂ) {k : ℕ} (hk : ¬ N ∣ k) :
    spec N ω (fun i => c - ofFin N hN w i) k = - ∑ i : Fin N, w i * ω ^ ((i : ℕ) * k) := by
  rw [complement_spec hN hζ (ofFin N hN w) c hk, spec_ofFin hN w k]

/-- **L5 (reverse) для окон `Fin N → ℂ`**: для `w'_i = w_{N−1−i}` и `k ≤ N`
`ω^k·X'_k = Σ_{i : Fin N} w_i·ω^{i·(N−k)}`. -/
theorem reverse_spec_fin {N : ℕ} {ω : ℂ} (hN : 0 < N) (hω : ω ^ N = 1) (w : Fin N → ℂ)
    {k : ℕ} (hk : k ≤ N) :
    ω ^ k * spec N ω (fun i => ofFin N hN w (N - 1 - i)) k
      = ∑ i : Fin N, w i * ω ^ ((i : ℕ) * (N - k)) := by
  have h := reverse_spec hN hω (ofFin N hN w) hk
  rw [spec_ofFin hN w (N - k)] at h
  exact h

-- ============================================================
-- §10. СВИДЕТЕЛИ (конкретные вычисления)
-- ============================================================

/-- Вещественное окно-свидетель: `w_0 = 3`, `w_1 = 5`
(в виде ℕ-периодической функции `w_i = 3 + 2·(i mod 2)`). -/
def w2 : ℕ → ℝ := fun i => 3 + 2 * ((i % 2 : ℕ) : ℝ)

/-- Спектр при `N = 2`, `ω = −1`: `X_k = w_0 + (−1)^k·w_1`. -/
lemma spec_two_neg_one (wr : ℕ → ℝ) (k : ℕ) :
    spec 2 (-1 : ℂ) (fun i => (wr i : ℂ)) k
      = (wr 0 : ℂ) + (-1 : ℂ) ^ k * (wr 1 : ℂ) := by
  simp only [spec, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    one_mul, mul_one, zero_mul]
  ring

/-- **Свидетель L1 (Парсеваль)**: `N = 2`, `ω = −1`, окно `(3, 5)`:
`|X_0|² + |X_1|² = 8² + 2² = 68 = 2·(3² + 5²)`. -/
theorem parseval_witness_N2 :
    (∑ k ∈ Finset.range 2, Complex.normSq (spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k))
      = (2 : ℝ) * ∑ i ∈ Finset.range 2, Complex.normSq ((fun i => (w2 i : ℂ)) i) := by
  have h0 : w2 0 = 3 := by norm_num [w2]
  have h1 : w2 1 = 5 := by norm_num [w2]
  have hkey : ∀ k : ℕ, Complex.normSq (spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k)
      = (3 + (-1 : ℝ) ^ k * 5) * (3 + (-1 : ℝ) ^ k * 5) := by
    intro k
    have harg : (↑(w2 0) + (-1 : ℂ) ^ k * ↑(w2 1))
        = (((3 + (-1 : ℝ) ^ k * 5 : ℝ)) : ℂ) := by
      rw [h0, h1]
      push_cast
      ring
    rw [spec_two_neg_one w2 k, harg, Complex.normSq_ofReal]
  have hL : (∑ k ∈ Finset.range 2, Complex.normSq (spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) k))
      = ∑ k ∈ Finset.range 2, (3 + (-1 : ℝ) ^ k * 5) * (3 + (-1 : ℝ) ^ k * 5) :=
    Finset.sum_congr rfl (fun k _ => hkey k)
  rw [hL]
  dsimp only
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.normSq_ofReal,
    h0, h1]
  norm_num

/-- **Свидетель L4 (complement)**: `N = 2`, `ω = −1`, `c = 5`:
`X'_1 = −X_1` (дополнение окна `(3,5) → (2,0)`). -/
theorem complement_witness_N2 :
    spec 2 (-1 : ℂ) (fun i => ((5 - w2 i : ℝ) : ℂ)) 1
      = - spec 2 (-1 : ℂ) (fun i => (w2 i : ℂ)) 1 := by
  have h0 : w2 0 = 3 := by norm_num [w2]
  have h1 : w2 1 = 5 := by norm_num [w2]
  have hL0 : (5 - w2 0 : ℝ) = 2 := by rw [h0]; norm_num
  have hL1 : (5 - w2 1 : ℝ) = 0 := by rw [h1]; norm_num
  rw [spec_two_neg_one (fun i => 5 - w2 i) 1, spec_two_neg_one w2 1]
  rw [hL0, hL1, h0, h1]
  norm_num

end FlatWindows
