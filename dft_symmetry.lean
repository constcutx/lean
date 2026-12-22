import Mathlib

-- ============================================================
-- dft_symmetry.lean — DFT-2: X_{T−k} = conj(X_k) для вещественных цифр
-- (задача C7 пула; машина M1).
--
-- ТЕОРЕМА (ds_main): пусть d : ℕ → ℕ — цифры периода длины T (d_n : ℂ —
-- вещественные числа), ζ : ℂ — корень T-й степени из 1 (ζ^T = 1) с
-- сопряжением conj ζ = ζ^(T−1) (это следует из |ζ| = 1 — см. отчёт).
-- DFT-коэффициент X_k = Σ_{n<T} (d_n : ℂ)·ζ^(k·n). Тогда для 1 ≤ k ≤ T:
--     conj (X_k) = X_{T−k}
-- (вещественность цифр: conj(d_n) = d_n). Следствия:
--   * ds_normSq_symm: |X_k|² = |X_{T−k}|² (спектр симметричен);
--   * ds_shift_normSq: |X_k|² — инвариант ЦИКЛИЧЕСКОГО СДВИГА периода
--     (d'_n = d_{(n+s) mod T}): |X'_k|² = |X_k|².
--   Промежуточно: сдвиг умножает коэффициент на корень из 1:
--   ds_shift_X_mul: ζ^(k·s)·X'_k = X_k (все степени положительные).
--
-- ПРИМЕР (1/7, база 10; T = 6, цифры 1,4,2,8,5,7): |X_k|² для k = 0..5:
--   729, 52, 0, 121, 0, 52 — видна симметрия |X_k|² = |X_{6−k}|²
--   (|X_1|² = |X_5|² = 52, |X_2|² = |X_4|² = 121) и инвариантность сдвигу.
--
-- САМОДОСТАТОЧНОСТЬ: import Mathlib; namespace DftSymmetry; префикс ds_.
-- Циклическая переиндексация (ds_cyclic_reindex, ds_add_mod_inj) — копия
-- приёма из x_alt_numerator.lean (XAltNumerator, xn_*, rc=0) на ℂ.
-- БЕЗ sorry.
-- ============================================================

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate

namespace DftSymmetry

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Коэффициент DFT периода длины T: X_k = Σ_{n<T} (d_n : ℂ)·ζ^(k·n),
где ζ : ℂ — корень T-й степени из 1, d_n — вещественные цифры (ℕ → ℂ). -/
def ds_X (T : ℕ) (ζ : ℂ) (d : ℕ → ℕ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range T, (d n : ℂ) * ζ ^ (k * n)

/-- Циклический сдвиг последовательности цифр влево на s позиций
(период T): (ds_shift T d s) n = d ((n + s) % T). -/
def ds_shift (T : ℕ) (d : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  fun n => d ((n + s) % T)

-- ============================================================
-- §2. АРИФМЕТИКА ПОКАЗАТЕЛЕЙ (ℕ; аккуратно с усечённым вычитанием)
-- ============================================================

/-- (T−1)·m + m = T·m при 1 ≤ T. -/
lemma ds_mul_add_sub_one (T m : ℕ) (hT1 : 1 ≤ T) : (T - 1) * m + m = T * m := by
  calc
    (T - 1) * m + m = m + (T - 1) * m := by rw [add_comm]
    _ = (1 + (T - 1)) * m := by
      nth_rewrite 1 [← one_mul m]
      rw [← Nat.add_mul 1 (T - 1) m]
    _ = T * m := by rw [Nat.add_sub_of_le hT1]

/-- (T−k)·n + k·n = T·n при k ≤ T. -/
lemma ds_add_sub_mul (T k n : ℕ) (hk : k ≤ T) : (T - k) * n + k * n = T * n := by
  calc
    (T - k) * n + k * n = ((T - k) + k) * n := by rw [← Nat.add_mul (T - k) k n]
    _ = T * n := by rw [Nat.sub_add_cancel hk]

-- ============================================================
-- §3. СОПРЯЖЕНИЕ СТЕПЕНЕЙ КОРНЯ
-- ============================================================

/-- conj (ζ^m) = (conj ζ)^m = ζ^((T−1)·m) — сопряжение переходит в степени
по гипотезе hconj : conj ζ = ζ^(T−1) (сопряжение — кольцевой гомоморфизм:
map_pow, затем hconj, затем pow_mul). -/
lemma ds_conj_pow (T m : ℕ) {ζ : ℂ} (hconj : conj ζ = ζ ^ (T - 1)) :
    conj (ζ ^ m) = ζ ^ ((T - 1) * m) := by
  calc
    conj (ζ ^ m) = (conj ζ) ^ m := by rw [map_pow (starRingEnd ℂ)]
    _ = (ζ ^ (T - 1)) ^ m := by rw [hconj]
    _ = ζ ^ ((T - 1) * m) := by rw [pow_mul]

/-- conj(ζ^m)·ζ^m = 1: |ζ^m|² = 1 — произведение числа на сопряжённое равно
норме; через ζ^T = 1 и conj ζ = ζ^(T−1): ζ^((T−1)m)·ζ^m = ζ^(Tm) = (ζ^T)^m = 1. -/
lemma ds_conj_pow_mul_self (T m : ℕ) {ζ : ℂ} (hzpow : ζ ^ T = 1)
    (hconj : conj ζ = ζ ^ (T - 1)) (hTpos : 0 < T) :
    conj (ζ ^ m) * ζ ^ m = 1 := by
  have hm : (T - 1) * m + m = T * m := ds_mul_add_sub_one T m hTpos
  calc
    conj (ζ ^ m) * ζ ^ m = (conj ζ) ^ m * ζ ^ m := by rw [map_pow (starRingEnd ℂ)]
    _ = (ζ ^ (T - 1)) ^ m * ζ ^ m := by rw [hconj]
    _ = ζ ^ ((T - 1) * m) * ζ ^ m := by rw [pow_mul]
    _ = ζ ^ ((T - 1) * m + m) := by rw [← pow_add]
    _ = ζ ^ (T * m) := by exact congrArg (fun e : ℕ => ζ ^ e) hm
    _ = (ζ ^ T) ^ m := by rw [← pow_mul ζ T m]
    _ = 1 := by
      rw [hzpow]
      simp

/-- ЯДРО DFT-2 (поточечно): conj (ζ^(k·n)) = ζ^((T−k)·n) для 1 ≤ k ≤ T.
Доказательство: обе части имеют одинаковое произведение с ζ^(k·n), равное 1
(первое — ds_conj_pow_mul_self, второе — ζ^((T−k)n)·ζ^(kn) = ζ^(Tn) = 1),
а ζ^(k·n) ≠ 0 (ζ ≠ 0 из ζ^T = 1 при T > 0) — сокращение в ℂ. -/
lemma ds_conj_pow_eq (T k n : ℕ) {ζ : ℂ} (hzpow : ζ ^ T = 1)
    (hconj : conj ζ = ζ ^ (T - 1)) (hTpos : 0 < T) (hk : k ≤ T) :
    conj (ζ ^ (k * n)) = ζ ^ ((T - k) * n) := by
  have hz : ζ ≠ 0 := by
    intro hζ0
    have h0 : (0 : ℂ) ^ T = 0 := zero_pow (Nat.ne_of_gt hTpos)
    rw [hζ0] at hzpow
    exact zero_ne_one (h0.symm.trans hzpow)
  have hc1 : conj (ζ ^ (k * n)) * ζ ^ (k * n) = 1 :=
    ds_conj_pow_mul_self T (k * n) hzpow hconj hTpos
  have hc2 : ζ ^ ((T - k) * n) * ζ ^ (k * n) = 1 := by
    calc
      ζ ^ ((T - k) * n) * ζ ^ (k * n) = ζ ^ ((T - k) * n + k * n) := by rw [← pow_add]
      _ = ζ ^ (T * n) := by exact congrArg (fun e : ℕ => ζ ^ e) (ds_add_sub_mul T k n hk)
      _ = (ζ ^ T) ^ n := by rw [← pow_mul ζ T n]
      _ = 1 := by
        rw [hzpow]
        simp
  have hz' : ζ ^ (k * n) ≠ 0 := pow_ne_zero (k * n) hz
  exact mul_right_cancel₀ hz' (hc1.trans hc2.symm)

-- ============================================================
-- §4. ФИНАЛ DFT-2: conj (X_k) = X_{T−k}
-- ============================================================

/-- ФИНАЛ (DFT-2): conj (X_k) = X_{T−k} для 1 ≤ k ≤ T, где
X_k = Σ_{n<T} (d_n : ℂ)·ζ^(k·n), ζ^T = 1, conj ζ = ζ^(T−1), d — цифры
(вещественные: conj (d_n : ℂ) = d_n). Доказательство: conj проходит под
сумму (map_sum — сопряжение это кольцевой гомоморфизм starRingEnd ℂ),
conj ((d n : ℂ)·ζ^(k·n)) = (d n : ℂ)·conj(ζ^(k·n)) = (d n : ℂ)·ζ^((T−k)·n)
(conj_natCast + ds_conj_pow_eq), что и есть слагаемое X_{T−k}. -/
theorem ds_main (T : ℕ) {ζ : ℂ} (d : ℕ → ℕ) (k : ℕ)
    (hzpow : ζ ^ T = 1) (hconj : conj ζ = ζ ^ (T - 1))
    (hk1 : 1 ≤ k) (hk : k ≤ T) :
    conj (ds_X T ζ d k) = ds_X T ζ d (T - k) := by
  have hTpos : 0 < T := by omega
  unfold ds_X
  rw [map_sum (starRingEnd ℂ)]
  apply Finset.sum_congr rfl
  intro n hn
  have hp : conj (ζ ^ (k * n)) = ζ ^ ((T - k) * n) :=
    ds_conj_pow_eq T k n hzpow hconj hTpos hk
  calc
    conj ((d n : ℂ) * ζ ^ (k * n)) = conj (d n : ℂ) * conj (ζ ^ (k * n)) := by
      rw [map_mul (starRingEnd ℂ)]
    _ = (d n : ℂ) * conj (ζ ^ (k * n)) := by rw [Complex.conj_natCast]
    _ = (d n : ℂ) * ζ ^ ((T - k) * n) := by rw [hp]

/-- СЛЕДСТВИЕ (симметрия спектра): |X_k|² = |X_{T−k}|² (в ℝ).
Из ds_main: |conj (X_k)|² = |X_k|² (normSq_conj). -/
theorem ds_normSq_symm (T : ℕ) {ζ : ℂ} (d : ℕ → ℕ) (k : ℕ)
    (hzpow : ζ ^ T = 1) (hconj : conj ζ = ζ ^ (T - 1))
    (hk1 : 1 ≤ k) (hk : k ≤ T) :
    Complex.normSq (ds_X T ζ d k) = Complex.normSq (ds_X T ζ d (T - k)) := by
  rw [← ds_main T d k hzpow hconj hk1 hk]
  simp

-- ============================================================
-- §5. ЦИКЛИЧЕСКАЯ ПЕРЕИНДЕКСАЦИЯ (копия x_alt_numerator.lean:
--      xn_add_mod_inj / xn_cyclic_reindex, rc=0; здесь на ℂ)
-- ============================================================

/-- Каст остатка: ((a % T : ℕ) : ZMod T) = (a : ZMod T).
[копия xn_zmod_mod_natCast] -/
lemma ds_zmod_mod_natCast (T a : ℕ) : ((a % T : ℕ) : ZMod T) = (a : ZMod T) := by
  exact (ZMod.natCast_eq_natCast_iff (a % T) a T).mpr (Nat.mod_modEq a T)

/-- Инъективность сдвига с wrap-ом: из (i+s) mod T = (j+s) mod T и
i, j < T следует i = j. [копия xn_add_mod_inj] -/
lemma ds_add_mod_inj (T s : ℕ) {i j : ℕ} (hi : i < T) (hj : j < T)
    (h : (i + s) % T = (j + s) % T) : i = j := by
  have hcast : ((i + s) % T : ZMod T) = ((j + s) % T : ZMod T) :=
    congrArg (fun x : ℕ => (x : ZMod T)) h
  have h1 : ((i + s) : ZMod T) = ((j + s) : ZMod T) := by
    simpa [ds_zmod_mod_natCast] using hcast
  have h1' : (i : ZMod T) + (s : ZMod T) = (j : ZMod T) + (s : ZMod T) := by
    simpa [Nat.cast_add] using h1
  have h2 : (i : ZMod T) = (j : ZMod T) := add_right_cancel h1'
  have hmod : i ≡ j [MOD T] := (ZMod.natCast_eq_natCast_iff i j T).mp h2
  exact Nat.ModEq.eq_of_lt_of_lt hmod hi hj

/-- Переиндексация: i ↦ (i+s) mod T — биекция range T (сдвиг с wrap-ом;
сюръективность — по мощности). [копия xn_cyclic_reindex на ℂ] -/
theorem ds_cyclic_reindex (T s : ℕ) (G : ℕ → ℂ) (hTpos : 0 < T) :
    (∑ i ∈ Finset.range T, G ((i + s) % T)) = ∑ j ∈ Finset.range T, G j := by
  classical
  exact Finset.sum_bij (s := Finset.range T) (t := Finset.range T)
    (f := fun i : ℕ => G ((i + s) % T)) (g := G) (fun i hi => (i + s) % T)
    (by
      intro i hi
      exact Finset.mem_range.mpr (Nat.mod_lt (i + s) hTpos))
    (by
      intro i hi j hj h
      exact ds_add_mod_inj T s (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
    (by
      intro j hj
      let S : Finset ℕ := (Finset.range T).image (fun a : ℕ => (a + s) % T)
      have hSsub : S ⊆ Finset.range T := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt (a + s) hTpos)
      have hInj : Set.InjOn (fun a : ℕ => (a + s) % T) (Finset.range T : Set ℕ) := by
        intro a ha b hb h
        exact ds_add_mod_inj T s (by simpa using ha) (by simpa using hb) h
      have hcardS : S.card = T := by
        unfold S
        exact (Finset.card_image_of_injOn hInj).trans (Finset.card_range T)
      have hEq : S = Finset.range T := by
        exact Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_range, hcardS])
      have hjS : j ∈ S := by
        simpa [hEq] using hj
      rw [Finset.mem_image] at hjS
      rcases hjS with ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩)
    (by
      intro i hi
      rfl)

-- ============================================================
-- §6. СДВИГ УМНОЖАЕТ КОЭФФИЦИЕНТ НА КОРЕНЬ ИЗ 1: ζ^(k·s)·X'_k = X_k
-- ============================================================

/-- Редукция показателя по модулю T: ζ^(k·m) = ζ^(k·(m % T)) из ζ^T = 1
(разложение m = T·(m/T) + m%T, pow_add/pow_mul, (ζ^T)^q = 1). -/
lemma ds_pow_wrap (T m : ℕ) {ζ : ℂ} (k : ℕ) (hzpow : ζ ^ T = 1) :
    ζ ^ (k * m) = ζ ^ (k * (m % T)) := by
  have hkq : k * (T * (m / T)) = T * (k * (m / T)) := by ac_rfl
  have h1 : ζ ^ (k * m) = ζ ^ (k * (T * (m / T) + m % T)) := by
    exact congrArg (fun e : ℕ => ζ ^ (k * e)) (Nat.div_add_mod m T).symm
  have h2 : ζ ^ (k * (T * (m / T) + m % T))
        = ζ ^ (k * (T * (m / T)) + k * (m % T)) := by
    exact congrArg (fun e : ℕ => ζ ^ e) (mul_add k (T * (m / T)) (m % T))
  have h3 : ζ ^ (k * (T * (m / T)) + k * (m % T))
        = ζ ^ (k * (T * (m / T))) * ζ ^ (k * (m % T)) := by
    rw [pow_add]
  have h4 : ζ ^ (k * (T * (m / T))) * ζ ^ (k * (m % T))
        = ζ ^ (T * (k * (m / T))) * ζ ^ (k * (m % T)) := by
    exact congrArg (fun e : ℕ => ζ ^ e * ζ ^ (k * (m % T))) hkq
  have h5 : ζ ^ (T * (k * (m / T))) * ζ ^ (k * (m % T))
        = (ζ ^ T) ^ (k * (m / T)) * ζ ^ (k * (m % T)) := by
    exact congrArg (fun x : ℂ => x * ζ ^ (k * (m % T)))
      (pow_mul ζ T (k * (m / T)))
  have h6 : (ζ ^ T) ^ (k * (m / T)) * ζ ^ (k * (m % T)) = ζ ^ (k * (m % T)) := by
    rw [hzpow]
    simp
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- Вспомогательная степень: ζ^(k·s)·ζ^(k·n) = ζ^(k·(n+s)) (pow_add + ℕ-ring). -/
lemma ds_pow_shift_mul (s k n : ℕ) {ζ : ℂ} :
    ζ ^ (k * s) * ζ ^ (k * n) = ζ ^ (k * (n + s)) := by
  rw [← pow_add]
  exact congrArg (fun e : ℕ => ζ ^ e) (by ring : k * s + k * n = k * (n + s))

/-- Послагаемое преобразование: ζ^(k·s)·(d'ₙ·ζ^(k·n)) = d'ₙ·ζ^(k·(n+s)),
d'ₙ = d ((n+s) % T) — распределение и ds_pow_shift_mul. -/
lemma ds_sum_shift_mul (T s k : ℕ) {ζ : ℂ} (d : ℕ → ℕ) :
    (∑ n ∈ Finset.range T,
        ζ ^ (k * s) * ((d ((n + s) % T : ℕ) : ℂ) * ζ ^ (k * n)))
      = ∑ n ∈ Finset.range T, (d ((n + s) % T : ℕ) : ℂ) * ζ ^ (k * (n + s)) := by
  apply Finset.sum_congr rfl
  intro n hn
  calc
    ζ ^ (k * s) * ((d ((n + s) % T : ℕ) : ℂ) * ζ ^ (k * n))
        = (d ((n + s) % T : ℕ) : ℂ) * (ζ ^ (k * s) * ζ ^ (k * n)) := by
          ring
    _ = (d ((n + s) % T : ℕ) : ℂ) * ζ ^ (k * (n + s)) := by
          rw [ds_pow_shift_mul s k n]

/-- Редукция показателя под суммой: Σ d'ₙ·ζ^(k·(n+s)) = Σ d'ₙ·ζ^(k·((n+s)%T)),
d'ₙ = d ((n+s) % T), послагаемо через ds_pow_wrap. -/
lemma ds_sum_shift_wrap (T s k : ℕ) {ζ : ℂ} (d : ℕ → ℕ) (hzpow : ζ ^ T = 1) :
    (∑ n ∈ Finset.range T, (d ((n + s) % T : ℕ) : ℂ) * ζ ^ (k * (n + s)))
      = ∑ n ∈ Finset.range T, (d ((n + s) % T : ℕ) : ℂ) * ζ ^ (k * ((n + s) % T)) := by
  apply Finset.sum_congr rfl
  intro n hn
  exact congrArg (fun x : ℂ => (d ((n + s) % T : ℕ) : ℂ) * x)
    (ds_pow_wrap T (n + s) k hzpow)

/-- СДВИГ: для d' = ds_shift T d s (циклический сдвиг цифр влево на s)
выполнено ζ^(k·s)·X'_k = X_k (сдвиг периода умножает коэффициент на
ζ^(k·s); здесь — точное равенство с положительными степенями, а |ζ^(k·s)| = 1
даст инвариантность нормы в §7). Шаги: ζ^(ks)·Σ_n d'ₙ·ζ^(kn)
[Finset.mul_sum + ds_sum_shift_mul]; ζ^(k·(n+s)) = ζ^(k·((n+s) % T))
[ds_sum_shift_wrap]; переиндексация m = (n+s) % T [ds_cyclic_reindex]. -/
lemma ds_shift_X_mul (T s k : ℕ) {ζ : ℂ} (d : ℕ → ℕ)
    (hzpow : ζ ^ T = 1) (hTpos : 0 < T) :
    ζ ^ (k * s) * ds_X T ζ (ds_shift T d s) k = ds_X T ζ d k := by
  unfold ds_X ds_shift
  rw [Finset.mul_sum]
  rw [ds_sum_shift_mul T s k d]
  rw [ds_sum_shift_wrap T s k d hzpow]
  exact ds_cyclic_reindex T s (fun m : ℕ => (d m : ℂ) * ζ ^ (k * m)) hTpos

-- ============================================================
-- §7. ИНВАРИАНТНОСТЬ |X_k|² ПРИ ЦИКЛИЧЕСКОМ СДВИГЕ
-- ============================================================

/-- |X_k|² как комплексное число (произведение на сопряжённое) инвариантно
при сдвиге: conj(X_k)·X_k = conj(X'_k)·X'_k для X' = сдвиг X на s.
Из ζ^(k·s)·X'_k = X_k: conj(X_k)·X_k = conj(ζ^(ks)·X'_k)·(ζ^(ks)·X'_k)
= conj(ζ^(ks))·ζ^(ks)·conj(X'_k)·X'_k = 1·conj(X'_k)·X'_k
(conj(ζ^(ks))·ζ^(ks) = 1 — ds_conj_pow_mul_self). -/
lemma ds_shift_conj_mul (T s k : ℕ) {ζ : ℂ} (d : ℕ → ℕ)
    (hzpow : ζ ^ T = 1) (hconj : conj ζ = ζ ^ (T - 1)) (hTpos : 0 < T) :
    conj (ds_X T ζ d k) * ds_X T ζ d k
      = conj (ds_X T ζ (ds_shift T d s) k) * ds_X T ζ (ds_shift T d s) k := by
  have hX : ζ ^ (k * s) * ds_X T ζ (ds_shift T d s) k = ds_X T ζ d k :=
    ds_shift_X_mul T s k d hzpow hTpos
  have hc : conj (ζ ^ (k * s)) * ζ ^ (k * s) = 1 :=
    ds_conj_pow_mul_self T (k * s) hzpow hconj hTpos
  calc
    conj (ds_X T ζ d k) * ds_X T ζ d k
        = conj (ζ ^ (k * s) * ds_X T ζ (ds_shift T d s) k)
            * (ζ ^ (k * s) * ds_X T ζ (ds_shift T d s) k) := by
            rw [hX]
    _ = (conj (ζ ^ (k * s)) * conj (ds_X T ζ (ds_shift T d s) k))
            * (ζ ^ (k * s) * ds_X T ζ (ds_shift T d s) k) := by
            rw [map_mul (starRingEnd ℂ)]
    _ = (conj (ζ ^ (k * s)) * ζ ^ (k * s))
            * (conj (ds_X T ζ (ds_shift T d s) k) * ds_X T ζ (ds_shift T d s) k) := by
            ring
    _ = conj (ds_X T ζ (ds_shift T d s) k) * ds_X T ζ (ds_shift T d s) k := by
            rw [hc]
            ring

/-- ИНВАРИАНТ |X_k|² ПРИ СДВИГЕ (в ℝ): normSq (X'_k) = normSq (X_k) для
X' = циклический сдвиг X на s. Из ds_shift_conj_mul + комплексной
характеризации нормы (normSq z : ℂ) = conj z·z; инъективность ↑: ℝ → ℂ. -/
theorem ds_shift_normSq (T s k : ℕ) {ζ : ℂ} (d : ℕ → ℕ)
    (hzpow : ζ ^ T = 1) (hconj : conj ζ = ζ ^ (T - 1)) (hTpos : 0 < T) :
    Complex.normSq (ds_X T ζ (ds_shift T d s) k) = Complex.normSq (ds_X T ζ d k) := by
  have hc : conj (ds_X T ζ d k) * ds_X T ζ d k
      = conj (ds_X T ζ (ds_shift T d s) k) * ds_X T ζ (ds_shift T d s) k :=
    ds_shift_conj_mul T s k d hzpow hconj hTpos
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self]
  rw [Complex.normSq_eq_conj_mul_self]
  exact hc.symm

end DftSymmetry
