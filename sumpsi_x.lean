import Mathlib

/-!
# sumpsi_x.lean — ΣψX-тождество: формализация закрытой гипотезы (SUMSI-LEAN)

**Источник:** `ath/research/sumpsi_x.md` (гипотеза закрыта: это тождество
переиндексации, а не гипотеза), `ath/research/k_orbits_research.md` §4.5.
Обозначения: p — простое, b — база (b = 10), T = ord_p(b) > 0, k = (p−1)/T,
g — первообразный корень mod p (g^k — образующая подгруппы ⟨b⟩),
X(n) = X(n/p) = Σ_{i<T} (−1)^i·d_i — знакопеременная сумма цифр периода n/p,
S(n) = Σ_{i<T} (−1)^i·r_i, где r_i = (n·b^i) % p, d_i = ⌊b·r_i/p⌋.

## Что доказано

**Теорема 1 (телескоп, §2, любая чётность T).**
    p·X(n) = (b+1)·S(n) − (1−(−1)^T)·n        (n < p, r_T(n) = n).

**Теорема 2 (мастер-тождество, §4).** Для любых весов c : ℕ → ℤ и любой
функции τ : ℕ → ℤ, удовлетворяющей (на образах отображения (j,i) ↦ g^j·b^i)
условию τ((g^j·b^i) % p) = c(j)·(−1)^i,

    p·Σ_{j<k} c(j)·X(g^j) = (b+1)·Σ_{x∈[1,p−1]} τ(x)·x − (1−(−1)^T)·Σ_{j<k} c(j)·g^j.

Существенность τ — это биективность отображения (j,i) ↦ (g^j·b^i) % p
(Z/k × Z/T → [1,p−1]): доказаны инъективность (`spsi_phi_inj`) и
сюръективность (`spsi_phi_surj`, через мощность; используется только
orderOf g = p−1, т.е. примитивность g, и порядок b = T).

**Следствие 2a (T чётно — в точности гипотеза ΣψX).**
    Σ_j c(j)·X(g^j) = (b+1)·B,  B = (Σ_x τ(x)·x)/p  (форма в ℚ, §5).
При c(j) = ψ(g^j), τ = ψ̃(x) = ψ(g^{j(x)})·(−1)^{i(x)} это исходная формулировка
Σ_j ψ(g^j)·X(g^j) = (b+1)·B_{1,ψ̃}. **Условие T чётно существенно**: правая часть
содержит точный поправочный член.

**Следствие 2b (T нечётно — исходная формулировка ЛОЖНА; верна с поправкой).**
    Σ_j c(j)·X(g^j) = (b+1)·B − (2/p)·Σ_{j<k} c(j)·g^j   (форма в ℚ, §5);
это в точности (ΣψX′) отчёта: при c(j) = ψ(g^j) поправка −(2/p)·Σ_j ψ(g^j)·g^j.

**Честное ограничение.** Мультипликативность τ (= ψ̃ является характером ⟺
ψ(b) = −1) НЕ формализована — для этого нужны характеры со значениями в кольце
(в отчёте — критерий m = 2d, d | k, k/d нечётно). Формализовано строго более
общее утверждение с произвольными весами c и любой функцией τ,
согласованной с разложением x = g^{j}·b^{i} (существование и единственность
такой τ — ровно биекция).

0 sorry / 0 axiom / 0 native_decide. Витрины (§6): k=2, p=13 (g=2, c ≡ 1);
k=3, p=103 (g=5, c_j = χ(g^j) = (−1)^j, τ = χ — квадратичный характер);
k=4, p=53, T=13 нечётно (корректирующий член; исходная форма падает).
-/

noncomputable section

open scoped BigOperators

namespace SumPsiX

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- ============================================================
-- §0. ЗНАК (−1)^i
-- ============================================================

/-- sgn i = (−1)^i (в ℤ). -/
def spsi_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

theorem spsi_sgn_zero : spsi_sgn 0 = 1 := by simp [spsi_sgn]

theorem spsi_sgn_succ (i : ℕ) : spsi_sgn (i + 1) = -spsi_sgn i := by
  unfold spsi_sgn
  rw [pow_succ]
  ring

theorem spsi_sgn_two_mul (q : ℕ) : spsi_sgn (2 * q) = 1 := by
  unfold spsi_sgn
  rw [pow_mul]
  simp

theorem spsi_sgn_add_self (q : ℕ) : spsi_sgn (q + q) = 1 := by
  rw [show q + q = 2 * q by omega, spsi_sgn_two_mul]

theorem spsi_sgn_even {T : ℕ} (hT : T % 2 = 0) : spsi_sgn T = 1 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hT
  exact spsi_sgn_two_mul q

theorem spsi_sgn_odd {T : ℕ} (hT : T % 2 = 1) : spsi_sgn T = -1 := by
  have h1 : 2 * (T / 2) + 1 = T := by
    have := Nat.div_add_mod T 2
    omega
  rw [← h1]
  unfold spsi_sgn
  rw [pow_succ]
  have h2 : (-1 : ℤ) ^ (2 * (T / 2)) = 1 := by
    rw [pow_mul]
    simp
  rw [h2]
  norm_num

-- ============================================================
-- §1. ОСТАТКИ, ЦИФРЫ, X И S
-- ============================================================

/-- r_i = (n·b^i) % p — остатки длинного деления n/p в базе b. -/
def spsi_r (p b n i : ℕ) : ℕ := (n * b ^ i) % p

/-- d_i = ⌊b·r_i/p⌋ — цифры длинного деления n/p в базе b. -/
def spsi_d (p b n i : ℕ) : ℕ := (b * spsi_r p b n i) / p

/-- X(n) = Σ_{i<T} (−1)^i·d_i — знакопеременная сумма цифр периода n/p. -/
def spsi_X (p b T n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range T, spsi_sgn i * ((spsi_d p b n i : ℕ) : ℤ)

/-- S(n) = Σ_{i<T} (−1)^i·r_i — знакопеременная сумма остатков. -/
def spsi_S (p b T n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range T, spsi_sgn i * ((spsi_r p b n i : ℕ) : ℤ)

/-- (a%p)·b ≡ a·b (mod p). -/
theorem spsi_mul_mod_left (a b p : ℕ) : ((a % p) * b) % p = (a * b) % p := by
  have h1 := Nat.mul_mod (a % p) b p
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b p).symm

/-- Каст остатка: ((a%p : ℕ) : ZMod p) = (a : ZMod p). -/
theorem spsi_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- Шаг длинного деления: (b·r_i) % p = r_{i+1}. -/
theorem spsi_rest_step (p b n i : ℕ) :
    (b * spsi_r p b n i) % p = spsi_r p b n (i + 1) := by
  unfold spsi_r
  calc
    (b * ((n * b ^ i) % p)) % p = ((b % p) * (((n * b ^ i) % p) % p)) % p := by
      exact Nat.mul_mod b ((n * b ^ i) % p) p
    _ = ((b % p) * ((n * b ^ i) % p)) % p := by
      exact congrArg (fun x : ℕ => x % p)
        (congrArg (fun x : ℕ => (b % p) * x) (Nat.mod_mod (n * b ^ i) p))
    _ = (b * (n * b ^ i)) % p := by
      exact (Nat.mul_mod b (n * b ^ i) p).symm
    _ = (n * b ^ (i + 1)) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [Nat.pow_succ]
      ring

/-- Замена n на n % p не меняет остатков: r_i(n % p) = r_i(n). -/
theorem spsi_r_mod_eq (p b x i : ℕ) : spsi_r p b (x % p) i = spsi_r p b x i := by
  unfold spsi_r
  exact spsi_mul_mod_left x (b ^ i) p

/-- r_0 = n при n < p. -/
theorem spsi_r_zero (p b n : ℕ) (hnp : n < p) : spsi_r p b n 0 = n := by
  unfold spsi_r
  rw [pow_zero, mul_one, Nat.mod_eq_of_lt hnp]

/-- Замыкание цепочки остатков: r_T = n при n < p и b^T = 1 (в ZMod p). -/
theorem spsi_r_self (p b T n : ℕ) (hnp : n < p) (hbT : (b : ZMod p) ^ T = 1) :
    spsi_r p b n T = n := by
  unfold spsi_r
  have h1 : ((n * b ^ T : ℕ) : ZMod p) = (n : ZMod p) := by
    push_cast
    rw [hbT, mul_one]
  have h2 : (n * b ^ T) % p = n % p :=
    (ZMod.natCast_eq_natCast_iff (n * b ^ T) n p).mp h1
  rw [Nat.mod_eq_of_lt hnp] at h2
  exact h2

-- ============================================================
-- §2. ТЕЛЕСКОП (Теорема 1): p·X(n) = (b+1)·S(n) − (1−(−1)^T)·n
-- ============================================================

/-- Сдвиг суммирования: Σ_{i<T} f(i+1) = Σ_{i<T} f i − f 0 + f T. -/
theorem spsi_sum_range_shift (f : ℕ → ℤ) (T : ℕ) :
    (∑ i ∈ Finset.range T, f (i + 1)) = (∑ i ∈ Finset.range T, f i) - f 0 + f T := by
  have h1 := Finset.sum_range_succ f T
  have h2 := Finset.sum_range_succ' f T
  linarith

/-- ТЕЛЕСКОП (общая чётность T): p·X(n) = (b+1)·S(n) − (1−(−1)^T)·n.
Гипотезы: 0 < T, r_0(n) = n, r_T(n) = n (замыкание цепочки остатков;
в приложениях r_0 = n при n < p, r_T = n при b^T = 1 mod p). -/
theorem spsi_telescope (p b T n : ℕ) (hT : 0 < T) (h0 : spsi_r p b n 0 = n)
    (hper : spsi_r p b n T = n) :
    (p : ℤ) * spsi_X p b T n =
      ((b + 1 : ℕ) : ℤ) * spsi_S p b T n - (1 - spsi_sgn T) * (n : ℤ) := by
  have hstep : ∀ i, (b : ℤ) * (spsi_r p b n i : ℤ) =
      (p : ℤ) * (spsi_d p b n i : ℤ) + (spsi_r p b n (i + 1) : ℤ) := by
    intro i
    have hnat : p * spsi_d p b n i + spsi_r p b n (i + 1) = b * spsi_r p b n i := by
      unfold spsi_d
      rw [← spsi_rest_step p b n i]
      exact Nat.div_add_mod (b * spsi_r p b n i) p
    have := congrArg (fun x : ℕ => (x : ℤ)) hnat
    push_cast at this
    linarith
  have h1 : (b : ℤ) * spsi_S p b T n =
      (p : ℤ) * spsi_X p b T n +
        ∑ i ∈ Finset.range T, spsi_sgn i * (spsi_r p b n (i + 1) : ℤ) := by
    calc
      (b : ℤ) * spsi_S p b T n
          = ∑ i ∈ Finset.range T, spsi_sgn i * ((b : ℤ) * (spsi_r p b n i : ℤ)) := by
            rw [spsi_S, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = ∑ i ∈ Finset.range T, spsi_sgn i *
            ((p : ℤ) * (spsi_d p b n i : ℤ) + (spsi_r p b n (i + 1) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hstep i]
      _ = ∑ i ∈ Finset.range T, (spsi_sgn i * ((p : ℤ) * (spsi_d p b n i : ℤ)) +
            spsi_sgn i * (spsi_r p b n (i + 1) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = (p : ℤ) * spsi_X p b T n +
            ∑ i ∈ Finset.range T, spsi_sgn i * (spsi_r p b n (i + 1) : ℤ) := by
            rw [Finset.sum_add_distrib, spsi_X, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            ring
  have hshift : (∑ i ∈ Finset.range T, spsi_sgn i * (spsi_r p b n (i + 1) : ℤ)) =
      -spsi_S p b T n + (1 - spsi_sgn T) * (n : ℤ) := by
    have hs : (∑ i ∈ Finset.range T, spsi_sgn i * (spsi_r p b n (i + 1) : ℤ)) =
        -(∑ i ∈ Finset.range T, spsi_sgn (i + 1) * (spsi_r p b n (i + 1) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [spsi_sgn_succ]
      ring
    rw [hs]
    have hshift' := spsi_sum_range_shift (fun j => spsi_sgn j * (spsi_r p b n j : ℤ)) T
    rw [hshift']
    rw [h0, hper, spsi_sgn_zero, spsi_S]
    ring
  have hfin : (b : ℤ) * spsi_S p b T n =
      (p : ℤ) * spsi_X p b T n + (-spsi_S p b T n + (1 - spsi_sgn T) * (n : ℤ)) := by
    rw [h1, hshift]
  have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by push_cast; ring
  rw [hb1]
  linarith

-- ============================================================
-- §3. БИЕКЦИЯ (j,i) ↦ g^j·b^i mod p: Z/k × Z/T ↔ [1, p−1]
-- ============================================================

/-- (g^j·b^i) % p ∈ [1, p−1] (при g, b ≠ 0 mod p, p простое). -/
theorem spsi_phi_mem (p g b j i : ℕ) [Fact p.Prime]
    (hg0 : (g : ZMod p) ≠ 0) (hb0 : (b : ZMod p) ≠ 0) :
    (g ^ j * b ^ i) % p ∈ Finset.Icc 1 (p - 1) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hlt : (g ^ j * b ^ i) % p < p := Nat.mod_lt _ hp0
  have hne : (g ^ j * b ^ i) % p ≠ 0 := by
    intro h0
    have h1 : (((g ^ j * b ^ i) % p : ℕ) : ZMod p) = 0 := by
      rw [h0]
      exact Nat.cast_zero
    rw [spsi_zmod_mod_natCast] at h1
    have h2 : (g : ZMod p) ^ j * (b : ZMod p) ^ i = 0 := by
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    exact mul_ne_zero (pow_ne_zero j hg0) (pow_ne_zero i hb0) h2
  exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by omega⟩

/-- Степени g: отображение e ↦ (g^e) % p инъективно на [0, N), если
orderOf g = N: (g^e)%p = (g^f)%p (e,f < N) ⟹ e = f. -/
theorem spsi_pow_inj (p g N : ℕ) [Fact p.Prime] (hg0 : (g : ZMod p) ≠ 0)
    (hgN : orderOf (g : ZMod p) = N) (hNpos : 0 < N) :
    Set.InjOn (fun e : ℕ => (g ^ e) % p) (Finset.range N : Set ℕ) := by
  have hFO : IsOfFinOrder (g : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hNpos, by rw [← hgN]; exact pow_orderOf_eq_one _⟩
  intro e he f hf h
  have he' : e < N := by simpa using he
  have hf' : f < N := by simpa using hf
  have hZ : (g : ZMod p) ^ e = (g : ZMod p) ^ f := by
    have := congrArg (fun y : ℕ => (y : ZMod p)) h
    simpa [spsi_zmod_mod_natCast, Nat.cast_pow] using this
  have hm := (hFO.pow_inj_mod).mp hZ
  rw [hgN] at hm
  rwa [Nat.mod_eq_of_lt he', Nat.mod_eq_of_lt hf'] at hm

/-- ПОКРЫТИЕ: при orderOf g = N = p−1 (g — первообразный корень) каждое
x ∈ [1, p−1] равно (g^e) % p для некоторого e < N. -/
theorem spsi_g_pow_covers (p g N : ℕ) [Fact p.Prime] (hg0 : (g : ZMod p) ≠ 0)
    (hgN : orderOf (g : ZMod p) = N) (hN : N = p - 1) :
    ∀ x ∈ Finset.Icc 1 (p - 1), ∃ e < N, (g ^ e) % p = x := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : 0 < N := by
    rw [hN]
    exact Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hinj := spsi_pow_inj p g N hg0 hgN hNpos
  have hmem : ∀ e ∈ Finset.range N, (g ^ e) % p ∈ Finset.Icc 1 (p - 1) := by
    intro e _
    have hlt : (g ^ e) % p < p := Nat.mod_lt _ hp0
    have hne : (g ^ e) % p ≠ 0 := by
      intro h0
      have h1 : (((g ^ e) % p : ℕ) : ZMod p) = 0 := by
        rw [h0]
        exact Nat.cast_zero
      rw [spsi_zmod_mod_natCast] at h1
      have h2 : (g : ZMod p) ^ e = 0 := by simpa [Nat.cast_pow] using h1
      rcases Nat.eq_zero_or_pos e with hz | hpos
      · rw [hz, pow_zero] at h2
        exact one_ne_zero h2
      · exact hg0 ((pow_eq_zero_iff hpos.ne').mp h2)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by omega⟩
  have himg : (Finset.range N).image (fun e => (g ^ e) % p) = Finset.Icc 1 (p - 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨e, he, rfl⟩ := hy
      exact hmem e he
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hN, Nat.card_Icc]
      omega
  intro x hx
  have hx' : x ∈ (Finset.range N).image (fun e => (g ^ e) % p) := by
    rw [himg]
    exact hx
  rw [Finset.mem_image] at hx'
  obtain ⟨e, he, heq⟩ := hx'
  exact ⟨e, Finset.mem_range.mp he, heq⟩

/-- РАЗЛОЖЕНИЕ b: при orderOf g = k·T, orderOf b = T, g ≠ 0, b ≠ 0
существует s < T с b = g^{k·s} (mod p). Вывод: b = g^e для e < k·T;
ord(g^e) = T влечёт gcd(e, k·T) = k, т.е. k | e. -/
theorem spsi_b_pow_decomp (p g b k T : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T) :
    ∃ s < T, (b : ZMod p) = (g : ZMod p) ^ (k * s) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hba : (b % p) ∈ Finset.Icc 1 (p - 1) := by
    have hlt : b % p < p := Nat.mod_lt _ hp0
    have hne : b % p ≠ 0 := by
      intro h0
      apply hb0
      calc (b : ZMod p) = ((b % p : ℕ) : ZMod p) := (spsi_zmod_mod_natCast p b).symm
        _ = 0 := by rw [h0]; exact Nat.cast_zero
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by omega⟩
  obtain ⟨e, he, heq⟩ := spsi_g_pow_covers p g (k * T) hg0 hg hkT (b % p) hba
  have hbpe : (g : ZMod p) ^ e = (b : ZMod p) := by
    have h1 : (((g ^ e) % p : ℕ) : ZMod p) = (((b % p) : ℕ) : ZMod p) := by
      rw [heq]
    rw [spsi_zmod_mod_natCast, spsi_zmod_mod_natCast] at h1
    simpa [Nat.cast_pow] using h1
  have hgpowT : (g : ZMod p) ^ (e * T) = 1 := by
    rw [pow_mul, hbpe, ← hbT]
    exact pow_orderOf_eq_one (b : ZMod p)
  have hk_dvd_e : k ∣ e := by
    have h1 : orderOf (g : ZMod p) ∣ e * T := orderOf_dvd_iff_pow_eq_one.mpr hgpowT
    rw [hg] at h1
    exact Nat.dvd_of_mul_dvd_mul_right hT h1
  obtain ⟨s, hs⟩ := hk_dvd_e
  refine ⟨s, ?_, ?_⟩
  · rw [hs] at he
    exact Nat.lt_of_mul_lt_mul_left he
  · rw [← hbpe, hs]

/-- ИНЪЕКТИВНОСТЬ φ(j,i) = (g^j·b^i) % p на Z/k × Z/T: если
(g^{j₁}b^{i₁})%p = (g^{j₂}b^{i₂})%p, то j₁ = j₂ и i₁ = i₂. -/
theorem spsi_phi_inj (p g b k T : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    {j₁ i₁ j₂ i₂ : ℕ} (h1 : j₁ < k) (h2 : i₁ < T) (h3 : j₂ < k) (h4 : i₂ < T)
    (h : (g ^ j₁ * b ^ i₁) % p = (g ^ j₂ * b ^ i₂) % p) :
    j₁ = j₂ ∧ i₁ = i₂ := by
  obtain ⟨s, _hsT, hbs⟩ := spsi_b_pow_decomp p g b k T hk hT hkT hg0 hg hb0 hbT
  have hZ : (g : ZMod p) ^ j₁ * (b : ZMod p) ^ i₁ =
      (g : ZMod p) ^ j₂ * (b : ZMod p) ^ i₂ := by
    have := congrArg (fun y : ℕ => (y : ZMod p)) h
    simpa [spsi_zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow] using this
  have hL : (g : ZMod p) ^ (j₁ + (k * s) * i₁) =
      (g : ZMod p) ^ j₁ * (b : ZMod p) ^ i₁ := by
    rw [pow_add, pow_mul, ← hbs]
  have hR : (g : ZMod p) ^ (j₂ + (k * s) * i₂) =
      (g : ZMod p) ^ j₂ * (b : ZMod p) ^ i₂ := by
    rw [pow_add, pow_mul, ← hbs]
  have hp : (g : ZMod p) ^ (j₁ + (k * s) * i₁) =
      (g : ZMod p) ^ (j₂ + (k * s) * i₂) := by
    rw [hL, hR]
    exact hZ
  have hFOg : IsOfFinOrder (g : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨k * T, Nat.mul_pos hk hT, by
      rw [← hg]
      exact pow_orderOf_eq_one _⟩
  have hmod : (j₁ + (k * s) * i₁) ≡ (j₂ + (k * s) * i₂) [MOD k * T] := by
    have hm := (hFOg.pow_inj_mod).mp hp
    rw [hg] at hm
    exact hm
  have hj : j₁ = j₂ := by
    have hk1 : j₁ ≡ j₂ [MOD k] := by
      have h2'' : (j₁ + (k * s) * i₁) % k = (j₂ + (k * s) * i₂) % k :=
        hmod.of_dvd (dvd_mul_right k T)
      rw [show (k * s) * i₁ = k * (s * i₁) from Nat.mul_assoc k s i₁,
        show (k * s) * i₂ = k * (s * i₂) from Nat.mul_assoc k s i₂] at h2''
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h2''
      exact h2''
    have hk1' : j₁ % k = j₂ % k := hk1
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3] at hk1'
    exact hk1'
  refine ⟨hj, ?_⟩
  rw [hj] at hZ
  have hbi : (b : ZMod p) ^ i₁ = (b : ZMod p) ^ i₂ :=
    mul_left_cancel₀ (pow_ne_zero j₂ hg0) hZ
  have hFOb : IsOfFinOrder (b : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨T, hT, by
      rw [← hbT]
      exact pow_orderOf_eq_one _⟩
  have hmod2 := (hFOb.pow_inj_mod).mp hbi
  rw [hbT] at hmod2
  rwa [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4] at hmod2

/-- СЮРЪЕКТИВНОСТЬ: каждое x ∈ [1, p−1] имеет вид (g^j·b^i) % p (j < k,
i < T). Доказательство — мощностью: φ инъективно, |Z/k × Z/T| = k·T = p−1 =
|[1,p−1]| (используется только orderOf g = k·T = p−1, т.е. примитивность g). -/
theorem spsi_phi_surj (p g b k T : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 (p - 1)) :
    ∃ j < k, ∃ i < T, (g ^ j * b ^ i) % p = x := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set s := (Finset.range k) ×ˢ (Finset.range T) with hs_def
  have hinj : Set.InjOn (fun ji : ℕ × ℕ => (g ^ ji.1 * b ^ ji.2) % p) ↑s := by
    intro ji₁ h₁ ji₂ h₂ heq
    have h₁' : ji₁ ∈ s := h₁
    have h₂' : ji₂ ∈ s := h₂
    have h1 : ji₁.1 < k := Finset.mem_range.mp (Finset.mem_product.mp h₁').1
    have h2 : ji₁.2 < T := Finset.mem_range.mp (Finset.mem_product.mp h₁').2
    have h3 : ji₂.1 < k := Finset.mem_range.mp (Finset.mem_product.mp h₂').1
    have h4 : ji₂.2 < T := Finset.mem_range.mp (Finset.mem_product.mp h₂').2
    obtain ⟨hj, hi⟩ := spsi_phi_inj p g b k T hk hT hkT hg0 hg hb0 hbT h1 h2 h3 h4 heq
    exact Prod.ext hj hi
  have hsub : s.image (fun ji : ℕ × ℕ => (g ^ ji.1 * b ^ ji.2) % p) ⊆
      Finset.Icc 1 (p - 1) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨ji, _, rfl⟩ := hy
    exact spsi_phi_mem p g b ji.1 ji.2 hg0 hb0
  have hcard : (Finset.Icc 1 (p - 1)).card ≤
      (s.image (fun ji : ℕ × ℕ => (g ^ ji.1 * b ^ ji.2) % p)).card := by
    rw [Finset.card_image_of_injOn hinj]
    simp only [hs_def, Finset.card_product, Finset.card_range, hkT, Nat.card_Icc]
    omega
  have heq : s.image (fun ji : ℕ × ℕ => (g ^ ji.1 * b ^ ji.2) % p) =
      Finset.Icc 1 (p - 1) := Finset.eq_of_subset_of_card_le hsub hcard
  have hx' : x ∈ s.image (fun ji : ℕ × ℕ => (g ^ ji.1 * b ^ ji.2) % p) := by
    rw [heq]
    exact hx
  rw [Finset.mem_image] at hx'
  obtain ⟨ji, hji, hjiq⟩ := hx'
  exact ⟨ji.1, Finset.mem_range.mp (Finset.mem_product.mp hji).1, ji.2,
    Finset.mem_range.mp (Finset.mem_product.mp hji).2, hjiq⟩

-- ============================================================
-- §4. МАСТЕР-ТОЖДЕСТВО (Теорема 2)
-- ============================================================

/-- ПЕРЕИНДЕКСАЦИЯ (τ-сумма): двойная сумма по (j,i) с весами c(j)·(−1)^i
равна сумме τ(x)·x по x ∈ [1, p−1] для любой τ, согласованной с биекцией
τ((g^j·b^i) % p) = c(j)·(−1)^i. Это и есть содержание гипотезы ΣψX. -/
theorem spsi_twist_sum (p g b k T : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    (c τ : ℕ → ℤ)
    (hτ : ∀ j, j < k → ∀ i, i < T → τ ((g ^ j * b ^ i) % p) = c j * spsi_sgn i) :
    (∑ ji ∈ (Finset.range k) ×ˢ (Finset.range T),
        c ji.1 * spsi_sgn ji.2 * (((g ^ ji.1 * b ^ ji.2) % p : ℕ) : ℤ))
      = ∑ x ∈ Finset.Icc 1 (p - 1), τ x * (x : ℤ) := by
  refine Finset.sum_bij (s := (Finset.range k) ×ˢ (Finset.range T))
    (t := Finset.Icc 1 (p - 1))
    (f := fun ji : ℕ × ℕ =>
      c ji.1 * spsi_sgn ji.2 * (((g ^ ji.1 * b ^ ji.2) % p : ℕ) : ℤ))
    (g := fun x : ℕ => τ x * (x : ℤ))
    (fun ji _ => (g ^ ji.1 * b ^ ji.2) % p) ?_ ?_ ?_ ?_
  · intro ji _
    exact spsi_phi_mem p g b ji.1 ji.2 hg0 hb0
  · intro ji₁ h₁ ji₂ h₂ heq
    have h₁' : ji₁ ∈ (Finset.range k) ×ˢ (Finset.range T) := h₁
    have h₂' : ji₂ ∈ (Finset.range k) ×ˢ (Finset.range T) := h₂
    have h1 : ji₁.1 < k := Finset.mem_range.mp (Finset.mem_product.mp h₁').1
    have h2 : ji₁.2 < T := Finset.mem_range.mp (Finset.mem_product.mp h₁').2
    have h3 : ji₂.1 < k := Finset.mem_range.mp (Finset.mem_product.mp h₂').1
    have h4 : ji₂.2 < T := Finset.mem_range.mp (Finset.mem_product.mp h₂').2
    obtain ⟨hj, hi⟩ := spsi_phi_inj p g b k T hk hT hkT hg0 hg hb0 hbT h1 h2 h3 h4 heq
    exact Prod.ext hj hi
  · intro x hx
    obtain ⟨j, hj, i, hi, heq⟩ :=
      spsi_phi_surj p g b k T hk hT hkT hg0 hg hb0 hbT hx
    exact ⟨(j, i),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, heq⟩
  · intro ji hji
    have hji' : ji ∈ (Finset.range k) ×ˢ (Finset.range T) := hji
    have h1 : ji.1 < k := Finset.mem_range.mp (Finset.mem_product.mp hji').1
    have h2 : ji.2 < T := Finset.mem_range.mp (Finset.mem_product.mp hji').2
    rw [hτ ji.1 h1 ji.2 h2]

/-- МАСТЕР-ТОЖДЕСТВО: p·Σ_j c(j)·X(g^j) =
(b+1)·Σ_x τ(x)·x − (1−(−1)^T)·Σ_j c(j)·g^j. -/
theorem spsi_master (p k T g b : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    (c τ : ℕ → ℤ)
    (hτ : ∀ j, j < k → ∀ i, i < T → τ ((g ^ j * b ^ i) % p) = c j * spsi_sgn i) :
    (p : ℤ) * (∑ j ∈ Finset.range k, c j * spsi_X p b T ((g ^ j) % p)) =
      ((b + 1 : ℕ) : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), τ x * (x : ℤ)) -
      (1 - spsi_sgn T) * (∑ j ∈ Finset.range k, c j * (((g ^ j) % p : ℕ) : ℤ)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hbpow : (b : ZMod p) ^ T = 1 := by
    rw [← hbT]
    exact pow_orderOf_eq_one (b : ZMod p)
  have htel : ∀ j, (p : ℤ) * spsi_X p b T ((g ^ j) % p) =
      ((b + 1 : ℕ) : ℤ) * spsi_S p b T ((g ^ j) % p) -
        (1 - spsi_sgn T) * (((g ^ j) % p : ℕ) : ℤ) := by
    intro j
    refine spsi_telescope p b T ((g ^ j) % p) hT
      (spsi_r_zero p b _ (Nat.mod_lt _ hp0))
      (spsi_r_self p b T _ (Nat.mod_lt _ hp0) hbpow)
  have hS : (∑ j ∈ Finset.range k, c j * spsi_S p b T ((g ^ j) % p)) =
      ∑ ji ∈ (Finset.range k) ×ˢ (Finset.range T),
        c ji.1 * spsi_sgn ji.2 * (((g ^ ji.1 * b ^ ji.2) % p : ℕ) : ℤ) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    rw [spsi_S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : spsi_r p b ((g ^ j) % p) i = (g ^ j * b ^ i) % p := by
      unfold spsi_r
      exact spsi_mul_mod_left (g ^ j) (b ^ i) p
    rw [h1]
    ring
  have htw := spsi_twist_sum p g b k T hk hT hkT hg0 hg hb0 hbT c τ hτ
  have hdist : (∑ j ∈ Finset.range k, c j *
        (((b + 1 : ℕ) : ℤ) * spsi_S p b T ((g ^ j) % p) -
          (1 - spsi_sgn T) * (((g ^ j) % p : ℕ) : ℤ))) =
      ((b + 1 : ℕ) : ℤ) * (∑ j ∈ Finset.range k, c j * spsi_S p b T ((g ^ j) % p)) -
        (1 - spsi_sgn T) * (∑ j ∈ Finset.range k, c j * (((g ^ j) % p : ℕ) : ℤ)) := by
    rw [show (∑ j ∈ Finset.range k, c j *
          (((b + 1 : ℕ) : ℤ) * spsi_S p b T ((g ^ j) % p) -
            (1 - spsi_sgn T) * (((g ^ j) % p : ℕ) : ℤ))) =
        ∑ j ∈ Finset.range k, (c j * (((b + 1 : ℕ) : ℤ) * spsi_S p b T ((g ^ j) % p)) -
          c j * ((1 - spsi_sgn T) * (((g ^ j) % p : ℕ) : ℤ))) from
      Finset.sum_congr rfl (fun j _ => by ring)]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
  calc (p : ℤ) * (∑ j ∈ Finset.range k, c j * spsi_X p b T ((g ^ j) % p))
      = ∑ j ∈ Finset.range k, c j * ((p : ℤ) * spsi_X p b T ((g ^ j) % p)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ j ∈ Finset.range k, c j *
          (((b + 1 : ℕ) : ℤ) * spsi_S p b T ((g ^ j) % p) -
            (1 - spsi_sgn T) * (((g ^ j) % p : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [htel j]
    _ = ((b + 1 : ℕ) : ℤ) * (∑ j ∈ Finset.range k, c j * spsi_S p b T ((g ^ j) % p)) -
          (1 - spsi_sgn T) * (∑ j ∈ Finset.range k, c j * (((g ^ j) % p : ℕ) : ℤ)) := hdist
    _ = ((b + 1 : ℕ) : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), τ x * (x : ℤ)) -
          (1 - spsi_sgn T) * (∑ j ∈ Finset.range k, c j * (((g ^ j) % p : ℕ) : ℤ)) := by
        rw [hS, htw]

-- ============================================================
-- §5. СЛЕДСТВИЯ: T чётно (гипотеза ΣψX) и T нечётно (поправка)
-- ============================================================

/-- Следствие (T чётно): p·Σ_j c(j)·X(g^j) = (b+1)·Σ_x τ(x)·x. -/
theorem spsi_master_even (p k T g b : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    (hTe : T % 2 = 0) (c τ : ℕ → ℤ)
    (hτ : ∀ j, j < k → ∀ i, i < T → τ ((g ^ j * b ^ i) % p) = c j * spsi_sgn i) :
    (p : ℤ) * (∑ j ∈ Finset.range k, c j * spsi_X p b T ((g ^ j) % p)) =
      ((b + 1 : ℕ) : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), τ x * (x : ℤ)) := by
  have h := spsi_master p k T g b hk hT hkT hg0 hg hb0 hbT c τ hτ
  have h1 : (1 : ℤ) - spsi_sgn T = 0 := by rw [spsi_sgn_even hTe]; ring
  rw [h1, zero_mul, sub_zero] at h
  exact h

/-- Следствие (T нечётно; исходная формулировка ложна): точная поправка
−2·Σ_j c(j)·g^j к (b+1)·Σ_x τ(x)·x. -/
theorem spsi_master_odd (p k T g b : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    (hTo : T % 2 = 1) (c τ : ℕ → ℤ)
    (hτ : ∀ j, j < k → ∀ i, i < T → τ ((g ^ j * b ^ i) % p) = c j * spsi_sgn i) :
    (p : ℤ) * (∑ j ∈ Finset.range k, c j * spsi_X p b T ((g ^ j) % p)) =
      ((b + 1 : ℕ) : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), τ x * (x : ℤ)) -
        2 * (∑ j ∈ Finset.range k, c j * (((g ^ j) % p : ℕ) : ℤ)) := by
  have h := spsi_master p k T g b hk hT hkT hg0 hg hb0 hbT c τ hτ
  have h1 : (1 : ℤ) - spsi_sgn T = 2 := by rw [spsi_sgn_odd hTo]; ring
  rw [h1] at h
  exact h

/-- ГИПОТЕЗА ΣψX (T чётно), форма в ℚ: Σ_j c(j)·X(g^j) = (b+1)·B,
B = (Σ_x τ(x)·x)/p. При c(j) = ψ(g^j), τ = ψ̃ это Σ_j ψ(g^j)·X(g^j) = (b+1)·B_{1,ψ̃}. -/
theorem spsi_sumpsi_x_even (p k T g b : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    (hTe : T % 2 = 0) (c τ : ℕ → ℤ)
    (hτ : ∀ j, j < k → ∀ i, i < T → τ ((g ^ j * b ^ i) % p) = c j * spsi_sgn i) :
    (∑ j ∈ Finset.range k, (c j : ℚ) * (spsi_X p b T ((g ^ j) % p) : ℚ)) =
      ((b + 1 : ℕ) : ℚ) *
        ((∑ x ∈ Finset.Icc 1 (p - 1), (τ x : ℚ) * (x : ℚ)) / (p : ℚ)) := by
  have h := spsi_master_even p k T g b hk hT hkT hg0 hg hb0 hbT hTe c τ hτ
  have hcast : (p : ℚ) *
        (∑ j ∈ Finset.range k, (c j : ℚ) * (spsi_X p b T ((g ^ j) % p) : ℚ)) =
      ((b + 1 : ℕ) : ℚ) * (∑ x ∈ Finset.Icc 1 (p - 1), (τ x : ℚ) * (x : ℚ)) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at this ⊢
    exact this
  have hpQ : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← mul_div_assoc, eq_div_iff hpQ]
  linarith [hcast]

/-- Исходная формулировка при T нечётном ЛОЖНА; верна форма с поправкой:
Σ_j c(j)·X(g^j) = (b+1)·B − (2/p)·Σ_j c(j)·g^j. -/
theorem spsi_sumpsi_x_odd (p k T g b : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hT : 0 < T) (hkT : k * T = p - 1)
    (hg0 : (g : ZMod p) ≠ 0) (hg : orderOf (g : ZMod p) = k * T)
    (hb0 : (b : ZMod p) ≠ 0) (hbT : orderOf (b : ZMod p) = T)
    (hTo : T % 2 = 1) (c τ : ℕ → ℤ)
    (hτ : ∀ j, j < k → ∀ i, i < T → τ ((g ^ j * b ^ i) % p) = c j * spsi_sgn i) :
    (∑ j ∈ Finset.range k, (c j : ℚ) * (spsi_X p b T ((g ^ j) % p) : ℚ)) =
      ((b + 1 : ℕ) : ℚ) *
          ((∑ x ∈ Finset.Icc 1 (p - 1), (τ x : ℚ) * (x : ℚ)) / (p : ℚ)) -
        2 * ((∑ j ∈ Finset.range k, (c j : ℚ) * (((g ^ j) % p : ℕ) : ℚ)) / (p : ℚ)) := by
  have h := spsi_master_odd p k T g b hk hT hkT hg0 hg hb0 hbT hTo c τ hτ
  have hcast : (p : ℚ) *
        (∑ j ∈ Finset.range k, (c j : ℚ) * (spsi_X p b T ((g ^ j) % p) : ℚ)) =
      ((b + 1 : ℕ) : ℚ) * (∑ x ∈ Finset.Icc 1 (p - 1), (τ x : ℚ) * (x : ℚ)) -
        2 * (∑ j ∈ Finset.range k, (c j : ℚ) * (((g ^ j) % p : ℕ) : ℚ)) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at this ⊢
    exact this
  have hpQ : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show ((b + 1 : ℕ) : ℚ) *
          ((∑ x ∈ Finset.Icc 1 (p - 1), (τ x : ℚ) * (x : ℚ)) / (p : ℚ)) -
        2 * ((∑ j ∈ Finset.range k, (c j : ℚ) * (((g ^ j) % p : ℕ) : ℚ)) / (p : ℚ)) =
      (((b + 1 : ℕ) : ℚ) * (∑ x ∈ Finset.Icc 1 (p - 1), (τ x : ℚ) * (x : ℚ)) -
        2 * (∑ j ∈ Finset.range k, (c j : ℚ) * (((g ^ j) % p : ℕ) : ℚ))) / (p : ℚ) from by
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]]
  rw [eq_div_iff hpQ]
  linarith [hcast]

-- ============================================================
-- §6. ВИТРИНЫ
-- ============================================================

namespace Witness

-- ---------- ТАБЛИЦЫ ТВИСТА (τ(x) = (−1)^{i(x)}) ----------

/-- τ₁₃(x) = (−1)^{i(x)} для x = 2^{j(x)}·10^{i(x)} (mod 13): +1 на
{1,2,3,5,6,9}, −1 на {4,7,8,10,11,12}. -/
def tau13 (x : ℕ) : ℤ := if x ∈ ({1, 2, 3, 5, 6, 9} : Finset ℕ) then 1 else -1

/-- τ₅₃(x) = (−1)^{i(x)} для x = 2^{j(x)}·10^{i(x)} (mod 53). -/
def tau53 (x : ℕ) : ℤ := if x ∈ ({1, 2, 4, 5, 7, 8, 11, 14, 15, 16, 19, 21, 22, 23, 24, 29,
  30, 32, 33, 36, 37, 38, 41, 43, 45, 47, 48, 49} : Finset ℕ) then 1 else -1

/-- χ₁₀₃(x) — квадратичный характер mod 103 (индикатор QR). -/
def tau103 (x : ℕ) : ℤ := if (x ^ 51) % 103 = 1 then 1 else -1

/-- c₁₀₃(j) = (−1)^j = χ₁₀₃(5^j) (5 — первообразный корень mod 103). -/
def c103 (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

-- ---------- k = 2, p = 13 (g = 2, b = 10, T = 6) ----------

theorem w13_g0 : (2 : ZMod 13) ≠ 0 := by decide

theorem w13_b0 : (10 : ZMod 13) ≠ 0 := by decide

theorem w13_gord : orderOf (2 : ZMod 13) = 12 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 12)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

theorem w13_bord : orderOf (10 : ZMod 13) = 6 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 6)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

theorem w13_htau : ∀ j, j < 2 → ∀ i, i < 6 →
    tau13 ((2 ^ j * 10 ^ i) % 13) = (1 : ℤ) * spsi_sgn i := by
  intro j hj i hi
  interval_cases j <;> interval_cases i <;> decide

/-- Применение мастер-тождества: 13·(X(1) + X(2)) = 11·Σ_x τ₁₃(x)·x. -/
theorem w13_master :
    (13 : ℤ) * (∑ j ∈ Finset.range 2, (1 : ℤ) * spsi_X 13 10 6 ((2 ^ j) % 13)) =
      ((10 + 1 : ℕ) : ℤ) * (∑ x ∈ Finset.Icc 1 12, tau13 x * (x : ℤ)) -
      (1 - spsi_sgn 6) * (∑ j ∈ Finset.range 2, (1 : ℤ) * (((2 ^ j) % 13 : ℕ) : ℤ)) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact spsi_master 13 2 6 2 10 (by norm_num) (by norm_num) (by norm_num) w13_g0
    w13_gord w13_b0 w13_bord (fun _ => 1) tau13 w13_htau

/-- Числа витрины p = 13: X(1) = X(2) = −11, S(1) = S(2) = −13,
τ₁₃-сумма = −26. -/
theorem w13_numbers :
    spsi_X 13 10 6 1 = -11 ∧ spsi_X 13 10 6 2 = -11 ∧
    spsi_S 13 10 6 1 = -13 ∧ spsi_S 13 10 6 2 = -13 ∧
    (∑ x ∈ Finset.Icc 1 12, tau13 x * (x : ℤ)) = -26 := by decide

/-- Витрина p = 13 (ΣψX при c ≡ 1): 13·(−11−11) = −286 = 11·(−26). -/
theorem w13_final :
    (13 : ℤ) * (spsi_X 13 10 6 1 + spsi_X 13 10 6 2) =
      11 * (∑ x ∈ Finset.Icc 1 12, tau13 x * (x : ℤ)) := by decide

-- ---------- k = 3, p = 103 (g = 5, b = 10, T = 34) ----------

theorem w103_g0 : (5 : ZMod 103) ≠ 0 := by decide

theorem w103_b0 : (10 : ZMod 103) ≠ 0 := by decide

theorem w103_gord : orderOf (5 : ZMod 103) = 102 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 102)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

theorem w103_bord : orderOf (10 : ZMod 103) = 34 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 34)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

theorem w103_htau : ∀ j, j < 3 → ∀ i, i < 34 →
    tau103 ((5 ^ j * 10 ^ i) % 103) = c103 j * spsi_sgn i := by
  intro j hj i hi
  interval_cases j <;> interval_cases i <;> decide

/-- Применение мастер-тождества: 103·(X(1) − X(5) + X(25)) = 11·Σ_x χ₁₀₃(x)·x. -/
theorem w103_master :
    (103 : ℤ) * (∑ j ∈ Finset.range 3, c103 j * spsi_X 103 10 34 ((5 ^ j) % 103)) =
      ((10 + 1 : ℕ) : ℤ) * (∑ x ∈ Finset.Icc 1 102, tau103 x * (x : ℤ)) -
      (1 - spsi_sgn 34) * (∑ j ∈ Finset.range 3, c103 j * (((5 ^ j) % 103 : ℕ) : ℤ)) := by
  haveI : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  exact spsi_master 103 3 34 5 10 (by norm_num) (by norm_num) (by norm_num) w103_g0
    w103_gord w103_b0 w103_bord c103 tau103 w103_htau

/-- Числа витрины p = 103: X(1) = −11, X(5) = 11, X(25) = −33;
Σ_j χ(5^j)·X(5^j) = −55 = 11·B_{1,χ} (B_{1,χ} = −h(−p) = −5);
χ-сумма Σ_x χ(x)·x = −515. -/
theorem w103_numbers :
    spsi_X 103 10 34 1 = -11 ∧ spsi_X 103 10 34 5 = 11 ∧
    spsi_X 103 10 34 25 = -33 ∧
    (∑ x ∈ Finset.Icc 1 102, tau103 x * (x : ℤ)) = -515 := by decide

/-- Витрина p = 103 (ΣψX с ψ = χ): 103·(−55) = −5665 = 11·(−515). -/
theorem w103_final :
    (103 : ℤ) * (spsi_X 103 10 34 1 - spsi_X 103 10 34 5 + spsi_X 103 10 34 25) =
      11 * (∑ x ∈ Finset.Icc 1 102, tau103 x * (x : ℤ)) := by decide

-- ---------- k = 4, p = 53 (g = 2, b = 10, T = 13 — НЕЧЁТНО) ----------

theorem w53_g0 : (2 : ZMod 53) ≠ 0 := by decide

theorem w53_b0 : (10 : ZMod 53) ≠ 0 := by decide

theorem w53_gord : orderOf (2 : ZMod 53) = 52 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 52)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

theorem w53_bord : orderOf (10 : ZMod 53) = 13 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 13)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

theorem w53_htau : ∀ j, j < 4 → ∀ i, i < 13 →
    tau53 ((2 ^ j * 10 ^ i) % 53) = (1 : ℤ) * spsi_sgn i := by
  intro j hj i hi
  interval_cases j <;> interval_cases i <;> decide

/-- Применение мастер-тождества при T = 13 (нечётно): поправка
−(1−sgn 13)·Σ_j g^j = −2·(1+2+4+8) = −30. -/
theorem w53_master :
    (53 : ℤ) * (∑ j ∈ Finset.range 4, (1 : ℤ) * spsi_X 53 10 13 ((2 ^ j) % 53)) =
      ((10 + 1 : ℕ) : ℤ) * (∑ x ∈ Finset.Icc 1 52, tau53 x * (x : ℤ)) -
      (1 - spsi_sgn 13) * (∑ j ∈ Finset.range 4, (1 : ℤ) * (((2 ^ j) % 53 : ℕ) : ℤ)) := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  exact spsi_master 53 4 13 2 10 (by norm_num) (by norm_num) (by norm_num) w53_g0
    w53_gord w53_b0 w53_bord (fun _ => 1) tau53 w53_htau

/-- Числа витрины p = 53: X(2^j) = 1, 13, 4, −14; S(2^j) = 5, 63, 20, −66;
τ₅₃-сумма = 22; Σ_j 2^j = 15. -/
theorem w53_numbers :
    spsi_X 53 10 13 1 = 1 ∧ spsi_X 53 10 13 2 = 13 ∧
    spsi_X 53 10 13 4 = 4 ∧ spsi_X 53 10 13 8 = -14 ∧
    (∑ x ∈ Finset.Icc 1 52, tau53 x * (x : ℤ)) = 22 := by decide

/-- Витрина p = 53 (T нечётно): 53·4 = 212 = 11·22 − 2·15 (с точной
поправкой −2·Σ_j g^j); исходная формулировка (без поправки) даёт 242 ≠ 212. -/
theorem w53_final :
    (53 : ℤ) * (spsi_X 53 10 13 1 + spsi_X 53 10 13 2 + spsi_X 53 10 13 4 +
        spsi_X 53 10 13 8) =
      11 * (∑ x ∈ Finset.Icc 1 52, tau53 x * (x : ℤ)) - 2 * (1 + 2 + 4 + 8) := by decide

/-- ПАДЕНИЕ ИСХОДНОЙ ФОРМУЛИРОВКИ при T нечётном (p = 53): 212 ≠ 242. -/
theorem w53_raw_fails :
    (53 : ℤ) * (spsi_X 53 10 13 1 + spsi_X 53 10 13 2 + spsi_X 53 10 13 4 +
        spsi_X 53 10 13 8) ≠
      11 * (∑ x ∈ Finset.Icc 1 52, tau53 x * (x : ℤ)) := by decide

end Witness

-- ============================================================
-- §7. ЧТО НЕ ФОРМАЛИЗОВАНО (честные ограничения, без заглушек)
-- ============================================================

/-!
* **Мультипликативность твиста.** Для характера ψ (значения в кольце)
  равенство τ = ψ выполняется ⟺ ψ(b) = −1; в отчёте показано, что это
  равносильно m = 2d, d | k, k/d нечётно (m = порядок ψ). Формализация
  требует характеров со значениями в произвольном кольце и критерия
  единственности подгруппы порядка T; здесь не сделано — вместо этого
  доказано строго более общее (M) с произвольной τ.
* **T нечётно + характеры.** Форма (ΣψX′) при нечётном T доказана как
  тождество для любых весов (следствие `spsi_sumpsi_x_odd`); конкретные
  провалы p = 53, 67, 79, ... — витрина p = 53.
* **Численное согласие с `sumpsi_x_verify.py`** отчёта: все сканы A–J
  остаются в силе; Lean покрывает тождество (M), биекцию и обе ветви
  чётности, но не ℂ-значные характеры как таковые.
-/

end SumPsiX

