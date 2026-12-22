import Mathlib

noncomputable section

open scoped BigOperators

/-!
# dft_transfer.lean — главная теорема статьи 01 «DFT theorem for the digits
of the period» (T39) и Midy-нули.

Обозначения: P простое, b ≥ 2, gcd(P, b) = 1, T — период (b^T ≡ 1 mod P),
r_n = b^n mod P (r_0 = 1, r_{n+1} = b r_n mod P),
d_n = ⌊b r_n / P⌋ = (b r_n) / P,
ω — комплексный корень T-й степени из 1 (ω^T = 1; для ω = exp(2πi/T)
это первообразный корень).
X_k = Σ_{n<T} d_n ω^{−kn}, R_k = Σ_{n<T} r_n ω^{−kn}.

ГЛАВНАЯ ТЕОРЕМА (dt_main):
    X_k = (b − ω^k) / P · R_k    для всех k.

Доказательство (2 строки): b r_n = d_n P + r_{n+1}; умножаем на ω^{−kn}
(n<T), суммируем: b R_k = P X_k + Σ r_{n+1} ω^{−kn}; сдвиг индекса и
r_T = r_0 = 1 дают Σ r_{n+1} ω^{−kn} = ω^k R_k; сокращаем R_k.

Midy-нули (dt_midy_*): если T чётно и b^{T/2} ≡ −1 (mod P), то
d_{n+T/2} = b − 1 − d_n, откуда для чётных k, 0 < k < T, R_k = 0 и X_k = 0.
-/

namespace DftTransfer

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Остаток длинного деления 1/P в базе b: r_n = b^n mod P. -/
def dt_r (P b n : ℕ) : ℕ := b ^ n % P

/-- Цифра длинного деления: d_n = ⌊b·r_n / P⌋ = (b·r_n) / P. -/
def dt_d (P b n : ℕ) : ℕ := b * dt_r P b n / P

/-- Вес ω^{−kn} = (ω⁻¹)^{kn}; при ω^T = 1, ω ≠ 0 это буквально ω^{−kn}. -/
def dt_wp (ω : ℂ) (k n : ℕ) : ℂ := (ω⁻¹) ^ (k * n)

/-- Коэффициент DFT цифр: X_k = Σ_{n<T} d_n ω^{−kn}. -/
def dt_X (T : ℕ) (ω : ℂ) (P b k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range T, (dt_d P b n : ℂ) * dt_wp ω k n

/-- Коэффициент DFT остатков: R_k = Σ_{n<T} r_n ω^{−kn}. -/
def dt_R (T : ℕ) (ω : ℂ) (P b k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range T, (dt_r P b n : ℂ) * dt_wp ω k n

/-- Связь с буквальной записью ω^{−kn} через zpow. -/
lemma dt_wp_eq_zpow (ω : ℂ) (k n : ℕ) :
    dt_wp ω k n = ω ^ (-((k * n : ℕ) : ℤ)) := by
  unfold dt_wp
  rw [zpow_neg, zpow_natCast, inv_pow]


/-- Цифра через floor: (d_n : ℤ) = ⌊(b·r_n)/P⌋ (согласование с обозначением
d_n = floor(b r_n / P) из статьи). -/
lemma dt_d_eq_floor (P b n : ℕ) :
    ((dt_d P b n : ℕ) : ℤ) = ⌊(((b * dt_r P b n : ℕ) : ℚ) / (P : ℚ))⌋ := by
  unfold dt_d
  rw [Rat.floor_natCast_div_natCast (b * dt_r P b n) P, Int.natCast_ediv]

-- ============================================================
-- §2. ОСТАТКИ И ЦИФРЫ: ШАГ ДЛИННОГО ДЕЛЕНИЯ
-- ============================================================

/-- r_0 = 1 (P простое ⟹ 1 < P, поэтому 1 mod P = 1). -/
lemma dt_r_zero (P b : ℕ) [Fact P.Prime] : dt_r P b 0 = 1 := by
  unfold dt_r
  rw [pow_zero]
  exact Nat.mod_eq_of_lt (Nat.Prime.one_lt (Fact.out : P.Prime))

/-- Остаток лежит в [0, P): r_n < P. -/
lemma dt_r_lt_P (P b n : ℕ) [Fact P.Prime] : dt_r P b n < P :=
  Nat.mod_lt _ (Nat.Prime.pos (Fact.out : P.Prime))

/-- Шаг остатков: r_{n+1} = (b·r_n) mod P. -/
lemma dt_mod_step (P b n : ℕ) :
    dt_r P b (n + 1) = (b * dt_r P b n) % P := by
  unfold dt_r
  rw [pow_succ']
  exact (Nat.ModEq.mul_left b (Nat.mod_modEq (b ^ n) P)).symm

/-- Разложение шага длинного деления: d_n·P + r_{n+1} = b·r_n. -/
lemma dt_step (P b n : ℕ) :
    dt_d P b n * P + dt_r P b (n + 1) = b * dt_r P b n := by
  unfold dt_d
  rw [dt_mod_step P b n]
  have h := Nat.div_add_mod (b * dt_r P b n) P
  calc
    (b * dt_r P b n / P) * P + (b * dt_r P b n) % P
        = P * (b * dt_r P b n / P) + (b * dt_r P b n) % P := by
          rw [Nat.mul_comm (b * dt_r P b n / P) P]
    _ = b * dt_r P b n := h

/-- Если b^T ≡ 1 (mod P), то r_T = 1 = r_0. -/
lemma dt_r_T_eq_one (P b T : ℕ) [Fact P.Prime]
    (hbt : (b : ZMod P) ^ T = 1) : dt_r P b T = 1 := by
  have hP1 : 1 < P := Nat.Prime.one_lt (Fact.out : P.Prime)
  have hcast : ((b ^ T : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by
    rw [Nat.cast_pow]
    simpa using hbt
  have hmod : b ^ T ≡ 1 [MOD P] :=
    (ZMod.natCast_eq_natCast_iff (b ^ T) 1 P).mp hcast
  unfold dt_r
  rw [hmod, Nat.mod_eq_of_lt hP1]

-- ============================================================
-- §3. СДВИГ СУММЫ ОСТАТКОВ: Σ r_{n+1} ω^{−kn} = ω^k · Σ r_n ω^{−kn}
-- ============================================================

/-- Ключевой сдвиг: для ω^T = 1, r_T = r_0 и T > 0
    Σ_{n<T} r_{n+1} ω^{−kn} = ω^k · Σ_{n<T} r_n ω^{−kn}.
Доказательство: положив η = ω⁻¹, умножаем левую сумму на η^k:
η^k·Σ r_{n+1} η^{kn} = Σ r_{n+1} η^{k(n+1)}; замена m = n+1 и
r_T = r_0, η^{kT} = 1 дают Σ_{m<T} r_m η^{km} = R_k; остаётся
умножить на ω^k (η^k ω^k = 1). -/
lemma dt_shift_sum (T k : ℕ) (ω : ℂ) (r : ℕ → ℕ) (hTpos : 0 < T)
    (hω : ω ^ T = 1) (hrT : r T = r 0) :
    (∑ n ∈ Finset.range T, ((r (n + 1) : ℕ) : ℂ) * dt_wp ω k n)
      = ω ^ k * (∑ n ∈ Finset.range T, ((r n : ℕ) : ℂ) * dt_wp ω k n) := by
  let η : ℂ := ω⁻¹
  have hω0 : ω ≠ 0 := by
    intro h0
    have hpow : (0 : ℂ) ^ T = 0 := zero_pow (Nat.ne_of_gt hTpos)
    rw [h0, hpow] at hω
    exact zero_ne_one hω
  have hηT : η ^ T = 1 := by
    dsimp [η]
    rw [inv_pow, hω, inv_one]
  let f : ℕ → ℂ := fun n => ((r n : ℕ) : ℂ) * η ^ (k * n)
  have hηkT : η ^ (k * T) = 1 := by
    rw [Nat.mul_comm k T, pow_mul, hηT, one_pow]
  have hfT : f T = f 0 := by
    dsimp [f]
    rw [hηkT]
    simp only [mul_one]
    rw [hrT]
    simp
  have hterm : ∀ n, η ^ k * (((r (n + 1) : ℕ) : ℂ) * η ^ (k * n))
      = ((r (n + 1) : ℕ) : ℂ) * η ^ (k * (n + 1)) := by
    intro n
    have hpow : η ^ k * η ^ (k * n) = η ^ (k * (n + 1)) := by
      rw [← pow_add]
      congr 1
      ring
    calc
      η ^ k * (((r (n + 1) : ℕ) : ℂ) * η ^ (k * n))
          = ((r (n + 1) : ℕ) : ℂ) * (η ^ k * η ^ (k * n)) := by ring
      _ = ((r (n + 1) : ℕ) : ℂ) * η ^ (k * (n + 1)) := by rw [hpow]
  have hsum1 : η ^ k * (∑ n ∈ Finset.range T,
        ((r (n + 1) : ℕ) : ℂ) * dt_wp ω k n)
      = ∑ n ∈ Finset.range T,
          ((r (n + 1) : ℕ) : ℂ) * η ^ (k * (n + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact hterm n
  have hreindex : (∑ n ∈ Finset.range T,
        ((r (n + 1) : ℕ) : ℂ) * η ^ (k * (n + 1)))
      = ∑ n ∈ Finset.range T, ((r n : ℕ) : ℂ) * η ^ (k * n) := by
    have hs1 := Finset.sum_range_succ' f T
    have hs2 := Finset.sum_range_succ f T
    have heq : (∑ n ∈ Finset.range T, f (n + 1)) + f 0
        = (∑ n ∈ Finset.range T, f n) + f 0 := by
      calc
        (∑ n ∈ Finset.range T, f (n + 1)) + f 0
            = ∑ n ∈ Finset.range (T + 1), f n := hs1.symm
        _ = (∑ n ∈ Finset.range T, f n) + f T := hs2
        _ = (∑ n ∈ Finset.range T, f n) + f 0 := by rw [hfT]
    exact add_right_cancel heq
  have hηS : η ^ k * (∑ n ∈ Finset.range T,
        ((r (n + 1) : ℕ) : ℂ) * dt_wp ω k n)
      = ∑ n ∈ Finset.range T, ((r n : ℕ) : ℂ) * dt_wp ω k n := by
    rw [hsum1, hreindex]
    rfl
  have hηω : ω ^ k * η ^ k = 1 := by
    rw [← mul_pow]
    dsimp [η]
    rw [mul_inv_cancel₀ hω0, one_pow]
  calc
    (∑ n ∈ Finset.range T, ((r (n + 1) : ℕ) : ℂ) * dt_wp ω k n)
        = ω ^ k * (η ^ k * (∑ n ∈ Finset.range T,
              ((r (n + 1) : ℕ) : ℂ) * dt_wp ω k n)) := by
          rw [← mul_assoc, hηω, one_mul]
    _ = ω ^ k * (∑ n ∈ Finset.range T,
          ((r n : ℕ) : ℂ) * dt_wp ω k n) := by rw [hηS]

-- ============================================================
-- §4. ГЛАВНАЯ ТЕОРЕМА (T39): X_k = (b − ω^k)/P · R_k
-- ============================================================

/-- ГЛАВНАЯ ТЕОРЕМА (DFT theorem for the digits of the period):
P простое, b ≥ 2, gcd(P,b)=1, T > 0, b^T ≡ 1 (mod P), ω^T = 1.
Тогда для любого k
    X_k = (b − ω^k) / P · R_k.
(Достаточно b^T ≡ 1: T может быть порядком b или кратным ему, напр. P−1.) -/
theorem dt_main (P b T : ℕ) (ω : ℂ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P) (hTpos : 0 < T)
    (hbt : (b : ZMod P) ^ T = 1) (hω : ω ^ T = 1) (k : ℕ) :
    dt_X T ω P b k = ((b : ℂ) - ω ^ k) / (P : ℂ) * dt_R T ω P b k := by
  have _ : 0 < b := by omega
  have _ : Nat.gcd b P = 1 := hcop
  have hP2 : 2 ≤ P := Nat.Prime.two_le (Fact.out : P.Prime)
  have hP0 : (P : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < P))
  have hrT : dt_r P b T = dt_r P b 0 := by
    rw [dt_r_T_eq_one P b T hbt, dt_r_zero P b]
  -- пошаговое равенство b·r_n = P·d_n + r_{n+1} в ℂ
  have hstepC : ∀ n, (b : ℂ) * (dt_r P b n : ℂ)
      = (P : ℂ) * (dt_d P b n : ℂ) + (dt_r P b (n + 1) : ℂ) := by
    intro n
    have hnat := dt_step P b n
    have hcast : (dt_d P b n : ℂ) * (P : ℂ) + (dt_r P b (n + 1) : ℂ)
        = (b : ℂ) * (dt_r P b n : ℂ) := by
      exact_mod_cast hnat
    rw [← hcast]
    ring
  have hBR : (b : ℂ) * dt_R T ω P b k
      = (P : ℂ) * dt_X T ω P b k
        + ∑ n ∈ Finset.range T,
            (dt_r P b (n + 1) : ℂ) * dt_wp ω k n := by
    unfold dt_R dt_X
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have h := hstepC n
    calc
      (b : ℂ) * ((dt_r P b n : ℂ) * dt_wp ω k n)
          = ((b : ℂ) * (dt_r P b n : ℂ)) * dt_wp ω k n := by ring
      _ = ((P : ℂ) * (dt_d P b n : ℂ)
            + (dt_r P b (n + 1) : ℂ)) * dt_wp ω k n := by rw [h]
      _ = (P : ℂ) * ((dt_d P b n : ℂ) * dt_wp ω k n)
            + (dt_r P b (n + 1) : ℂ) * dt_wp ω k n := by ring
  have hS : (∑ n ∈ Finset.range T,
        (dt_r P b (n + 1) : ℂ) * dt_wp ω k n)
      = ω ^ k * dt_R T ω P b k := by
    simpa [dt_R] using dt_shift_sum T k ω (dt_r P b) hTpos hω hrT
  have hPX : (P : ℂ) * dt_X T ω P b k
      = ((b : ℂ) - ω ^ k) * dt_R T ω P b k := by
    calc
      (P : ℂ) * dt_X T ω P b k
          = (b : ℂ) * dt_R T ω P b k
              - ∑ n ∈ Finset.range T,
                  (dt_r P b (n + 1) : ℂ) * dt_wp ω k n := by
            rw [hBR]
            ring
      _ = (b : ℂ) * dt_R T ω P b k - ω ^ k * dt_R T ω P b k := by rw [hS]
      _ = ((b : ℂ) - ω ^ k) * dt_R T ω P b k := by ring
  calc
    dt_X T ω P b k
        = (P : ℂ) * dt_X T ω P b k / (P : ℂ) := by
          rw [mul_div_cancel_left₀ _ hP0]
    _ = ((b : ℂ) - ω ^ k) * dt_R T ω P b k / (P : ℂ) := by rw [hPX]
    _ = ((b : ℂ) - ω ^ k) / (P : ℂ) * dt_R T ω P b k := by ring


-- ============================================================
-- §5. MIDY: ЦИФРЫ И ОСТАТКИ ПРИ b^{T/2} ≡ −1 (mod P)
-- ============================================================

/-- Цифра ограничена: d_n = (b·r_n)/P ≤ b − 1 (при 0 < b, 0 < P). -/
lemma dt_d_le (P b n : ℕ) (hPpos : 0 < P) (hb : 0 < b) :
    dt_d P b n ≤ b - 1 := by
  unfold dt_d
  have hr : dt_r P b n < P := Nat.mod_lt _ hPpos
  have hmul : b * dt_r P b n < b * P := Nat.mul_lt_mul_of_pos_left hr hb
  have hdiv : (b * dt_r P b n) / P < b :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hmul)
  omega

/-- Остаток ненулевой при gcd(b,P) = 1: если P ∣ b^n, то P ∣ b
(простота P), что противоречит взаимной простоте. -/
lemma dt_r_ne_zero (P b n : ℕ) [Fact P.Prime] (hcop : Nat.Coprime b P) :
    dt_r P b n ≠ 0 := by
  intro h0
  have hdiv : P ∣ b ^ n := Nat.dvd_of_mod_eq_zero (by simpa [dt_r] using h0)
  have hPdvd : P ∣ b := Nat.Prime.dvd_of_dvd_pow (Fact.out : P.Prime) hdiv
  have hPgcd : P ∣ Nat.gcd b P := Nat.dvd_gcd hPdvd (dvd_refl P)
  have hg : Nat.gcd b P = 1 := hcop
  rw [hg] at hPgcd
  have hPle : P ≤ 1 := Nat.le_of_dvd (by norm_num) hPgcd
  have hP2 : 2 ≤ P := Nat.Prime.two_le (Fact.out : P.Prime)
  omega

/-- b^{T/2} ≡ −1 (mod P) ⟹ r_{T/2} = P − 1. -/
lemma dt_r_half_eq_pred (P b T : ℕ) [Fact P.Prime]
    (hneg : (b : ZMod P) ^ (T / 2) = -1) :
    dt_r P b (T / 2) = P - 1 := by
  have hP1 : 1 ≤ P := (Nat.Prime.one_lt (Fact.out : P.Prime)).le
  have hcast : ((b ^ (T / 2) : ℕ) : ZMod P) = ((P - 1 : ℕ) : ZMod P) := by
    calc
      ((b ^ (T / 2) : ℕ) : ZMod P) = (b : ZMod P) ^ (T / 2) := by rw [Nat.cast_pow]
      _ = -1 := hneg
      _ = ((P - 1 : ℕ) : ZMod P) := by
        have hsub : ((P - 1 : ℕ) : ZMod P) + 1 = 0 := by
          have hcast2 : ((P - 1 : ℕ) : ZMod P) + ((1 : ℕ) : ZMod P)
              = ((P : ℕ) : ZMod P) := by
            rw [← Nat.cast_add]
            congr 1
            exact Nat.sub_add_cancel hP1
          simpa using hcast2
        exact (eq_neg_of_add_eq_zero_left hsub).symm
  have hmod : b ^ (T / 2) ≡ (P - 1) [MOD P] :=
    (ZMod.natCast_eq_natCast_iff (b ^ (T / 2)) (P - 1) P).mp hcast
  unfold dt_r
  rw [hmod, Nat.mod_eq_of_lt]
  exact Nat.sub_lt (Nat.Prime.pos (Fact.out : P.Prime)) (by norm_num)

/-- Дополнительность остатков (Midy): при b^{T/2} ≡ −1 (mod P)
r_{n+T/2} = P − r_n для всех n. Доказательство: b^{n+T/2} + b^n ≡ 0
(так как b^{T/2} = −1), значит P ∣ r_{n+T/2} + r_n; оба остатка лежат
в (0, P), их сумма в (0, 2P), единственное кратное P в этом интервале — P. -/
lemma dt_r_add_half (P b T n : ℕ) [Fact P.Prime]
    (hcop : Nat.Coprime b P) (hneg : (b : ZMod P) ^ (T / 2) = -1) :
    dt_r P b (n + T / 2) = P - dt_r P b n := by
  have hcast_r : ∀ i, ((dt_r P b i : ℕ) : ZMod P) = (b : ZMod P) ^ i := by
    intro i
    unfold dt_r
    calc
      ((b ^ i % P : ℕ) : ZMod P) = ((b ^ i : ℕ) : ZMod P) :=
        (ZMod.natCast_eq_natCast_iff (b ^ i % P) (b ^ i) P).mpr
          (Nat.mod_modEq (b ^ i) P)
      _ = (b : ZMod P) ^ i := by rw [Nat.cast_pow]
  have hsum : ((dt_r P b n + dt_r P b (n + T / 2) : ℕ) : ZMod P) = 0 := by
    rw [Nat.cast_add, hcast_r n, hcast_r (n + T / 2), pow_add, hneg]
    ring
  have hdvd : P ∣ dt_r P b n + dt_r P b (n + T / 2) :=
    (ZMod.natCast_eq_zero_iff (dt_r P b n + dt_r P b (n + T / 2)) P).mp hsum
  have hrpos : 0 < dt_r P b n + dt_r P b (n + T / 2) := by
    have h1 : 0 < dt_r P b n := Nat.pos_of_ne_zero (dt_r_ne_zero P b n hcop)
    have h2 : 0 < dt_r P b (n + T / 2) :=
      Nat.pos_of_ne_zero (dt_r_ne_zero P b (n + T / 2) hcop)
    omega
  have hrlt : dt_r P b n + dt_r P b (n + T / 2) < 2 * P := by
    have h1 : dt_r P b n < P := dt_r_lt_P P b n
    have h2 : dt_r P b (n + T / 2) < P := dt_r_lt_P P b (n + T / 2)
    omega
  have hsle : 1 * P ≤ dt_r P b n + dt_r P b (n + T / 2) := by
    have := Nat.le_of_dvd hrpos hdvd
    simpa using this
  have hslt : dt_r P b n + dt_r P b (n + T / 2) < (1 + 1) * P := by
    have h2P : (1 + 1) * P = 2 * P := by ring
    rw [h2P]
    exact hrlt
  have hdiv1 : (dt_r P b n + dt_r P b (n + T / 2)) / P = 1 :=
    Nat.div_eq_of_lt_le hsle hslt
  have hmod0 : (dt_r P b n + dt_r P b (n + T / 2)) % P = 0 :=
    Nat.mod_eq_zero_of_dvd hdvd
  have hdm := Nat.div_add_mod (dt_r P b n + dt_r P b (n + T / 2)) P
  rw [hdiv1, hmod0] at hdm
  have hsumP : dt_r P b n + dt_r P b (n + T / 2) = P := by
    simpa using hdm.symm
  omega

/-- Дополнительность цифр (Midy): при b^{T/2} ≡ −1 (mod P)
d_{n+T/2} = b − 1 − d_n для всех n.
Доказательство: r_{n+T/2} = P − r_n и r_{n+T/2+1} = P − r_{n+1};
b·r_{n+T/2} = b(P − r_n) = (b − 1 − d_n)P + (P − r_{n+1}),
остаток P − r_{n+1} < P, значит частное равно b − 1 − d_n. -/
lemma dt_d_add_half (P b T n : ℕ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hneg : (b : ZMod P) ^ (T / 2) = -1) :
    dt_d P b (n + T / 2) = b - 1 - dt_d P b n := by
  have hPpos : 0 < P := Nat.Prime.pos (Fact.out : P.Prime)
  have hbpos : 0 < b := by omega
  have hdle : dt_d P b n ≤ b - 1 := dt_d_le P b n hPpos hbpos
  have hstep : dt_d P b n * P + dt_r P b (n + 1) = b * dt_r P b n :=
    dt_step P b n
  have hcomp : dt_r P b (n + T / 2) = P - dt_r P b n :=
    dt_r_add_half P b T n hcop hneg
  have hcomp1 : dt_r P b (n + T / 2 + 1) = P - dt_r P b (n + 1) := by
    have h := dt_r_add_half P b T (n + 1) hcop hneg
    have hidx : (n + 1) + T / 2 = n + T / 2 + 1 := by omega
    rw [hidx] at h
    exact h
  have hr1le : dt_r P b (n + 1) ≤ P := le_of_lt (dt_r_lt_P P b (n + 1))
  have hx : b * dt_r P b (n + T / 2)
      = (b - 1 - dt_d P b n) * P + dt_r P b (n + T / 2 + 1) := by
    calc
      b * dt_r P b (n + T / 2)
          = b * (P - dt_r P b n) := by rw [hcomp]
      _ = b * P - b * dt_r P b n :=
            Nat.mul_sub_left_distrib b P (dt_r P b n)
      _ = b * P - (dt_d P b n * P + dt_r P b (n + 1)) := by rw [hstep]
      _ = (b * P - dt_d P b n * P) - dt_r P b (n + 1) := by
            rw [← Nat.sub_sub]
      _ = (b - dt_d P b n) * P - dt_r P b (n + 1) := by
            rw [← Nat.sub_mul]
      _ = ((b - dt_d P b n) - 1) * P + (P - dt_r P b (n + 1)) := by
            have hA : 1 ≤ b - dt_d P b n := by omega
            have hAP : (b - dt_d P b n) * P
                = ((b - dt_d P b n) - 1) * P + P := by
              calc
                (b - dt_d P b n) * P
                    = (((b - dt_d P b n) - 1) + 1) * P := by
                        rw [Nat.sub_add_cancel hA]
                _ = ((b - dt_d P b n) - 1) * P + 1 * P := by
                        rw [Nat.add_mul]
                _ = ((b - dt_d P b n) - 1) * P + P := by rw [one_mul]
            rw [hAP, Nat.add_sub_assoc hr1le]
      _ = (b - 1 - dt_d P b n) * P + dt_r P b (n + T / 2 + 1) := by
            rw [hcomp1]
            have hq : (b - dt_d P b n) - 1 = b - 1 - dt_d P b n := by omega
            rw [hq]
  have hq : (b - 1 - dt_d P b n) + 1 = b - dt_d P b n := by omega
  have hAP : (b - dt_d P b n) * P
      = (b - 1 - dt_d P b n) * P + P := by
    have hA : 1 ≤ b - dt_d P b n := by omega
    calc
      (b - dt_d P b n) * P
          = (((b - dt_d P b n) - 1) + 1) * P := by rw [Nat.sub_add_cancel hA]
      _ = ((b - dt_d P b n) - 1) * P + 1 * P := by rw [Nat.add_mul]
      _ = (b - 1 - dt_d P b n) * P + P := by
            have hq' : (b - dt_d P b n) - 1 = b - 1 - dt_d P b n := by omega
            rw [hq', one_mul]
  have hle : (b - 1 - dt_d P b n) * P ≤ b * dt_r P b (n + T / 2) := by
    rw [hx]; omega
  have hlt : b * dt_r P b (n + T / 2)
      < ((b - 1 - dt_d P b n) + 1) * P := by
    rw [hx, hq, hAP]
    have hlt' : dt_r P b (n + T / 2 + 1) < P := dt_r_lt_P P b _
    omega
  have hdiv : (b * dt_r P b (n + T / 2)) / P = b - 1 - dt_d P b n :=
    Nat.div_eq_of_lt_le hle hlt
  simpa [dt_d] using hdiv


-- ============================================================
-- §6. MIDY-НУЛИ: R_k = 0 И X_k = 0 ДЛЯ ЧЁТНЫХ k (0 < k < T)
-- ============================================================

/-- Геометрическая сумма нетривиального m-го корня из 1 равна 0:
если x^m = 1 и x ≠ 1, то Σ_{n<m} x^n = 0. -/
lemma dt_geom_sum_zero (m : ℕ) (x : ℂ) (hx1 : x ≠ 1) (hxm : x ^ m = 1) :
    (∑ n ∈ Finset.range m, x ^ n) = 0 := by
  rw [geom_sum_eq hx1 m, hxm]
  simp

/-- MIDY-НУЛИ ДЛЯ ОСТАТКОВ: T чётно, b^{T/2} ≡ −1 (mod P), ω — первообразный
корень T-й степени из 1. Тогда для чётного k с 0 < k < T
    R_k = Σ_{n<T} r_n ω^{−kn} = 0.
Доказательство: пара n и n+T/2 даёт r_n + (P − r_n)·ω^{−kT/2} = r_n + (P−r_n)
(так как k чётно и ω^T=1 ⟹ ω^{−kT/2}=1); сумма равна
P·Σ_{n<T/2} (ω^{−k})^n, а геометрическая сумма (ω^{−k})^{T/2}=1, ω^{−k}≠1
равна нулю (первообразность ω). -/
theorem dt_midy_R_zero (P b T k : ℕ) (ω : ℂ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hTeven : Even T) (hneg : (b : ZMod P) ^ (T / 2) = -1)
    (hωprim : IsPrimitiveRoot ω T)
    (hkpos : 0 < k) (hklt : k < T) (hkeven : Even k) :
    dt_R T ω P b k = 0 := by
  have _ : 0 < b := by omega
  let m : ℕ := T / 2
  have hT2m : T = 2 * m := by
    rcases hTeven with ⟨q, hq⟩
    dsimp [m]
    omega
  have hTmm : T = m + m := by omega
  have hTpos : 0 < T := by omega
  have hωT : ω ^ T = 1 := hωprim.pow_eq_one
  have hω0 : ω ≠ 0 := hωprim.ne_zero (Nat.ne_of_gt hTpos)
  let η : ℂ := ω⁻¹
  have hηT : η ^ T = 1 := by
    dsimp [η]
    rw [inv_pow, hωT, inv_one]
  have hk_eq : ∃ j, k = 2 * j := by
    rcases hkeven with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  rcases hk_eq with ⟨j, hj⟩
  have hkm1 : η ^ (k * m) = 1 := by
    have hkT : k * m = T * j := by
      rw [hj, hT2m]
      ring
    rw [hkT, pow_mul, hηT, one_pow]
  have hηkm : (η ^ k) ^ m = 1 := by
    rw [← pow_mul]
    exact hkm1
  have hωk_ne : ω ^ k ≠ 1 :=
    hωprim.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hkpos) hklt
  have hηk_ne : η ^ k ≠ 1 := by
    intro h
    apply hωk_ne
    have hηω : η ^ k * ω ^ k = 1 := by
      dsimp [η]
      rw [← mul_pow, inv_mul_cancel₀ hω0, one_pow]
    rw [h, one_mul] at hηω
    exact hηω
  change (∑ n ∈ Finset.range T, (dt_r P b n : ℂ) * η ^ (k * n)) = 0
  rw [hTmm, Finset.sum_range_add
    (fun n => (dt_r P b n : ℂ) * η ^ (k * n)) m m]
  have hsecond : (∑ x ∈ Finset.range m,
        (dt_r P b (m + x) : ℂ) * η ^ (k * (m + x)))
      = ∑ x ∈ Finset.range m,
          ((P : ℂ) - (dt_r P b x : ℂ)) * η ^ (k * x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hmx : m + x = x + T / 2 := by dsimp [m]; omega
    have hcomp : dt_r P b (m + x) = P - dt_r P b x := by
      rw [hmx]
      exact dt_r_add_half P b T x hcop hneg
    have hpowx : η ^ (k * (m + x)) = η ^ (k * x) := by
      rw [Nat.mul_add, pow_add, hkm1, one_mul]
    rw [hcomp, Nat.cast_sub (le_of_lt (dt_r_lt_P P b x)), hpowx]
  have hpair : (∑ x ∈ Finset.range m,
        (dt_r P b x : ℂ) * η ^ (k * x))
      + (∑ x ∈ Finset.range m,
          ((P : ℂ) - (dt_r P b x : ℂ)) * η ^ (k * x))
      = (P : ℂ) * ∑ x ∈ Finset.range m, η ^ (k * x) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hgeom : (∑ x ∈ Finset.range m, η ^ (k * x)) = 0 := by
    have h1 : (∑ x ∈ Finset.range m, (η ^ k) ^ x) = 0 :=
      dt_geom_sum_zero m (η ^ k) hηk_ne hηkm
    calc
      (∑ x ∈ Finset.range m, η ^ (k * x))
          = ∑ x ∈ Finset.range m, (η ^ k) ^ x := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [pow_mul]
      _ = 0 := h1
  rw [hsecond, hpair, hgeom, mul_zero]

/-- MIDY-НУЛИ ДЛЯ ЦИФР: в условиях dt_midy_R_zero для чётного k с 0 < k < T
    X_k = Σ_{n<T} d_n ω^{−kn} = 0.
Следствие переноса dt_main: X_k = (b − ω^k)/P · R_k, а R_k = 0. -/
theorem dt_midy_X_zero (P b T k : ℕ) (ω : ℂ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hTeven : Even T) (hneg : (b : ZMod P) ^ (T / 2) = -1)
    (hωprim : IsPrimitiveRoot ω T)
    (hkpos : 0 < k) (hklt : k < T) (hkeven : Even k) :
    dt_X T ω P b k = 0 := by
  have hR : dt_R T ω P b k = 0 :=
    dt_midy_R_zero P b T k ω hb hcop hTeven hneg hωprim hkpos hklt hkeven
  have hTpos : 0 < T := by omega
  have hTmm : T = T / 2 + T / 2 := by
    rcases hTeven with ⟨q, hq⟩
    omega
  have hbt : (b : ZMod P) ^ T = 1 := by
    rw [hTmm, pow_add, hneg]
    ring
  have hωT : ω ^ T = 1 := hωprim.pow_eq_one
  rw [dt_main P b T ω hb hcop hTpos hbt hωT k, hR, mul_zero]

/-- Совместная форма: при условиях Миди для чётного k, 0 < k < T,
X_k = R_k = 0 (в частности X_k = R_k). -/
theorem dt_midy_even_zero (P b T k : ℕ) (ω : ℂ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hTeven : Even T) (hneg : (b : ZMod P) ^ (T / 2) = -1)
    (hωprim : IsPrimitiveRoot ω T)
    (hkpos : 0 < k) (hklt : k < T) (hkeven : Even k) :
    dt_X T ω P b k = 0 ∧ dt_R T ω P b k = 0 :=
  ⟨dt_midy_X_zero P b T k ω hb hcop hTeven hneg hωprim hkpos hklt hkeven,
   dt_midy_R_zero P b T k ω hb hcop hTeven hneg hωprim hkpos hklt hkeven⟩

theorem dt_midy_X_eq_R (P b T k : ℕ) (ω : ℂ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hTeven : Even T) (hneg : (b : ZMod P) ^ (T / 2) = -1)
    (hωprim : IsPrimitiveRoot ω T)
    (hkpos : 0 < k) (hklt : k < T) (hkeven : Even k) :
    dt_X T ω P b k = dt_R T ω P b k := by
  rw [dt_midy_X_zero P b T k ω hb hcop hTeven hneg hωprim hkpos hklt hkeven,
    dt_midy_R_zero P b T k ω hb hcop hTeven hneg hωprim hkpos hklt hkeven]


-- ============================================================
-- §7. СЛЕДСТВИЯ: T = orderOf, T = P−1, ω = exp(2πi/T)
-- ============================================================

/-- b ≠ 0 в ZMod P для простого P и gcd(b,P)=1. -/
lemma dt_zmod_ne_zero_of_coprime (P b : ℕ) [Fact P.Prime]
    (hcop : Nat.Coprime b P) : (b : ZMod P) ≠ 0 := by
  intro h0
  have hPdiv : P ∣ b := (ZMod.natCast_eq_zero_iff b P).mp h0
  have hPgcd : P ∣ Nat.gcd b P := Nat.dvd_gcd hPdiv (dvd_refl P)
  have hg : Nat.gcd b P = 1 := hcop
  rw [hg] at hPgcd
  have hPle : P ≤ 1 := Nat.le_of_dvd (by norm_num) hPgcd
  have hP2 : 2 ≤ P := Nat.Prime.two_le (Fact.out : P.Prime)
  omega

/-- Порядок b mod P положителен: он делит P−1 (Ферма), а 0 не делит P−1. -/
lemma dt_orderOf_pos (P b : ℕ) [Fact P.Prime] (hcop : Nat.Coprime b P) :
    0 < orderOf (b : ZMod P) := by
  have hpow : (b : ZMod P) ^ (P - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (dt_zmod_ne_zero_of_coprime P b hcop)
  have hdvd : orderOf (b : ZMod P) ∣ P - 1 :=
    (orderOf_dvd_iff_pow_eq_one).mpr hpow
  by_contra h
  have h0 : orderOf (b : ZMod P) = 0 := by omega
  have hzero : (0 : ℕ) ∣ P - 1 := by rwa [h0] at hdvd
  rcases hzero with ⟨q, hq⟩
  simp at hq
  have hP2 : 2 ≤ P := Nat.Prime.two_le (Fact.out : P.Prime)
  omega

/-- Вариант главной теоремы, когда T = orderOf (b : ZMod P):
b^T = 1 по определению порядка, T > 0 (делитель P−1 по Ферма). -/
theorem dt_main_orderOf (P b : ℕ) (ω : ℂ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hω : ω ^ orderOf (b : ZMod P) = 1) (k : ℕ) :
    dt_X (orderOf (b : ZMod P)) ω P b k
      = ((b : ℂ) - ω ^ k) / (P : ℂ)
          * dt_R (orderOf (b : ZMod P)) ω P b k := by
  exact dt_main P b (orderOf (b : ZMod P)) ω hb hcop
    (dt_orderOf_pos P b hcop) (pow_orderOf_eq_one _) hω k

/-- Вариант главной теоремы для T = P−1 (по теореме Ферма b^{P−1} = 1). -/
theorem dt_main_fermat (P b : ℕ) (ω : ℂ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hω : ω ^ (P - 1) = 1) (k : ℕ) :
    dt_X (P - 1) ω P b k
      = ((b : ℂ) - ω ^ k) / (P : ℂ) * dt_R (P - 1) ω P b k := by
  have hP2 : 2 ≤ P := Nat.Prime.two_le (Fact.out : P.Prime)
  have hTpos : 0 < P - 1 := by omega
  have hbt : (b : ZMod P) ^ (P - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (dt_zmod_ne_zero_of_coprime P b hcop)
  exact dt_main P b (P - 1) ω hb hcop hTpos hbt hω k

/-- Стандартный комплексный корень ω = exp(2πi/T). -/
def dt_omega (T : ℕ) : ℂ :=
  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I / (T : ℂ))

/-- ω = exp(2πi/T) — первообразный корень T-й степени из 1 при T ≠ 0. -/
lemma dt_omega_isPrimitiveRoot (T : ℕ) (hT : T ≠ 0) :
    IsPrimitiveRoot (dt_omega T) T :=
  Complex.isPrimitiveRoot_exp T hT

/-- Главная теорема для ω = exp(2πi/T) (буквальная формулировка статьи):
    X_k = (b − ω^k)/P · R_k. -/
theorem dt_main_exp (P b T : ℕ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P) (hTpos : 0 < T)
    (hbt : (b : ZMod P) ^ T = 1) (k : ℕ) :
    dt_X T (dt_omega T) P b k
      = ((b : ℂ) - (dt_omega T) ^ k) / (P : ℂ)
          * dt_R T (dt_omega T) P b k := by
  have hω : (dt_omega T) ^ T = 1 :=
    (dt_omega_isPrimitiveRoot T (Nat.ne_of_gt hTpos)).pow_eq_one
  exact dt_main P b T (dt_omega T) hb hcop hTpos hbt hω k

/-- Midy-нули для ω = exp(2πi/T): R_k = 0. -/
theorem dt_midy_R_zero_exp (P b T k : ℕ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hTeven : Even T) (hneg : (b : ZMod P) ^ (T / 2) = -1)
    (hkpos : 0 < k) (hklt : k < T) (hkeven : Even k) :
    dt_R T (dt_omega T) P b k = 0 := by
  have hTpos : 0 < T := by omega
  exact dt_midy_R_zero P b T k (dt_omega T) hb hcop hTeven hneg
    (dt_omega_isPrimitiveRoot T (Nat.ne_of_gt hTpos)) hkpos hklt hkeven

/-- Midy-нули для ω = exp(2πi/T): X_k = 0. -/
theorem dt_midy_X_zero_exp (P b T k : ℕ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P)
    (hTeven : Even T) (hneg : (b : ZMod P) ^ (T / 2) = -1)
    (hkpos : 0 < k) (hklt : k < T) (hkeven : Even k) :
    dt_X T (dt_omega T) P b k = 0 := by
  have hTpos : 0 < T := by omega
  exact dt_midy_X_zero P b T k (dt_omega T) hb hcop hTeven hneg
    (dt_omega_isPrimitiveRoot T (Nat.ne_of_gt hTpos)) hkpos hklt hkeven


/-- ГЛАВНАЯ ТЕОРЕМА В ТОЧНОЙ ФОРМУЛИРОВКЕ СТАТЬИ: P простое, b ≥ 2,
gcd(P,b)=1, T = ord_P(b), ω = exp(2πi/T). Тогда для всех k
    X_k = (b − ω^k) / P · R_k. -/
theorem dt_main_article (P b : ℕ) [Fact P.Prime]
    (hb : 2 ≤ b) (hcop : Nat.Coprime b P) (k : ℕ) :
    dt_X (orderOf (b : ZMod P)) (dt_omega (orderOf (b : ZMod P))) P b k
      = ((b : ℂ) - (dt_omega (orderOf (b : ZMod P))) ^ k) / (P : ℂ)
          * dt_R (orderOf (b : ZMod P)) (dt_omega (orderOf (b : ZMod P))) P b k := by
  have hTpos : 0 < orderOf (b : ZMod P) := dt_orderOf_pos P b hcop
  have hω : (dt_omega (orderOf (b : ZMod P))) ^ orderOf (b : ZMod P) = 1 :=
    (dt_omega_isPrimitiveRoot (orderOf (b : ZMod P)) (Nat.ne_of_gt hTpos)).pow_eq_one
  exact dt_main_orderOf P b (dt_omega (orderOf (b : ZMod P))) hb hcop hω k

end DftTransfer
