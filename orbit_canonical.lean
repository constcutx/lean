import Mathlib

open scoped BigOperators

-- ============================================================
-- orbit_canonical.lean — ТЕОРЕМА C: КАНОНИЧЕСКАЯ ФОРМА ПЕРИОДА
-- (namespace OrbitCanonical; самодостаточный файл, import Mathlib)
--
-- МАТЕМАТИКА (theorems.md раздел I, теорема C; nth_reptend_orbits.md
-- §8.1): для дроби n/P в базе b (T = ord_P(b) — длина периода) канони-
-- ческая форма = минимальный циклический сдвиг периода. Формализация
-- через ЧИСЛОВОЕ значение сдвига: для T-значного блока цифр
-- [d_0..d_{T−1}] его значение Σ_i d_i·b^{T−1−i}, сдвиг-значение
-- (shiftVal) для сдвига s: Σ_i d_{(i+s)%T}·b^{T−1−i}; канон = минимум
-- shiftVal по всем s < T. При фиксированной длине T минимум значения
-- = лексикографический минимум цифровых строк (с ведущими нулями), так
-- что это в точности «минимальный циклический сдвиг» из теоремы C.
--
-- Теорема C: (1) инвариантность: если n' = (n·b^s) % P, то набор
-- сдвиг-значений периода n' = набор сдвиг-значений периода n (сдвиги
-- s' периода n' суть сдвиги (s+s')%T периода n; u ↦ (s+u)%T — биекция
-- диапазона 0..T−1), откуда canon(n') = canon(n);
-- (2) различие: canon(n) = canon(n') ⟹ ∃ s1 s2 < T с равными
-- сдвиг-значениями (min' достижим), а из тождества длинного деления
--     p·shiftVal(m, s) = ((m·b^s) % p)·(b^T − 1)        (телескоп)
-- равные значения дают ((n·b^{s1})%p) = ((n'·b^{s2})%p), т.е.
-- (в ZMod p) n·b^{s1} = n'·b^{s2} ⟹ n' = (n·b^k)%p при k < T —
-- n' лежит в орбите n (класс циклических сдвигов). Итог: канон
-- постоянен на классе и РАЗЛИЧЕН на разных классах:
--     c_canonVal n = c_canonVal n' ↔ n' ∈ c_orbit n
--
-- ЧТО В ФАЙЛЕ (0 sorry/axiom/admit/unsafe):
--   §1 определения: c_r (остатки), c_d (цифры), c_orbit (класс n·⟨b⟩),
--      c_blockVal (значение T-блока), c_shiftVal (сдвиг-значение),
--      c_canonVal (канон = min сдвиг-значений);
--   §2 фундамент (без гипотез, копии orbit_shift.lean/os_* и
--      orbit_classes.lean/oc_*, rc=0): c_mul_mod_left/right,
--      c_r_mod_eq, c_rest_step, c_shift (лемма A: умножение числителя
--      на b сдвигает цифры), c_shift_multi, c_in_orbit;
--   §3 ZMod-мосты и периодичность ([Fact p.Prime], hT):
--      c_zmod_mod_natCast, c_pow_order_eq_one, c_bpow_mod_one,
--      c_r_periodic, c_d_periodic, c_r_periodic_mod, c_d_periodic_mod,
--      c_d_shift_mod (циклическая форма леммы A);
--   §4 сдвиг-значения: c_mod_add_mod, c_longdiv, c_blockVal_eq
--      (ТЕЛЕСКОП: p·blockVal(m) = (m%p)·(b^T−1)), c_shiftVal_eq_block,
--      c_shiftVal_mul_eq (p·shiftVal(m,s) = ((m·b^s)%p)·(b^T−1)),
--      c_shiftVal_of_mul (сдвиги периода n' = сдвиги периода n),
--      c_range_image_add_mod (биекция u ↦ (s+u)%T на 0..T−1);
--   §5 КАНОН: c_canonVal_of_mul (ИНВАРИАНТНОСТЬ: canon((n·b^s)%p)
--      = canon n), c_mem_orbit_iff, c_eq_of_zmod_eq,
--      c_shiftVal_eq_in_orbit (равные сдвиг-значения ⟹ n' ∈ орбита),
--      c_canonVal_eq_in_orbit (равные каноны ⟹ n' ∈ орбита),
--      c_canonVal_eq_iff_mem_orbit (ТЕОРЕМА C: канон постоянен на
--      классе и различен на разных классах), c_canonVal_distinct;
--   §6 свидетели (native_decide/norm_num): P=7 (полный рептенд, одна
--      орбита: canon(1/7) = canon(2/7) = canon(3/7) = 142857),
--      P=13 (две орбиты: canon = 076923-значение 76923 на классе QR
--      {1,3,4,9,10,12}, canon = 153846 на классе {2,5,6,7,8,11};
--      canon(1/13) ≠ canon(2/13)); orderOf (10 : ZMod 7) = 6,
--      orderOf (10 : ZMod 13) = 6.
-- ============================================================

namespace OrbitCanonical

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Остатки дроби n/p в базе b: r_i = (n·b^i) % p.
[копия orbit_shift.lean os_r / orbit_classes.lean oc_r, rc=0] -/
def c_r (p b n i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифры n/p: d_i = (b·r_i)/p = ⌊b·r_i/p⌋.
[копия os_d / oc_d, rc=0] -/
def c_d (p b n i : ℕ) : ℕ := (b * c_r p b n i) / p

/-- Орбита (класс циклических сдвигов) числителя n: { (n·b^s) % p : s < T }. -/
def c_orbit (p b n T : ℕ) : Finset ℕ :=
  (Finset.range T).image (fun s : ℕ => c_r p b n s)

/-- Значение T-цифрового блока периода m/p: Σ_{i<T} d_i·b^{T−1−i}. -/
def c_blockVal (p b m T : ℕ) : ℕ :=
  ∑ i ∈ Finset.range T, c_d p b m i * b ^ (T - 1 - i)

/-- Сдвиг-значение: значение периода n/p, циклически сдвинутого на s
(цифры d_{(i+s)%T}). -/
def c_shiftVal (p b n T s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range T, c_d p b n ((i + s) % T) * b ^ (T - 1 - i)

/-- Каноническая форма периода n/p: минимум сдвиг-значений по всем
сдвигам s = 0..T−1 (при 0 < T). -/
def c_canonVal (p b n T : ℕ) (hT0 : 0 < T) : ℕ :=
  ((Finset.range T).image (fun s : ℕ => c_shiftVal p b n T s)).min' (by
    exact ⟨c_shiftVal p b n T 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hT0, rfl⟩⟩)

-- ============================================================
-- §2. ФУНДАМЕНТ: МОДУЛЯРНЫЕ ТОЖДЕСТВА И ЛЕММА A (без гипотез;
--     копии orbit_shift.lean os_* / orbit_classes.lean oc_*, rc=0)
-- ============================================================

/-- (a%p)·b по модулю p неотличимо от a·b. -/
theorem c_mul_mod_left (a b p : ℕ) : ((a % p) * b) % p = (a * b) % p := by
  have h1 := Nat.mul_mod (a % p) b p
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b p).symm

/-- a·(b%p) по модулю p неотличимо от a·b. -/
theorem c_mul_mod_right (a b p : ℕ) : (a * (b % p)) % p = (a * b) % p := by
  have h1 := Nat.mul_mod a (b % p) p
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b p).symm

/-- Замена числителя на остаток не меняет остатков: r_i(x%p) = r_i(x). -/
theorem c_r_mod_eq (p b x i : ℕ) : c_r p b (x % p) i = c_r p b x i := by
  unfold c_r
  exact c_mul_mod_left x (b ^ i) p

/-- Шаг остатков: (b·r_i)%p = r_{i+1}. -/
theorem c_rest_step (p b n i : ℕ) : (b * c_r p b n i) % p = c_r p b n (i + 1) := by
  unfold c_r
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

/-- Длинное деление: b·r_i = d_i·p + r_{i+1}. -/
theorem c_longdiv (p b m i : ℕ) :
    b * c_r p b m i = c_d p b m i * p + c_r p b m (i + 1) := by
  have hnat : ((b * c_r p b m i) / p) * p + (b * c_r p b m i) % p
      = b * c_r p b m i := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (b * c_r p b m i) p)
  rw [c_rest_step p b m i] at hnat
  simpa [c_d] using hnat.symm

/-- ЛЕММА A (сдвиг умножением на b): цифры ((b·n mod p)/p) = цифры
(n/p), сдвинутые на 1: c_d(b·n%p, i) = c_d(n, i+1). -/
theorem c_shift (p b n i : ℕ) : c_d p b (b * n % p) i = c_d p b n (i + 1) := by
  have hrr : c_r p b (b * n % p) i = c_r p b n (i + 1) := by
    unfold c_r
    calc
      ((b * n % p) * b ^ i) % p = ((b * n) * b ^ i) % p := by
        exact c_mul_mod_left (b * n) (b ^ i) p
      _ = (n * b ^ (i + 1)) % p := by
        apply congrArg (fun x : ℕ => x % p)
        rw [Nat.pow_succ]
        ring
  calc
    c_d p b (b * n % p) i = (b * c_r p b (b * n % p) i) / p := rfl
    _ = (b * c_r p b n (i + 1)) / p := by rw [hrr]
    _ = c_d p b n (i + 1) := rfl

/-- Итерация леммы A: умножение числителя на b^s сдвигает цифры на s. -/
theorem c_shift_multi (p b n : ℕ) : ∀ s i : ℕ,
    c_d p b (b ^ s * n % p) i = c_d p b n (i + s) := by
  intro s
  induction s with
  | zero =>
      intro i
      have hb0 : b ^ 0 * n % p = n % p := by simp
      have hmod : c_d p b (n % p) i = c_d p b n i := by
        unfold c_d
        rw [c_r_mod_eq p b n i]
      rw [hb0, hmod, Nat.add_zero]
  | succ s ih =>
      intro i
      have hb : b ^ (s + 1) * n % p = b * (b ^ s * n % p) % p := by
        calc
          b ^ (s + 1) * n % p = (b * (b ^ s * n)) % p := by
            apply congrArg (fun x : ℕ => x % p)
            rw [Nat.pow_succ]
            ring
          _ = b * (b ^ s * n % p) % p := (c_mul_mod_right b (b ^ s * n) p).symm
      calc
        c_d p b (b ^ (s + 1) * n % p) i
            = c_d p b (b * (b ^ s * n % p) % p) i := by rw [hb]
        _ = c_d p b (b ^ s * n % p) (i + 1) := c_shift p b (b ^ s * n % p) i
        _ = c_d p b n ((i + 1) + s) := ih (i + 1)
        _ = c_d p b n (i + (s + 1)) := by
            apply congrArg (fun e : ℕ => c_d p b n e)
            omega

/-- Цифры ((n·b^s)%p / p) = цифры (n/p), сдвинутые на s (без гипотез). -/
theorem c_in_orbit (p b n s i : ℕ) :
    c_d p b ((n * b ^ s) % p) i = c_d p b n (i + s) := by
  have h := c_shift_multi p b n s i
  have harg : (n * b ^ s) % p = (b ^ s * n) % p := by
    apply congrArg (fun x : ℕ => x % p)
    exact mul_comm n (b ^ s)
  rw [← harg] at h
  exact h

-- ============================================================
-- §3. ZMOD-МОСТЫ И ПЕРИОДИЧНОСТЬ ([Fact p.Prime]; копии
--     orbit_classes.lean oc_*, rc=0)
-- ============================================================

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p). -/
lemma c_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- b^T = 1 для элемента b порядка T (в ZMod p). -/
theorem c_pow_order_eq_one (p b : ℕ) {T : ℕ} (hT : orderOf (b : ZMod p) = T) :
    (b : ZMod p) ^ T = 1 := by
  simpa [hT] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- T = orderOf (b : ZMod p) ⟹ b^T % p = 1. -/
theorem c_bpow_mod_one (p b : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : b ^ T % p = 1 := by
  have hpow : (b : ZMod p) ^ T = ((1 : ℕ) : ZMod p) := by
    simpa using (c_pow_order_eq_one p b hT)
  have hnat : ((b ^ T : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    exact (Nat.cast_pow b T).trans hpow
  have h1p : 1 < p := (Fact.out : p.Prime).one_lt
  have hme : b ^ T % p = 1 % p := (ZMod.natCast_eq_natCast_iff' (b ^ T) 1 p).mp hnat
  rwa [Nat.mod_eq_of_lt h1p] at hme

/-- Остатки периодичны с периодом T: r_{i+T} = r_i. -/
theorem c_r_periodic (p b n i : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : c_r p b n (i + T) = c_r p b n i := by
  unfold c_r
  have hbT1 : b ^ T % p = 1 := c_bpow_mod_one p b hT
  calc
    (n * b ^ (i + T)) % p = ((n * b ^ i) * b ^ T) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [pow_add]
      exact (mul_assoc n (b ^ i) (b ^ T)).symm
    _ = ((n * b ^ i) * (b ^ T % p)) % p := by
      exact (c_mul_mod_right (n * b ^ i) (b ^ T) p).symm
    _ = ((n * b ^ i) * 1) % p := by
      rw [hbT1]
    _ = (n * b ^ i) % p := by simp

/-- Цифры периодичны с периодом T: d_{i+T} = d_i. -/
theorem c_d_periodic (p b n i : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : c_d p b n (i + T) = c_d p b n i := by
  unfold c_d
  rw [c_r_periodic p b n i hT]

/-- Редукция индекса по модулю T в остатках: r_k = r_{k % T}. -/
theorem c_r_periodic_mod (p b n k : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : c_r p b n k = c_r p b n (k % T) := by
  have hper : c_r p b n (k % T + (k / T) * T) = c_r p b n (k % T) := by
    induction (k / T) with
    | zero => simp
    | succ m ih =>
        have hstep : k % T + (m + 1) * T = (k % T + m * T) + T := by
          calc
            k % T + (m + 1) * T = k % T + (m * T + T) := by
              apply congrArg (fun x : ℕ => k % T + x)
              rw [Nat.add_mul, one_mul]
            _ = (k % T + m * T) + T := by rw [Nat.add_assoc]
        calc
          c_r p b n (k % T + (m + 1) * T) = c_r p b n ((k % T + m * T) + T) := by
            rw [hstep]
          _ = c_r p b n (k % T + m * T) := c_r_periodic p b n (k % T + m * T) hT
          _ = c_r p b n (k % T) := ih
  have hk : k = k % T + (k / T) * T := by
    have h := (Nat.mod_add_div k T).symm
    rw [mul_comm T (k / T)] at h
    exact h
  calc
    c_r p b n k = c_r p b n (k % T + (k / T) * T) :=
      congrArg (fun e : ℕ => c_r p b n e) hk
    _ = c_r p b n (k % T) := hper

/-- Редукция индекса по модулю T в цифрах: d_k = d_{k % T}. -/
theorem c_d_periodic_mod (p b n k : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : c_d p b n k = c_d p b n (k % T) := by
  unfold c_d
  rw [c_r_periodic_mod p b n k hT]

/-- Циклическая форма леммы A: c_d((n·b^s)%p, i) = c_d(n, (i+s)%T). -/
theorem c_d_shift_mod (p b n s i : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) :
    c_d p b ((n * b ^ s) % p) i = c_d p b n ((i + s) % T) := by
  have hin := c_in_orbit p b n s i
  have hmod : c_d p b n (i + s) = c_d p b n ((i + s) % T) :=
    c_d_periodic_mod p b n (i + s) hT
  exact hin.trans hmod

-- ============================================================
-- §4. СДВИГ-ЗНАЧЕНИЯ И ТОЖДЕСТВО ТЕЛЕСКОПА
-- ============================================================

/-- Модулярная перегруппировка: ((a+b)%T + c)%T = (a + (b+c)%T)%T. -/
lemma c_mod_add_mod (a b c T : ℕ) : ((a + b) % T + c) % T = (a + (b + c) % T) % T := by
  have h1 : ((a + b) % T + c) % T = (a + b + c) % T := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod (a + b) c T, Nat.add_assoc]
  have h2 : (a + (b + c) % T) % T = (a + b + c) % T := by
    rw [Nat.add_mod a ((b + c) % T) T, Nat.mod_mod, ← Nat.add_mod a (b + c) T, Nat.add_assoc]
  exact h1.trans h2.symm

/-- ТЕЛЕСКОП: p·blockVal(m) = (m%p)·(b^T − 1): значение T-цифрового
блока периода m/p, умноженное на p, равно (m%p)·(b^T−1).
Доказательство: длинное деление b·r_i = d_i·p + r_{i+1}, умноженное на
b^{T−1−i} и просуммированное по i = 0..T−1, телескопируется в ℤ:
Σ (b^{T−i}·r_i − b^{T−1−i}·r_{i+1}) = b^T·r_0 − r_T = (b^T−1)·(m%p)
(периодичность r_T = r_0). -/
theorem c_blockVal_eq (p b m T : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hb : 0 < b) :
    p * c_blockVal p b m T = (m % p) * (b ^ T - 1) := by
  -- ℤ-версия длинного деления: (b:ℤ)·r_i − r_{i+1} = d_i·p:
  have hzsub : ∀ i : ℕ, (b : ℤ) * (c_r p b m i : ℤ) - (c_r p b m (i + 1) : ℤ)
      = (c_d p b m i : ℤ) * (p : ℤ) := by
    intro i
    have hdiv : b * c_r p b m i = c_d p b m i * p + c_r p b m (i + 1) :=
      c_longdiv p b m i
    have hc : (b : ℤ) * (c_r p b m i : ℤ)
        = (c_d p b m i : ℤ) * (p : ℤ) + (c_r p b m (i + 1) : ℤ) := by
      exact_mod_cast hdiv
    calc
      (b : ℤ) * (c_r p b m i : ℤ) - (c_r p b m (i + 1) : ℤ)
          = ((c_d p b m i : ℤ) * (p : ℤ) + (c_r p b m (i + 1) : ℤ))
              - (c_r p b m (i + 1) : ℤ) := by rw [hc]
      _ = (c_d p b m i : ℤ) * (p : ℤ) := by ring
  let G : ℕ → ℤ := fun j => (b : ℤ) ^ (T - j) * (c_r p b m j : ℤ)
  -- отдельный член телескопа:
  have hterm : ∀ (i : ℕ), i < T → G i - G (i + 1)
      = ((b : ℤ) ^ (T - 1 - i) * (c_d p b m i : ℤ)) * (p : ℤ) := by
    intro i hi
    have hidx1 : T - i = (T - 1 - i) + 1 := by omega
    have hidx2 : T - (i + 1) = T - 1 - i := by omega
    calc
      G i - G (i + 1)
          = (b : ℤ) ^ (T - i) * (c_r p b m i : ℤ)
              - (b : ℤ) ^ (T - (i + 1)) * (c_r p b m (i + 1) : ℤ) := rfl
      _ = (b : ℤ) ^ (T - 1 - i + 1) * (c_r p b m i : ℤ)
              - (b : ℤ) ^ (T - 1 - i) * (c_r p b m (i + 1) : ℤ) := by
            rw [hidx1, hidx2]
      _ = (b : ℤ) ^ (T - 1 - i) * (b : ℤ) * (c_r p b m i : ℤ)
              - (b : ℤ) ^ (T - 1 - i) * (c_r p b m (i + 1) : ℤ) := by
            simp [pow_succ]
      _ = (b : ℤ) ^ (T - 1 - i)
              * ((b : ℤ) * (c_r p b m i : ℤ) - (c_r p b m (i + 1) : ℤ)) := by ring
      _ = (b : ℤ) ^ (T - 1 - i) * ((c_d p b m i : ℤ) * (p : ℤ)) := by
            rw [hzsub i]
      _ = ((b : ℤ) ^ (T - 1 - i) * (c_d p b m i : ℤ)) * (p : ℤ) := by ring
  -- сумма членов телескопа:
  have htel := Finset.sum_range_sub' G T
  have hL : (∑ i ∈ Finset.range T, (G i - G (i + 1)))
      = ∑ i ∈ Finset.range T, ((b : ℤ) ^ (T - 1 - i) * (c_d p b m i : ℤ)) * (p : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm i (Finset.mem_range.mp hi)
  -- правая часть телескопа: G 0 − G T = (b^T − 1)·(m%p):
  have hrT : c_r p b m T = c_r p b m 0 := by
    have h := c_r_periodic p b m 0 hT
    simpa using h
  have hr0 : c_r p b m 0 = m % p := by simp [c_r]
  have hR : G 0 - G T = ((b : ℤ) ^ T - 1) * (((m % p : ℕ)) : ℤ) := by
    calc
      G 0 - G T = (b : ℤ) ^ (T - 0) * (c_r p b m 0 : ℤ)
          - (b : ℤ) ^ (T - T) * (c_r p b m T : ℤ) := rfl
      _ = (b : ℤ) ^ T * (c_r p b m 0 : ℤ) - (c_r p b m T : ℤ) := by simp
      _ = (b : ℤ) ^ T * (c_r p b m 0 : ℤ) - (c_r p b m 0 : ℤ) := by rw [hrT]
      _ = ((b : ℤ) ^ T - 1) * (c_r p b m 0 : ℤ) := by ring
      _ = ((b : ℤ) ^ T - 1) * (((m % p : ℕ)) : ℤ) := by rw [hr0]
  -- итог в ℤ:
  have hZ : (∑ i ∈ Finset.range T, ((b : ℤ) ^ (T - 1 - i) * (c_d p b m i : ℤ)) * (p : ℤ))
      = ((b : ℤ) ^ T - 1) * (((m % p : ℕ)) : ℤ) := by
    exact (hL.symm.trans htel).trans hR
  -- каст блок-значения:
  have hB : ((c_blockVal p b m T : ℕ) : ℤ)
      = ∑ i ∈ Finset.range T, (b : ℤ) ^ (T - 1 - i) * (c_d p b m i : ℤ) := by
    unfold c_blockVal
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_mul, Nat.cast_pow]
    ring
  have h1le : 1 ≤ b ^ T := Nat.succ_le_of_lt (pow_pos hb T)
  have hcastR : (((b ^ T - 1 : ℕ) : ℤ)) = (b : ℤ) ^ T - 1 := by
    rw [Int.ofNat_sub h1le, Nat.cast_pow]
    simp
  have hZ2 : ((c_blockVal p b m T : ℕ) : ℤ) * (p : ℤ)
      = ((m % p : ℕ) : ℤ) * (((b ^ T - 1 : ℕ) : ℤ)) := by
    calc
      ((c_blockVal p b m T : ℕ) : ℤ) * (p : ℤ)
          = (∑ i ∈ Finset.range T, (b : ℤ) ^ (T - 1 - i) * (c_d p b m i : ℤ)) * (p : ℤ) := by
            rw [hB]
      _ = ∑ i ∈ Finset.range T, ((b : ℤ) ^ (T - 1 - i) * (c_d p b m i : ℤ)) * (p : ℤ) := by
            rw [Finset.sum_mul]
      _ = ((b : ℤ) ^ T - 1) * (((m % p : ℕ)) : ℤ) := hZ
      _ = ((m % p : ℕ) : ℤ) * (((b ^ T - 1 : ℕ) : ℤ)) := by
            rw [hcastR]
            ring
  have hZ3 : (p : ℤ) * ((c_blockVal p b m T : ℕ) : ℤ)
      = ((m % p : ℕ) : ℤ) * (((b ^ T - 1 : ℕ) : ℤ)) := by
    simpa [mul_comm] using hZ2
  exact_mod_cast hZ3

/-- Сдвиг-значение периода n равно блок-значению периода ((n·b^s)%p)/p:
цифры совпадают по лемме A + периодичности. -/
theorem c_shiftVal_eq_block (p b n T s : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) :
    c_shiftVal p b n T s = c_blockVal p b ((n * b ^ s) % p) T := by
  unfold c_shiftVal c_blockVal
  apply Finset.sum_congr rfl
  intro i hi
  have hd : c_d p b ((n * b ^ s) % p) i = c_d p b n ((i + s) % T) :=
    c_d_shift_mod p b n s i hT
  rw [hd]

/-- Следствие телескопа для сдвигов: p·shiftVal(n,s) =
((n·b^s)%p)·(b^T − 1). -/
theorem c_shiftVal_mul_eq (p b n T s : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hb : 0 < b) :
    p * c_shiftVal p b n T s = ((n * b ^ s) % p) * (b ^ T - 1) := by
  calc
    p * c_shiftVal p b n T s = p * c_blockVal p b ((n * b ^ s) % p) T := by
      rw [c_shiftVal_eq_block p b n T s hT]
    _ = (((n * b ^ s) % p) % p) * (b ^ T - 1) :=
      c_blockVal_eq p b ((n * b ^ s) % p) T hT hb
    _ = ((n * b ^ s) % p) * (b ^ T - 1) := by rw [Nat.mod_mod]

/-- Сдвиги периода ((n·b^s)%p)/p суть сдвиги периода n/p:
val(n', s') = val(n, (s+s')%T). -/
theorem c_shiftVal_of_mul (p b n T s s' : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) :
    c_shiftVal p b ((n * b ^ s) % p) T s' = c_shiftVal p b n T ((s + s') % T) := by
  unfold c_shiftVal
  apply Finset.sum_congr rfl
  intro i hi
  have hd : c_d p b ((n * b ^ s) % p) ((i + s') % T)
      = c_d p b n ((i + ((s + s') % T)) % T) := by
    calc
      c_d p b ((n * b ^ s) % p) ((i + s') % T)
          = c_d p b n (((i + s') % T) + s) := c_in_orbit p b n s ((i + s') % T)
      _ = c_d p b n ((((i + s') % T) + s) % T) :=
            c_d_periodic_mod p b n (((i + s') % T) + s) hT
      _ = c_d p b n ((i + ((s + s') % T)) % T) := by
            calc
              c_d p b n ((((i + s') % T) + s) % T)
                  = c_d p b n ((i + (s' + s) % T) % T) := by
                    rw [c_mod_add_mod i s' s T]
              _ = c_d p b n ((i + ((s + s') % T)) % T) := by
                    rw [Nat.add_comm s' s]
  rw [hd]

/-- Биекция сдвигов: u ↦ (s+u)%T переставляет диапазон 0..T−1
(при 0 < T), т.е. множество сдвигов не зависит от добавления s. -/
theorem c_range_image_add_mod (T s : ℕ) (hT0 : 0 < T) :
    (Finset.range T).image (fun x : ℕ => (s + x) % T) = Finset.range T := by
  have hsubset : (Finset.range T).image (fun x : ℕ => (s + x) % T) ⊆ Finset.range T := by
    intro y hy
    rcases (Finset.mem_image.mp hy) with ⟨u, hu, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt (s + u) hT0)
  have hinj : Set.InjOn (fun x : ℕ => (s + x) % T) (Finset.range T : Set ℕ) := by
    intro x hx y hy h
    have hxT : x < T := Finset.mem_range.mp hx
    have hyT : y < T := Finset.mem_range.mp hy
    have hz : ((s + x : ℕ) : ZMod T) = ((s + y : ℕ) : ZMod T) :=
      (ZMod.natCast_eq_natCast_iff' (s + x) (s + y) T).mpr h
    have hz2 : (s : ZMod T) + (x : ZMod T) = (s : ZMod T) + (y : ZMod T) := by
      rw [Nat.cast_add, Nat.cast_add] at hz
      exact hz
    have hxy : (x : ZMod T) = (y : ZMod T) := add_left_cancel hz2
    have hxy2 : x % T = y % T := (ZMod.natCast_eq_natCast_iff' x y T).mp hxy
    rw [Nat.mod_eq_of_lt hxT, Nat.mod_eq_of_lt hyT] at hxy2
    exact hxy2
  have hcard : ((Finset.range T).image (fun x : ℕ => (s + x) % T)).card = T := by
    exact (Finset.card_image_of_injOn hinj).trans (Finset.card_range T)
  exact Finset.eq_of_subset_of_card_le hsubset (by rw [hcard, Finset.card_range])

-- ============================================================
-- §5. КАНОНИЧЕСКАЯ ФОРМА: ТЕОРЕМА C
-- ============================================================

/-- Независимость min' от доказательства непустоты. -/
lemma min'_eq_of_eq {s1 s2 : Finset ℕ} (h1 : s1.Nonempty) (h2 : s2.Nonempty)
    (h : s1 = s2) : s1.min' h1 = s2.min' h2 := by
  subst s2
  exact congrArg (fun hh : s1.Nonempty => s1.min' hh) (Subsingleton.elim h1 h2)

/-- Канон не зависит от доказательства 0 < T. -/
lemma c_canonVal_irrel (p b n T : ℕ) (h1 h2 : 0 < T) :
    c_canonVal p b n T h1 = c_canonVal p b n T h2 := by
  unfold c_canonVal
  exact min'_eq_of_eq _ _ rfl

/-- Характеризация членства в орбите: n' ∈ c_orbit n ↔ ∃ s < T, n' = (n·b^s)%p. -/
theorem c_mem_orbit_iff (p b n n' T : ℕ) :
    n' ∈ c_orbit p b n T ↔ ∃ s < T, n' = c_r p b n s := by
  unfold c_orbit
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, Finset.mem_range.mp hs, hf.symm⟩
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, Finset.mem_range.mpr hs, hf.symm⟩

/-- Извлечение из ZMod p: x, y < p и (x : ZMod p) = (y : ZMod p) ⟹ x = y. -/
lemma c_eq_of_zmod_eq (p x y : ℕ) (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hxy : x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy

/-- Разные остатки по модулю p дают разные элементы ZMod p. -/
lemma c_zmod_ne_of_mod_ne (p a b : ℕ) (h : a % p ≠ b % p) : (a : ZMod p) ≠ (b : ZMod p) := by
  intro hz
  exact h ((ZMod.natCast_eq_natCast_iff' a b p).mp hz)

/-- Ядро различия: равенство (в ZMod p) n·b^{s1} = n'·b^{s2} при s1, s2 < T
влечёт n' ∈ орбита n (n' = (n·b^{s1−s2})%p при s1 ≥ s2; иначе
n' = (n·b^{T−(s2−s1)})%p, используя b^T = 1). -/
lemma c_zmod_eq_orbit (p b n n' s1 s2 T : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hb0 : (b : ZMod p) ≠ 0) (hn'p : n' < p)
    (hs1 : s1 < T) (hs2 : s2 < T)
    (hz : (n : ZMod p) * (b : ZMod p) ^ s1 = (n' : ZMod p) * (b : ZMod p) ^ s2) :
    n' ∈ c_orbit p b n T := by
  have hpz : 0 < p := lt_trans Nat.zero_lt_one (Nat.Prime.one_lt (Fact.out : p.Prime))
  by_cases hge : s1 ≥ s2
  · -- случай s1 ≥ s2: k = s1 − s2 < T:
    have hklt : s1 - s2 < T := lt_of_le_of_lt (Nat.sub_le s1 s2) hs1
    have hb12 : (b : ZMod p) ^ s1 = (b : ZMod p) ^ s2 * (b : ZMod p) ^ (s1 - s2) := by
      calc
        (b : ZMod p) ^ s1 = (b : ZMod p) ^ (s2 + (s1 - s2)) := by
          exact congrArg (fun e : ℕ => (b : ZMod p) ^ e) (Nat.add_sub_of_le hge).symm
        _ = (b : ZMod p) ^ s2 * (b : ZMod p) ^ (s1 - s2) := by rw [pow_add]
    have hz3 : ((n : ZMod p) * (b : ZMod p) ^ (s1 - s2)) * (b : ZMod p) ^ s2
        = (n' : ZMod p) * (b : ZMod p) ^ s2 := by
      calc
        ((n : ZMod p) * (b : ZMod p) ^ (s1 - s2)) * (b : ZMod p) ^ s2
            = (n : ZMod p) * ((b : ZMod p) ^ (s1 - s2) * (b : ZMod p) ^ s2) := by rw [mul_assoc]
        _ = (n : ZMod p) * ((b : ZMod p) ^ s2 * (b : ZMod p) ^ (s1 - s2)) := by
              rw [mul_comm (a := (b : ZMod p) ^ (s1 - s2)) (b := (b : ZMod p) ^ s2)]
        _ = (n : ZMod p) * (b : ZMod p) ^ (s2 + (s1 - s2)) := by rw [← pow_add]
        _ = (n : ZMod p) * (b : ZMod p) ^ s1 := by
              exact congrArg (fun e : ℕ => (n : ZMod p) * (b : ZMod p) ^ e) (Nat.add_sub_of_le hge)
        _ = (n' : ZMod p) * (b : ZMod p) ^ s2 := hz
    have hz4 : (n : ZMod p) * (b : ZMod p) ^ (s1 - s2) = (n' : ZMod p) := by
      exact mul_right_cancel₀ (pow_ne_zero s2 hb0) hz3
    have hzN : (((n * b ^ (s1 - s2)) % p : ℕ) : ZMod p) = ((n' : ℕ) : ZMod p) := by
      simpa [c_zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow] using hz4
    have hEqN : (n * b ^ (s1 - s2)) % p = n' :=
      c_eq_of_zmod_eq p ((n * b ^ (s1 - s2)) % p) n' (Nat.mod_lt _ hpz) hn'p hzN
    exact (c_mem_orbit_iff p b n n' T).mpr ⟨s1 - s2, hklt, hEqN.symm⟩
  · -- случай s2 > s1: j = s2 − s1, k' = T − j < T; n' = (n·b^{k'})%p:
    have hs1le : s1 ≤ s2 := le_of_not_ge hge
    have hs1lt2 : s1 < s2 := lt_of_not_ge hge
    have hjleT : s2 - s1 ≤ T := le_trans (Nat.sub_le s2 s1) (le_of_lt hs2)
    have hjk : (s2 - s1) + (T - (s2 - s1)) = T := Nat.add_sub_of_le hjleT
    have hk'lt : T - (s2 - s1) < T := by
      have hjpos : 0 < s2 - s1 := Nat.sub_pos_of_lt hs1lt2
      omega
    have hb21 : (b : ZMod p) ^ s2 = (b : ZMod p) ^ s1 * (b : ZMod p) ^ (s2 - s1) := by
      calc
        (b : ZMod p) ^ s2 = (b : ZMod p) ^ (s1 + (s2 - s1)) := by
          exact congrArg (fun e : ℕ => (b : ZMod p) ^ e) (Nat.add_sub_of_le hs1le).symm
        _ = (b : ZMod p) ^ s1 * (b : ZMod p) ^ (s2 - s1) := by rw [pow_add]
    have hz6 : (n : ZMod p) * (b : ZMod p) ^ s1
        = ((n' : ZMod p) * (b : ZMod p) ^ (s2 - s1)) * (b : ZMod p) ^ s1 := by
      calc
        (n : ZMod p) * (b : ZMod p) ^ s1 = (n' : ZMod p) * (b : ZMod p) ^ s2 := hz
        _ = (n' : ZMod p) * ((b : ZMod p) ^ s1 * (b : ZMod p) ^ (s2 - s1)) := by rw [hb21]
        _ = ((n' : ZMod p) * (b : ZMod p) ^ (s2 - s1)) * (b : ZMod p) ^ s1 := by
              rw [mul_assoc]
              rw [mul_comm (a := (b : ZMod p) ^ s1) (b := (b : ZMod p) ^ (s2 - s1))]
    have hz7 : (n : ZMod p) = (n' : ZMod p) * (b : ZMod p) ^ (s2 - s1) := by
      exact mul_right_cancel₀ (pow_ne_zero s1 hb0) hz6
    have hz8 : (n : ZMod p) * (b : ZMod p) ^ (T - (s2 - s1)) = (n' : ZMod p) := by
      calc
        (n : ZMod p) * (b : ZMod p) ^ (T - (s2 - s1))
            = ((n' : ZMod p) * (b : ZMod p) ^ (s2 - s1)) * (b : ZMod p) ^ (T - (s2 - s1)) := by
              rw [hz7]
        _ = (n' : ZMod p) * ((b : ZMod p) ^ (s2 - s1) * (b : ZMod p) ^ (T - (s2 - s1))) := by
              rw [mul_assoc]
        _ = (n' : ZMod p) * (b : ZMod p) ^ ((s2 - s1) + (T - (s2 - s1))) := by rw [← pow_add]
        _ = (n' : ZMod p) * (b : ZMod p) ^ T := by rw [hjk]
        _ = (n' : ZMod p) := by rw [c_pow_order_eq_one p b hT]; simp
    have hzN : (((n * b ^ (T - (s2 - s1))) % p : ℕ) : ZMod p) = ((n' : ℕ) : ZMod p) := by
      simpa [c_zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow] using hz8
    have hEqN : (n * b ^ (T - (s2 - s1))) % p = n' :=
      c_eq_of_zmod_eq p ((n * b ^ (T - (s2 - s1))) % p) n' (Nat.mod_lt _ hpz) hn'p hzN
    exact (c_mem_orbit_iff p b n n' T).mpr ⟨T - (s2 - s1), hk'lt, hEqN.symm⟩

/-- РАЗЛИЧИЕ (ядро): равные сдвиг-значения val(n, s1) = val(n', s2) при
s1, s2 < T влекут n' ∈ орбита n: тождество телескопа даёт равные остатки
((n·b^{s1})%p) = ((n'·b^{s2})%p), откуда c_zmod_eq_orbit. -/
theorem c_shiftVal_eq_in_orbit (p b n n' T s1 s2 : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hT0 : 0 < T) (hb0 : (b : ZMod p) ≠ 0)
    (hb1 : 1 < b) (hn'p : n' < p) (hs1 : s1 < T) (hs2 : s2 < T)
    (h : c_shiftVal p b n T s1 = c_shiftVal p b n' T s2) : n' ∈ c_orbit p b n T := by
  have hbpos : 0 < b := lt_trans (by decide : 0 < 1) hb1
  have hRpos : 0 < b ^ T - 1 := by
    have hbT : 1 < b ^ T := one_lt_pow₀ hb1 (ne_of_gt hT0)
    omega
  have hpm : p * c_shiftVal p b n T s1 = p * c_shiftVal p b n' T s2 :=
    congrArg (fun x : ℕ => p * x) h
  have hEqR : ((n * b ^ s1) % p) * (b ^ T - 1) = ((n' * b ^ s2) % p) * (b ^ T - 1) := by
    rwa [c_shiftVal_mul_eq p b n T s1 hT hbpos, c_shiftVal_mul_eq p b n' T s2 hT hbpos] at hpm
  have hrest : (n * b ^ s1) % p = (n' * b ^ s2) % p := Nat.mul_right_cancel hRpos hEqR
  have hz : (n : ZMod p) * (b : ZMod p) ^ s1 = (n' : ZMod p) * (b : ZMod p) ^ s2 := by
    have hc : (((n * b ^ s1) % p : ℕ) : ZMod p) = (((n' * b ^ s2) % p : ℕ) : ZMod p) :=
      congrArg (fun x : ℕ => (x : ZMod p)) hrest
    simpa [c_zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow] using hc
  exact c_zmod_eq_orbit p b n n' s1 s2 T hT hb0 hn'p hs1 hs2 hz

/-- ТЕОРЕМА C (1): ИНВАРИАНТНОСТЬ. canon((n·b^s)%p) = canon n:
сдвиги периода ((n·b^s)%p)/p суть все сдвиги периода n/p (u ↦ (s+u)%T —
биекция 0..T−1), минимумы совпадают. -/
theorem c_canonVal_of_mul (p b n T s : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hT0 : 0 < T) :
    c_canonVal p b ((n * b ^ s) % p) T hT0 = c_canonVal p b n T hT0 := by
  let S1 : Finset ℕ :=
    (Finset.range T).image (fun u : ℕ => c_shiftVal p b ((n * b ^ s) % p) T u)
  let S2 : Finset ℕ :=
    (Finset.range T).image (fun u : ℕ => c_shiftVal p b n T u)
  have hS : S1 = S2 := by
    apply Finset.Subset.antisymm
    · intro y hy
      rcases (by simpa [S1] using hy) with ⟨u, hu, rfl⟩
      refine Finset.mem_image.mpr ⟨(s + u) % T,
        Finset.mem_range.mpr (Nat.mod_lt (s + u) hT0), ?_⟩
      exact (c_shiftVal_of_mul p b n T s u hT).symm
    · intro y hy
      rcases (by simpa [S2] using hy) with ⟨w, hw, rfl⟩
      have hw' : w ∈ (Finset.range T).image (fun u : ℕ => (s + u) % T) := by
        rw [c_range_image_add_mod T s hT0]
        exact Finset.mem_range.mpr hw
      rcases (Finset.mem_image.mp hw') with ⟨u, hu, hf⟩
      refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
      rw [← hf]
      exact c_shiftVal_of_mul p b n T s u hT
  unfold c_canonVal
  exact min'_eq_of_eq _ _ hS

/-- ТЕОРЕМА C (2): РАЗЛИЧИЕ. Равные каноны влекут n' ∈ орбита n
(min' достижим: canon = val(n, s1) = val(n', s2), далее c_shiftVal_eq_in_orbit). -/
theorem c_canonVal_eq_in_orbit (p b n n' T : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hT0 : 0 < T) (hb0 : (b : ZMod p) ≠ 0)
    (hb1 : 1 < b) (hn'p : n' < p)
    (h : c_canonVal p b n T hT0 = c_canonVal p b n' T hT0) : n' ∈ c_orbit p b n T := by
  have hm1 : c_canonVal p b n T hT0
      ∈ (Finset.range T).image (fun u : ℕ => c_shiftVal p b n T u) := by
    unfold c_canonVal
    exact Finset.min'_mem _ _
  rcases (Finset.mem_image.mp hm1) with ⟨s1, hs1, hf1⟩
  have hm2 : c_canonVal p b n' T hT0
      ∈ (Finset.range T).image (fun u : ℕ => c_shiftVal p b n' T u) := by
    unfold c_canonVal
    exact Finset.min'_mem _ _
  rcases (Finset.mem_image.mp hm2) with ⟨s2, hs2, hf2⟩
  have hEq : c_shiftVal p b n T s1 = c_shiftVal p b n' T s2 := by
    calc
      c_shiftVal p b n T s1 = c_canonVal p b n T hT0 := hf1
      _ = c_canonVal p b n' T hT0 := h
      _ = c_shiftVal p b n' T s2 := hf2.symm
  exact c_shiftVal_eq_in_orbit p b n n' T s1 s2 hT hT0 hb0 hb1 hn'p
    (Finset.mem_range.mp hs1) (Finset.mem_range.mp hs2) hEq

/-- ТЕОРЕМА C (полная): канон постоянен на классе орбиты и различен на
разных классах: canon(n) = canon(n') ↔ n' ∈ класс(n) = n·⟨b⟩. -/
theorem c_canonVal_eq_iff_mem_orbit (p b n n' T : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hT0 : 0 < T) (hb0 : (b : ZMod p) ≠ 0)
    (hb1 : 1 < b) (hn'p : n' < p) :
    c_canonVal p b n T hT0 = c_canonVal p b n' T hT0 ↔ n' ∈ c_orbit p b n T := by
  constructor
  · intro h
    exact c_canonVal_eq_in_orbit p b n n' T hT hT0 hb0 hb1 hn'p h
  · intro hm
    rcases (c_mem_orbit_iff p b n n' T).mp hm with ⟨s, hs, hf⟩
    rw [hf]
    exact (c_canonVal_of_mul p b n T s hT hT0).symm

/-- Следствие (различие на разных классах): n' вне орбиты ⟹ каноны
различны. -/
theorem c_canonVal_distinct (p b n n' T : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hT0 : 0 < T) (hb0 : (b : ZMod p) ≠ 0)
    (hb1 : 1 < b) (hn'p : n' < p) (hne : n' ∉ c_orbit p b n T) :
    c_canonVal p b n T hT0 ≠ c_canonVal p b n' T hT0 := by
  intro h
  exact hne (c_canonVal_eq_in_orbit p b n n' T hT hT0 hb0 hb1 hn'p h)

/-- orderOf = 6 по критерию минимальности (x^6 = 1, x^1, x^2, x^3 ≠ 1;
остальные делители 4, 5 числа 6 не делят 6). -/
lemma c_orderOf_eq_six {p b : ℕ} (h6 : (b : ZMod p) ^ 6 = 1)
    (h1 : (b : ZMod p) ≠ 1) (h2 : (b : ZMod p) ^ 2 ≠ 1) (h3 : (b : ZMod p) ^ 3 ≠ 1) :
    orderOf (b : ZMod p) = 6 := by
  let o : ℕ := orderOf (b : ZMod p)
  change o = 6
  have hdvd : o ∣ 6 := by
    simpa [o] using (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr h6
  have hpow1 : (b : ZMod p) ^ o = 1 := by
    simpa [o] using pow_orderOf_eq_one (b : ZMod p)
  have hpos : 0 < o := by
    by_contra hz
    have hz0 : o = 0 := by omega
    rcases hdvd with ⟨k, hk⟩
    rw [hz0, zero_mul] at hk
    norm_num at hk
  have ho_le : o ≤ 6 := Nat.le_of_dvd (by norm_num : 0 < 6) hdvd
  have hne1 : o ≠ 1 := by
    intro h1o
    exact h1 (by simpa [h1o] using hpow1)
  have hne2 : o ≠ 2 := by
    intro h2o
    exact h2 (by simpa [h2o] using hpow1)
  have hne3 : o ≠ 3 := by
    intro h3o
    exact h3 (by simpa [h3o] using hpow1)
  have hne4 : o ≠ 4 := by
    intro h4o
    rw [h4o] at hdvd
    exact (by norm_num : ¬ 4 ∣ 6) hdvd
  have hne5 : o ≠ 5 := by
    intro h5o
    rw [h5o] at hdvd
    exact (by norm_num : ¬ 5 ∣ 6) hdvd
  interval_cases o
  · exact False.elim (hne1 rfl)
  · exact False.elim (hne2 rfl)
  · exact False.elim (hne3 rfl)
  · exact False.elim (hne4 rfl)
  · exact False.elim (hne5 rfl)
  · rfl

end OrbitCanonical

-- ============================================================
-- §6. ЧИСЛЕННЫЕ СВИДЕТЕЛИ
-- (native_decide/norm_num; ср. python-проверку canon-значений:
--  P=7: canon(n/7) = 142857 для всех n = 1..6 (одна орбита);
--  P=13: класс QR {1,3,4,9,10,12}: canon = 76923 (период 076923);
--  класс NQR {2,5,6,7,8,11}: canon = 153846; canon(1/13) ≠ canon(2/13))
-- ============================================================

namespace OrbitCanonical

/-- ord_10(7) = 6 (1/7 в базе 10: период 142857 длины 6). -/
theorem cw_ord_10_7 : orderOf (10 : ZMod 7) = 6 := by
  apply c_orderOf_eq_six <;> native_decide

/-- ord_10(13) = 6 (1/13 в базе 10: период 076923 длины 6). -/
theorem cw_ord_10_13 : orderOf (10 : ZMod 13) = 6 := by
  apply c_orderOf_eq_six <;> native_decide

/-- Тождество телескопа для 1/7 (b=10): 7·blockVal = 1·(10^6 − 1)
(7·142857 = 999999). -/
theorem cw_block_eq_7 (hT : orderOf (10 : ZMod 7) = 6) :
    7 * c_blockVal 7 10 1 6 = (1 % 7) * (10 ^ 6 - 1) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact c_blockVal_eq 7 10 1 6 hT (by norm_num : 0 < 10)

/-- Значение T-блока периода 1/7: 142857. -/
theorem cw_block7_val : c_blockVal 7 10 1 6 = 142857 := by native_decide

/-- P=7 (полный рептенд: одна орбита): canon(1/7) = 142857. -/
theorem cw7_1 : c_canonVal 7 10 1 6 (by norm_num) = 142857 := by native_decide

/-- P=7: canon(2/7) = 142857 (2 лежит в той же орбите: 2 = 10^2 mod 7). -/
theorem cw7_2 : c_canonVal 7 10 2 6 (by norm_num) = 142857 := by native_decide

/-- ИНВАРИАНТНОСТЬ в действии (P=7): умножение числителя 1 на b = 10
(сдвиг периода на 1: 142857 ↦ 428571) не меняет канона. -/
theorem cw7_shift (h0 : 0 < 6) :
    c_canonVal 7 10 ((1 * 10 ^ 1) % 7) 6 h0 = c_canonVal 7 10 1 6 h0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact c_canonVal_of_mul 7 10 1 6 1 cw_ord_10_7 h0

/-- P=13, класс 1 (QR): canon(1/13) = 76923 (T-блок 076923 с ведущим 0). -/
theorem cw13_1 : c_canonVal 13 10 1 6 (by norm_num) = 76923 := by native_decide

/-- P=13, класс 1: canon(10/13) = 76923 (10 = 10^1 mod 13 ∈ орбита 1). -/
theorem cw13_10 : c_canonVal 13 10 10 6 (by norm_num) = 76923 := by native_decide

/-- P=13, класс 2 (NQR): canon(2/13) = 153846. -/
theorem cw13_2 : c_canonVal 13 10 2 6 (by norm_num) = 153846 := by native_decide

/-- ИНВАРИАНТНОСТЬ в действии (P=13): 3 = 10^4 mod 13 лежит в орбите 1,
canon(3/13) = canon(1/13). -/
theorem cw13_shift3 (h0 : 0 < 6) :
    c_canonVal 13 10 3 6 h0 = c_canonVal 13 10 1 6 h0 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h := c_canonVal_of_mul 13 10 1 6 4 cw_ord_10_13 h0
  norm_num at h
  exact h

/-- 2 НЕ лежит в орбите 1 по модулю 13 (классы различны). -/
theorem cw13_not_mem_2 : 2 ∉ c_orbit 13 10 1 6 := by native_decide

/-- РАЗЛИЧИЕ в действии (P=13): canon(1/13) ≠ canon(2/13) — канон
различен на разных классах (2 вне орбиты 1). -/
theorem cw13_diff_class (h0 : 0 < 6) :
    c_canonVal 13 10 1 6 h0 ≠ c_canonVal 13 10 2 6 h0 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact c_canonVal_distinct 13 10 1 2 6 cw_ord_10_13 h0
    (c_zmod_ne_of_mod_ne 13 10 0 (by norm_num : 10 % 13 ≠ 0 % 13))
    (by norm_num : 1 < 10) (by norm_num : 2 < 13) cw13_not_mem_2

/-- Численное различие классов P=13. -/
theorem cw13_diff : c_canonVal 13 10 1 6 (by norm_num) ≠
    c_canonVal 13 10 2 6 (by norm_num) := by native_decide

end OrbitCanonical
