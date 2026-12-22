import Mathlib

-- ============================================================
-- orbit_classes.lean — ТЕОРЕМА B (ОРБИТЫ ЦИКЛИЧЕСКИХ СДВИГОВ ПЕРИОДА)
-- (задача C2 пула, машина M1; самодостаточный файл, import Mathlib)
--
-- МАТЕМАТИКА (Gupta–Sury, INTEGERS 2005 — элементарная версия).
-- Для дроби n/p в базе b: остатки длинного деления r_i = (n·b^i) % p,
-- цифры d_i = (b·r_i)/p. Пусть T = ord_p(b) = orderOf (b : ZMod p) —
-- период (длина цикла) дроби n/p (при n ≢ 0 mod p; b ≢ 0 mod p).
-- Дроби n/p (1 ≤ n < p) группируются по ЦИКЛИЧЕСКОМУ СДВИГУ периода ровно
-- в k = (p−1)/T классов; класс дроби n — это её ОРБИТА под умножением на b:
--     класс(n) = { (n·b^s) % p : 0 ≤ s < T },  |класс(n)| = T,  k·T = p−1.
-- Связь сдвигов и умножений (двусторонняя):
--   (⇒) n' = (n·b^s) % p  ⟹  период(n'/p) = период(n/p), циклически
--       сдвинутый на s (лемма A «умножение числителя на b сдвигает цифры»,
--       итерация s раз + периодичность с T);
--   (⇐) если период(n'/p) = сдвиг периода(n/p) на s (поразрядно), то
--       n'/p = (n·b^s mod p)/p как рациональные числа (ряд цифр
--       Σ_i d_i·b^{−(i+1)} инвариантен при сдвиге периодической
--       последовательности), и равенство дробей x/p = y/p при 1 ≤ x,y < p
--       даёт x = y.  Обратное направление опирается на разложение
--       n/p = Σ_{i<T} d_i/b^{i+1} в ℚ (формализация — отдельная задача,
--       см. oc_expansion в docstring ниже; здесь оно НЕ формализовано).
--
-- ФОРМАЛИЗОВАНО (rc = 0, без sorry; определения — копии/адаптации
-- orbit_shift.lean os_* (задача C1, namespace OrbitShift, rc=0):
--   oc_r p b n i = (n·b^i) % p        [= os_r]
--   oc_d p b n i = (b·oc_r p b n i)/p [= os_d]
--   oc_period p b n = период (функция ℕ → ℕ)
--   oc_orbit p b n T = Finset { (n·b^s) % p : s < T }
-- и леммы:
--   * фундамент (копии из orbit_shift.lean): oc_mul_mod_left,
--     oc_mul_mod_right, oc_r_mod_eq, oc_rest_step, oc_shift (лемма A:
--     цифры (b·n%p)/p = цифры n/p, сдвинутые на 1), oc_shift_multi
--     (s-кратный сдвиг);
--   * ZMod-мосты: oc_zmod_mod_natCast, oc_pow_order_eq_one (b^T = 1),
--     oc_bpow_mod_one (b^T % p = 1), oc_r_zmod_ne_zero (остатки ≠ 0 в ZMod);
--   * ПЕРИОДИЧНОСТЬ: oc_r_periodic, oc_d_periodic (d_{i+T} = d_i),
--     oc_r_periodic_mul (d_{i+m·T} = d_i), oc_r_periodic_mod,
--     oc_d_periodic_mod (индекс по модулю T);
--   * СДВИГ-УМНОЖЕНИЕ (направление ⇒ теоремы B): oc_in_orbit
--     (n' = (n·b^s)%p, s < T ⟹ oc_d n' i = oc_d n (i+s) для ВСЕХ i),
--     oc_d_shift_mod (циклическая форма: oc_d n' i = oc_d n ((i+s) % T));
--   * ОРБИТА: oc_pow_inj (степени b инъективны на s < T — порядок T),
--     oc_injOn_orbit (s ↦ (n·b^s)%p инъективна на s < T: n, b обратимы),
--     oc_card_orbit ((oc_orbit ...).card = T — |класс| = T),
--     oc_r_mul_index, oc_orbit_sub_of_shift, oc_orbit_eq_of_shift
--     (орбита не меняется при умножении представителя на b^s —
--     «класс сдвигов = орбита» в сильной форме).
--   ИТОГ теоремы B: |класс(n)| = T (oc_card_orbit), и умножение
--   представителя на b^s не выводит за класс (oc_orbit_eq_of_shift),
--   откуда число классов k = (p−1)/T (мощность всех ненулевых дробей
--   p−1 делится на размер класса T; орбиты — классы эквивалентности:
--   попарно равны либо не пересекаются).
--
-- ГИПОТЕЗЫ: [Fact p.Prime] (p простое; даёт Field (ZMod p) — сокращения
-- на ненулевые элементы), T = orderOf (b : ZMod p) — параметр; для
-- инъективности орбиты дополнительно hb0 : (b : ZMod p) ≠ 0 (b ≢ 0 mod p,
-- т.е. p ∤ b) и hzn : (n : ZMod p) ≠ 0 (n ≢ 0 mod p; при 1 ≤ n < p это
-- просто n ≠ 0).  ВАЖНО: oc_shift/oc_shift_multi/oc_in_orbit НЕ требуют
-- гипотез (чистая модулярная арифметика; в orbit_shift.lean они оставлены
-- по ТЗ C1, здесь опущены — теоремы от этого только общее).
-- ============================================================

namespace OrbitClasses

-- ============================================================
-- ОПРЕДЕЛЕНИЯ (адаптация os_r/os_d из orbit_shift.lean, rc=0;
-- задача C1; см. комментарий-источник в шапке)
-- ============================================================

/-- Остатки дроби n/p в базе b: r_i = (n·b^i) % p (r_0 = n%p = n при n < p).
[копия orbit_shift.lean os_r, rc=0] -/
def oc_r (p b n i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифры n/p: d_i = (b·r_i)/p = ⌊b·r_i/p⌋ (в ℕ).
[копия orbit_shift.lean os_d, rc=0] -/
def oc_d (p b n i : ℕ) : ℕ := (b * oc_r p b n i) / p

/-- Период дроби n/p как бесконечная последовательность цифр: i ↦ oc_d i. -/
def oc_period (p b n : ℕ) : ℕ → ℕ := fun i => oc_d p b n i

/-- Орбита дроби n/p под умножением на b: { (n·b^s) % p : s < T } (Finset).
T — период orderOf (b : ZMod p); при 1 ≤ n < p и p ∤ b это в точности
класс циклических сдвигов периода n/p (теорема B). -/
def oc_orbit (p b n T : ℕ) : Finset ℕ :=
  (Finset.range T).image (fun s : ℕ => oc_r p b n s)

-- ============================================================
-- 1. МОДУЛЯРНЫЕ ТОЖДЕСТВА (копии из orbit_shift.lean, rc=0; без гипотез)
-- ============================================================

/-- (a%p)·b по модулю p неотличимо от a·b: ((a%p)·b)%p = (a·b)%p.
[копия orbit_shift.lean os_mul_mod_left, rc=0] -/
theorem oc_mul_mod_left (a b p : ℕ) : ((a % p) * b) % p = (a * b) % p := by
  have h1 := Nat.mul_mod (a % p) b p
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b p).symm

/-- a·(b%p) по модулю p неотличимо от a·b: (a·(b%p))%p = (a·b)%p.
[копия orbit_shift.lean os_mul_mod_right, rc=0] -/
theorem oc_mul_mod_right (a b p : ℕ) : (a * (b % p)) % p = (a * b) % p := by
  have h1 := Nat.mul_mod a (b % p) p
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b p).symm

/-- Замена числителя на его остаток не меняет последовательности остатков:
oc_r p b (x % p) i = oc_r p b x i.
[копия orbit_shift.lean os_r_mod_eq, rc=0] -/
theorem oc_r_mod_eq (p b x i : ℕ) : oc_r p b (x % p) i = oc_r p b x i := by
  unfold oc_r
  exact oc_mul_mod_left x (b ^ i) p

/-- Шаг остатков: (b·r_i) % p = r_{i+1}, т.е.
(b·((n·b^i) % p)) % p = (n·b^(i+1)) % p.
[копия orbit_shift.lean os_rest_step, rc=0] -/
theorem oc_rest_step (p b n i : ℕ) : (b * oc_r p b n i) % p = oc_r p b n (i + 1) := by
  unfold oc_r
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

-- ============================================================
-- 2. ЛЕММА A: УМНОЖЕНИЕ ЧИСЛИТЕЛЯ НА b СДВИГАЕТ ЦИФРЫ (копии os_shift,
--    os_shift_multi из orbit_shift.lean, rc=0; гипотезы не нужны — в C1
--    они присутствовали по ТЗ, в доказательствах не использовались)
-- ============================================================

/-- ЦИФРЫ ((b·n mod p)/p) = ЦИФРЫ (n/p), СДВИНУТЫЕ НА 1:
oc_d p b (b·n % p) i = oc_d p b n (i+1) для ВСЕХ i (без гипотез).
[копия orbit_shift.lean os_shift, rc=0] -/
theorem oc_shift (p b n i : ℕ) : oc_d p b (b * n % p) i = oc_d p b n (i + 1) := by
  have hrr : oc_r p b (b * n % p) i = oc_r p b n (i + 1) := by
    unfold oc_r
    calc
      ((b * n % p) * b ^ i) % p = ((b * n) * b ^ i) % p := by
        exact oc_mul_mod_left (b * n) (b ^ i) p
      _ = (n * b ^ (i + 1)) % p := by
        apply congrArg (fun x : ℕ => x % p)
        rw [Nat.pow_succ]
        ring
  calc
    oc_d p b (b * n % p) i = (b * oc_r p b (b * n % p) i) / p := rfl
    _ = (b * oc_r p b n (i + 1)) / p := by rw [hrr]
    _ = oc_d p b n (i + 1) := rfl

/-- Итерация Леммы A: oc_d p b (b^s · n % p) i = oc_d p b n (i+s)
(s-кратное умножение числителя на b сдвигает цифры на s позиций;
индукция по s; без гипотез). [копия orbit_shift.lean os_shift_multi] -/
theorem oc_shift_multi (p b n : ℕ) : ∀ s i : ℕ,
    oc_d p b (b ^ s * n % p) i = oc_d p b n (i + s) := by
  intro s
  induction s with
  | zero =>
      intro i
      have hb0 : b ^ 0 * n % p = n % p := by simp
      have hmod : oc_d p b (n % p) i = oc_d p b n i := by
        unfold oc_d
        rw [oc_r_mod_eq p b n i]
      rw [hb0, hmod, Nat.add_zero]
  | succ s ih =>
      intro i
      have hb : b ^ (s + 1) * n % p = b * (b ^ s * n % p) % p := by
        calc
          b ^ (s + 1) * n % p = (b * (b ^ s * n)) % p := by
            apply congrArg (fun x : ℕ => x % p)
            rw [Nat.pow_succ]
            ring
          _ = b * (b ^ s * n % p) % p := (oc_mul_mod_right b (b ^ s * n) p).symm
      calc
        oc_d p b (b ^ (s + 1) * n % p) i
            = oc_d p b (b * (b ^ s * n % p) % p) i := by rw [hb]
        _ = oc_d p b (b ^ s * n % p) (i + 1) := oc_shift p b (b ^ s * n % p) i
        _ = oc_d p b n ((i + 1) + s) := ih (i + 1)
        _ = oc_d p b n (i + (s + 1)) := by
            apply congrArg (fun e : ℕ => oc_d p b n e)
            omega

-- ============================================================
-- 3. ZMod-МОСТЫ: порядок b ⟹ b^T ≡ 1 (mod p) ⟹ b^T % p = 1
-- ============================================================

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p).
[копия x_alt_numerator.lean xn_zmod_mod_natCast / conv_s3_real.lean, rc=0] -/
lemma oc_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- b^T = 1 для элемента b порядка T (в ZMod p): из pow_orderOf_eq_one. -/
theorem oc_pow_order_eq_one (p b : ℕ) {T : ℕ} (hT : orderOf (b : ZMod p) = T) :
    (b : ZMod p) ^ T = 1 := by
  simpa [hT] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- Порядок переходит в ℕ: T = orderOf (b : ZMod p) ⟹ b^T % p = 1
(в ZMod p: (b^T : ℕ) = (b : ZMod p)^T = 1, откуда b^T ≡ 1 [MOD p]). -/
theorem oc_bpow_mod_one (p b : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : b ^ T % p = 1 := by
  have hpow : (b : ZMod p) ^ T = ((1 : ℕ) : ZMod p) := by
    simpa using (oc_pow_order_eq_one p b hT)
  have hnat : ((b ^ T : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    exact (Nat.cast_pow b T).trans hpow
  have h1p : 1 < p := (Fact.out : p.Prime).one_lt
  have hme : b ^ T % p = 1 % p := (ZMod.natCast_eq_natCast_iff' (b ^ T) 1 p).mp hnat
  rwa [Nat.mod_eq_of_lt h1p] at hme

/-- Остаток дроби n/p не обращается в ноль в ZMod p при n ≢ 0 и b ≢ 0
(mod p; p простое — поле): ((oc_r p b n s : ℕ) : ZMod p) ≠ 0. -/
theorem oc_r_zmod_ne_zero (p b n s : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0)
    (hzn : (n : ZMod p) ≠ 0) : ((oc_r p b n s : ℕ) : ZMod p) ≠ 0 := by
  unfold oc_r
  intro hz
  have hz1 : ((n * b ^ s : ℕ) : ZMod p) = 0 := by
    simpa [oc_zmod_mod_natCast] using hz
  have hz2 : (n : ZMod p) * (b : ZMod p) ^ s = 0 := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hz1
  exact (mul_ne_zero hzn (pow_ne_zero s hb0)) hz2

-- ============================================================
-- 4. ПЕРИОДИЧНОСТЬ: d_{i+T} = d_i (T = orderOf (b : ZMod p))
-- ============================================================

/-- Остатки периодичны с периодом T: r_{i+T} = r_i
((n·b^(i+T))%p = ((n·b^i)·b^T)%p = (n·b^i)%p, т.к. b^T % p = 1). -/
theorem oc_r_periodic (p b n i : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : oc_r p b n (i + T) = oc_r p b n i := by
  unfold oc_r
  have hbT1 : b ^ T % p = 1 := oc_bpow_mod_one p b hT
  calc
    (n * b ^ (i + T)) % p = ((n * b ^ i) * b ^ T) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [pow_add]
      exact (mul_assoc n (b ^ i) (b ^ T)).symm
    _ = ((n * b ^ i) * (b ^ T % p)) % p := by
      exact (oc_mul_mod_right (n * b ^ i) (b ^ T) p).symm
    _ = ((n * b ^ i) * 1) % p := by
      rw [hbT1]
    _ = (n * b ^ i) % p := by simp

/-- Цифры периодичны с периодом T: d_{i+T} = d_i (период дроби n/p —
чисто периодический, длина T). -/
theorem oc_d_periodic (p b n i : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : oc_d p b n (i + T) = oc_d p b n i := by
  unfold oc_d
  rw [oc_r_periodic p b n i hT]

/-- Остатки периодичны с любым кратным периода: r_{k+m·T} = r_k. -/
theorem oc_r_periodic_mul (p b n k m : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : oc_r p b n (k + m * T) = oc_r p b n k := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : k + (m + 1) * T = (k + m * T) + T := by
        calc
          k + (m + 1) * T = k + (m * T + T) := by
            apply congrArg (fun x : ℕ => k + x)
            rw [Nat.add_mul, one_mul]
          _ = (k + m * T) + T := by rw [Nat.add_assoc]
      calc
        oc_r p b n (k + (m + 1) * T) = oc_r p b n ((k + m * T) + T) := by rw [hstep]
        _ = oc_r p b n (k + m * T) := oc_r_periodic p b n (k + m * T) hT
        _ = oc_r p b n k := ih

/-- Редукция индекса по модулю T в остатках: r_k = r_{k % T}
(k = k%T + (k/T)·T и r_{·+m·T} = r_·). -/
theorem oc_r_periodic_mod (p b n k : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : oc_r p b n k = oc_r p b n (k % T) := by
  have hk : k = k % T + (k / T) * T := by
    have h := (Nat.mod_add_div k T).symm
    rw [mul_comm T (k / T)] at h
    exact h
  calc
    oc_r p b n k = oc_r p b n (k % T + (k / T) * T) :=
      congrArg (fun e : ℕ => oc_r p b n e) hk
    _ = oc_r p b n (k % T) := oc_r_periodic_mul p b n (k % T) (k / T) hT

/-- Редукция индекса по модулю T в цифрах: d_k = d_{k % T}. -/
theorem oc_d_periodic_mod (p b n k : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : oc_d p b n k = oc_d p b n (k % T) := by
  unfold oc_d
  rw [oc_r_periodic_mod p b n k hT]

-- ============================================================
-- 5. СДВИГ-УМНОЖЕНИЕ (направление ⇒ теоремы B):
--    n' = (n·b^s) % p ⟹ период n'/p = сдвиг периода n/p на s
-- ============================================================

/-- ТЕОРЕМА B (⇒): если n' = (n·b^s) % p при s < T, то для ВСЕХ i
oc_d p b n' i = oc_d p b n (i + s): период дроби n'/p есть период n/p,
сдвинутый на s позиций (индекс растёт БЕЗ wrap — верно для любого i;
гипотезы _hT, _hs фиксируют постановку теоремы B (T = порядок b, s < T),
в доказательстве они не нужны — чистая модулярная арифметика:
oc_shift_multi + mul_comm). -/
theorem oc_in_orbit (p b n s : ℕ) [Fact p.Prime] {T : ℕ}
    (_hT : orderOf (b : ZMod p) = T) (_hs : s < T) (i : ℕ) :
    oc_d p b ((n * b ^ s) % p) i = oc_d p b n (i + s) := by
  have h := oc_shift_multi p b n s i
  have harg : (n * b ^ s) % p = (b ^ s * n) % p := by
    apply congrArg (fun x : ℕ => x % p)
    exact mul_comm n (b ^ s)
  rw [← harg] at h
  exact h

/-- Теорема B (⇒), ЦИКЛИЧЕСКАЯ форма: n' = (n·b^s)%p, s < T ⟹
d_i(n'/p) = d_{(i+s) % T}(n/p): период n'/p есть период n/p, циклически
сдвинутый на s (периодичность с T позволяет взять индекс по модулю T). -/
theorem oc_d_shift_mod (p b n s : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) (hs : s < T) (i : ℕ) :
    oc_d p b ((n * b ^ s) % p) i = oc_d p b n ((i + s) % T) := by
  have hin := oc_in_orbit p b n s hT hs i
  have hmod : oc_d p b n (i + s) = oc_d p b n ((i + s) % T) :=
    oc_d_periodic_mod p b n (i + s) hT
  exact hin.trans hmod

-- ============================================================
-- 6. ОРБИТА: инъективность s ↦ (n·b^s)%p на s < T и |орбита| = T
-- ============================================================

/-- Вспомогательная: степени b инъективны при i ≤ j (случай «≤»):
из b^i = b^j следует b^(j−i) = 1 (сокращение на b^i ≠ 0), порядок T
делит j−i, а j−i < T ⟹ j−i = 0. -/
private lemma oc_pow_inj_of_le (p b : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) (hb0 : (b : ZMod p) ≠ 0) {i j : ℕ}
    (hij : i ≤ j) (hj : j < T) (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hstep : (b : ZMod p) ^ j = (b : ZMod p) ^ i * (b : ZMod p) ^ (j - i) := by
    calc
      (b : ZMod p) ^ j = (b : ZMod p) ^ (i + (j - i)) := by
        exact congrArg (fun e : ℕ => (b : ZMod p) ^ e) (Nat.add_sub_of_le hij).symm
      _ = (b : ZMod p) ^ i * (b : ZMod p) ^ (j - i) := by rw [pow_add]
  have hpow1 : (b : ZMod p) ^ (j - i) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero i hb0)
    calc
      (b : ZMod p) ^ i * (b : ZMod p) ^ (j - i) = (b : ZMod p) ^ j := hstep.symm
      _ = (b : ZMod p) ^ i * 1 := by rw [← h]; simp
  have hdiv : T ∣ j - i := by
    have hd := (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpow1
    simpa [hT] using hd
  have hji0 : j - i = 0 := by
    by_contra hne
    have hpos : 0 < j - i := Nat.pos_of_ne_zero hne
    have hleT : T ≤ j - i := Nat.le_of_dvd hpos hdiv
    have hsub : j - i ≤ j := Nat.sub_le j i
    have hlt : j - i < T := lt_of_le_of_lt hsub hj
    omega
  exact le_antisymm hij ((Nat.sub_eq_zero_iff_le.mp hji0))

/-- Степени b инъективны на показателях < T: b^i = b^j, i, j < T ⟹ i = j
(b ≢ 0 mod p — b обратим в поле ZMod p; порядок ровно T). -/
theorem oc_pow_inj (p b : ℕ) [Fact p.Prime] {T : ℕ} (hT : orderOf (b : ZMod p) = T)
    (hb0 : (b : ZMod p) ≠ 0) {i j : ℕ} (hi : i < T) (hj : j < T)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  by_cases hij : i ≤ j
  · exact oc_pow_inj_of_le p b hT hb0 hij hj h
  · have hji : j ≤ i := le_of_not_ge hij
    exact (oc_pow_inj_of_le p b hT hb0 hji hi h.symm).symm

/-- Инъективность s ↦ oc_r p b n s = (n·b^s)%p на s < T:
равенство остатков (n·b^i)%p = (n·b^j)%p ⟹ равенство в ZMod p:
n·b^i = n·b^j ⟹ (сокращение на n ≠ 0) b^i = b^j ⟹ (порядок T) i = j. -/
theorem oc_injOn_orbit (p b n : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) (hb0 : (b : ZMod p) ≠ 0) (hzn : (n : ZMod p) ≠ 0) :
    Set.InjOn (fun s : ℕ => oc_r p b n s) (Finset.range T : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < T := by simpa using hi
  have hj' : j < T := by simpa using hj
  have hc : (((n * b ^ i) % p : ℕ) : ZMod p) = (((n * b ^ j) % p : ℕ) : ZMod p) := by
    unfold oc_r at h
    exact congrArg (fun x : ℕ => (x : ZMod p)) h
  have hnz : (n : ZMod p) * (b : ZMod p) ^ i = (n : ZMod p) * (b : ZMod p) ^ j := by
    simpa [oc_zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow] using hc
  have hzi : (b : ZMod p) ^ i = (b : ZMod p) ^ j := mul_left_cancel₀ hzn hnz
  exact oc_pow_inj p b hT hb0 hi' hj' hzi

/-- |класс(n)| = T: орбита { (n·b^s)%p : s < T } имеет ровно T элементов
(инъективный образ range T). Это половина теоремы B: каждый класс
циклических сдвигов состоит ровно из T дробей. -/
theorem oc_card_orbit (p b n T : ℕ) [Fact p.Prime] (hT : orderOf (b : ZMod p) = T)
    (hb0 : (b : ZMod p) ≠ 0) (hzn : (n : ZMod p) ≠ 0) : (oc_orbit p b n T).card = T := by
  unfold oc_orbit
  exact (Finset.card_image_of_injOn (oc_injOn_orbit p b n hT hb0 hzn)).trans (Finset.card_range T)

/-- s < T ⟹ (n·b^s)%p лежит в орбите n/p. -/
theorem oc_mem_orbit (p b n s T : ℕ) (hs : s < T) : oc_r p b n s ∈ oc_orbit p b n T := by
  unfold oc_orbit
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩

/-- Характеризация членства в орбите: n' ∈ орбита n/p ↔ ∃ s < T,
n' = (n·b^s)%p. -/
theorem oc_mem_orbit_iff (p b n n' T : ℕ) :
    n' ∈ oc_orbit p b n T ↔ ∃ s < T, n' = oc_r p b n s := by
  unfold oc_orbit
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, Finset.mem_range.mp hs, hf.symm⟩
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, Finset.mem_range.mpr hs, hf.symm⟩

-- ============================================================
-- 7. ОРБИТА — КЛАСС ЭКВИВАЛЕНТНОСТИ: умножение представителя на b^s
--    не меняет орбиту («класс сдвигов = орбита»)
-- ============================================================

/-- Композиция шагов: r_t(r_s(n)) = r_{s+t}(n): умножение остатка на b^t
даёт остаток с индексом s+t (чистая модулярная арифметика, без гипотез). -/
theorem oc_r_mul_index (p b n s t : ℕ) : oc_r p b (oc_r p b n s) t = oc_r p b n (s + t) := by
  unfold oc_r
  calc
    ((n * b ^ s) % p * b ^ t) % p = ((n * b ^ s) * b ^ t) % p := by
      exact oc_mul_mod_left (n * b ^ s) (b ^ t) p
    _ = (n * (b ^ s * b ^ t)) % p := by
      apply congrArg (fun x : ℕ => x % p)
      exact mul_assoc n (b ^ s) (b ^ t)
    _ = (n * b ^ (s + t)) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [pow_add]

/-- Орбита замкнута: орбита дроби ((n·b^s)%p)/p содержится в орбите n/p
(любой элемент орбиты сдвинутой дроби — остаток n/p с индексом
(s+t)%T < T, периодичность по T). -/
theorem oc_orbit_sub_of_shift (p b n s : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) :
    oc_orbit p b (oc_r p b n s) T ⊆ oc_orbit p b n T := by
  intro x hx
  unfold oc_orbit at hx ⊢
  rw [Finset.mem_image] at hx ⊢
  rcases hx with ⟨t, ht, rfl⟩
  have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le t) (Finset.mem_range.mp ht)
  refine ⟨(s + t) % T, Finset.mem_range.mpr (Nat.mod_lt (s + t) hTpos), ?_⟩
  calc
    oc_r p b n ((s + t) % T) = oc_r p b n (s + t) :=
      (oc_r_periodic_mod p b n (s + t) hT).symm
    _ = oc_r p b (oc_r p b n s) t := (oc_r_mul_index p b n s t).symm

/-- КЛАСС = ОРБИТА (сильная форма теоремы B): умножение числителя на b^s
(взятие остатка) не меняет орбиту — орбита дроби ((n·b^s)%p)/p РАВНА
орбите n/p. Вместе с oc_card_orbit: класс сдвигов периода n/p — это
ровно T различных дробей { (n·b^s)%p : s < T }; разные представители
одной орбиты дают один класс. (n ≢ 0, b ≢ 0 mod p — для мощности.) -/
theorem oc_orbit_eq_of_shift (p b n s : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) (hb0 : (b : ZMod p) ≠ 0) (hzn : (n : ZMod p) ≠ 0) :
    oc_orbit p b (oc_r p b n s) T = oc_orbit p b n T := by
  have hsub : oc_orbit p b (oc_r p b n s) T ⊆ oc_orbit p b n T :=
    oc_orbit_sub_of_shift p b n s hT
  have hcard1 : (oc_orbit p b (oc_r p b n s) T).card = T :=
    oc_card_orbit p b (oc_r p b n s) T hT hb0 (oc_r_zmod_ne_zero p b n s hb0 hzn)
  have hcard2 : (oc_orbit p b n T).card = T := oc_card_orbit p b n T hT hb0 hzn
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hcard1])

-- ============================================================
-- ЗАМЕТКА ОБ oc_expansion (НЕ формализовано здесь — план):
-- обратное направление теоремы B (⇐) — «равенство периодов-со-сдвигом
-- влечёт n' = (n·b^s)%p» — выводится из РАЗЛОЖЕНИЯ ПЕРИОДА В РЯД:
--     n/p = Σ_{i≥0} oc_d p b n i · b^{−(i+1)}   (в ℚ),
-- точнее из его конечной (чисто периодической) формы
--     oc_expansion : (∑ i ∈ Finset.range T, (oc_d p b n i : ℚ) / (b : ℚ) ^ (i+1))
--                      = (n : ℚ) / (p : ℚ)
-- (эквивалент: p·(Σ_{i<T} d_i·b^{T−1−i}) = n·(b^T − 1); выводится
-- телескопированием b·r_i = d_i·p + r_{i+1} с r_T = r_0 = n и
-- r_i = (n·b^i)%p; требует ℚ-арифметики сумм — отдельная трудоёмкая
-- формализация). Тогда: если ∀i d'(i) = d(i+s) (сдвиг), то оба ряда
-- равны (сдвиг периодической последовательности не меняет сумму), и
-- n'/p = (n·b^s mod p)/p ⟹ n' = (n·b^s)%p (равенство дробей с общим
-- знаменателем p и числителями < p). В данном файле формализовано
-- направление (⇒) (oc_in_orbit, oc_d_shift_mod) и мощность орбиты
-- (oc_card_orbit) — этого достаточно, чтобы класс сдвигов периода n/p
-- содержал орбиту и имел мощность T.
-- ============================================================

end OrbitClasses
