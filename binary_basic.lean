import Mathlib

-- ============================================================
-- binary_basic.lean — СУММА ЦИФР ПОЛНОГО ПЕРИОДА 1/P В БАЗЕ b
-- (базовые теоремы; бинарный/общий случай).
--
-- МАТЕМАТИКА. p — простое, gcd(b, p) = 1, ord_p(b) = p − 1 (полный
-- рептенд, b — примитивный корень). Цифры периода 1/p в базе b:
--     r_0 = 1 % p,  r_{i+1} = (b·r_i) % p,   d_i = ⌊b·r_i/p⌋ = (b·r_i)/p.
-- Так как b^i ≡ r_i (mod p), есть замкнутый вид r_i = b^i % p.
-- ГЛАВНАЯ ТЕОРЕМА (численно подтверждена 255/255 простых при b = 2,
-- а также p=7, b=10; скрипт ath/research/binary_cyclic_research.py):
--     Σ_{i=0}^{p−2} d_i = (b−1)(p−1)/2,
-- в частности для b = 2 сумма битов периода равна (p−1)/2.
--
-- ПЛАН ДОКАЗАТЕЛЬСТВА (реализован полностью, без sorry).
--   (1) Тождество шага деления: b·r_i = p·d_i + r_{i+1}
--       (это Nat.div_add_mod для b·r_i с остатком r_{i+1} = (b·r_i)%p);
--   (2) Суммирование по i = 0..p−2: b·Σr_i = p·Σd_i + Σr_{i+1}, при этом
--       Σ_{i<p−1} r_{i+1} = Σ_{i<p−1} r_i (цикличность r_{p−1} = r_0 из
--       b^{p−1} ≡ 1 mod p);  ⟹  (b−1)·Σr_i = p·Σd_i;
--   (3) Биекция i ↦ r_i (i < p−1) на 1..p−1: степени b^0..b^{p−2}
--       дают p−1 различных ненулевых вычетов (порядок равен p−1),
--       значит Σr_i = 1 + 2 + ... + (p−1) = p(p−1)/2;
--   (4) Умножаем на 2 и сокращаем p:
--       p·(2·Σd_i) = 2·p·Σd_i = 2·(b−1)·Σr_i = (b−1)·(2·Σr_i)
--                  = (b−1)·p·(p−1) = p·((b−1)(p−1)).
--
-- Содержание:
--   §1. Определения r (остаток) и dig (цифра);
--   §2. r_zero/r_succ, тождество шага dig_step;
--   §3. Цикличность r_cycle и сдвиг сумм sum_r_shift;
--   §4. Биекция image_r_eq, Σr_i = p(p−1)/2 (sum_r_eq_half),
--       (b−1)·Σr_i = p·Σd_i (sum_dig_mul) и ГЛАВНАЯ sum_digits_full;
--   §5. Следствие для b = 2: sum_digits_two_mul / sum_digits_two_eq_half;
--   §6. Свидетели: p=7,b=10 (Σ=27), p=11,b=2 (Σ=5), p=13,b=2 (Σ=6).
--
-- Модель цифр согласована с уже формализованными в проекте:
-- fd_r/fd_d (free_digits.lean), mg_r/mg_d (midy_general.lean),
-- dr_* (digits_rests.lean: dr_div_add_mod — тот же шаг деления).
-- Запрещено: sorry/axiom/native_decide/unsafe (не используются).
-- ============================================================

namespace BinaryBasic

open Finset

open scoped BigOperators

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ: ОСТАТОК ПЕРИОДА И ЦИФРА
-- ============================================================

/-- Остаток периода 1/p в базе b на позиции i (замкнутый вид):
r_i = b^i mod p. Эквивалентно рекурсии r_0 = 1 % p, r_{i+1} = (b·r_i) % p
(см. r_zero, r_succ). -/
def r (p b : ℕ) (i : ℕ) : ℕ := (b ^ i) % p

/-- Цифра периода на позиции i: d_i = (b·r_i) / p = ⌊b·r_i/p⌋.
(Согласовано с dr_succ_floor из digits_rests.lean, где показано, что
(b·r_i − r_{i+1})/p = ⌊b·r_i/p⌋ = это же частное.) -/
def dig (p b : ℕ) (i : ℕ) : ℕ := (b * r p b i) / p

-- ============================================================
-- §2. ШАГ ДЛИННОГО ДЕЛЕНИЯ
-- ============================================================

/-- r_0 = 1 % p. -/
theorem r_zero (p b : ℕ) : r p b 0 = 1 % p := rfl

/-- Рекурсия остатков: r_{i+1} = (b·r_i) % p.
Для замкнутой формы b^i % p: b·(b^i % p) ≡ b^{i+1} (mod p). -/
theorem r_succ (p b i : ℕ) : r p b (i + 1) = (b * r p b i) % p := by
  dsimp [r]
  rw [pow_succ, Nat.mul_comm (b ^ i) b]
  rw [Nat.mul_mod b (b ^ i % p) p, Nat.mod_mod, ← Nat.mul_mod b (b ^ i) p]

/-- ТОЖДЕСТВО ШАГА ДЕЛЕНИЯ (§2): b·r_i = p·d_i + r_{i+1}, где
d_i = (b·r_i)/p и r_{i+1} = (b·r_i) % p. Это ровно `Nat.div_add_mod`. -/
theorem dig_step (p b i : ℕ) : b * r p b i = p * dig p b i + r p b (i + 1) := by
  dsimp [dig]
  rw [r_succ]
  exact (Nat.div_add_mod (b * r p b i) p).symm

-- ============================================================
-- §3. ЦИКЛИЧНОСТЬ И СДВИГ СУММ
-- ============================================================

/-- ЦИКЛИЧНОСТЬ (§3): при orderOf (b : ZMod p) = p − 1 остаток возвращается:
r_{p−1} = r_0, т.е. b^{p−1} ≡ 1 ≡ b^0 (mod p). -/
theorem r_cycle (p b : ℕ) (hord : orderOf (b : ZMod p) = p - 1) :
    r p b (p - 1) = r p b 0 := by
  have hpw : (b : ZMod p) ^ (p - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod p)
  dsimp [r]
  exact (ZMod.natCast_eq_natCast_iff' (b ^ (p - 1)) 1 p).mp (by push_cast; exact hpw)

/-- Сдвиг суммы по циклу: Σ_{i<p−1} r_{i+1} = Σ_{i<p−1} r_i
(сумма по полному циклу не меняется при сдвиге индекса: r_{p−1} = r_0). -/
theorem sum_r_shift (p b : ℕ) (hp : 1 ≤ p) (hcycle : r p b (p - 1) = r p b 0) :
    (∑ i ∈ Finset.range (p - 1), r p b (i + 1)) = ∑ i ∈ Finset.range (p - 1), r p b i := by
  have hs := Finset.sum_range_succ' (fun k => r p b k) (p - 1)
  have hs2 := Finset.sum_range_succ (fun k => r p b k) (p - 1)
  rw [Nat.sub_add_cancel hp] at hs hs2
  -- hs  : Σ_{k<p} r_k = Σ_{k<p−1} r_{k+1} + r_0
  -- hs2 : Σ_{k<p} r_k = Σ_{k<p−1} r_k + r_{p−1}
  omega

-- ============================================================
-- §4. БИЕКЦИЯ ОСТАТКОВ, СУММА Σr_i И ГЛАВНАЯ ТЕОРЕМА
-- ============================================================

/-- Остаток периода лежит в диапазоне: r_i < p (при 0 < p). -/
theorem r_lt (p b i : ℕ) (hp : 0 < p) : r p b i < p := Nat.mod_lt _ hp

/-- (b : ZMod p) ≠ 0: gcd(b, p) = 1 и p простое ⟹ p ∤ b. -/
theorem b_cast_ne_zero (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (b : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hz
  have hg : p ∣ Nat.gcd b p := Nat.dvd_gcd hdvd (dvd_refl p)
  rw [hcop.gcd_eq_one] at hg
  have hp1 : p = 1 := Nat.dvd_one.mp hg
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- Каст остатка в ZMod p: ((r_i : ℕ) : ZMod p) = (b : ZMod p)^i. -/
theorem r_cast (p b i : ℕ) : ((r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
  dsimp [r]
  rw [ZMod.natCast_mod]
  push_cast
  rfl

/-- Остаток периода ненулевой: r_i ≠ 0 (p ∤ b^i при gcd(b,p)=1, p простом). -/
theorem r_ne_zero (p b i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) : r p b i ≠ 0 := by
  intro h0
  have hz : (b : ZMod p) ^ i = 0 := by
    have h := r_cast p b i
    rw [h0] at h
    simpa using h.symm
  exact (pow_ne_zero i (b_cast_ne_zero p b hcop)) hz

/-- Различные индексы i < j < p−1 дают различные остатки: иначе
b^{j−i} = 1 (сокращаем b^i ≠ 0) и p−1 = orderOf(b) ∣ j−i, что
невозможно при 0 < j−i < p−1. -/
theorem r_inj_lt (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) {i j : ℕ} (hij : i < j) (hj : j < p - 1) :
    r p b i ≠ r p b j := by
  intro heq
  have hcast : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    rw [← r_cast p b i, ← r_cast p b j, heq]
  have hb0 : (b : ZMod p) ≠ 0 := b_cast_ne_zero p b hcop
  have hpw : (b : ZMod p) ^ (j - i) = 1 := by
    have h1 : (b : ZMod p) ^ i * (b : ZMod p) ^ (j - i) = (b : ZMod p) ^ i * 1 := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
      exact hcast.symm
    exact mul_left_cancel₀ (pow_ne_zero i hb0) h1
  have hdvd : p - 1 ∣ j - i := by
    have h := (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpw
    rwa [hord] at h
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hle : p - 1 ≤ j - i := Nat.le_of_dvd hpos hdvd
  have hle' : j - i ≤ j := Nat.sub_le j i
  omega

/-- Инъективность i ↦ r_i на range (p−1). -/
theorem r_injOn (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    Set.InjOn (r p b) ↑(Finset.range (p - 1)) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact r_inj_lt p b hcop hord hlt hj hij
  · exact r_inj_lt p b hcop hord hgt hi hij.symm

/-- БИЕКЦИЯ (§3–§4): образ i ↦ r_i (i < p−1) — это ровно {1, ..., p−1}.
Включение: остатки лежат в [1, p−1]. Равенство кардиналов: инъективность
даёт p−1 различных значений, а |Icc 1 (p−1)| = p−1. -/
theorem image_r_eq (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (Finset.range (p - 1)).image (r p b) = Finset.Icc 1 (p - 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsub : (Finset.range (p - 1)).image (r p b) ⊆ Finset.Icc 1 (p - 1) := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨i, -, rfl⟩ := hm
    rw [Finset.mem_Icc]
    have hlt : r p b i < p := r_lt p b i hp
    have hne : r p b i ≠ 0 := r_ne_zero p b i hcop
    omega
  have hcard : ((Finset.range (p - 1)).image (r p b)).card = p - 1 := by
    rw [Finset.card_image_of_injOn (r_injOn p b hcop hord), Finset.card_range]
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hcard, Nat.card_Icc]
  omega

/-- СУММА ОСТАТКОВ (§3): Σ_{i<p−1} r_i = Σ_{k<p} k — сумма по p−1
различным ненулевым вычетам равна 1 + 2 + ... + (p−1). -/
theorem sum_r_eq_range (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (∑ i ∈ Finset.range (p - 1), r p b i) = ∑ k ∈ Finset.range p, k := by
  have hp1 : 1 ≤ p := by
    have h := (Fact.out : p.Prime).one_lt
    omega
  have hinj := r_injOn p b hcop hord
  have himg := image_r_eq p b hcop hord
  -- (a) Σr_i = Σ_{m ∈ image} m (сумма по образу)
  have h1 : (∑ i ∈ Finset.range (p - 1), r p b i)
      = ∑ m ∈ (Finset.range (p - 1)).image (r p b), m := by
    have h₁ := Finset.sum_image (s := Finset.range (p - 1))
      (f := fun m : ℕ => m) (g := r p b) hinj
    rw [← h₁]
  -- (b) Σ_{m ∈ Icc 1 (p−1)} m = Σ_{i<p−1} (i+1) (сдвиг на 1)
  have h2 : (∑ m ∈ Finset.Icc 1 (p - 1), m)
      = ∑ i ∈ Finset.range (p - 1), (i + 1) := by
    have hIcc : Finset.Icc 1 (p - 1) = (Finset.range (p - 1)).image (fun i => i + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1m, h2m⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    have h₂ := Finset.sum_image (s := Finset.range (p - 1))
      (f := fun m : ℕ => m) (g := fun i => i + 1)
      (by
        intro a _ c _ h
        have h' : a + 1 = c + 1 := h
        omega)
    rw [hIcc, h₂]
  -- (c) Σ_{i<p−1} (i+1) = Σ_{k<p} k (пары i + 1 ↔ k при k = p−1 в конце)
  have h3 : (∑ i ∈ Finset.range (p - 1), (i + 1)) = ∑ k ∈ Finset.range p, k := by
    have hs := Finset.sum_range_succ' (fun k : ℕ => k) (p - 1)
    rw [Nat.sub_add_cancel hp1, add_zero] at hs
    exact hs.symm
  calc (∑ i ∈ Finset.range (p - 1), r p b i)
      = ∑ m ∈ (Finset.range (p - 1)).image (r p b), m := h1
    _ = ∑ m ∈ Finset.Icc 1 (p - 1), m := by rw [himg]
    _ = ∑ i ∈ Finset.range (p - 1), (i + 1) := h2
    _ = ∑ k ∈ Finset.range p, k := h3

/-- Σ_{i<p−1} r_i = p(p−1)/2 (формула Гаусса, sum_range_id). -/
theorem sum_r_eq_half (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (∑ i ∈ Finset.range (p - 1), r p b i) = p * (p - 1) / 2 := by
  rw [sum_r_eq_range p b hcop hord, Finset.sum_range_id]

/-- Удвоенная форма: (Σ r_i)·2 = p(p−1) (без деления на 2 — удобно
для арифметики сравнений). -/
theorem two_mul_sum_r (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (∑ i ∈ Finset.range (p - 1), r p b i) * 2 = p * (p - 1) := by
  rw [sum_r_eq_range p b hcop hord, Finset.sum_range_id_mul_two]

/-- ПРОМЕЖУТОЧНАЯ ЛЕММА (§4, шаг (2)): (b−1)·Σr_i = p·Σd_i.
Суммируем тождество шага b·r_i = p·d_i + r_{i+1}: слева b·Σr_i,
справа p·Σd_i + Σr_{i+1}; цикличность даёт Σr_{i+1} = Σr_i,
после вычитания Σr_i получаем (b−1)·Σr_i = p·Σd_i. -/
theorem sum_dig_mul (p b : ℕ) [Fact p.Prime] (_hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (b - 1) * (∑ i ∈ Finset.range (p - 1), r p b i)
      = p * (∑ i ∈ Finset.range (p - 1), dig p b i) := by
  have hp1 : 1 ≤ p := by
    have h := (Fact.out : p.Prime).one_lt
    omega
  have hshift : (∑ i ∈ Finset.range (p - 1), r p b (i + 1))
      = ∑ i ∈ Finset.range (p - 1), r p b i :=
    sum_r_shift p b hp1 (r_cycle p b hord)
  have hmain : b * (∑ i ∈ Finset.range (p - 1), r p b i)
      = p * (∑ i ∈ Finset.range (p - 1), dig p b i)
        + ∑ i ∈ Finset.range (p - 1), r p b i := by
    calc b * (∑ i ∈ Finset.range (p - 1), r p b i)
        = ∑ i ∈ Finset.range (p - 1), b * r p b i :=
          Finset.mul_sum (Finset.range (p - 1)) (r p b) b
      _ = ∑ i ∈ Finset.range (p - 1), (p * dig p b i + r p b (i + 1)) :=
          Finset.sum_congr rfl (fun i _ => dig_step p b i)
      _ = (∑ i ∈ Finset.range (p - 1), p * dig p b i)
            + ∑ i ∈ Finset.range (p - 1), r p b (i + 1) := Finset.sum_add_distrib
      _ = p * (∑ i ∈ Finset.range (p - 1), dig p b i)
            + ∑ i ∈ Finset.range (p - 1), r p b (i + 1) := by
          rw [Finset.mul_sum]
      _ = p * (∑ i ∈ Finset.range (p - 1), dig p b i)
            + ∑ i ∈ Finset.range (p - 1), r p b i := by rw [hshift]
  have hsub : b * (∑ i ∈ Finset.range (p - 1), r p b i)
      - (∑ i ∈ Finset.range (p - 1), r p b i)
      = p * (∑ i ∈ Finset.range (p - 1), dig p b i) := by omega
  rw [Nat.sub_mul, one_mul]
  exact hsub

/-- ГЛАВНАЯ ТЕОРЕМА (§4): сумма цифр полного периода 1/p в базе b
равна (b−1)(p−1)/2 — в форме без деления:
(Σ d_i)·2 = (b−1)(p−1). Гипотезы: p простое, gcd(b,p)=1,
orderOf (b : ZMod p) = p−1 (полный рептенд, b — примитивный корень). -/
theorem sum_digits_full (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (∑ i ∈ Finset.range (p - 1), dig p b i) * 2 = (b - 1) * (p - 1) := by
  have hmul := sum_dig_mul p b hcop hord
  have hsum := two_mul_sum_r p b hcop hord
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).pos.ne'
  apply mul_left_cancel₀ hp0
  calc p * ((∑ i ∈ Finset.range (p - 1), dig p b i) * 2)
      = (p * (∑ i ∈ Finset.range (p - 1), dig p b i)) * 2 := by ring
    _ = ((b - 1) * (∑ i ∈ Finset.range (p - 1), r p b i)) * 2 := by rw [← hmul]
    _ = (b - 1) * ((∑ i ∈ Finset.range (p - 1), r p b i) * 2) := by ring
    _ = (b - 1) * (p * (p - 1)) := by rw [hsum]
    _ = p * ((b - 1) * (p - 1)) := by ring

-- ============================================================
-- §5. СЛЕДСТВИЕ ДЛЯ b = 2: СУММА БИТОВ
-- ============================================================

/-- При orderOf (2 : ZMod p) = p − 1 выполнено gcd(2, p) = 1
(случай p = 2 отсекается: orderOf (0 : ZMod 2) = 0 ≠ 1). -/
theorem coprime_two_of_order (p : ℕ) [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = p - 1) : Nat.Coprime 2 p := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with hp2 | hodd
  · subst hp2
    have hzero : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [hzero] at hord
    have h0 : orderOf (0 : ZMod 2) = 0 := orderOf_eq_zero_iff_eq_zero.mpr rfl
    rw [h0] at hord
    omega
  · exact (Nat.odd_iff.mpr hodd).coprime_two_right.symm

/-- Следствие (§5) для b = 2: (Σ битов)·2 = p − 1. -/
theorem sum_digits_two_mul (p : ℕ) [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = p - 1) :
    (∑ i ∈ Finset.range (p - 1), dig p 2 i) * 2 = p - 1 := by
  have hcop := coprime_two_of_order p hord
  have h := sum_digits_full p 2 hcop hord
  simpa using h

/-- Следствие (§5) для b = 2, делённая форма: при 2 ∣ p − 1 сумма
битов полного периода 1/p равна (p−1)/2. -/
theorem sum_digits_two_eq_half (p : ℕ) [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = p - 1) (h2 : 2 ∣ p - 1) :
    (∑ i ∈ Finset.range (p - 1), dig p 2 i) = (p - 1) / 2 := by
  have hmul := sum_digits_two_mul p hord
  have hd : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2
  have h : (∑ i ∈ Finset.range (p - 1), dig p 2 i) * 2 = ((p - 1) / 2) * 2 := by
    rw [hmul, Nat.mul_comm ((p - 1) / 2) 2]
    exact hd.symm
  exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) h

-- ============================================================
-- §6. СВИДЕТЕЛИ (прямое вычисление конечных сумм)
-- ============================================================

/-- Свидетель: p = 7, b = 10 (1/7 = 0.(142857), цифры 1,4,2,8,5,7;
сумма 27 = (10−1)(7−1)/2). -/
theorem witness_p7_b10 : (∑ i ∈ Finset.range 6, dig 7 10 i) = 27 := by decide

/-- Свидетель: p = 11, b = 2 (период 0001011101₂, сумма битов 5 = (11−1)/2). -/
theorem witness_p11_b2 : (∑ i ∈ Finset.range 10, dig 11 2 i) = 5 := by decide

/-- Свидетель: p = 13, b = 2 (период 000100111011₂, сумма битов 6 = (13−1)/2). -/
theorem witness_p13_b2 : (∑ i ∈ Finset.range 12, dig 13 2 i) = 6 := by decide

/-- Сводный свидетель §6: все три контрольных значения. -/
theorem witnesses :
    (∑ i ∈ Finset.range 6, dig 7 10 i) = 27
      ∧ (∑ i ∈ Finset.range 10, dig 11 2 i) = 5
      ∧ (∑ i ∈ Finset.range 12, dig 13 2 i) = 6 :=
  ⟨witness_p7_b10, witness_p11_b2, witness_p13_b2⟩

end BinaryBasic
