import Mathlib

-- ============================================================
-- cyclic_shift_number.lean — ТЕОРЕМА 2: УМНОЖЕНИЕ ЦИКЛИЧЕСКОГО ЧИСЛА
-- НА СТЕПЕНЬ БАЗЫ = ЦИКЛИЧЕСКИЙ СДВИГ ЦИФР (задача C6 пула, машина M1)
--
-- МАТЕМАТИКА: для full-reptend p (T := p−1 = ord_p(b)) циклическое число
-- C = (b^T − 1)/p = Σ_{i<T} d_i·b^{T−1−i}, где d_i — цифры периода 1/p
-- (d_i = ⌊b·r_i/p⌋, r_i = b^i % p). Тогда
--     (C·b^s) % (b^T − 1) = csn_shift p b s % (b^T − 1),
-- где csn_shift p b s — ЦИКЛИЧЕСКИЙ СДВИГ ЦИФР на s позиций ВЛЕВО:
-- цифра на позиции j (вес b^{(p−1)−1−j}) равна d_{(j+s) % T}.
--
-- ПРОВЕРКА НАПРАВЛЕНИЯ СДВИГА: 1/7 = 0.142857 (b=10, p=7, T=6),
-- C = 142857, C·10 % (10^6−1) = 428571 = сдвиг влево на 1
-- (цифра j есть d_{(j+1)%6}). Поэтому в csn_shift индекс цифры
-- (j + s) % (p−1) (ЗНАК ПЛЮС). Черновик ТЗ содержал (j+T−s')%T, что отвечает
-- сдвигу ВПРАВО и НЕ равно (C·b^s)%R (численно: 428571 ≠ 714285).
--
-- ДОКАЗАТЕЛЬСТВО (csn_main) проводится в ZMod R, R := b^T − 1:
-- при 1 ≤ b имеем (b : ZMod R)^T = 1 (csn_zmod_pow_T), поэтому показатель
-- можно редуцировать по модулю T (csn_pow_mod), и остаётся чистое
-- комбинаторное тождество переиндексации: отображение
-- i ↦ (T−1−i+s)%T инволютивно на range T (csn_f_invol), и потому
-- Σ_i d_i·X^{(T−1−i+s)%T} = Σ_j d_{(j+s)%T}·X^{T−1−j} (csn_shift_sum:
-- sum_bij + реверс индекса Finset.sum_range_reflect).
--
-- САМОДОСТАТОЧНОСТЬ: import Mathlib; namespace CyclicShiftNumber; префикс csn_.
-- Определение цифр — копия OrbitShift.os_d p b 1 i (orbit_shift.lean);
-- приём переиндексации — адаптация XAltNumerator.xn_cyclic_reindex
-- (x_alt_numerator.lean). Доказательства полные, без заглушек.
-- ============================================================

noncomputable section

open scoped BigOperators

namespace CyclicShiftNumber

-- локальные инстансы (Fact) внутри доказательств — намеренно
set_option linter.style.haveILetI false

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Цифры периода 1/p в базе b: d_i = (b·(b^i % p))/p (⌊b·r_i/p⌋, r_i = b^i % p).
[копия OrbitShift.os_d p b 1 i из orbit_shift.lean, rc=0] -/
def csn_d (p b i : ℕ) : ℕ := (b * (b ^ i % p)) / p

/-- Циклическое число: C = Σ_{i<p−1} d_i·b^{(p−1)−1−i} (цифры старшим разрядом
вперёд; при full-reptend C = (b^{p−1}−1)/p). -/
def csn_C (p b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (p - 1), csn_d p b i * b ^ ((p - 1) - 1 - i)

/-- Циклический сдвиг ЦИФР csn_C на s позиций ВЛЕВО: цифра на позиции j
(вес b^{(p−1)−1−j}) равна d_{(j+s) % (p−1)}. ЗНАК ПЛЮС — см. шапку файла. -/
def csn_shift (p b s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (p - 1),
    csn_d p b ((j + s) % (p - 1)) * b ^ ((p - 1) - 1 - j)

-- ============================================================
-- §2. МОДУЛЯРНЫЕ МОСТЫ (в ZMod R, R := b^T − 1, при 1 ≤ b: b^T = 1)
-- ============================================================

/-- Каст остатка: ((a % R : ℕ) : ZMod R) = (a : ZMod R).
[копия XAltNumerator.xn_zmod_mod_natCast из x_alt_numerator.lean, rc=0] -/
lemma csn_zmod_mod_natCast (R a : ℕ) : ((a % R : ℕ) : ZMod R) = (a : ZMod R) := by
  exact (ZMod.natCast_eq_natCast_iff (a % R) a R).mpr (Nat.mod_mod a R)

/-- (R+1) % R = 1 % R для любого R (в Nat; частный случай Nat.ModEq). -/
lemma csn_succ_mod (R : ℕ) : (R + 1) % R = 1 % R := by
  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

/-- Редукция показателя в моноиде: если X^T = 1, то X^k = X^{k % T}
(k = T·(k/T) + k%T по div_add_mod; (X^T)^(k/T) = 1). -/
lemma csn_pow_mod {M : Type} [Monoid M] (T k : ℕ) (X : M) (hXT : X ^ T = 1) :
    X ^ k = X ^ (k % T) := by
  have hk : k = T * (k / T) + k % T := (Nat.div_add_mod k T).symm
  have h1 : X ^ (T * (k / T)) = (X ^ T) ^ (k / T) := by rw [pow_mul]
  calc
    X ^ k = X ^ (T * (k / T) + k % T) := congrArg (fun e : ℕ => X ^ e) hk
    _ = X ^ (T * (k / T)) * X ^ (k % T) := by rw [pow_add]
    _ = (X ^ T) ^ (k / T) * X ^ (k % T) := by rw [h1]
    _ = X ^ (k % T) := by rw [hXT]; simp

/-- База имеет период T в кольце ZMod (b^T − 1): (b : ZMod (b^T − 1))^T = 1
(при 1 ≤ b: b^T = (b^T−1)+1, а (R+1)%R = 1%R ≡ 1). -/
lemma csn_zmod_pow_T (b T : ℕ) (hb : 1 ≤ b) :
    (b : ZMod (b ^ T - 1)) ^ T = 1 := by
  have hbT1 : 1 ≤ b ^ T := by
    have hb0 : 0 < b := by omega
    have hp : 0 < b ^ T := Nat.pow_pos hb0
    exact Nat.succ_le_of_lt hp
  have hdec : b ^ T = (b ^ T - 1) + 1 := by omega
  have hpow : (b ^ T) % (b ^ T - 1) = 1 % (b ^ T - 1) := by
    calc
      (b ^ T) % (b ^ T - 1) = ((b ^ T - 1) + 1) % (b ^ T - 1) :=
        congrArg (fun x : ℕ => x % (b ^ T - 1)) hdec
      _ = 1 % (b ^ T - 1) := csn_succ_mod (b ^ T - 1)
  calc
    (b : ZMod (b ^ T - 1)) ^ T = ((b ^ T : ℕ) : ZMod (b ^ T - 1)) := by
      rw [← Nat.cast_pow]
    _ = ((b ^ T % (b ^ T - 1) : ℕ) : ZMod (b ^ T - 1)) := by
      exact (ZMod.natCast_eq_natCast_iff (b ^ T) (b ^ T % (b ^ T - 1)) (b ^ T - 1)).mpr
        (Nat.mod_mod (b ^ T) (b ^ T - 1)).symm
    _ = ((1 % (b ^ T - 1) : ℕ) : ZMod (b ^ T - 1)) := by rw [hpow]
    _ = (1 : ZMod (b ^ T - 1)) := by
      simpa using (ZMod.natCast_eq_natCast_iff (1 % (b ^ T - 1)) 1 (b ^ T - 1)).mpr
        (Nat.mod_mod 1 (b ^ T - 1))

-- ============================================================
-- §3. ИНВОЛЮТИВНОСТЬ СДВИГА: f(f(i)) = i для f(i) = (T−1−i+s)%T
--     (на [0, T); из этого следует биективность f на range T)
-- ============================================================

/-- ЯДРО переиндексации: для 0 < T и i < T:
(T−1−((T−1−i+s)%T)+s)%T = i. Доказательство: пишем (T−1−i+s) = T·q + e
(div_add_mod), тогда T−1+s = T·q+e+i, откуда (T−1−e+s)%T = (T·q+i)%T = i. -/
lemma csn_f_invol (T s : ℕ) {i : ℕ} (hT : 0 < T) (hi : i < T) :
    ((T - 1 - ((T - 1 - i + s) % T) + s) % T) = i := by
  set A := T - 1 - i + s
  have hlt : A % T < T := Nat.mod_lt A hT
  have hA2 : A + i = T - 1 + s := by
    dsimp [A]
    omega
  have hdiv2 : A = T * (A / T) + A % T := (Nat.div_add_mod A T).symm
  have hsum2 : T * (A / T) + A % T + i = T - 1 + s := by
    calc
      T * (A / T) + A % T + i = A + i := by rw [← hdiv2]
      _ = T - 1 + s := hA2
  have hsub : T - 1 - A % T + s = (T - 1 + s) - A % T := by
    omega
  calc
    (T - 1 - A % T + s) % T = ((T - 1 + s) - A % T) % T := by rw [hsub]
    _ = (T * (A / T) + A % T + i - A % T) % T := by rw [hsum2]
    _ = (T * (A / T) + i) % T := by
      congr 1
      have hx : T * (A / T) + A % T + i = (T * (A / T) + i) + A % T := by omega
      rw [hx]
      exact Nat.add_sub_cancel (T * (A / T) + i) (A % T)
    _ = i := by
      rw [Nat.add_mod]
      have hq : (T * (A / T)) % T = 0 := by
        rw [Nat.mul_mod]
        simp [Nat.mod_self]
      rw [hq, zero_add]
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hi]

-- ============================================================
-- §4. ПЕРЕИНДЕКСАЦИЯ СУММ (в любом аддитивном моноиде — здесь ZMod R)
-- ============================================================

/-- Шаг 1: замена переменной i ↦ f(i) = (T−1−i+s)%T (биекция range T,
инволютивность по csn_f_invol): Σ_i D_i·X^{f(i)} = Σ_j D_{f(j)}·X^j. -/
lemma csn_sum_f_step (T s : ℕ) (hT : 0 < T) {R : ℕ} (D : ℕ → ZMod R) (X : ZMod R) :
    (∑ i ∈ Finset.range T, D i * X ^ ((T - 1 - i + s) % T))
      = ∑ j ∈ Finset.range T, D ((T - 1 - j + s) % T) * X ^ j := by
  classical
  exact Finset.sum_bij (s := Finset.range T) (t := Finset.range T)
    (f := fun i : ℕ => D i * X ^ ((T - 1 - i + s) % T))
    (g := fun j : ℕ => D ((T - 1 - j + s) % T) * X ^ j)
    (fun a ha => (T - 1 - a + s) % T)
    (by
      intro a ha
      exact Finset.mem_range.mpr (Nat.mod_lt (T - 1 - a + s) hT))
    (by
      intro a ha b hb h
      have ha1 : a < T := Finset.mem_range.mp ha
      have hb1 : b < T := Finset.mem_range.mp hb
      calc
        a = (T - 1 - ((T - 1 - a + s) % T) + s) % T := (csn_f_invol T s hT ha1).symm
        _ = (T - 1 - ((T - 1 - b + s) % T) + s) % T :=
              congrArg (fun e : ℕ => (T - 1 - e + s) % T) h
        _ = b := csn_f_invol T s hT hb1)
    (by
      intro b hb
      have hb1 : b < T := Finset.mem_range.mp hb
      refine ⟨(T - 1 - b + s) % T,
        Finset.mem_range.mpr (Nat.mod_lt (T - 1 - b + s) hT), ?_⟩
      exact csn_f_invol T s hT hb1)
    (by
      intro a ha
      have ha1 : a < T := Finset.mem_range.mp ha
      rw [csn_f_invol T s hT ha1])

/-- ГЛАВНАЯ ПЕРЕИНДЕКСАЦИЯ: Σ_i D_i·X^{(T−1−i+s)%T}
= Σ_j D_{(j+s)%T}·X^{T−1−j} — «умножение на X^s переставляет показатели».
Шаги: замена i ↦ f(i) (csn_sum_f_step), затем реверс j ↦ T−1−j
(Finset.sum_range_reflect) и упрощение f(T−1−j) = (j+s)%T. -/
lemma csn_shift_sum (T s : ℕ) (hT : 0 < T) {R : ℕ} (D : ℕ → ZMod R) (X : ZMod R) :
    (∑ i ∈ Finset.range T, D i * X ^ ((T - 1 - i + s) % T))
      = ∑ j ∈ Finset.range T, D ((j + s) % T) * X ^ (T - 1 - j) := by
  calc
    (∑ i ∈ Finset.range T, D i * X ^ ((T - 1 - i + s) % T))
        = ∑ j ∈ Finset.range T, D ((T - 1 - j + s) % T) * X ^ j :=
          csn_sum_f_step T s hT D X
    _ = ∑ j ∈ Finset.range T, D ((T - 1 - (T - 1 - j) + s) % T) * X ^ (T - 1 - j) := by
          exact (Finset.sum_range_reflect
            (fun j : ℕ => D ((T - 1 - j + s) % T) * X ^ j) T).symm
    _ = ∑ j ∈ Finset.range T, D ((j + s) % T) * X ^ (T - 1 - j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjT : j < T := Finset.mem_range.mp hj
          have hjj : j ≤ T - 1 := by omega
          have hss : T - 1 - (T - 1 - j) = j := by omega
          rw [hss]

-- ============================================================
-- §5. ГЛАВНАЯ ТЕОРЕМА (ТЕОРЕМА 2)
-- ============================================================

/-- ТЕОРЕМА 2 (csn_main): для full-reptend p (порядок b по модулю p равен
T = p−1) умножение циклического числа C = csn_C p b на b^s и взятие остатка
по модулю R = b^T − 1 даёт циклический сдвиг цифр csn_shift p b s:
    (C·b^s) % R = csn_shift p b s % R.
Доказательство: равенство в ZMod R (там X^T = 1, csn_zmod_pow_T);
разворачиваем C·X^s в сумму, редуцируем показатели (csn_pow_mod),
переиндексируем (csn_shift_sum) и сворачиваем обратно в csn_shift;
в конце переносим равенство из ZMod R в ℕ через natCast_eq_natCast_iff. -/
theorem csn_main (p b s : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) (hpb : 2 ≤ p) :
    (csn_C p b * b ^ s) % (b ^ (p - 1) - 1) = csn_shift p b s % (b ^ (p - 1) - 1) := by
  let T := p - 1
  let R := b ^ T - 1
  have hT : 0 < T := by
    dsimp [T]
    omega
  have hb1 : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    have hpow : (b : ZMod p) ^ (p - 1) = 1 := by
      simpa [hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
    rw [hb0] at hpow
    simp at hpow
    have hp1 : 0 < p - 1 := by omega
    rw [zero_pow (ne_of_gt hp1)] at hpow
    haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) hpow.symm
  have hz : ((csn_C p b * b ^ s : ℕ) : ZMod R) = (csn_shift p b s : ZMod R) := by
    have hXT : (b : ZMod R) ^ T = 1 := by
      dsimp [R]
      exact csn_zmod_pow_T b T hb1
    have hmod : ∀ k : ℕ, (b : ZMod R) ^ k = (b : ZMod R) ^ (k % T) :=
      fun k => csn_pow_mod T k (b : ZMod R) hXT
    have hC : (csn_C p b : ZMod R)
        = ∑ i ∈ Finset.range T, (csn_d p b i : ZMod R) * (b : ZMod R) ^ (T - 1 - i) := by
      unfold csn_C
      rw [Nat.cast_sum]
      simp [Nat.cast_mul, Nat.cast_pow, T]
    have hS : (csn_shift p b s : ZMod R)
        = ∑ j ∈ Finset.range T,
            (csn_d p b ((j + s) % T) : ZMod R) * (b : ZMod R) ^ (T - 1 - j) := by
      unfold csn_shift
      rw [Nat.cast_sum]
      simp [Nat.cast_mul, Nat.cast_pow, T]
    calc
      ((csn_C p b * b ^ s : ℕ) : ZMod R)
          = (csn_C p b : ZMod R) * (b : ZMod R) ^ s := by
            rw [Nat.cast_mul, Nat.cast_pow]
      _ = (∑ i ∈ Finset.range T, (csn_d p b i : ZMod R) * (b : ZMod R) ^ (T - 1 - i))
            * (b : ZMod R) ^ s := by rw [hC]
      _ = ∑ i ∈ Finset.range T,
            ((csn_d p b i : ZMod R) * (b : ZMod R) ^ (T - 1 - i)) * (b : ZMod R) ^ s := by
            rw [Finset.sum_mul]
      _ = ∑ i ∈ Finset.range T,
            (csn_d p b i : ZMod R) * ((b : ZMod R) ^ (T - 1 - i) * (b : ZMod R) ^ s) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [mul_assoc]
      _ = ∑ i ∈ Finset.range T,
            (csn_d p b i : ZMod R) * (b : ZMod R) ^ (T - 1 - i + s) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← pow_add]
      _ = ∑ i ∈ Finset.range T,
            (csn_d p b i : ZMod R) * (b : ZMod R) ^ ((T - 1 - i + s) % T) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hmod (T - 1 - i + s)]
      _ = ∑ j ∈ Finset.range T,
            (csn_d p b ((j + s) % T) : ZMod R) * (b : ZMod R) ^ (T - 1 - j) :=
            csn_shift_sum T s hT (fun i => (csn_d p b i : ZMod R)) (b : ZMod R)
      _ = (csn_shift p b s : ZMod R) := hS.symm
  exact (ZMod.natCast_eq_natCast_iff (csn_C p b * b ^ s) (csn_shift p b s) R).mp hz

-- ============================================================
-- §6. ТЕОРЕМА 1: C·p = b^{p−1} − 1 (телескоп длинного деления)
-- ============================================================

/-- Остатки длинного деления 1/p: r_i = b^i % p (r_0 = 1; при full-reptend
r_T = 1, T = p−1). Цифра d_i = (b·r_i)/p = csn_d p b i. -/
def csn_r (p b i : ℕ) : ℕ := b ^ i % p

/-- Шаг остатков: (b·r_i)%p = r_{i+1}. Доказательство:
(b·(b^i%p))%p = ((b%p)·(b^i%p))%p = (b·b^i)%p = b^(i+1)%p (Nat.mul_mod +
Nat.mod_mod + pow_succ'). -/
lemma csn_rest_step (p b i : ℕ) : (b * csn_r p b i) % p = csn_r p b (i + 1) := by
  unfold csn_r
  calc
    (b * (b ^ i % p)) % p = ((b % p) * ((b ^ i % p) % p)) % p := by rw [Nat.mul_mod]
    _ = ((b % p) * (b ^ i % p)) % p := by rw [Nat.mod_mod]
    _ = (b * b ^ i) % p := by rw [← Nat.mul_mod]
    _ = b ^ (i + 1) % p := by rw [pow_succ']

/-- ДЛИННОЕ ДЕЛЕНИЕ: b·r_i = d_i·p + r_{i+1} для всех i (без гипотез).
[копия OrbitExpansion.oe_longdiv из orbit_expansion.lean: Nat.div_add_mod +
шаг остатков csn_rest_step; d_i = (b·r_i)/p = csn_d p b i] -/
lemma csn_longdiv (p b i : ℕ) :
    csn_d p b i * p + csn_r p b (i + 1) = b * csn_r p b i := by
  have hd := Nat.div_add_mod (b * csn_r p b i) p
  rw [csn_rest_step p b i] at hd
  simpa [csn_d, csn_r, Nat.mul_comm] using hd

-- ============================================================
-- §7. ТЕЛЕСКОП СУММ (в ℤ)
-- ============================================================

/-- Базовый телескоп: Σ_{i<T} (f i − f (i+1)) = f 0 − f T.
[копия OrbitExpansion.oe_tele из orbit_expansion.lean, rc=0] -/
theorem csn_tele (f : ℕ → ℤ) (T : ℕ) :
    (∑ i ∈ Finset.range T, (f i - f (i + 1))) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      ring

/-- Телескоп с весами: Σ_{i<T} (b·r_i − r_{i+1})·b^{T−1−i} = b^T·r_0 − r_T.
(почленно (b·r_i − r_{i+1})·b^{T−1−i} = r_i·b^{T−i} − r_{i+1}·b^{T−(i+1)} =
x_i − x_{i+1} при x_k = r_k·b^{T−k}, затем csn_tele).
[копия OrbitExpansion.oe_tele_weights из orbit_expansion.lean, rc=0] -/
theorem csn_tele_weights (b : ℤ) (r : ℕ → ℤ) (T : ℕ) :
    (∑ i ∈ Finset.range T, (b * r i - r (i + 1)) * b ^ (T - 1 - i))
      = b ^ T * r 0 - r T := by
  have hpair : ∀ i, i < T → (b * r i - r (i + 1)) * b ^ (T - 1 - i)
      = r i * b ^ (T - i) - r (i + 1) * b ^ (T - (i + 1)) := by
    intro i hi
    have hpow1 : b * b ^ (T - 1 - i) = b ^ (T - i) := by
      rw [← pow_succ']
      congr 1
      omega
    have hpow2 : b ^ (T - (i + 1)) = b ^ (T - 1 - i) := by
      congr 1
      omega
    calc
      (b * r i - r (i + 1)) * b ^ (T - 1 - i)
          = b * r i * b ^ (T - 1 - i) - r (i + 1) * b ^ (T - 1 - i) := by ring
      _ = r i * (b * b ^ (T - 1 - i)) - r (i + 1) * b ^ (T - (i + 1)) := by
          rw [hpow2]
          ring
      _ = r i * b ^ (T - i) - r (i + 1) * b ^ (T - (i + 1)) := by rw [hpow1]
  calc
    (∑ i ∈ Finset.range T, (b * r i - r (i + 1)) * b ^ (T - 1 - i))
        = ∑ i ∈ Finset.range T, (r i * b ^ (T - i) - r (i + 1) * b ^ (T - (i + 1))) := by
            exact Finset.sum_congr rfl (fun i hi => hpair i (Finset.mem_range.mp hi))
    _ = r 0 * b ^ (T - 0) - r T * b ^ (T - T) := by
            simpa using (csn_tele (fun k : ℕ => r k * b ^ (T - k)) T)
    _ = b ^ T * r 0 - r T := by
        have hT0 : T - 0 = T := by omega
        have hTT : T - T = 0 := by omega
        rw [hT0, hTT]
        simp
        ring

-- ============================================================
-- §8. ZMod-МОСТЫ: порядок b ⟹ b^T ≡ 1 (mod p) ⟹ b^T % p = 1
-- ============================================================

/-- b^T = 1 для элемента b порядка T (в ZMod p): из pow_orderOf_eq_one.
[копия OrbitClasses.oc_pow_order_eq_one из orbit_classes.lean, rc=0] -/
theorem csn_pow_order_eq_one (p b : ℕ) {T : ℕ} (hT : orderOf (b : ZMod p) = T) :
    (b : ZMod p) ^ T = 1 := by
  simpa [hT] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- Порядок переходит в ℕ: T = orderOf (b : ZMod p) ⟹ b^T % p = 1
(в ZMod p: (b^T : ℕ) = (b : ZMod p)^T = 1, откуда b^T ≡ 1 [MOD p]).
[копия OrbitClasses.oc_bpow_mod_one из orbit_classes.lean, rc=0] -/
theorem csn_bpow_mod_one (p b : ℕ) [Fact p.Prime] {T : ℕ}
    (hT : orderOf (b : ZMod p) = T) : b ^ T % p = 1 := by
  have hpow : (b : ZMod p) ^ T = ((1 : ℕ) : ZMod p) := by
    simpa using (csn_pow_order_eq_one p b hT)
  have hnat : ((b ^ T : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    exact (Nat.cast_pow b T).trans hpow
  have h1p : 1 < p := (Fact.out : p.Prime).one_lt
  have hme : b ^ T % p = 1 % p := (ZMod.natCast_eq_natCast_iff' (b ^ T) 1 p).mp hnat
  rwa [Nat.mod_eq_of_lt h1p] at hme

/-- r_0 = 1: (b^0)%p = 1 (p простое, 1 < p). -/
theorem csn_r_zero (p b : ℕ) [Fact p.Prime] : csn_r p b 0 = 1 := by
  unfold csn_r
  rw [pow_zero, Nat.mod_eq_of_lt (Nat.Prime.one_lt (Fact.out : p.Prime))]

/-- r_T = 1 (T = p−1): b^{p−1} ≡ 1 (mod p) из orderOf (b : ZMod p) = p−1
(csn_bpow_mod_one, копия oc_bpow_mod_one из orbit_classes.lean). -/
theorem csn_r_T (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) : csn_r p b (p - 1) = 1 := by
  unfold csn_r
  exact csn_bpow_mod_one p b hord

-- ============================================================
-- §9. ГЛАВНОЕ ТЕЛЕСКОПИРОВАНИЕ (ТЕОРЕМА 1)
-- ============================================================

/-- ТЕОРЕМА 1 (csn_C_mul_p): для full-reptend p (порядок b по модулю p равен
T = p−1) циклическое число C = csn_C p b удовлетворяет
    C·p = b^{p−1} − 1,
т.е. C = (b^{p−1} − 1)/p. Доказательство — телескоп в ℤ (как
OrbitExpansion.oe_period_num_int из orbit_expansion.lean при n = 1):
из длинного деления p·d_i = b·r_i − r_{i+1} (csn_longdiv) и тождества
Σ (b·r_i − r_{i+1})·b^{T−1−i} = b^T·r_0 − r_T (csn_tele_weights); края:
r_0 = 1 (csn_r_zero), r_T = 1 (csn_r_T: b^{p−1} ≡ 1 (mod p) из
orderOf = p−1, csn_bpow_mod_one). В конце ℤ-равенство переносится в ℕ:
C·p + 1 = b^{p−1} ⟹ C·p = b^{p−1} − 1. -/
theorem csn_C_mul_p (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) :
    csn_C p b * p = b ^ (p - 1) - 1 := by
  have hz : ((csn_C p b * p : ℕ) : ℤ) = (b : ℤ) ^ (p - 1) - 1 := by
    calc
      ((csn_C p b * p : ℕ) : ℤ)
          = ((csn_C p b : ℕ) : ℤ) * (p : ℤ) := by rw [Nat.cast_mul]
      _ = (∑ i ∈ Finset.range (p - 1),
              (csn_d p b i : ℤ) * (b : ℤ) ^ ((p - 1) - 1 - i)) * (p : ℤ) := by
            unfold csn_C
            rw [Nat.cast_sum]
            simp [Nat.cast_mul, Nat.cast_pow]
      _ = ∑ i ∈ Finset.range (p - 1),
            ((csn_d p b i : ℤ) * (b : ℤ) ^ ((p - 1) - 1 - i)) * (p : ℤ) := by
            rw [Finset.sum_mul]
      _ = ∑ i ∈ Finset.range (p - 1),
            ((csn_d p b i : ℤ) * (p : ℤ)) * (b : ℤ) ^ ((p - 1) - 1 - i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i ∈ Finset.range (p - 1),
            ((b : ℤ) * (csn_r p b i : ℤ) - (csn_r p b (i + 1) : ℤ))
              * (b : ℤ) ^ ((p - 1) - 1 - i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hz' : (csn_d p b i : ℤ) * (p : ℤ)
                = (b : ℤ) * (csn_r p b i : ℤ) - (csn_r p b (i + 1) : ℤ) := by
              have hc := congrArg (fun x : ℕ => (x : ℤ)) (csn_longdiv p b i)
              push_cast at hc
              omega
            rw [hz']
      _ = (b : ℤ) ^ (p - 1) * (csn_r p b 0 : ℤ) - (csn_r p b (p - 1) : ℤ) := by
            exact csn_tele_weights (b : ℤ) (fun k : ℕ => (csn_r p b k : ℤ)) (p - 1)
      _ = (b : ℤ) ^ (p - 1) * (1 : ℤ) - (1 : ℤ) := by
            have hr0 : (csn_r p b 0 : ℤ) = (1 : ℤ) := by
              simp [csn_r_zero p b]
            have hrT : (csn_r p b (p - 1) : ℤ) = (1 : ℤ) := by
              simp [csn_r_T p b hord]
            rw [hr0, hrT]
      _ = (b : ℤ) ^ (p - 1) - 1 := by ring
  have hz1 : ((csn_C p b * p + 1 : ℕ) : ℤ) = ((b ^ (p - 1) : ℕ) : ℤ) := by
    calc
      ((csn_C p b * p + 1 : ℕ) : ℤ) = ((csn_C p b * p : ℕ) : ℤ) + (1 : ℤ) := by
            simp
      _ = (b : ℤ) ^ (p - 1) - 1 + 1 := by rw [hz]
      _ = (b : ℤ) ^ (p - 1) := by ring
      _ = ((b ^ (p - 1) : ℕ) : ℤ) := by rw [Nat.cast_pow]
  have hn : csn_C p b * p + 1 = b ^ (p - 1) := by
    exact Nat.cast_injective hz1
  omega

end CyclicShiftNumber
