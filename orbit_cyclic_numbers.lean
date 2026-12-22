import Mathlib

open scoped BigOperators

-- ============================================================
-- orbit_cyclic_numbers.lean — ОРБИТАЛЬНЫЕ ЦИКЛИЧЕСКИЕ ЧИСЛА
-- (Блок C, задача C6; theorems.md §II «Циклические числа: умножение на n»,
--  Теоремы 1–3; cyclic_numbers.md §2, §5)
--
-- МАТЕМАТИКА (обозначения theorems.md): P — простое (k-й рептенд),
-- b — база (b ≥ 2), T — период (T ≥ 1), R = b^T − 1 — репьюнит,
-- C₁ = R/P — главное циклическое число (T-значное; C₁·P = R при P ∣ R),
-- C_j = C₁·n_j — орбитальные циклические числа (n_j — минимальный
-- числитель орбиты j, 1 ≤ n_j < P; C_j < R — T-значное).
-- Цифры слева направо: d 0, …, d (T−1): C₁ = Σ_{i<T} d i·b^(T−1−i).
--
-- ДОКАЗЫВАЕМ (чистая модулярная арифметика в ℕ; без аксиом-заглушек; rc = 0):
--   (1) ЦЕЛЬ: умножение C₁ на b по модулю b^T−1 = циклический сдвиг
--       цифр влево на 1: (C₁·b) mod R имеет цифры (d₁ … d_{T−1} d₀)
--       — ocn_C1_mul_b_digits (общее: ocn_shift_digits_one;
--       div/mod-форма сдвига: ocn_mul_b_shift);
--   (2) ЦЕЛЬ: при n ≡ b^s (mod P): (C₁·n) mod R = (C₁·b^s) mod R,
--       а (C₁·b^s) mod R = сдвиг цифр C₁ на s влево — ocn_n_shift_pow,
--       ocn_shift_digits_pow, ocn_mul_n_digits;
--   (3) ЦЕЛЬ: C₁·n mod R = сдвиг на s числа C_j = C₁·n_j
--       ⟺ n % P = (n_j·b^s) % P (n в орбите j), с фиксированным s —
--       ocn_shift_iff_orbit (доказаны ОБА направления), через C_j —
--       ocn_orbit_iff_shift_Cj, ∃-форма «n ∈ орбита j» —
--       ocn_shift_some_iff_mem_orbit.
--
-- ВАЖНО (о гипотезе полноты периода, ср. theorems.md Теорема 3):
-- направления (2), (3⟸) и (3⟹) НЕ требуют полноты периода: они сводятся
-- к «раздвижке» C₁·n = (n/P)·R + C₁·(n%P) (кастинг-аут) и к
-- инъективности умножения на C₁ (0 < C₁). Полнота понадобилась бы лишь
-- для сюръективных вариантов («каждый сдвиг достигается»).
-- ============================================================

namespace OrbitCyclicNumbers

-- ============================================================
-- ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- R = b^T − 1 — репьюнит: b^T ≡ 1 (mod R). -/
def ocn_R (b T : ℕ) : ℕ := b ^ T - 1

/-- C₁ = R/P — главное циклическое число (T-значное; C₁·P = R при P ∣ R). -/
def ocn_C1 (b T P : ℕ) : ℕ := ocn_R b T / P

/-- C_j = C₁·n_j — орбитальное циклическое число орбиты j
(числитель n_j = минимальный элемент орбиты, 1 ≤ n_j < P; при n_j < P
число C_j T-значное: C_j = C₁·n_j < C₁·P = R, см. ocn_Cj_lt_R). -/
def ocn_Cj (b T P : ℕ) (nj : ℕ) : ℕ := ocn_C1 b T P * nj

/-- Значение числа с цифрами d 0, …, d (T−1) (d i — цифра слева,
0 ≤ i < T): C = Σ_{i<T} d i · b^(T−1−i). -/
def ocn_dval (b T : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range T, d i * b ^ (T - 1 - i)

/-- «Сдвинутый хвост»: младшие T−1 цифры d₁…d_{T−1}, сдвинутые влево на
одну позицию: Σ_{x<T−1} d(x+1)·b^(T−1−x) (старшая позиция T−1 свободна
под перенос; при сдвиге: C·b ≡ d₀·b^T + хвост). -/
def ocn_dtail (b T : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range (T - 1), d (x + 1) * b ^ (T - 1 - x)

-- ============================================================
-- 1. БАЗОВЫЕ ФАКТЫ: R > 0, C₁·P = R, C₁ > 0, P > 0
-- ============================================================

/-- R = b^T − 1 > 0 при b ≥ 2, T ≥ 1. -/
theorem ocn_R_pos (b T : ℕ) (hB : 1 < b) (hT : 0 < T) : 0 < ocn_R b T := by
  unfold ocn_R
  have hTs : (T - 1) + 1 = T := by omega
  have hpow : b ^ T = b ^ (T - 1) * b := by
    calc
      b ^ T = b ^ ((T - 1) + 1) := congrArg (fun e : ℕ => b ^ e) (by omega : T = (T - 1) + 1)
      _ = b ^ (T - 1) * b := by rw [pow_succ]
  have hbT : 2 ≤ b ^ T := by
    rw [hpow]
    have hb2 : 2 ≤ b := hB
    have h1 : 1 ≤ b ^ (T - 1) := Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < b))
    have hm : 1 * b ≤ b ^ (T - 1) * b := Nat.mul_le_mul_right b h1
    calc
      2 ≤ b := hb2
      _ = 1 * b := by simp
      _ ≤ b ^ (T - 1) * b := hm
  omega

/-- Разложение b^T = R + 1 (b ≥ 2, T ≥ 1). -/
theorem ocn_powT_decomp (b T : ℕ) (hB : 1 < b) (hT : 0 < T) :
    b ^ T = (b ^ T - 1) + 1 := by
  have hR : 0 < b ^ T - 1 := ocn_R_pos b T hB hT
  omega

/-- C₁·P = R: (R/P)·P = R (из P ∣ R). -/
theorem ocn_C1_mul_comm (b T P : ℕ) (hdvd : P ∣ ocn_R b T) :
    ocn_C1 b T P * P = ocn_R b T := by
  unfold ocn_C1
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel' hdvd

/-- Пучок гипотез контекста: R > 0, C₁ > 0, P > 0 и C₁·P = R. -/
theorem ocn_context (b T P : ℕ) (hB : 1 < b) (hT : 0 < T) (hdvd : P ∣ ocn_R b T) :
    0 < ocn_R b T ∧ 0 < ocn_C1 b T P ∧ 0 < P ∧ ocn_C1 b T P * P = ocn_R b T := by
  have hR0 : 0 < ocn_R b T := ocn_R_pos b T hB hT
  have hCP : ocn_C1 b T P * P = ocn_R b T := ocn_C1_mul_comm b T P hdvd
  have hCP0 : 0 < ocn_C1 b T P * P := by
    rw [hCP]
    exact hR0
  have hC1ne : ocn_C1 b T P ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hCP0
    omega
  have hP0ne : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hCP0
    omega
  have hC1 : 0 < ocn_C1 b T P := Nat.pos_of_ne_zero hC1ne
  have hP0 : 0 < P := Nat.pos_of_ne_zero hP0ne
  exact ⟨hR0, hC1, hP0, hCP⟩

/-- C·n = (n/P)·R + C·(n%P) — «раздвигание» (кастинг-аут; из C·P = R).
Оригинал: cyclic_basic.lean expand_full / theorems.md Теорема 1. -/
theorem ocn_expand_full (C P R : ℕ) (h : C * P = R) (n : ℕ) :
    C * n = (n / P) * R + C * (n % P) := by
  have hdiv : n / P * P + n % P = n := by
    exact Nat.div_add_mod' n P
  calc
    C * n = C * (n / P * P + n % P) := by rw [hdiv]
    _ = C * (n / P * P) + C * (n % P) := by rw [Nat.mul_add]
    _ = (n / P) * (C * P) + C * (n % P) := by
      congr 1
      rw [← Nat.mul_assoc]
      rw [Nat.mul_comm C (n / P)]
      rw [Nat.mul_assoc]
    _ = (n / P) * R + C * (n % P) := by rw [h]

/-- Вспомогательный кастинг-аут для произведения на q·P + r. -/
theorem ocn_casting_out (C P R q r : ℕ) (h : C * P = R) :
    (C * (q * P + r)) % R = (C * r) % R := by
  have h1 : C * (q * P + r) = q * R + C * r := by
    rw [Nat.mul_add]
    have h2 : C * (q * P) = q * (C * P) := by
      rw [← Nat.mul_assoc]
      rw [Nat.mul_comm C q]
      rw [Nat.mul_assoc]
    rw [h2, h]
  rw [h1]
  have h3 : (q * R + C * r) % R = (C * r + q * R) % R := by
    rw [Nat.add_comm]
  rw [h3]
  exact Nat.add_mul_mod_self_right (C * r) q R

/-- Модульность: (C·n) % R = (C·(n%P)) % R при C·P = R (для ЛЮБОГО n). -/
theorem ocn_cast_any (C P R : ℕ) (h : C * P = R) (n : ℕ) :
    (C * n) % R = (C * (n % P)) % R := by
  have hdiv : n / P * P + n % P = n := by
    exact Nat.div_add_mod' n P
  calc
    (C * n) % R = (C * (n / P * P + n % P)) % R := by rw [hdiv]
    _ = (C * (n % P)) % R := ocn_casting_out C P R (n / P) (n % P) h

/-- ТОЧНОЕ значение: (C·n) % R = C·(n%P) как РАВЕНСТВО ЧИСЕЛ (без % справа):
C·(n%P) < C·P = R при C > 0, P > 0. Это и есть «период n/P как T-значное
число» (theorems.md Теорема 3). -/
theorem ocn_eq_mod_exact (C P R n : ℕ) (h : C * P = R) (hC : 0 < C) (hP : 0 < P) :
    (C * n) % R = C * (n % P) := by
  rw [ocn_cast_any C P R h n]
  have hlt : C * (n % P) < R := by
    have hm : C * (n % P) < C * P := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hP) hC
    simpa [h] using hm
  exact Nat.mod_eq_of_lt hlt

/-- Числитель дроби: (C·n)/R = n/P (из раздвигания: (q·R + s)/R = q при
s < R). Дробь n/P равна (C₁·n)/R — «период как рациональное». -/
theorem ocn_num_quot (C P R : ℕ) (h : C * P = R) (hC : 0 < C) (hP : 0 < P) (n : ℕ) :
    (C * n) / R = n / P := by
  have he := ocn_expand_full C P R h n
  rw [he]
  have hs : C * (n % P) < R := by
    have hm : C * (n % P) < C * P := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hP) hC
    simpa [h] using hm
  -- Nat.div_eq_of_lt_le {k n m} (lo : k*n ≤ m) (hi : m < (k+1)*n) : m/n = k
  exact Nat.div_eq_of_lt_le (k := n / P) (n := R) (m := (n / P) * R + C * (n % P))
    (by omega)
    (by
      rw [Nat.add_mul, Nat.one_mul]
      omega)

/-- C_j = C₁·n_j < R при n_j < P: орбитальное циклическое число —
T-значное (T цифр). -/
theorem ocn_Cj_lt_R (b T P : ℕ) (nj : ℕ) (hB : 1 < b) (hT : 0 < T)
    (hdvd : P ∣ ocn_R b T) (hnj : nj < P) : ocn_Cj b T P nj < ocn_R b T := by
  have ⟨hR0, hC1, hP0, hCP⟩ := ocn_context b T P hB hT hdvd
  unfold ocn_Cj
  have hm : ocn_C1 b T P * nj < ocn_C1 b T P * P := Nat.mul_lt_mul_of_pos_left hnj hC1
  simpa [hCP] using hm

-- ============================================================
-- 2. МОДУЛЯРНЫЕ ТОЖДЕСТВА ДЛЯ СУММ/СТЕПЕНЕЙ (вспомогательные)
-- ============================================================

/-- (a·b)%n = (a%n)·b (mod n): умножение остатка слева эквивалентно. -/
theorem ocn_mul_mod_left (a b n : ℕ) : ((a % n) * b) % n = (a * b) % n := by
  have h1 := Nat.mul_mod (a % n) b n
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b n).symm

/-- ((a%n) + b)%n = (a + b)%n. -/
theorem ocn_add_mod (a b n : ℕ) : ((a % n) + b) % n = (a + b) % n := by
  calc
    ((a % n) + b) % n = ((a % n) % n + b % n) % n := by rw [Nat.add_mod]
    _ = (a % n + b % n) % n := by rw [Nat.mod_mod]
    _ = (a + b) % n := by rw [← Nat.add_mod]

/-- Равенство сумм цифр при поточечном равенстве цифр (для i < T). -/
theorem ocn_dval_congr {b T : ℕ} {f g : ℕ → ℕ} (hfg : ∀ i, i < T → f i = g i) :
    ocn_dval b T f = ocn_dval b T g := by
  unfold ocn_dval
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun x : ℕ => x * b ^ (T - 1 - i)) (hfg i (Finset.mem_range.mp hi))

/-- Сдвиг влево на 1 позицию — шаг по орбите: умножение dval на b
раскладывается на старшую цифру d₀ (множитель b^T) и сдвинутый хвост:
dval d·b = d 0·b^T + ocn_dtail b T d. -/
theorem ocn_dval_mul_b_split (b T : ℕ) (d : ℕ → ℕ) (hT : 0 < T) :
    ocn_dval b T d * b = d 0 * b ^ T + ocn_dtail b T d := by
  unfold ocn_dval
  have hTs : (T - 1) + 1 = T := by omega
  calc
    (∑ i ∈ Finset.range T, d i * b ^ (T - 1 - i)) * b
        = ∑ i ∈ Finset.range T, (d i * b ^ (T - 1 - i)) * b := by rw [Finset.sum_mul]
    _ = ∑ i ∈ Finset.range T, d i * b ^ (T - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have he : (T - 1 - i) + 1 = T - i := by
        have hiT : i < T := Finset.mem_range.mp hi
        omega
      calc
        (d i * b ^ (T - 1 - i)) * b = d i * (b ^ (T - 1 - i) * b) := by rw [Nat.mul_assoc]
        _ = d i * b ^ ((T - 1 - i) + 1) := by rw [← pow_succ]
        _ = d i * b ^ (T - i) := by rw [he]
    _ = d 0 * b ^ (T - 0) + ∑ x ∈ Finset.range (T - 1), d (x + 1) * b ^ (T - (x + 1)) := by
      have hA : Finset.range T = Finset.range ((T - 1) + 1) := by
        rw [hTs]
      rw [hA]
      rw [Finset.sum_range_succ' (fun i : ℕ => d i * b ^ (T - i)) (T - 1)]
      rw [Nat.add_comm]
    _ = d 0 * b ^ T + ocn_dtail b T d := by
      rw [ocn_dtail]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hxT : x < T - 1 := Finset.mem_range.mp hx
      rw [show T - (x + 1) = (T - 1) - x by omega]

/-- Сдвинутые цифры e j = d ((j+1) % T) собираются в число
«хвост + старшая цифра»: dval (d∘(+1) по mod T) = ocn_dtail + d 0
(цифры (d₁ … d_{T−1} d₀)). -/
theorem ocn_dval_shift_split (b T : ℕ) (d : ℕ → ℕ) (hT : 0 < T) :
    ocn_dval b T (fun j => d ((j + 1) % T)) = ocn_dtail b T d + d 0 := by
  unfold ocn_dval
  have hTs : (T - 1) + 1 = T := by omega
  have hA : Finset.range T = Finset.range ((T - 1) + 1) := by
    rw [hTs]
  calc
    (∑ j ∈ Finset.range T, d ((j + 1) % T) * b ^ (T - 1 - j))
        = ∑ j ∈ Finset.range ((T - 1) + 1), d ((j + 1) % T) * b ^ (T - 1 - j) := by
          rw [hA]
    _ = (∑ x ∈ Finset.range (T - 1), d ((x + 1) % T) * b ^ (T - 1 - x))
            + d ((T - 1 + 1) % T) * b ^ (T - 1 - (T - 1)) := by
          rw [Finset.sum_range_succ (fun j : ℕ => d ((j + 1) % T) * b ^ (T - 1 - j)) (T - 1)]
    _ = ocn_dtail b T d + d 0 := by
      rw [ocn_dtail]
      congr 1
      · apply Finset.sum_congr rfl
        intro x hx
        have hxT : x + 1 < T := by
          have hx' : x < T - 1 := Finset.mem_range.mp hx
          omega
        rw [Nat.mod_eq_of_lt hxT]
      · have hm : (T - 1 + 1) % T = 0 := by
          rw [hTs]
          exact Nat.mod_self T
        have hb : b ^ (T - 1 - (T - 1)) = 1 := by
          have hsub : T - 1 - (T - 1) = 0 := by omega
          rw [hsub, pow_zero]
        rw [hm, hb, Nat.mul_one]

-- ============================================================
-- 3. ЦЕЛЬ (1): УМНОЖЕНИЕ НА b mod R = ЦИКЛИЧЕСКИЙ СДВИГ ЦИФР НА 1
-- ============================================================

/-- ЦЕЛЬ (1), общая цифровая форма: для числа с цифрами d (значение
dval b T d) умножение на b по модулю b^T−1 даёт число с циклически
сдвинутыми влево на 1 цифрами: e j = d ((j+1) % T), т.е. (d₁ … d_{T−1} d₀).
Доказательство: dval·b = d₀·b^T + хвост ≡ d₀ + хвост (mod R), а
d₀ + хвост = dval сдвинутой последовательности. -/
theorem ocn_shift_digits_one (b T : ℕ) (d : ℕ → ℕ) (hB : 1 < b) (hT : 0 < T) :
    (ocn_dval b T d * b) % (b ^ T - 1) = ocn_dval b T (fun j => d ((j + 1) % T)) % (b ^ T - 1) := by
  rw [ocn_dval_mul_b_split b T d hT]
  rw [ocn_dval_shift_split b T d hT]
  have hpow : b ^ T = (b ^ T - 1) + 1 := ocn_powT_decomp b T hB hT
  have hd : d 0 * b ^ T = d 0 * ((b ^ T - 1) + 1) := congrArg (fun x : ℕ => d 0 * x) hpow
  calc
    (d 0 * b ^ T + ocn_dtail b T d) % (b ^ T - 1)
        = (d 0 * ((b ^ T - 1) + 1) + ocn_dtail b T d) % (b ^ T - 1) := by rw [hd]
    _ = (d 0 * (b ^ T - 1) + d 0 + ocn_dtail b T d) % (b ^ T - 1) := by
          rw [Nat.mul_add, Nat.mul_one]
    _ = (d 0 * (b ^ T - 1) + (d 0 + ocn_dtail b T d)) % (b ^ T - 1) := by rw [Nat.add_assoc]
    _ = (d 0 + ocn_dtail b T d) % (b ^ T - 1) := by
          rw [Nat.add_comm]
          exact Nat.add_mul_mod_self_right (d 0 + ocn_dtail b T d) (d 0) (b ^ T - 1)
    _ = (ocn_dtail b T d + d 0) % (b ^ T - 1) := by rw [Nat.add_comm]

/-- div/mod-форма сдвига (для ЛЮБОГО C, не только T-значного):
(C·b) mod R = (C/b^(T−1) + (C%b^(T−1))·b) mod R — «отбросить старшую
цифру C/b^(T−1), сдвинуть остаток влево, приписать цифру справа». -/
theorem ocn_mul_b_shift (b T C : ℕ) (hB : 1 < b) (hT : 0 < T) :
    (C * b) % (b ^ T - 1) = (C / b ^ (T - 1) + (C % b ^ (T - 1)) * b) % (b ^ T - 1) := by
  have hdm : C / b ^ (T - 1) * b ^ (T - 1) + C % b ^ (T - 1) = C :=
    Nat.div_add_mod' C (b ^ (T - 1))
  have hpow : b ^ T = (b ^ T - 1) + 1 := ocn_powT_decomp b T hB hT
  calc
    (C * b) % (b ^ T - 1)
        = ((C / b ^ (T - 1) * b ^ (T - 1) + C % b ^ (T - 1)) * b) % (b ^ T - 1) := by
          conv_lhs =>
            arg 1
            rw [← hdm]
    _ = (C / b ^ (T - 1) * b ^ T + C % b ^ (T - 1) * b) % (b ^ T - 1) := by
          have hA' : (C / b ^ (T - 1) * b ^ (T - 1)) * b = C / b ^ (T - 1) * b ^ T := by
            calc
              (C / b ^ (T - 1) * b ^ (T - 1)) * b = C / b ^ (T - 1) * (b ^ (T - 1) * b) := by
                rw [Nat.mul_assoc]
              _ = C / b ^ (T - 1) * b ^ T := by
                have hs' : (T - 1) + 1 = T := by omega
                rw [← pow_succ, hs']
          have h1 : ((C / b ^ (T - 1) * b ^ (T - 1) + C % b ^ (T - 1)) * b)
              = C / b ^ (T - 1) * b ^ T + C % b ^ (T - 1) * b := by
            rw [Nat.add_mul, hA']
          rw [h1]
    _ = (C / b ^ (T - 1) + (C % b ^ (T - 1)) * b) % (b ^ T - 1) := by
          have hq' : C / b ^ (T - 1) * b ^ T = C / b ^ (T - 1) * ((b ^ T - 1) + 1) :=
            congrArg (fun x : ℕ => C / b ^ (T - 1) * x) hpow
          rw [hq']
          rw [Nat.mul_add, Nat.mul_one]
          rw [Nat.add_assoc]
          rw [Nat.add_comm]
          exact Nat.add_mul_mod_self_right (C / b ^ (T - 1) + (C % b ^ (T - 1)) * b)
            (C / b ^ (T - 1)) (b ^ T - 1)

/-- ЦЕЛЬ (1) для C₁: (C₁·b) mod R = число с цифрами (d₁ … d_{T−1} d₀),
где d — цифры C₁ (гипотеза hdec: C₁ = Σ d i·b^(T−1−i)). -/
theorem ocn_C1_mul_b_digits (b T P : ℕ) (d : ℕ → ℕ) (hB : 1 < b) (hT : 0 < T)
    (_hdvd : P ∣ ocn_R b T) (hdec : ocn_C1 b T P = ocn_dval b T d) :
    (ocn_C1 b T P * b) % ocn_R b T = ocn_dval b T (fun j => d ((j + 1) % T)) % ocn_R b T := by
  rw [hdec]
  exact ocn_shift_digits_one b T d hB hT

-- ============================================================
-- 4. ЦЕЛЬ (2): СДВИГ НА s СТЕПЕНЬЮ БАЗЫ
-- ============================================================

/-- Сдвиг цифр на s (индукция по s из ocn_shift_digits_one + композиция
сдвигов: ((X mod R)·b) mod R = (X·b) mod R):
(dval d · b^s) mod R = dval цифр d ((j+s) % T), т.е. цифры C, сдвинутые
влево на s позиций ((C·b^s) mod R — «сдвиг на s», theorems.md Теорема 2). -/
theorem ocn_shift_digits_pow (b T : ℕ) (d : ℕ → ℕ) (hB : 1 < b) (hT : 0 < T) :
    ∀ s : ℕ, (ocn_dval b T d * b ^ s) % (b ^ T - 1)
      = ocn_dval b T (fun j => d ((j + s) % T)) % (b ^ T - 1) := by
  intro s
  induction s with
  | zero =>
      have hc : ocn_dval b T d = ocn_dval b T (fun j => d ((j + 0) % T)) := by
        apply ocn_dval_congr
        intro j hj
        have hm : (j + 0) % T = j := by
          rw [Nat.add_zero]
          exact Nat.mod_eq_of_lt hj
        rw [hm]
      rw [pow_zero, mul_one]
      rw [hc]
  | succ s ih =>
      calc
        (ocn_dval b T d * b ^ (s + 1)) % (b ^ T - 1)
            = (ocn_dval b T d * (b ^ s * b)) % (b ^ T - 1) := by rw [pow_succ]
        _ = ((ocn_dval b T d * b ^ s) * b) % (b ^ T - 1) := by rw [← Nat.mul_assoc]
        _ = (((ocn_dval b T d * b ^ s) % (b ^ T - 1)) * b) % (b ^ T - 1) := by
              rw [← ocn_mul_mod_left (ocn_dval b T d * b ^ s) b (b ^ T - 1)]
        _ = ((ocn_dval b T (fun j => d ((j + s) % T)) % (b ^ T - 1)) * b) % (b ^ T - 1) := by
              rw [ih]
        _ = (ocn_dval b T (fun j => d ((j + s) % T)) * b) % (b ^ T - 1) := by
              rw [ocn_mul_mod_left (ocn_dval b T (fun j => d ((j + s) % T))) b (b ^ T - 1)]
        _ = ocn_dval b T (fun j => d ((j + (s + 1)) % T)) % (b ^ T - 1) := by
              rw [ocn_shift_digits_one b T (fun j => d ((j + s) % T)) hB hT]
              apply congrArg (fun x : ℕ => x % (b ^ T - 1))
              apply ocn_dval_congr
              intro j hj
              congr 1
              rw [ocn_add_mod (j + 1) s T]
              congr 1
              omega

/-- ЦЕЛЬ (2): (C₁·b^s) mod R = сдвиг цифр C₁ на s влево. -/
theorem ocn_C1_mul_pow_digits (b T P : ℕ) (d : ℕ → ℕ) (s : ℕ) (hB : 1 < b) (hT : 0 < T)
    (_hdvd : P ∣ ocn_R b T) (hdec : ocn_C1 b T P = ocn_dval b T d) :
    (ocn_C1 b T P * b ^ s) % ocn_R b T = ocn_dval b T (fun j => d ((j + s) % T)) % ocn_R b T := by
  rw [hdec]
  exact ocn_shift_digits_pow b T d hB hT s

-- ============================================================
-- 5. ЦЕЛЬ (3): C₁·n mod R = СДВИГ C_j ⟺ n % P = (n_j·b^s) % P
-- ============================================================

/-- ЦЕЛЬ (3) с фиксированным s: C₁·n mod R = сдвиг на s числа C₁·n_j
(= (C₁·n_j)·b^s mod R, сдвиг влево) ⟺ n % P = (n_j·b^s) % P, т.е.
n лежит в орбите j = n_j·⟨b⟩ (класс n_j·b^s по модулю P).
Оба направления доказаны. Идея: (C₁·n) mod R = C₁·(n%P) точно
(ocn_eq_mod_exact) и ((C₁·n_j)·b^s) mod R = C₁·((n_j·b^s)%P) точно;
равенство значений C₁·x = C₁·y ⟺ x = y (0 < C₁). -/
theorem ocn_shift_iff_orbit (b T P : ℕ) (n nj s : ℕ) (hB : 1 < b) (hT : 0 < T)
    (hdvd : P ∣ ocn_R b T) :
    ((ocn_C1 b T P * n) % ocn_R b T = ((ocn_C1 b T P * nj) * b ^ s) % ocn_R b T)
      ↔ n % P = (nj * b ^ s) % P := by
  have ⟨hR0, hC1, hP0, hCP⟩ := ocn_context b T P hB hT hdvd
  have he1 : ∀ m : ℕ, (ocn_C1 b T P * m) % ocn_R b T = ocn_C1 b T P * (m % P) := by
    intro m
    exact ocn_eq_mod_exact (ocn_C1 b T P) P (ocn_R b T) m hCP hC1 hP0
  constructor
  · intro heq
    have hEq : ocn_C1 b T P * (n % P) = ocn_C1 b T P * ((nj * b ^ s) % P) := by
      calc
        ocn_C1 b T P * (n % P) = (ocn_C1 b T P * n) % ocn_R b T := (he1 n).symm
        _ = ((ocn_C1 b T P * nj) * b ^ s) % ocn_R b T := heq
        _ = ocn_C1 b T P * ((nj * b ^ s) % P) := by
              rw [Nat.mul_assoc]
              exact he1 (nj * b ^ s)
    have hmul : (n % P) * ocn_C1 b T P = ((nj * b ^ s) % P) * ocn_C1 b T P := by
      rw [Nat.mul_comm (n % P)]
      rw [Nat.mul_comm ((nj * b ^ s) % P)]
      exact hEq
    exact Nat.eq_of_mul_eq_mul_right hC1 hmul
  · intro hcong
    calc
      (ocn_C1 b T P * n) % ocn_R b T = ocn_C1 b T P * (n % P) := he1 n
      _ = ocn_C1 b T P * ((nj * b ^ s) % P) := by rw [hcong]
      _ = ((ocn_C1 b T P * nj) * b ^ s) % ocn_R b T := by
            rw [Nat.mul_assoc]
            exact (he1 (nj * b ^ s)).symm

/-- ЦЕЛЬ (3) в терминах C_j = C₁·n_j: (C₁·n) mod R = (C_j·b^s) mod R
⟺ n % P = (n_j·b^s) % P. -/
theorem ocn_orbit_iff_shift_Cj (b T P : ℕ) (n nj s : ℕ) (hB : 1 < b) (hT : 0 < T)
    (hdvd : P ∣ ocn_R b T) :
    ((ocn_C1 b T P * n) % ocn_R b T = (ocn_Cj b T P nj * b ^ s) % ocn_R b T)
      ↔ n % P = (nj * b ^ s) % P := by
  unfold ocn_Cj
  exact ocn_shift_iff_orbit b T P n nj s hB hT hdvd

/-- ЦЕЛЬ (3), ∃-форма («n ∈ орбита j», theorems.md Теорема 3):
C₁·n mod R = некоторый сдвиг C_j ⟺ ∃ s, n % P = (n_j·b^s) % P. -/
theorem ocn_shift_some_iff_mem_orbit (b T P : ℕ) (n nj : ℕ) (hB : 1 < b) (hT : 0 < T)
    (hdvd : P ∣ ocn_R b T) :
    (∃ s : ℕ, (ocn_C1 b T P * n) % ocn_R b T = (ocn_Cj b T P nj * b ^ s) % ocn_R b T)
      ↔ ∃ s : ℕ, n % P = (nj * b ^ s) % P := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (ocn_orbit_iff_shift_Cj b T P n nj s hB hT hdvd).mp hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (ocn_orbit_iff_shift_Cj b T P n nj s hB hT hdvd).mpr hs⟩

-- ============================================================
-- 6. ЦЕЛЬ (2), ЧАСТЬ ПРО n: n ≡ b^s (mod P) ⟹ (C₁·n) mod R = (C₁·b^s) mod R
-- ============================================================

/-- ЦЕЛЬ (2), часть про n: если n ≡ b^s (mod P), то
(C₁·n) mod R = (C₁·b^s) mod R (частный случай ЦЕЛИ (3) с n_j = 1:
модулярность «раздвижки», полнота периода не нужна). -/
theorem ocn_n_shift_pow (b T P : ℕ) (n s : ℕ) (hB : 1 < b) (hT : 0 < T)
    (hdvd : P ∣ ocn_R b T) (hns : n % P = b ^ s % P) :
    (ocn_C1 b T P * n) % ocn_R b T = (ocn_C1 b T P * b ^ s) % ocn_R b T := by
  have hns' : n % P = (1 * b ^ s) % P := by simpa using hns
  have hif : (ocn_C1 b T P * n) % ocn_R b T = ((ocn_C1 b T P * 1) * b ^ s) % ocn_R b T :=
    (ocn_shift_iff_orbit (b := b) (T := T) (P := P) (n := n) (nj := 1) (s := s)
      hB hT hdvd).mpr hns'
  simpa using hif

/-- ЦЕЛЬ (2), итог: n ≡ b^s (mod P) ⟹ C₁·n mod R = сдвиг цифр C₁ на s. -/
theorem ocn_mul_n_digits (b T P : ℕ) (d : ℕ → ℕ) (n s : ℕ) (hB : 1 < b) (hT : 0 < T)
    (hdvd : P ∣ ocn_R b T) (hns : n % P = b ^ s % P) (hdec : ocn_C1 b T P = ocn_dval b T d) :
    (ocn_C1 b T P * n) % ocn_R b T = ocn_dval b T (fun j => d ((j + s) % T)) % ocn_R b T := by
  rw [ocn_n_shift_pow b T P n s hB hT hdvd hns]
  exact ocn_C1_mul_pow_digits b T P d s hB hT hdvd hdec

-- ============================================================
-- Численная сверка (1/P, b=10, T=6, P=7: C₁ = 142857, R = 999999;
-- цифры d = [1,4,2,8,5,7]) — блок до закрытия namespace:
-- ============================================================

/-- Цифры 142857 слева направо (для i < 6; вне диапазона — не важно). -/
def oc6_dig142857 (i : ℕ) : ℕ := 142857 / 10 ^ (5 - i) % 10

#eval ocn_R 10 6
#eval ocn_C1 10 6 7
#eval (142857 * 10) % 999999
#eval (142857 * 3) % 999999
#eval ocn_dval 10 6 oc6_dig142857
#eval (ocn_dval 10 6 oc6_dig142857 * 10) % ocn_R 10 6
#eval ocn_dval 10 6 (fun j => oc6_dig142857 ((j + 1) % 6)) % ocn_R 10 6
#eval (ocn_dval 10 6 oc6_dig142857 * 10 ^ 2) % ocn_R 10 6
#eval ocn_dval 10 6 (fun j => oc6_dig142857 ((j + 2) % 6)) % ocn_R 10 6
#eval ocn_Cj 10 6 7 2

end OrbitCyclicNumbers
