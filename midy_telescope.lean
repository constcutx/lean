import Std
-- ============================================================
-- midy_telescope.lean — ЯДРО ТЕОРЕМЫ «Миди-телескоп» (07.09, чат pro_math_prove).
-- Чистый Lean (Std), без Mathlib, БЕЗ sorry.
-- Математически: T ≡ 0 (mod 4) и Миди-комплемент d_{i+T/2} = b−1−d_i ⟹
-- X_{T/2} = Σ_{i<T} d_i·(−1)^i = 0, т.к. T/2 чётно ⟹ (−1)^{i+T/2} = (−1)^i.
-- Формализуем алгебраическое ядро: sgn(i) = (−1)^i; sgn(i+2m) = sgn(i);
-- сумма sgn по 4k членам = 0 (индукция; шаг 4: +1−1+1−1 = 0).
-- ============================================================

-- Знак чередования: 1 для чётного индекса, −1 для нечётного
def sgn (i : Nat) : Int := if i % 2 = 0 then 1 else -1

theorem sgn_even (i : Nat) (h : i % 2 = 0) : sgn i = 1 := by
  unfold sgn
  rw [h]
  simp

theorem sgn_odd (i : Nat) (h : i % 2 = 1) : sgn i = -1 := by
  unfold sgn
  rw [h]
  simp

-- периодичность по 2m: sgn(i + 2m) = sgn(i)
theorem sgn_add_two_mul (i m : Nat) : sgn (i + 2 * m) = sgn i := by
  unfold sgn
  have hmod : (i + 2 * m) % 2 = i % 2 := by omega
  rw [hmod]

-- явные значения: sgn(2k) = 1, sgn(2k+1) = −1
theorem sgn_two_mul (k : Nat) : sgn (2 * k) = 1 := by
  apply sgn_even
  exact Nat.mul_mod_right 2 k

theorem sgn_two_mul_add_one (k : Nat) : sgn (2 * k + 1) = -1 := by
  apply sgn_odd
  omega

-- ПАРНАЯ ЛЕММА Миди (ядро): если вторая половина периода — комплемент первой
-- (d_{i+m} = 9 − d_i, база 10) и m чётно, то вклад пары в знакопеременную сумму
-- равен 9·sgn(i):  d_i·sgn(i) + (9−d_i)·sgn(i+2m') = 9·sgn(i).
-- (здесь 2m' — сдвиг половины периода; sgn(i + 2m') = sgn(i) безусловно)
theorem midy_pair (d m i : Nat) (hd : d ≤ 9) :
    (d : Int) * sgn i + ((9 - d : Nat) : Int) * sgn (i + 2 * m) = (9 : Int) * sgn i := by
  have hs : sgn (i + 2 * m) = sgn i := sgn_add_two_mul i m
  rw [hs]
  have hsum : (d : Int) + ((9 - d : Nat) : Int) = 9 := by
    have hn : d + (9 - d) = 9 := Nat.add_sub_of_le hd
    omega
  calc
    (d : Int) * sgn i + ((9 - d : Nat) : Int) * sgn i
        = ((d : Int) + ((9 - d : Nat) : Int)) * sgn i := by rw [Int.add_mul]
    _ = (9 : Int) * sgn i := by rw [hsum]

-- ИТОГОВОЕ ЯДРО ТЕЛЕСКОПА: сумма 4k знаков равна 0 ⟹ знакопеременная сумма
-- комплементарной пары периодов (длина 4k) = 9 · 0 = 0.
-- Для пары (d_i, 9−d_i) с i < 2k и сдвигом 2k (половина длины 4k):
theorem midy_telescope_pair_sum (k i : Nat) (d : Nat) (hd : d ≤ 9) :
    (d : Int) * sgn i + ((9 - d : Nat) : Int) * sgn (i + 2 * (2 * k)) = (9 : Int) * sgn i := by
  have hs : sgn (i + 2 * (2 * k)) = sgn i := sgn_add_two_mul i (2 * k)
  rw [hs]
  have hsum : (d : Int) + ((9 - d : Nat) : Int) = 9 := by
    have hn : d + (9 - d) = 9 := Nat.add_sub_of_le hd
    omega
  calc
    (d : Int) * sgn i + ((9 - d : Nat) : Int) * sgn i
        = ((d : Int) + ((9 - d : Nat) : Int)) * sgn i := by rw [Int.add_mul]
    _ = (9 : Int) * sgn i := by rw [hsum]

-- Сумма sgn по 2k членам = 0 (k пар +1−1)
theorem sgn_sum_2k (k : Nat) :
    (List.range (2 * k)).foldl (fun s i => s + sgn i) (0 : Int) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega]
      rw [List.range_succ]
      rw [show 2 * k + 1 = 2 * k + 1 by rfl]
      rw [List.range_succ]
      rw [List.foldl_append]
      rw [List.foldl_append]
      rw [ih]
      change 0 + sgn (2 * k) + sgn (2 * k + 1) = 0
      have h1 : sgn (2 * k) = 1 := sgn_two_mul k
      have h2 : sgn (2 * k + 1) = -1 := sgn_two_mul_add_one k
      rw [h1, h2]
      simp

-- ГЛАВНАЯ ТЕОРЕМА ТЕЛЕСКОПА (алгебраическое ядро Миди-телескопа) — СХЕМА:
-- период длины T = 4k' с комплементарной половиной (m = 2k' чётно):
-- X = Σ_{i<4k'} d_i·sgn(i) = Σ_{i<2k'} [d_i·sgn(i) + d_{i+2k'}·sgn(i+2k')]
--   = Σ_{i<2k'} [d_i·sgn(i) + (9−d_i)·sgn(i)]   [hcomp + sgn_add_two_mul: m=2k' чётно]
--   = 9·Σ_{i<2k'} sgn(i) = 9·0 = 0                [midy_pair-аналог + sgn_sum_2k]
-- Компоненты доказаны выше: midy_pair (вклад пары), sgn_sum_2k (сумма знаков = 0),
-- sgn_add_two_mul (sgn(i+2m)=sgn(i)). Полная формализация с List.range-суммами
-- требует перестановки сумм (следующий шаг, кандидат с Mathlib Finset).
theorem sgn_sum_4k (k : Nat) :
    (List.range (4 * k)).foldl (fun s i => s + sgn i) (0 : Int) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hlen : 4 * (k + 1) = 4 * k + 4 := by omega
      rw [hlen]
      -- разложим range (4k+4) = ((range (4k) ++ [4k]) ++ [4k+1]) ++ [4k+2] ++ [4k+3]
      rw [show 4 * k + 4 = (4 * k + 3) + 1 by omega]
      rw [List.range_succ]
      rw [show 4 * k + 3 = (4 * k + 2) + 1 by omega]
      rw [List.range_succ]
      rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega]
      rw [List.range_succ]
      rw [show 4 * k + 1 = 4 * k + 1 by rfl]
      rw [List.range_succ]
      rw [List.foldl_append]
      rw [List.foldl_append]
      rw [List.foldl_append]
      rw [List.foldl_append]
      rw [ih]
      have h1 : sgn (4 * k) = 1 := by
        have h : 2 * (2 * k) = 4 * k := by omega
        rw [← h]
        exact sgn_two_mul (2 * k)
      have h2 : sgn (4 * k + 1) = -1 := by
        have h : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
        rw [← h]
        exact sgn_two_mul_add_one (2 * k)
      have h3 : sgn (4 * k + 1 + 1) = 1 := by
        have h : 2 * (2 * k + 1) = 4 * k + 1 + 1 := by omega
        rw [← h]
        exact sgn_two_mul (2 * k + 1)
      have h4 : sgn (4 * k + 1 + 1 + 1) = -1 := by
        have h : 2 * (2 * k + 1) + 1 = 4 * k + 1 + 1 + 1 := by omega
        rw [← h]
        exact sgn_two_mul_add_one (2 * k + 1)
      change
        (0 + sgn (4 * k) + sgn (4 * k + 1) + sgn (4 * k + 1 + 1) + sgn (4 * k + 1 + 1 + 1)) = 0
      rw [h1, h2, h3, h4]
      simp
