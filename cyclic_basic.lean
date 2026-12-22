import Std
-- ============================================================
-- Формализация теорем проекта full reptend / cyclic numbers в Lean 4.
-- Статус: чистый Lean (Std) — Mathlib не требуется.
-- Циклическое число: C = (10^T - 1) / p, где p | 10^T - 1 (p full, T = период).
-- Доказано: 3 теоремы (rc=0).
-- ============================================================

-- Теорема 1: p * C = 10^T - 1 (C=(10^T-1)/p)
theorem cyclic_mul (p T : Nat) (h : p ∣ 10^T - 1) :
    p * ((10^T - 1) / p) = 10^T - 1 := by
  exact Nat.mul_div_cancel' h

-- Теорема 2: C * p = 10^T - 1 (коммутативная форма)
theorem cyclic_mul_comm (p T : Nat) (h : p ∣ 10^T - 1) :
    ((10^T - 1) / p) * p = 10^T - 1 := by
  rw [Nat.mul_comm]
  exact cyclic_mul p T h

-- Лемма: (a/p) * (k*p) = k*a при p|a
theorem mul_div_kp (a p k : Nat) (h : p ∣ a) : (a / p) * (k * p) = k * a := by
  rw [Nat.mul_comm k p]
  rw [← Nat.mul_assoc]
  have hc : a / p * p = a := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' h
  rw [hc]
  rw [Nat.mul_comm]

-- Теорема 3 (репьюниты): C * (k*p) = k * (10^T - 1)
theorem cyclic_mul_kp (p T k : Nat) (h : p ∣ 10^T - 1) :
    ((10^T - 1) / p) * (k * p) = k * (10^T - 1) := by
  exact mul_div_kp (10^T - 1) p k h

-- Теорема 4 (кастинг-аут, 06.09): C*(qP+r) % R = (C*r) % R  (из C*P=R)
theorem casting_out (C P R q r : Nat) (h : C * P = R) :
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

-- Теорема 5 (репьюнит-декомпозиция): 10^T = p*C + 1 (T>0)
theorem pow10_pos (T : Nat) (hT : T > 0) : 0 < 10 ^ T := by
  exact Nat.pow_pos (by decide : 0 < 10)

theorem cyclic_plus_one (p T : Nat) (hT : T > 0) (h : p ∣ 10^T - 1) :
    p * ((10^T - 1) / p) + 1 = 10^T := by
  have h1 : p * ((10^T - 1) / p) = 10^T - 1 := cyclic_mul p T h
  rw [h1]
  have h10 : 0 < 10 ^ T := pow10_pos T hT
  omega

-- Теорема 6 (сдвиг-в-зачатке, 06.09): C*10 % R = C*(10 % P) % R (умножение на базу
-- = умножение на остаток базы mod P; из кастинг-аута: 10 = q*P + (10%P))
theorem cast_base (C P R : Nat) (h : C * P = R) :
    (C * 10) % R = (C * (10 % P)) % R := by
  let q := 10 / P
  let r := 10 % P
  have hdiv : q * P + r = 10 := by
    dsimp [q, r]
    rw [Nat.div_add_mod']
  calc
    (C * 10) % R = (C * (q * P + r)) % R := by rw [← hdiv]
    _ = (C * r) % R := casting_out C P R q r h

-- Теорема 7 (ПОЛНЫЙ кастинг-аут, 06.09): для ЛЮБОГО n: (C*n)%R = (C*(n%P))%R
-- (умножение циклического числа на n сводится к умножению на остаток n mod P)
theorem cast_any (C P R : Nat) (h : C * P = R) (n : Nat) :
    (C * n) % R = (C * (n % P)) % R := by
  have hdiv : n / P * P + n % P = n := by
    exact Nat.div_add_mod' n P
  calc
    (C * n) % R = (C * (n / P * P + n % P)) % R := by rw [hdiv]
    _ = (C * (n % P)) % R := casting_out C P R (n / P) (n % P) h

-- Теорема 8 (сдвиг-степень): (C*10^k)%R = (C*(10^k%P))%R — из cast_any (n=10^k)
theorem cast_pow (C P R : Nat) (h : C * P = R) (k : Nat) :
    (C * 10^k) % R = (C * (10^k % P)) % R := by
  exact cast_any C P R h (10^k)

-- Теорема 9 (единственность): если C*P=R и D*P=R (P>0), то C=D
theorem cyclic_unique (C D P R : Nat) (hP : P > 0)
    (hC : C * P = R) (hD : D * P = R) : C = D := by
  have h : C * P = D * P := by rw [hC, hD]
  exact Nat.eq_of_mul_eq_mul_right hP h

-- Теорема 10 (эквивалентность): n1%P = n2%P ⟹ (C*n1)%R = (C*n2)%R
-- (умножение C зависит только от класса n по модулю P)
theorem cyclic_eq_mod (C P R : Nat) (h : C * P = R) (n1 n2 : Nat)
    (heq : n1 % P = n2 % P) : (C * n1) % R = (C * n2) % R := by
  rw [cast_any C P R h n1]
  rw [heq]
  rw [← cast_any C P R h n2]

-- Теорема 11 (возврат периода): P | 10^T-1 ⟹ 10^T % P = 1 % P
-- (после T умножений на базу остаток возвращается)
theorem pow_mod_one_weak (P T : Nat) (hT : T > 0) (h : P ∣ 10^T - 1) :
    10^T % P = 1 % P := by
  rcases h with ⟨q, hq⟩
  have hdecomp : 10^T = (10^T - 1) + 1 := by
    have h10 : 0 < 10 ^ T := Nat.pow_pos (by decide : 0 < 10)
    omega
  rw [hdecomp]
  rw [Nat.add_mod]
  have h0 : (10^T - 1) % P = 0 := by
    rw [hq]
    exact Nat.mul_mod_right P q
  rw [h0]
  simp

-- Теорема 12 (РАЗДВИГАНИЕ, полная формула): C*n = (n/P)*R + C*(n%P)
-- (главная формула cyclic_numbers.md §2: C·n = q·R + C·r!)
theorem expand_full (C P R : Nat) (h : C * P = R) (n : Nat) :
    C * n = (n / P) * R + C * (n % P) := by
  have hdiv : n / P * P + n % P = n := by
    exact Nat.div_add_mod' n P
  calc
    C * n = C * ((n / P) * P + n % P) := by rw [hdiv]
    _ = C * ((n / P) * P) + C * (n % P) := by rw [Nat.mul_add]
    _ = (n / P) * (C * P) + C * (n % P) := by
      congr 1
      rw [← Nat.mul_assoc]
      rw [Nat.mul_comm C (n / P)]
      rw [Nat.mul_assoc]
    _ = (n / P) * R + C * (n % P) := by rw [h]

-- Теорема 13 (согласованность): (C*n)%R = (C*(n%P))%R из expand_full
-- (модуль R убивает слагаемое (n/P)*R)
theorem cast_any_from_expand (C P R : Nat) (h : C * P = R) (n : Nat) :
    (C * n) % R = (C * (n % P)) % R := by
  have he := expand_full C P R h n
  rw [he]
  have hswap : ((n / P) * R + C * (n % P)) % R = (C * (n % P) + (n / P) * R) % R := by
    rw [Nat.add_comm]
  rw [hswap]
  exact Nat.add_mul_mod_self_right (C * (n % P)) (n / P) R

-- Теорема 14 (9-комплемент): C*(P-1) ≡ -C (mod R), т.е. (C*(P-1)+C)%R = 0
-- (умножение на P-1 = -1 mod P даёт дополнение до R)
theorem cyclic_pred_mod (C P R : Nat) (h : C * P = R) (hP : P > 0) :
    (C * (P - 1) + C) % R = 0 := by
  have hdec : P - 1 + 1 = P := by omega
  have h1 : C * (P - 1) + C = C * (P - 1) + C * 1 := by simp
  rw [h1]
  rw [← Nat.mul_add]
  rw [hdec]
  rw [h]
  exact Nat.mod_self R

-- Теорема 15 (полный цикл): C*10^T % R = C % R — после T сдвигов возврат
-- (из cast_any + pow_mod_one_weak: 10^T ≡ 1 mod P ⟹ C·10^T ≡ C mod R)
theorem cycle_full (C P R T : Nat) (h : C * P = R) (hP : P > 1) (hT : T > 0)
    (hdiv : P ∣ 10^T - 1) : (C * 10^T) % R = C % R := by
  rw [cast_any C P R h (10^T)]
  have h10 : 10^T % P = 1 := by
    have hw := pow_mod_one_weak P T hT hdiv
    rw [hw]
    exact Nat.mod_eq_of_lt hP
  rw [h10]
  simp

-- Теорема 16 (периодичность сдвига): C*10^(k+T) ≡ C*10^k (mod R)
theorem pow_add_mod (P k T : Nat) (hT : 10^T % P = 1) :
    10^(k+T) % P = 10^k % P := by
  have hp : 10^(k+T) = 10^k * 10^T := by
    rw [Nat.pow_add]
  rw [hp]
  rw [Nat.mul_mod]
  rw [hT]
  simp

theorem shift_periodic (C P R : Nat) (h : C * P = R) (k T : Nat)
    (hT : 10^T % P = 1) : (C * 10^(k+T)) % R = (C * 10^k) % R := by
  rw [cast_any C P R h (10^(k+T))]
  rw [cast_any C P R h (10^k)]
  have hp := pow_add_mod P k T hT
  rw [hp]

-- Теорема 17 (композиция): ((a%n)*b)%n = (a*b)%n — умножение остатка эквивалентно
theorem mul_mod_left (a b n : Nat) : ((a % n) * b) % n = (a * b) % n := by
  calc
    ((a % n) * b) % n = (((a % n) % n) * (b % n)) % n := by
      rw [Nat.mul_mod]
    _ = ((a % n) * (b % n)) % n := by
      have hm : (a % n) % n = a % n := Nat.mod_mod a n
      rw [hm]
    _ = (a * b) % n := by
      rw [← Nat.mul_mod a b n]

-- Теорема 18 (композиция сдвигов): ((C·10^k)%R · 10^s)%R = (C·10^(k+s))%R
theorem shift_comp (C R k s : Nat) : ((C * 10^k) % R * 10^s) % R = (C * 10^(k+s)) % R := by
  rw [mul_mod_left (C * 10^k) (10^s) R]
  have h1 : C * 10^k * 10^s = C * (10^k * 10^s) := by
    rw [Nat.mul_assoc]
  rw [h1]
  have hp : 10^k * 10^s = 10^(k+s) := by
    rw [Nat.pow_add]
  rw [hp]

-- Теорема 19 (раздвигание q,r-форма): C*(qP+r) = qR + C*r
theorem expand_qr (C P R q r : Nat) (h : C * P = R) :
    C * (q * P + r) = q * R + C * r := by
  rw [Nat.mul_add]
  have h2 : C * (q * P) = q * (C * P) := by
    rw [← Nat.mul_assoc]
    rw [Nat.mul_comm C q]
    rw [Nat.mul_assoc]
  rw [h2, h]

-- Теорема 20 (раздвигание на кратное): C*(qP) = qR (без остатка)
theorem mul_kR (C P R q : Nat) (h : C * P = R) :
    C * (q * P) = q * R := by
  have h2 : C * (q * P) = q * (C * P) := by
    rw [← Nat.mul_assoc]
    rw [Nat.mul_comm C q]
    rw [Nat.mul_assoc]
  rw [h2, h]

-- Теорема 21 (обратное определение): C*P=R, P>0 ⟹ R/P = C
theorem quotient_eq (C P R : Nat) (h : C * P = R) (hP : P > 0) :
    R / P = C := by
  rw [← h]
  have hc : C * P = P * C := Nat.mul_comm C P
  rw [hc]
  exact Nat.mul_div_right C hP

-- Теорема 22 (КОМПЛЕМЕНТ): (C*(P-1)) % R = (R - C) % R при C ≤ R
-- (C·(P−1) ≡ −C ≡ R−C mod R — «9-комплемент», 12xxx)
theorem complement_mod (C P R : Nat) (h : C * P = R) (hP : P > 0) (hC : C ≤ R) :
    (C * (P - 1)) % R = (R - C) % R := by
  have hdec : P - 1 + 1 = P := by omega
  have hsum : C * (P - 1) + C = R := by
    have hmul : C * (P - 1) + C * 1 = C * ((P - 1) + 1) := by
      rw [Nat.mul_add]
    have hc1 : C * (P - 1) + C = C * (P - 1) + C * 1 := by simp
    rw [hc1, hmul, hdec, h]
  have hsub : (R - C) + C = R := Nat.sub_add_cancel hC
  have heq : C * (P - 1) = R - C := by
    have hboth : C * (P - 1) + C = (R - C) + C := by rw [hsum, hsub]
    exact Nat.add_right_cancel hboth
  rw [heq]

-- Теорема 23 (комплемент для n): C*(P-n) + C*n ≡ 0 (mod R), т.е. C*(P-n) ≡ -C*n
theorem complement_any (C P R n : Nat) (h : C * P = R) (hn : n ≤ P) :
    (C * (P - n) + C * n) % R = 0 := by
  have hpn : (P - n) + n = P := Nat.sub_add_cancel hn
  have hsum : C * (P - n) + C * n = C * P := by
    rw [← Nat.mul_add]
    rw [hpn]
  rw [hsum, h]
  exact Nat.mod_self R

-- Теорема 24 (монотонность): n < P, C > 0 ⟹ C*n < C*P = R
-- (умножение на n<P даёт число < R — «малые» n не переполняют)
theorem mul_lt_mul_of_pos (C P n : Nat) (hC : C > 0) (hn : n < P) : C * n < C * P := by
  exact Nat.mul_lt_mul_of_pos_left hn hC
