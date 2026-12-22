import Mathlib

-- =====================================================================
-- rotation_formula.lean — «Theorem (rotation formula)» из статьи 01
-- (DLOG-вставка: «Discrete logarithms: multiplication as a rotation»)
-- =====================================================================
-- ОБОБЩЕНИЕ rotate_shift.lean (там база 10) НА ПРОИЗВОЛЬНУЮ БАЗУ b.
--
-- Формулировка статьи. Пусть P простое, P ∤ b, T = ord_P(b) — период 1/P
-- в базе b, C = (b^T − 1)/P — циклическое число (T-значная запись периода),
-- L_j — циклический сдвиг влево T-значной записи на j позиций.
-- Если n ≡ b^j (mod P), 1 ≤ n ≤ P−1, то:
--   (a) C·n = L_j(C) как целые;
--   (b) L_i ∘ L_j = L_{(i+j) mod T}  (сдвиги образуют циклическую группу;
--       на значениях x < b^T);
--   (c) если b — первообразный корень по модулю P (full reptend,
--       T = P−1), то j = log_b n mod (P−1) определён однозначно, и
--       n ↦ C·n mod (b^T − 1) — биекция {1,…,P−1} на множество P−1
--       вращений C.
--
-- ЧТО ПРОВЕРЕНО В ЭТОМ ФАЙЛЕ (машинная проверка, без заглушек и доп. аксиом):
--   R1 — базис сдвига в базе b: rot_eq, rot_lt, rot_modEq,
--        rot_iterate_modEq, rot_modEq_of_modEq  (аналоги §2 rotate_shift.lean);
--   R2 — каноничность остатка: modEq_eq_of_lt, dlog_residue_unique;
--   R3 — периодичность итераций и композиция (b):
--        rot_top, rot_iterate_T, rot_iterate_mod_T, rot_comp(=L_i∘L_j);
--   R4 — числовое ядро (a):
--        rot_mul_cyclic         : rot(k·C) = (b·k mod p)·C  (шаг индукции);
--        rot_iterate_mul_pow    : rot^[j](C) = (b^j mod p)·C (индукция по j);
--        rotation_formula_a     : n ≡ b^j (mod p) ⟹ C·n = L_j(C);
--        rotation_formula_a_of_orderOf — то же с T = orderOf(b mod p),
--        C = (b^T − 1)/p;
--   R5 — первообразный корень (c):
--        orderOf_eq_iff_modEq  : orderOf(b mod p) = T ↔ «ord_P(b) = T»
--                                (b^T ≡ 1 и нет меньшей степени);
--        dlog_exists, dlog_unique, dlog_exists_unique;
--        rotation_formula_c    : Set.BijOn (n ↦ C·n mod (b^T−1)) {1..P−1}
--                                (вращения C);
--        rotation_formula_c_card : вращений ровно P−1 (различны);
--   R6 — витрины: база 3, p = 7 (T = 6, C = 104), база 10, p = 7
--        (T = 6, C = 142857) как частные случаи.
-- =====================================================================

namespace RotationFormula

-- ============================================================
-- §1. ЦИКЛИЧЕСКИЙ СДВИГ В БАЗЕ b
-- ============================================================

/-- `rot b T x` — циклический сдвиг `T` младших цифр числа `x` в базе `b`
на одну позицию влево: старшая из этих `T` цифр переезжает в конец.
Если `x = q·b^{T−1} + r` (`q = x / b^{T−1}`, `r = x % b^{T−1}`), то
`rot b T x = r·b + q`. При `T = 1` (модуль `b^0 = 1`) — тождественное
отображение. Аналог `rot` из rotate_shift.lean (там `b = 10`). -/
def rot (b T x : ℕ) : ℕ := (x % b ^ (T - 1)) * b + x / b ^ (T - 1)

/-- `L b T j` — сдвиг на `j` позиций (обозначение `L_j` статьи):
`j`-я итерация `rot b T`. -/
def L (b T j x : ℕ) : ℕ := (rot b T)^[j] x

-- ============================================================
-- §2. ОБЩАЯ ТЕОРИЯ ЗНАЧЕНИЙ (ПАРАМЕТРЫ b, T)
-- ============================================================
-- Математика. Обозначим d = b^{T−1}, x = q·d + r (q = x/d, r = x % d):
--     b·x = q·(b·d) + b·r = q·(b^T − 1) + (b·r + q) = q·(b^T − 1) + rot b T x.
-- Отсюда: rot b T x ≡ b·x [MOD b^T − 1] для ЛЮБОГО x; а для x < b^T
-- поворот снова лежит в [0, b^T).

/-- КЛЮЧЕВОЕ ТОЖДЕСТВО (значения):
`b·x = (x / b^{T−1})·(b^T − 1) + rot b T x`. -/
theorem rot_eq {b T x : ℕ} (hb : 1 ≤ b) (hT : 1 ≤ T) :
    b * x = (x / b ^ (T - 1)) * (b ^ T - 1) + rot b T x := by
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT
  have hpow : b ^ T = b ^ (T - 1) * b := by
    conv_lhs => rw [← hT']
    exact Nat.pow_succ b (T - 1)
  have hb0 : 0 < b := by omega
  have hd : 0 < b ^ (T - 1) := Nat.pow_pos hb0
  have hd10 : 1 ≤ b ^ (T - 1) * b := Nat.succ_le_of_lt (Nat.mul_pos hd hb0)
  have hm : (b ^ T - 1) + 1 = b ^ (T - 1) * b := by
    rw [hpow]
    exact Nat.sub_add_cancel hd10
  calc
    b * x
        = b * (x % b ^ (T - 1) + b ^ (T - 1) * (x / b ^ (T - 1))) := by
          rw [Nat.mod_add_div]
    _ = b * (x % b ^ (T - 1)) + (b ^ (T - 1) * b) * (x / b ^ (T - 1)) := by
          ring
    _ = b * (x % b ^ (T - 1)) + ((b ^ T - 1) + 1) * (x / b ^ (T - 1)) := by
          rw [← hm]
    _ = (x / b ^ (T - 1)) * (b ^ T - 1) + rot b T x := by
          rw [rot]
          ring

/-- ОЦЕНКА: сдвиг `T`-значного числа (`T ≥ 1`, `x < b^T`) снова лежит
в `[0, b^T)`: q = x/d ≤ b−1, r = x % d ≤ d−1, поэтому
rot b T x = r·b + q ≤ (d−1)·b + (b−1) = b^T − 1 < b^T. -/
theorem rot_lt {b T x : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hx : x < b ^ T) :
    rot b T x < b ^ T := by
  have hpow : b ^ T = b ^ (T - 1) * b := by
    conv_lhs => rw [← Nat.sub_add_cancel hT]
    exact Nat.pow_succ b (T - 1)
  have hd : 0 < b ^ (T - 1) := Nat.pow_pos (by omega)
  have hr : x % b ^ (T - 1) < b ^ (T - 1) := Nat.mod_lt x hd
  have hq : x / b ^ (T - 1) < b :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hx)
  have hr' : x % b ^ (T - 1) ≤ b ^ (T - 1) - 1 := Nat.le_sub_one_of_lt hr
  have hq' : x / b ^ (T - 1) ≤ b - 1 := Nat.le_sub_one_of_lt hq
  have h1 : (x % b ^ (T - 1)) * b ≤ (b ^ (T - 1) - 1) * b :=
    Nat.mul_le_mul_right b hr'
  have h2 : (x % b ^ (T - 1)) * b + x / b ^ (T - 1) ≤
      (b ^ (T - 1) - 1) * b + (b - 1) := add_le_add h1 hq'
  have h3 : (b ^ (T - 1) - 1) * b + (b - 1) = b ^ T - 1 := by
    rw [Nat.sub_mul, one_mul]
    set D : ℕ := b ^ (T - 1) * b with hD
    have hbD : b ≤ D := by
      rw [hD, mul_comm]
      exact Nat.le_mul_of_pos_right b hd
    have : D - b + (b - 1) = D - 1 := by omega
    simpa [hpow] using this
  calc rot b T x
      = (x % b ^ (T - 1)) * b + x / b ^ (T - 1) := rfl
    _ ≤ (b ^ (T - 1) - 1) * b + (b - 1) := h2
    _ = b ^ T - 1 := h3
    _ < b ^ T := Nat.sub_lt (Nat.pow_pos (by omega)) (by norm_num)

/-- ГЛАВНАЯ КОНГРУЭНЦИЯ: `rot b T x ≡ b·x [MOD b^T − 1]` для всех x и T ≥ 1. -/
theorem rot_modEq {b T : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (x : ℕ) :
    rot b T x ≡ b * x [MOD b ^ T - 1] := by
  show rot b T x % (b ^ T - 1) = (b * x) % (b ^ T - 1)
  rw [rot_eq (by omega) hT]
  rw [Nat.mul_add_mod_self_right]

/-- k-кратная итерация: `rot^[k] x ≡ b^k·x [MOD b^T − 1]`. -/
theorem rot_iterate_modEq {b T : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (x k : ℕ) :
    (rot b T)^[k] x ≡ b ^ k * x [MOD b ^ T - 1] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc rot b T ((rot b T)^[k] x)
          ≡ b * (rot b T)^[k] x [MOD b ^ T - 1] := rot_modEq hb hT _
        _ ≡ b * (b ^ k * x) [MOD b ^ T - 1] := Nat.ModEq.mul_left b ih
        _ ≡ b ^ (k + 1) * x [MOD b ^ T - 1] := by
            have h : b * (b ^ k * x) = b ^ (k + 1) * x := by
              rw [Nat.pow_succ]
              ring
            rw [h]

/-- Сдвиг сохраняет классы вычетов по модулю `b^T − 1`. -/
theorem rot_modEq_of_modEq {b T x y : ℕ} (hb : 1 < b) (hT : 1 ≤ T)
    (h : x ≡ y [MOD b ^ T - 1]) :
    rot b T x ≡ rot b T y [MOD b ^ T - 1] :=
  (rot_modEq hb hT x).trans ((Nat.ModEq.mul_left b h).trans (rot_modEq hb hT y).symm)

-- ============================================================
-- §3. КАНОНИЧНОСТЬ ОСТАТКА
-- ============================================================

/-- Каноничность представителя вычета: числа из `[0, m)`, сравнимые по
модулю `m`, равны. -/
theorem modEq_eq_of_lt {m x y : ℕ} (h : x ≡ y [MOD m]) (hx : x < m) (hy : y < m) :
    x = y := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- DLOG-версия каноничности для модуля `b^T − 1`: остаток в диапазоне
`[0, b^T − 1)` однозначно определяет число. -/
theorem dlog_residue_unique {b T x y : ℕ} (h : x ≡ y [MOD b ^ T - 1])
    (hx : x < b ^ T - 1) (hy : y < b ^ T - 1) : x = y :=
  modEq_eq_of_lt h hx hy

-- ============================================================
-- §4. ПЕРИОДИЧНОСТЬ ИТЕРАЦИЙ И КОМПОЗИЦИЯ СДВИГОВ (часть (b))
-- ============================================================

/-- «Все цифры b−1»: значение `b^T − 1` — неподвижная точка сдвига. -/
theorem rot_top {b T : ℕ} (hb : 1 < b) (hT : 1 ≤ T) :
    rot b T (b ^ T - 1) = b ^ T - 1 := by
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT
  have hpow : b ^ T = b ^ (T - 1) * b := by
    conv_lhs => rw [← hT']
    exact Nat.pow_succ b (T - 1)
  have hb0 : 0 < b := by omega
  have hd : 0 < b ^ (T - 1) := Nat.pow_pos hb0
  -- разложение b^T − 1 = d·(b−1) + (d−1), где d = b^{T−1}
  have hdecomp : b ^ T - 1 = b ^ (T - 1) * (b - 1) + (b ^ (T - 1) - 1) := by
    have hsub : b ^ (T - 1) * (b - 1) = b ^ (T - 1) * b - b ^ (T - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hdle : b ^ (T - 1) ≤ b ^ (T - 1) * b :=
      Nat.le_mul_of_pos_right (b ^ (T - 1)) hb0
    rw [hpow, hsub]
    omega
  have hmod : (b ^ T - 1) % b ^ (T - 1) = b ^ (T - 1) - 1 := by
    rw [hdecomp, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (b ^ T - 1) / b ^ (T - 1) = b - 1 := by
    rw [hdecomp, Nat.add_comm, Nat.add_mul_div_left _ _ hd]
    rw [Nat.div_eq_of_lt (by omega : b ^ (T - 1) - 1 < b ^ (T - 1))]
    omega
  rw [rot, hmod, hdiv]
  -- (d−1)·b + (b−1) = d·b − 1 = b^T − 1
  have hsub2 : (b ^ (T - 1) - 1) * b = b ^ (T - 1) * b - b := by
    rw [Nat.sub_mul, one_mul]
  have hdb : b ≤ b ^ (T - 1) * b := by
    rw [mul_comm (b ^ (T - 1)) b]
    exact Nat.le_mul_of_pos_right b hd
  rw [hpow]
  omega

/-- `rot^[T] x = x` для любого `x < b^T` (сдвиг T раз возвращает число). -/
theorem rot_iterate_T {b T x : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hx : x < b ^ T) :
    (rot b T)^[T] x = x := by
  have hlt : ∀ k : ℕ, (rot b T)^[k] x < b ^ T := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact rot_lt hb hT ih
  -- rot^[T] x ≡ b^T·x ≡ x  (mod b^T − 1)
  have hmod : (rot b T)^[T] x ≡ x [MOD b ^ T - 1] := by
    refine (rot_iterate_modEq hb hT x T).trans ?_
    have hdecomp : b ^ T * x = (b ^ T - 1) * x + x := by
      have hbT : b ^ T = (b ^ T - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_pow T b (by omega))).symm
      calc b ^ T * x = ((b ^ T - 1) + 1) * x := congrArg (fun t => t * x) hbT
        _ = (b ^ T - 1) * x + x := by ring
    show (b ^ T * x) % (b ^ T - 1) = x % (b ^ T - 1)
    rw [hdecomp, Nat.add_comm, Nat.add_mul_mod_self_left]
  by_cases hxm : x = b ^ T - 1
  · rw [hxm]
    exact Function.iterate_fixed (rot_top hb hT) T
  · have hxlt : x < b ^ T - 1 := by omega
    have hyle : (rot b T)^[T] x ≤ b ^ T - 1 := by
      have := hlt T; omega
    rcases Nat.lt_or_eq_of_le hyle with hylt | hyeq
    · exact modEq_eq_of_lt hmod hylt hxlt
    · exfalso
      have h0 : (rot b T)^[T] x % (b ^ T - 1) = 0 := by rw [hyeq, Nat.mod_self]
      have hx0 : x = 0 := by
        have h := hmod
        unfold Nat.ModEq at h
        rw [h0, Nat.mod_eq_of_lt hxlt] at h
        exact h.symm
      subst hx0
      have hz : (rot b T)^[T] 0 = 0 := by
        have h0 : rot b T 0 = 0 := by simp [rot]
        exact Function.iterate_fixed h0 T
      omega

/-- Периодичность по показателю: `rot^[n] x = rot^[n mod T] x` для `x < b^T`. -/
theorem rot_iterate_mod_T {b T x n : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hx : x < b ^ T) :
    (rot b T)^[n] x = (rot b T)^[n % T] x := by
  have hlt : ∀ k : ℕ, (rot b T)^[k] x < b ^ T := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact rot_lt hb hT ih
  have hnm : T * (n / T) + n % T = n := Nat.div_add_mod n T
  conv_lhs => rw [← hnm]
  rw [Function.iterate_add_apply, Function.iterate_mul]
  -- ((rot^[T])^[n/T]) ((rot)^[n%T] x) = (rot)^[n%T] x
  have hfix : (rot b T)^[T] ((rot b T)^[n % T] x) = (rot b T)^[n % T] x := by
    apply rot_iterate_T hb hT
    exact hlt (n % T)
  exact Function.iterate_fixed hfix (n / T)

/-- ЧАСТЬ (b): `L_i ∘ L_j = L_{(i+j) mod T}` на `T`-значных значениях
(`x < b^T`). Сдвиги образуют циклическую группу порядка T. -/
theorem rot_comp {b T i j x : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hx : x < b ^ T) :
    (rot b T)^[i] ((rot b T)^[j] x) = (rot b T)^[(i + j) % T] x := by
  rw [← Function.iterate_add_apply]
  exact rot_iterate_mod_T hb hT hx

/-- То же в обозначениях `L_j` статьи. -/
theorem L_comp {b T i j x : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hx : x < b ^ T) :
    L b T i (L b T j x) = L b T ((i + j) % T) x :=
  rot_comp hb hT hx

/-- Тождество `L_T = id` на `T`-значных значениях. -/
theorem L_T {b T x : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hx : x < b ^ T) :
    L b T T x = x :=
  rot_iterate_T hb hT hx

-- ============================================================
-- §5. ЧИСЛОВОЕ ЯДРО: УМНОЖЕНИЕ ЦИКЛИЧЕСКОГО ЧИСЛА = СДВИГ
-- ============================================================
-- Пусть p — простое, p ∤ b, C ≥ 1 и p·C = b^T − 1 (C — циклическое число
-- периода T в базе b), 1 ≤ k ≤ p−1. Тогда
--     rot b T (k·C) = (b·k mod p)·C,
-- т.е. сдвиг T-значной записи k·C реализует умножение индекса k на b
-- по модулю p. Доказательство — элементарная арифметика ℕ:
--   x = kC < b^T; b·k = p·q + r (r = b·k mod p ≠ 0);
--   b·x = b·k·C = q·(pC) + r·C = q·(b^T − 1) + r·C  ⟹  b·x ≡ rC;
--   rot x ≡ b·x ⟹ rot x ≡ rC; rC < b^T − 1 (канонический диапазон);
--   rot x < b^T и rot x ≠ b^T − 1 (иначе остаток 0 ≠ rC > 0) ⟹ rot x = rC.

/-- БАЗОВЫЙ ШАГ (аналог `rot_mul_cyclic` из rotate_shift.lean для базы b):
`rot b T (k·C) = (b·k mod p)·C`. -/
theorem rot_mul_cyclic {b T p C k : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hC : 1 ≤ C)
    (hpC : p * C = b ^ T - 1) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    rot b T (k * C) = (b * k % p) * C := by
  have hp2 : 2 ≤ p := hp.two_le
  -- (a) x = k·C < b^T
  have hx : k * C < b ^ T := by
    have h1 : k * C ≤ (p - 1) * C := Nat.mul_le_mul_right C hk
    have h2 : (p - 1) * C = (b ^ T - 1) - C := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, hpC]
    rw [h2] at h1
    have hpos : 0 < b ^ T := Nat.pow_pos (by omega)
    omega
  -- (b) r = b·k mod p ≠ 0
  have hr : b * k % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ b * k := Nat.dvd_of_mod_eq_zero h0
    have hpk : p ∣ k := (hp.dvd_mul.mp hdvd).resolve_left hpb
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hpk
    omega
  -- (c) b·(k·C) ≡ r·C [MOD b^T − 1]
  have hmod : b * (k * C) ≡ (b * k % p) * C [MOD b ^ T - 1] := by
    have hdiv : p * (b * k / p) + b * k % p = b * k := Nat.div_add_mod (b * k) p
    have heq : b * (k * C) = (b * k / p) * (b ^ T - 1) + (b * k % p) * C := by
      calc b * (k * C) = (b * k) * C := by ring
        _ = (p * (b * k / p) + b * k % p) * C := by rw [hdiv]
        _ = (b * k / p) * (p * C) + (b * k % p) * C := by ring
        _ = (b * k / p) * (b ^ T - 1) + (b * k % p) * C := by rw [hpC]
    show (b * (k * C)) % (b ^ T - 1) = ((b * k % p) * C) % (b ^ T - 1)
    rw [heq, Nat.mul_add_mod_self_right]
  have hmod' : rot b T (k * C) ≡ (b * k % p) * C [MOD b ^ T - 1] :=
    (rot_modEq hb hT (k * C)).trans hmod
  -- (d) r·C < b^T − 1
  have hrC_lt : (b * k % p) * C < b ^ T - 1 := by
    have hrp : b * k % p < p := Nat.mod_lt (b * k) (by omega)
    have h1 : (b * k % p) * C ≤ (p - 1) * C := Nat.mul_le_mul_right C (by omega)
    have h2 : (p - 1) * C = (b ^ T - 1) - C := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, hpC]
    rw [h2] at h1
    have h1T : 1 < b ^ T := Nat.one_lt_pow (by omega : T ≠ 0) hb
    have hposm : 0 < b ^ T - 1 := Nat.sub_pos_of_lt h1T
    omega
  -- (e) канонический представитель
  have hrot_lt : rot b T (k * C) < b ^ T := rot_lt hb hT hx
  have hrot_le : rot b T (k * C) ≤ b ^ T - 1 := by omega
  have hrC_pos : 0 < (b * k % p) * C := Nat.mul_pos (Nat.pos_of_ne_zero hr) hC
  have hkey : rot b T (k * C) % (b ^ T - 1) = (b * k % p) * C := by
    have h := hmod'
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hrC_lt] at h
  have hrot_lt_m : rot b T (k * C) < b ^ T - 1 := by
    rcases Nat.lt_or_eq_of_le hrot_le with hlt | heq
    · exact hlt
    · exfalso
      have h0 : rot b T (k * C) % (b ^ T - 1) = 0 := by rw [heq, Nat.mod_self]
      rw [h0] at hkey
      exact hrC_pos.ne' hkey.symm
  exact (Nat.mod_eq_of_lt hrot_lt_m).symm.trans hkey

/-- ИНДУКЦИЯ ПО j: `L_j(C) = (b^j mod p)·C` для всех j.
(База j = 0: b^0 mod p = 1; шаг: rot_mul_cyclic для k = b^j mod p,
и `b·(b^j mod p) ≡ b^{j+1} (mod p)`.) -/
theorem rot_iterate_mul_pow {b p T C : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hC : 1 ≤ C)
    (hpC : p * C = b ^ T - 1) (hp : p.Prime) (hpb : ¬ p ∣ b) (j : ℕ) :
    (rot b T)^[j] C = (b ^ j % p) * C := by
  induction j with
  | zero =>
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : b ^ 0 % p = 1 := by
        show 1 % p = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, one_mul]
      simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      have hne : b ^ j % p ≠ 0 := by
        intro h0
        exact hpb (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
      have h1 : 1 ≤ b ^ j % p := Nat.pos_of_ne_zero hne
      have h2 : b ^ j % p ≤ p - 1 := by
        have hmodlt : b ^ j % p < p := Nat.mod_lt (b ^ j) hp.pos
        omega
      rw [rot_mul_cyclic hb hT hC hpC hp hpb h1 h2]
      congr 1
      calc b * (b ^ j % p) % p
          = (b % p) * (b ^ j % p) % p := by rw [Nat.mul_mod, Nat.mod_mod]
        _ = b ^ (j + 1) % p := by
            rw [Nat.pow_succ, Nat.mul_mod (b ^ j) b p, mul_comm (b % p) (b ^ j % p)]

/-- ЧАСТЬ (a) ТЕОРЕМЫ (rotation formula): если `n ≡ b^j (mod p)` и
`1 ≤ n ≤ p−1`, `p·C = b^T − 1`, то `C·n = L_j(C)` как целые числа. -/
theorem rotation_formula_a {b p T C j n : ℕ}
    (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b) (hT : 1 ≤ T)
    (hC : 1 ≤ C) (hpC : p * C = b ^ T - 1)
    (hn1 : 1 ≤ n) (hn : n ≤ p - 1) (hj : n ≡ b ^ j [MOD p]) :
    C * n = (rot b T)^[j] C := by
  have hp2 : 2 ≤ p := hp.two_le
  have hn_lt : n < p := by have := hn1; omega
  have hn_eq : n = b ^ j % p := by
    have h := hj
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hn_lt] at h
  rw [hn_eq, rot_iterate_mul_pow hb hT hC hpC hp hpb j]
  ring

-- ============================================================
-- §6. ПЕРИОД T = ord_p(b) = orderOf (b mod p) И ФОРМА (a) ДЛЯ C = (b^T − 1)/p
-- ============================================================

/-- Из `orderOf (b : ZMod p) = T` (p простое, p ∤ b) следуют `T ≥ 1` и
`p ∣ b^T − 1` (значит, `C = (b^T − 1)/p` — целое). -/
theorem orderOf_pow_sub_one {b p T : ℕ} (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hord : orderOf (b : ZMod p) = T) :
    1 ≤ T ∧ p ∣ b ^ T - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    have hmod : b ≡ 0 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff b 0 p).mp (by simpa using h)
    exact hpb (Nat.modEq_zero_iff_dvd.mp hmod)
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨p - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one hb0⟩
  have hpos : 0 < orderOf (b : ZMod p) := hfin.orderOf_pos
  have hT1 : 1 ≤ T := by omega
  have hpow1 : (b : ZMod p) ^ T = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have hmod : b ^ T ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff (b ^ T) 1 p).mp
    simpa [Nat.cast_pow] using hpow1
  have h1b : 1 ≤ b ^ T := by
    have h1 : 1 < b ^ T := Nat.one_lt_pow (by omega : T ≠ 0) hb
    omega
  have hdvd : p ∣ b ^ T - 1 := (Nat.modEq_iff_dvd' h1b).mp hmod.symm
  exact ⟨hT1, hdvd⟩

/-- Характеризация «T = ord_p(b)» в терминах статьи: `orderOf (b : ZMod p) = T`
тогда и только тогда, когда `b^T ≡ 1 (mod p)` и никакая меньшая положительная
степень `b^m` не сравнима с 1 по модулю p. -/
theorem orderOf_eq_iff_modEq {b p T : ℕ} (hp : p.Prime) (hT : 0 < T) :
    orderOf (b : ZMod p) = T ↔
      (b ^ T ≡ 1 [MOD p] ∧ ∀ m, 0 < m → m < T → ¬ b ^ m ≡ 1 [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_eq_iff hT]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · apply (ZMod.natCast_eq_natCast_iff (b ^ T) 1 p).mp
      simpa [Nat.cast_pow] using h1
    · intro m hm0 hmT hmod
      have hEq : (b : ZMod p) ^ m = 1 := by
        simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff (b ^ m) 1 p).mpr hmod
      exact h2 m hmT hm0 hEq
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h := (ZMod.natCast_eq_natCast_iff (b ^ T) 1 p).mpr h1
      simpa [Nat.cast_pow] using h
    · intro m hmT hm0 hx
      exact h2 m hm0 hmT
        ((ZMod.natCast_eq_natCast_iff (b ^ m) 1 p).mp
          (by simpa [Nat.cast_pow] using hx))

/-- ЧАСТЬ (a) в «боевой» форме статьи: `T = orderOf (b mod p)`,
`C = (b^T − 1)/p`; если `n ≡ b^j (mod p)` и `1 ≤ n ≤ p−1`, то `C·n = L_j(C)`. -/
theorem rotation_formula_a_of_orderOf {b p T j n : ℕ}
    (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hord : orderOf (b : ZMod p) = T)
    (hn1 : 1 ≤ n) (hn : n ≤ p - 1) (hj : n ≡ b ^ j [MOD p]) :
    ((b ^ T - 1) / p) * n = (rot b T)^[j] ((b ^ T - 1) / p) := by
  obtain ⟨hT, hdvd⟩ := orderOf_pow_sub_one hb hp hpb hord
  have hpC : p * ((b ^ T - 1) / p) = b ^ T - 1 := Nat.mul_div_cancel' hdvd
  have hC : 1 ≤ (b ^ T - 1) / p := by
    rcases Nat.eq_zero_or_pos ((b ^ T - 1) / p) with h0 | hpos
    · exfalso
      rw [h0, mul_zero] at hpC
      have h1b : 1 < b ^ T := Nat.one_lt_pow (by omega : T ≠ 0) hb
      have : 0 < b ^ T - 1 := Nat.sub_pos_of_lt h1b
      omega
    · omega
  exact rotation_formula_a hb hp hpb hT hC hpC hn1 hn hj

-- ============================================================
-- §7. ПЕРВООБРАЗНЫЙ КОРЕНЬ: ДИСКРЕТНЫЙ ЛОГАРИФМ И БИЕКЦИЯ (часть (c))
-- ============================================================
-- Если b — первообразный корень по модулю p (full reptend, T = p−1), то
-- степени b^0, …, b^{p−2} пробегают все ненулевые вычеты по модулю p
-- (единицы (ZMod p)ˣ — группа порядка p−1, и порядок b равен p−1).
-- Поэтому у каждого n ∈ {1,…,p−1} есть ровно один j ∈ [0, p−2] с
-- n ≡ b^j (mod p) — дискретный логарифм log_b n, — и отображение
-- n ↦ C·n mod (b^{p−1} − 1) биективно переводит {1,…,p−1} во множество
-- вращений C (их ровно p−1 различных).

/-- СУЩЕСТВОВАНИЕ ДИСКРЕТНОГО ЛОГАРИФМА: при `orderOf (b : ZMod p) = p − 1`
каждый ненулевой вычет `n ∈ {1,…,p−1}` есть степень b. -/
theorem dlog_exists {b p : ℕ} (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hroot : orderOf (b : ZMod p) = p - 1) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ p - 1) :
    ∃ j, j < p - 1 ∧ n ≡ b ^ j [MOD p] := by
  have _hb := hb
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hnp : ¬ p ∣ n := by
    intro h
    have hle : p ≤ n := Nat.le_of_dvd (by omega) h
    omega
  have hcop : Nat.Coprime b p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr hpb
  have hcopn : Nat.Coprime n p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr hnp
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime b hcop
  let v : (ZMod p)ˣ := ZMod.unitOfCoprime n hcopn
  have hu : (u : ZMod p) = (b : ZMod p) := by simp [u]
  have hv : (v : ZMod p) = (n : ZMod p) := by simp [v]
  have hord_u : orderOf u = p - 1 := by
    rw [← orderOf_units, hu]
    exact hroot
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_u, Nat.card_eq_fintype_card, ZMod.card_units]
  have hfin_u : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hmem : v ∈ Subgroup.zpowers u := by
    rw [htop]
    exact Subgroup.mem_top v
  have hrange : v ∈ Finset.image (fun j => u ^ j) (Finset.range (orderOf u)) :=
    (hfin_u.mem_zpowers_iff_mem_range_orderOf).mp hmem
  rw [Finset.mem_image] at hrange
  obtain ⟨j, hjrange, hju⟩ := hrange
  rw [Finset.mem_range] at hjrange
  refine ⟨j, by omega, ?_⟩
  have h1 : (b : ZMod p) ^ j = (n : ZMod p) := by
    have h' := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hju
    simpa [hu, hv] using h'
  exact ((ZMod.natCast_eq_natCast_iff (b ^ j) n p).mp
    (by simpa [Nat.cast_pow] using h1)).symm

/-- ЕДИНСТВЕННОСТЬ ДИСКРЕТНОГО ЛОГАРИФМА: если `i, j < p − 1` и
`b^i ≡ b^j ≡ n (mod p)`, то `i = j` (порядок b равен p−1). -/
theorem dlog_unique {b p : ℕ} (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hroot : orderOf (b : ZMod p) = p - 1) {n i j : ℕ}
    (hi : i < p - 1) (hj : j < p - 1)
    (hin : n ≡ b ^ i [MOD p]) (hjn : n ≡ b ^ j [MOD p]) : i = j := by
  have _hb := hb
  have _hpb := hpb
  have : Fact p.Prime := ⟨hp⟩
  have hfin : IsOfFinOrder (b : ZMod p) := by
    have hpos : 0 < orderOf (b : ZMod p) := by omega
    exact orderOf_pos_iff.mp hpos
  have hbij : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    have hmod : b ^ i ≡ b ^ j [MOD p] := hin.symm.trans hjn
    have hEq : ((b ^ i : ℕ) : ZMod p) = ((b ^ j : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff (b ^ i) (b ^ j) p).mpr hmod
    simpa [Nat.cast_pow] using hEq
  have h2 : i % orderOf (b : ZMod p) = j % orderOf (b : ZMod p) :=
    (hfin.pow_inj_mod).mp hbij
  rw [hroot] at h2
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

/-- Дискретный логарифм существует и единствен (множественная форма). -/
theorem dlog_exists_unique {b p : ℕ} (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hroot : orderOf (b : ZMod p) = p - 1) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ p - 1) :
    ∃! j, j < p - 1 ∧ n ≡ b ^ j [MOD p] := by
  obtain ⟨j, hj, hjn⟩ := dlog_exists hb hp hpb hroot hn1 hn
  refine ⟨j, ⟨hj, hjn⟩, ?_⟩
  rintro j' ⟨hj', hj'n⟩
  exact dlog_unique hb hp hpb hroot hj' hj hj'n hjn

/-- ЧАСТЬ (c) ТЕОРЕМЫ (rotation formula), полный рептенд:
`n ↦ C·n mod (b^{p−1} − 1)` — биекция `{1,…,p−1}` на множество вращений
`L_j(C)` (`0 ≤ j < p−1`) циклического числа `C = (b^{p−1} − 1)/p`. -/
theorem rotation_formula_c {b p : ℕ} (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hroot : orderOf (b : ZMod p) = p - 1) :
    Set.BijOn
      (fun n => ((b ^ (p - 1) - 1) / p * n) % (b ^ (p - 1) - 1))
      (Set.Icc 1 (p - 1))
      {y | ∃ j, j < p - 1 ∧ y = (rot b (p - 1))^[j] ((b ^ (p - 1) - 1) / p)} := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hT, hdvd⟩ := orderOf_pow_sub_one (T := p - 1) hb hp hpb hroot
  have hpC : p * ((b ^ (p - 1) - 1) / p) = b ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd
  have hC : 1 ≤ (b ^ (p - 1) - 1) / p := by
    rcases Nat.eq_zero_or_pos ((b ^ (p - 1) - 1) / p) with h0 | hpos
    · exfalso
      rw [h0, mul_zero] at hpC
      have h1b : 1 < b ^ (p - 1) := Nat.one_lt_pow (by omega : p - 1 ≠ 0) hb
      have : 0 < b ^ (p - 1) - 1 := Nat.sub_pos_of_lt h1b
      omega
    · omega
  have hmpos : 0 < b ^ (p - 1) - 1 := by
    have h1b : 1 < b ^ (p - 1) := Nat.one_lt_pow (by omega : p - 1 ≠ 0) hb
    exact Nat.sub_pos_of_lt h1b
  -- ключевая оценка: C·n < b^{p−1} − 1 при n ≤ p−1
  have hCmul_lt : ∀ n, n ≤ p - 1 →
      (b ^ (p - 1) - 1) / p * n < b ^ (p - 1) - 1 := by
    intro n hn
    have h1 : (b ^ (p - 1) - 1) / p * n ≤ (b ^ (p - 1) - 1) / p * (p - 1) :=
      Nat.mul_le_mul_left _ hn
    have h2 : (b ^ (p - 1) - 1) / p * (p - 1) =
        (b ^ (p - 1) - 1) - (b ^ (p - 1) - 1) / p := by
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm ((b ^ (p - 1) - 1) / p) p, hpC]
    have h3 : (b ^ (p - 1) - 1) - (b ^ (p - 1) - 1) / p < b ^ (p - 1) - 1 :=
      Nat.sub_lt hmpos (by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo
    intro n hn
    rw [Set.mem_Icc] at hn
    obtain ⟨hn1, hn2⟩ := hn
    obtain ⟨j, hj, hjn⟩ := dlog_exists hb hp hpb hroot hn1 hn2
    refine ⟨j, hj, ?_⟩
    have hCn : ((b ^ (p - 1) - 1) / p) * n =
        (rot b (p - 1))^[j] ((b ^ (p - 1) - 1) / p) :=
      rotation_formula_a hb hp hpb hT hC hpC hn1 hn2 hjn
    have hlt := hCmul_lt n hn2
    show (((b ^ (p - 1) - 1) / p) * n) % (b ^ (p - 1) - 1) =
      (rot b (p - 1))^[j] ((b ^ (p - 1) - 1) / p)
    rw [Nat.mod_eq_of_lt hlt]
    exact hCn
  · -- InjOn
    intro x hx y hy hxy
    rw [Set.mem_Icc] at hx hy
    have hxlt := hCmul_lt x hx.2
    have hylt := hCmul_lt y hy.2
    dsimp only at hxy
    rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hxy
    exact Nat.mul_left_cancel (by omega : 0 < (b ^ (p - 1) - 1) / p) hxy
  · -- SurjOn
    intro y hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hne : b ^ j % p ≠ 0 := by
      intro h0
      exact hpb (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
    have hn1 : 1 ≤ b ^ j % p := by omega
    have hnlt : b ^ j % p < p := Nat.mod_lt (b ^ j) hp.pos
    have hn2 : b ^ j % p ≤ p - 1 := by omega
    refine ⟨b ^ j % p, ?_, ?_⟩
    · rw [Set.mem_Icc]
      exact ⟨hn1, hn2⟩
    · have hjn : b ^ j % p ≡ b ^ j [MOD p] := Nat.mod_mod (b ^ j) p
      have hCn := rotation_formula_a hb hp hpb hT hC hpC hn1 hn2 hjn
      have hlt := hCmul_lt (b ^ j % p) hn2
      show (((b ^ (p - 1) - 1) / p) * (b ^ j % p)) % (b ^ (p - 1) - 1) =
        (rot b (p - 1))^[j] ((b ^ (p - 1) - 1) / p)
      rw [Nat.mod_eq_of_lt hlt]
      exact hCn

/-- «P−1 вращений C»: вращения `L_j(C)`, `0 ≤ j < p−1`, попарно различны,
их ровно p−1. -/
theorem rotation_formula_c_card {b p : ℕ} (hb : 1 < b) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hroot : orderOf (b : ZMod p) = p - 1) :
    (Finset.image (fun j => (rot b (p - 1))^[j] ((b ^ (p - 1) - 1) / p))
      (Finset.range (p - 1))).card = p - 1 := by
  obtain ⟨hT, hdvd⟩ := orderOf_pow_sub_one (T := p - 1) hb hp hpb hroot
  have hpC : p * ((b ^ (p - 1) - 1) / p) = b ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd
  have hC : 1 ≤ (b ^ (p - 1) - 1) / p := by
    rcases Nat.eq_zero_or_pos ((b ^ (p - 1) - 1) / p) with h0 | hpos
    · exfalso
      rw [h0, mul_zero] at hpC
      have h1b : 1 < b ^ (p - 1) := Nat.one_lt_pow (by omega : p - 1 ≠ 0) hb
      have : 0 < b ^ (p - 1) - 1 := Nat.sub_pos_of_lt h1b
      omega
    · omega
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  have hCi : (b ^ i % p) * ((b ^ (p - 1) - 1) / p) =
      (b ^ j % p) * ((b ^ (p - 1) - 1) / p) := by
    rw [← rot_iterate_mul_pow hb hT hC hpC hp hpb i,
      ← rot_iterate_mul_pow hb hT hC hpC hp hpb j]
    exact hij
  rw [mul_comm (b ^ i % p), mul_comm (b ^ j % p)] at hCi
  have hres : b ^ i % p = b ^ j % p :=
    Nat.mul_left_cancel (by omega : 0 < (b ^ (p - 1) - 1) / p) hCi
  have hin : b ^ i % p ≡ b ^ i [MOD p] := Nat.mod_mod (b ^ i) p
  have hjn : b ^ i % p ≡ b ^ j [MOD p] := by
    rw [hres]
    exact Nat.mod_mod (b ^ j) p
  exact dlog_unique hb hp hpb hroot hi hj hin hjn

-- ============================================================
-- §8. ВИТРИНЫ: ПРОИЗВОЛЬНАЯ БАЗА (b = 3, p = 7) И БАЗА 10 (p = 7)
-- ============================================================

/-- База 3, p = 7: 3 — первообразный корень, T = 6, C = (3^6 − 1)/7 = 104. -/
theorem three_N : (3 ^ 6 - 1) / 7 = 104 := by norm_num

/-- Целочисленность: 7·104 = 3^6 − 1. -/
theorem three_mul_N : 7 * 104 = 3 ^ 6 - 1 := by norm_num

/-- Период: orderOf (3 : ZMod 7) = 6 (3 — первообразный корень). -/
theorem three_order : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm h0m
  interval_cases m <;> decide

/-- База 10, p = 7: orderOf (10 : ZMod 7) = 6. -/
theorem ten_order : orderOf (10 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm h0m
  interval_cases m <;> decide

/-- Витрина базы 3: шаги цикла вращений 104 → 312 → 208 → 624 → 416 → 520 → 104. -/
example : rot 3 6 104 = 312 := by norm_num [rot]
example : rot 3 6 312 = 208 := by norm_num [rot]
example : rot 3 6 208 = 624 := by norm_num [rot]
example : rot 3 6 624 = 416 := by norm_num [rot]
example : rot 3 6 416 = 520 := by norm_num [rot]
example : rot 3 6 520 = 104 := by norm_num [rot]

/-- Витрина базы 3: итерации сдвига дают умножения 104·(3^j mod 7). -/
example : (rot 3 6)^[2] 104 = 208 := by norm_num [rot, Function.iterate_succ_apply']
example : (rot 3 6)^[3] 104 = 624 := by norm_num [rot, Function.iterate_succ_apply']

/-- Витрина базы 10: 142857·2 = 285714 — сдвиг на 2 позиции (n ≡ 10^2 mod 7). -/
example : (rot 10 6)^[2] 142857 = 285714 := by
  norm_num [rot, Function.iterate_succ_apply']

/-- Применение части (a) к базе 3 (j = 2, n = 2 ≡ 3^2 mod 7): 104·2 = L_2(104). -/
example : 104 * 2 = (rot 3 6)^[2] 104 := by
  rw [← three_N]
  exact rotation_formula_a_of_orderOf (b := 3) (p := 7) (T := 6) (j := 2) (n := 2)
    (by norm_num) (by decide) (by norm_num) three_order (by norm_num) (by norm_num)
    (by decide)

/-- Применение части (c) к базе 3, p = 7: биекция {1,…,6} → вращения 104. -/
example : Set.BijOn
    (fun n => ((3 ^ (7 - 1) - 1) / 7 * n) % (3 ^ (7 - 1) - 1))
    (Set.Icc 1 (7 - 1))
    {y | ∃ j, j < 7 - 1 ∧ y = (rot 3 (7 - 1))^[j] ((3 ^ (7 - 1) - 1) / 7)} :=
  rotation_formula_c (by norm_num) (by decide) (by norm_num) three_order

/-- Применение части (c) к базе 10, p = 7: биекция {1,…,6} → вращения 142857. -/
example : Set.BijOn
    (fun n => ((10 ^ (7 - 1) - 1) / 7 * n) % (10 ^ (7 - 1) - 1))
    (Set.Icc 1 (7 - 1))
    {y | ∃ j, j < 7 - 1 ∧ y = (rot 10 (7 - 1))^[j] ((10 ^ (7 - 1) - 1) / 7)} :=
  rotation_formula_c (by norm_num) (by decide) (by norm_num) ten_order

end RotationFormula
