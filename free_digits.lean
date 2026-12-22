import Mathlib

-- ============================================================
-- free_digits.lean — ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ 2 (14o, «свободные цифры
-- unfolded-слоя», пул F2; on_reptend_prime_rus.tex 14o).
--
-- МАТЕМАТИКА. P простое, b_f < P — folded full-база (b_f — примитивный
-- корень mod P), unfolded база b_u = b_f + P. Тогда:
--   (1) ord_P(b_u) = P−1  (b_u ≡ b_f (mod P) — порядки равны);
--   (2) свободных цифр ровно b_f + 1: цифра m «свободна» = не встречается
--       в периоде 1/P в базе b_u. Диапазон цифр базы b_u: 0..b_u−1,
--       период даёт ровно P−1 РАЗЛИЧНЫХ цифр (цифра-функция
--       f(r) = r + ⌊b_f·r/P⌋ строго монотонна по остатку r ∈ 1..P−1,
--       остатки периода при ord = P−1 покрывают 1..P−1);
--   (3) 0 и b_u−1 = P+b_f−1 свободны всегда (f(r) ≥ 1 и f(r) ≤ P+b_f−2);
--       внутренних свободных b_f−1;
--   (4) свободные образуют АП {j·(b_u−1)/b_f : 0≤j≤b_f} ⟺ b_f | (P−1)
--       (156/156 против 0/7913; в Lean НЕ формализовано — см. конец файла).
-- Проверка: 1780 пар, 0 нарушений (ath/research/free_digits_theorem.py).
--
-- ФОРМАЛИЗАЦИЯ (самодостаточна: import Mathlib; namespace FreeDigits,
-- префикс fd_). Всё на ℕ. Цифра периода как функция остатка:
--   f(r) = r + ⌊b·r/P⌋ (длинное деление в базе P+b: цифра = ⌊(P+b)r/P⌋,
--   см. fd_digit_floor; мост к unfolded_reverse.lean ur_digit_floor).
-- «Использованные» цифры — образ строго монотонной f на остатках
-- r = 1..P−1 (Finset.range (P−1) ∋ r ↦ f(r+1)):
--   fd_used P b = {f(r+1) : r < P−1};
-- свободные — дополнение в диапазоне цифр 0..P+b−1 = range (P+b):
--   fd_free P b = range (P+b) \ fd_used P b.
-- Доказано (БЕЗ sorry):
--   * fd_f_step / fd_f_strict / fd_f_le — строгая монотонность f;
--   * fd_digit_floor / fd_rest_base / fd_period_digit — ⌊(P+b)·r/P⌋ = f(r),
--     остатки ((P+b)^i)%P = (b^i)%P, цифра позиции периода = f(остаток);
--   * fd_f_ge_r / fd_f_gt_zero / fd_f_le_top / fd_f_lt_base — диапазон
--     значений f на 1..P−1: [1, P+b−2] (значит 0 и P+b−1 не используются);
--   * fd_f_inj_on_used / fd_used_card — |fd_used| = P−1 (f инъективна);
--   * fd_used_sub — использованные ⊆ диапазон цифр (кардинал дополнения
--     корректен: Finset.card_sdiff);
--   * fd_zero_notin_used / fd_top_notin_used — (3): 0 и P+b−1 свободны;
--   * fd_free_mem / fd_zero_free_mem / fd_top_free_mem — критерий и
--     свободность крайних цифр;
--   * fd_free_card — (2): |свободных| = b+1 (P+b − (P−1) = b+1);
--   * fd_inner_free_card — внутренних свободных b−1 (без 0 и P+b−1);
--   * fd_cast_unfold / fd_order_same / fd_ord_unfold — (1): b_u ≡ b_f
--     (mod P) ⟹ orderOf (b_u : ZMod P) = orderOf (b_f : ZMod P) = P−1;
--   * fd_r_ne_zero / fd_d_in_used / fd_used_eq_digits — мост к периоду:
--     остатки периода ненулевые (P простое, (b,P)=1), все цифры периода
--     лежат в fd_used; при покрытии остатков (hsurj — верно для
--     примитивного корня) множества совпадают;
--   * fd_free_main / fd_user2 — сводные формулировки теоремы 14o.
-- Гипотезы (минимальные, на ℕ-уровне): hp1 : 1 < P; hb : 0 < b (b = b_f);
-- примитивность b_f: orderOf (b_f : ZMod P) = P−1 (нужна только для (1)
-- и для интерпретации «период»); взаимная простота: Nat.Coprime b P.
-- АП-критерий (4) оставлен как открытая цель (см. комментарий в конце).
-- ============================================================

namespace FreeDigits

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ: цифра-функция, остатки/цифры периода, использованные
--    и свободные цифры
-- ============================================================

/-- Цифра-функция unfolded базы P+b по остатку r:
f(r) = r + ⌊b·r/P⌋ (вторая форма ⌊(P+b)·r/P⌋ — см. fd_digit_floor).
b = b_f < P — folded база, P — простое. -/
def fd_f (p b : ℕ) (r : ℕ) : ℕ := r + (b * r) / p

/-- Остаток периода 1/P на позиции i в базе b (folded или unfolded — одно
и то же, см. fd_rest_base): r_i = (b^i) % P. -/
def fd_r (p b : ℕ) (i : ℕ) : ℕ := (b ^ i) % p

/-- Цифра периода на позиции i: d_i = f(r_i). -/
def fd_d (p b : ℕ) (i : ℕ) : ℕ := fd_f p b (fd_r p b i)

/-- ИСПОЛЬЗОВАННЫЕ цифры: значения f на остатках 1..P−1 периода
(при ord = P−1 остатки периода в точности 1..P−1; цифра-функция
определена на ℕ, остатки повторяются — image не дублирует). -/
def fd_used (p b : ℕ) : Finset ℕ :=
  (Finset.range (p - 1)).image (fun r : ℕ => fd_f p b (r + 1))

/-- СВОБОДНЫЕ цифры базы P+b: цифры 0..P+b−1 (= range (P+b)),
не встретившиеся в периоде. -/
def fd_free (p b : ℕ) : Finset ℕ :=
  Finset.range (p + b) \ fd_used p b

/-- Внутренние свободные: свободные без крайних 0 и P+b−1. -/
def fd_inner_free (p b : ℕ) : Finset ℕ :=
  fd_free p b \ ({0, p + b - 1} : Finset ℕ)

-- ============================================================
-- 2. МОСТ К ДЛИННОМУ ДЕЛЕНИЮ: ⌊(P+b)·r/P⌋ = f(r), остатки базы P+b
-- ============================================================

/-- Цифра длинного деления в базе p+b: ⌊(p+b)·r/p⌋ = f(r) = r + ⌊b·r/p⌋.
[копия unfolded_reverse.lean ur_digit_floor, rc=0] -/
theorem fd_digit_floor (p b r : ℕ) (hp : 0 < p) : ((p + b) * r) / p = fd_f p b r := by
  unfold fd_f
  set q : ℕ := (b * r) / p with hqdef
  have hs : (b * r) % p < p := Nat.mod_lt (b * r) hp
  have hq : q * p + (b * r) % p = b * r := by
    rw [hqdef]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (b * r) p
  have hdec : (p + b) * r = (r + q) * p + (b * r) % p := by
    calc
      (p + b) * r = p * r + b * r := by rw [add_mul]
      _ = p * r + (q * p + (b * r) % p) := by rw [hq]
      _ = (r + q) * p + (b * r) % p := by
        rw [add_mul]
        nlinarith
  have hm : ((p + b) * r) / p = r + q := by
    let s : ℕ := (b * r) % p
    have hs2 : s < p := by simpa [s] using hs
    have hdec2 : (p + b) * r = (r + q) * p + s := by simpa [s] using hdec
    apply Nat.div_eq_of_lt_le
    · nlinarith [hdec2]
    · nlinarith [hdec2, hs2]
  exact hm

/-- Остатки базы b_u = p+b совпадают с остатками folded базы b:
((p+b)^i) % p = (b^i) % p (так как p+b ≡ b mod p).
[копия ur_rest_base, rc=0] -/
theorem fd_rest_base (p b i : ℕ) : ((p + b) ^ i) % p = fd_r p b i := by
  unfold fd_r
  have hbase : p + b ≡ b [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod]
    simp
  exact Nat.ModEq.pow i hbase

/-- Цифра периода 1/P в базе p+b на позиции i (остаток r_i = ((p+b)^i)%p):
⌊(p+b)·r_i/p⌋ = f(r_i) = d_i. -/
theorem fd_period_digit (p b i : ℕ) (hp : 0 < p) :
    ((p + b) * (((p + b) ^ i) % p)) / p = fd_d p b i := by
  unfold fd_d
  rw [fd_rest_base p b i]
  rw [fd_digit_floor p b (fd_r p b i) hp]

-- ============================================================
-- 3. МОНОТОННОСТЬ f(r) = r + ⌊b·r/p⌋
-- ============================================================

/-- Шаг: f(r) < f(r+1) (приращение ≥ 1: ⌊b(r+1)/p⌋ ≥ ⌊br/p⌋).
[копия ur_f_step, rc=0] -/
theorem fd_f_step (p b r : ℕ) : fd_f p b r < fd_f p b (r + 1) := by
  unfold fd_f
  set q1 : ℕ := (b * r) / p with hq1
  set q2 : ℕ := (b * (r + 1)) / p with hq2
  have hq : q1 ≤ q2 := by
    rw [hq1, hq2]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left b (Nat.le_succ r))
  omega

/-- Строгая монотонность: r1 < r2 ⟹ f(r1) < f(r2). [копия ur_f_strict] -/
theorem fd_f_strict (p b r1 r2 : ℕ) (h : r1 < r2) : fd_f p b r1 < fd_f p b r2 := by
  revert h
  induction r2 with
  | zero =>
      intro h
      omega
  | succ r2 ih =>
      intro h
      have hle : r1 ≤ r2 := Nat.le_of_lt_succ h
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact lt_trans (ih hlt) (fd_f_step p b r2)
      · simpa [heq] using fd_f_step p b r2

/-- Слабая монотонность: r1 ≤ r2 ⟹ f(r1) ≤ f(r2). [копия ur_f_le] -/
theorem fd_f_le (p b r1 r2 : ℕ) (h : r1 ≤ r2) : fd_f p b r1 ≤ fd_f p b r2 := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (fd_f_strict p b r1 r2 hlt)
  · simp [heq]

-- ============================================================
-- 4. ДИАПАЗОН ЗНАЧЕНИЙ f НА 1..P−1: [1, P+b−2]
-- ============================================================

/-- Нижняя оценка: f(r) ≥ r (слагаемое ⌊b·r/p⌋ ≥ 0). -/
theorem fd_f_ge_r (p b r : ℕ) : r ≤ fd_f p b r := by
  unfold fd_f
  have hq : 0 ≤ (b * r) / p := Nat.zero_le ((b * r) / p)
  omega

/-- f(r) > 0 при r > 0 (следствие f(r) ≥ r). -/
theorem fd_f_gt_zero (p b r : ℕ) (hr : 0 < r) : 0 < fd_f p b r := by
  exact lt_of_lt_of_le hr (fd_f_ge_r p b r)

/-- Верхняя оценка: при 0 < b и r < p (остаток периода) f(r) ≤ p+b−2.
Доказательство: ⌊b·r/p⌋ < b (r < p ⟹ b·r < b·p), значит частное ≤ b−1,
а f(r) = r + ⌊·⌋ ≤ (p−1) + (b−1) = p+b−2. -/
theorem fd_f_le_top (p b r : ℕ) (hb : 0 < b) (hrp : r < p) :
    fd_f p b r ≤ p + b - 2 := by
  unfold fd_f
  set q : ℕ := (b * r) / p with hqdef
  have hq : q < b := by
    rw [hqdef]
    have hb1 : b * r < b * p := (Nat.mul_lt_mul_left hb).mpr hrp
    have hb2 : b * r < p * b := by simpa [Nat.mul_comm] using hb1
    exact Nat.div_lt_of_lt_mul hb2
  have hrle : r ≤ p - 1 := by omega
  omega

/-- Значение f(r) — корректная цифра базы p+b: f(r) < p+b
(следствие f(r) ≤ p+b−2 < p+b при r < p). -/
theorem fd_f_lt_base (p b r : ℕ) (hb : 0 < b) (hrp : r < p) :
    fd_f p b r < p + b := by
  have hle := fd_f_le_top p b r hb hrp
  omega

-- ============================================================
-- 5. ИСПОЛЬЗОВАННЫЕ ЦИФРЫ: инъективность f, кардинал, диапазон
-- ============================================================

/-- f инъективна на {r+1 : r < P−1} = {1..P−1} (из строгой монотонности). -/
theorem fd_f_inj_on_used (p b : ℕ) :
    Set.InjOn (fun r : ℕ => fd_f p b (r + 1)) (Finset.range (p - 1) : Set ℕ) := by
  intro a ha c hc h
  by_contra hne
  have hac : a < c ∨ c < a := lt_or_gt_of_ne hne
  rcases hac with hac | hca
  · have hlt : fd_f p b (a + 1) < fd_f p b (c + 1) :=
      fd_f_strict p b (a + 1) (c + 1) (by omega)
    exact (ne_of_lt hlt) h
  · have hlt : fd_f p b (c + 1) < fd_f p b (a + 1) :=
      fd_f_strict p b (c + 1) (a + 1) (by omega)
    exact (ne_of_lt hlt) h.symm

/-- Число использованных цифр равно P−1 (по одному значению на каждый
остаток периода r = 1..P−1; период полный). -/
theorem fd_used_card (p b : ℕ) : (fd_used p b).card = p - 1 := by
  unfold fd_used
  rw [Finset.card_image_of_injOn (fd_f_inj_on_used p b)]
  exact Finset.card_range (p - 1)

/-- Использованные цифры лежат в диапазоне цифр базы p+b: 0..p+b−1
(значит дополнение fd_free корректно и |fd_free| = (p+b) − |fd_used|). -/
theorem fd_used_sub (p b : ℕ) (hp1 : 1 < p) (hb : 0 < b) :
    fd_used p b ⊆ Finset.range (p + b) := by
  intro m hm
  unfold fd_used at hm
  rw [Finset.mem_image] at hm
  rcases hm with ⟨r, hr, rfl⟩
  rw [Finset.mem_range]
  have hr' : r + 1 < p := by
    have hle : r + 1 ≤ p - 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    omega
  exact fd_f_lt_base p b (r + 1) hb hr'

-- ============================================================
-- 6. КРАЙНИЕ ЦИФРЫ 0 И P+b−1 СВОБОДНЫ (теорема (3))
-- ============================================================

/-- 0 не используется: f(r) ≥ 1 при r ≥ 1, а все использованные значения
суть f(r+1), r+1 ≥ 1. -/
theorem fd_zero_notin_used (p b : ℕ) : 0 ∉ fd_used p b := by
  intro hm
  unfold fd_used at hm
  rw [Finset.mem_image] at hm
  rcases hm with ⟨r, hr, h⟩
  have hpos : 0 < fd_f p b (r + 1) := fd_f_gt_zero p b (r + 1) (Nat.succ_pos r)
  omega

/-- P+b−1 (максимальная цифра базы P+b) не используется: все значения
f(r), r ≤ P−1, ≤ P+b−2 < P+b−1. -/
theorem fd_top_notin_used (p b : ℕ) (hp1 : 1 < p) (hb : 0 < b) :
    p + b - 1 ∉ fd_used p b := by
  intro hm
  unfold fd_used at hm
  rw [Finset.mem_image] at hm
  rcases hm with ⟨r, hr, h⟩
  have hr' : r + 1 < p := by
    have hle : r + 1 ≤ p - 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    omega
  have hle2 : fd_f p b (r + 1) ≤ p + b - 2 := fd_f_le_top p b (r + 1) hb hr'
  omega

/-- Критерий свободности: m свободна ⟺ m — цифра базы (m < P+b)
и m не использована. -/
theorem fd_free_mem (p b m : ℕ) : m ∈ fd_free p b ↔ m < p + b ∧ m ∉ fd_used p b := by
  unfold fd_free
  simp

/-- (3, часть 1): цифра 0 свободна всегда. -/
theorem fd_zero_free_mem (p b : ℕ) (hp1 : 1 < p) : 0 ∈ fd_free p b := by
  rw [fd_free_mem]
  constructor
  · omega
  · exact fd_zero_notin_used p b

/-- (3, часть 2): максимальная цифра P+b−1 свободна всегда. -/
theorem fd_top_free_mem (p b : ℕ) (hp1 : 1 < p) (hb : 0 < b) :
    p + b - 1 ∈ fd_free p b := by
  rw [fd_free_mem]
  constructor
  · omega
  · exact fd_top_notin_used p b hp1 hb

-- ============================================================
-- 7. КАРДИНАЛЫ: |свободных| = b+1, внутренних = b−1 (теорема (2))
-- ============================================================

/-- (2): свободных цифр ровно b+1 = b_f+1. Счёт:
диапазон цифр базы p+b имеет p+b значений; период использует p−1
(все различны — инъективность f); свободных = (p+b) − (p−1) = b+1. -/
theorem fd_free_card (p b : ℕ) (hp1 : 1 < p) (hb : 0 < b) :
    (fd_free p b).card = b + 1 := by
  unfold fd_free
  rw [Finset.card_sdiff]
  have hint : (fd_used p b ∩ Finset.range (p + b)).card = (fd_used p b).card := by
    have heq : fd_used p b ∩ Finset.range (p + b) = fd_used p b :=
      (Finset.inter_eq_left.mpr (fd_used_sub p b hp1 hb))
    rw [heq]
  rw [hint]
  rw [fd_used_card]
  rw [Finset.card_range]
  omega

/-- Крайние свободные {0, P+b−1} ⊆ fd_free (для вычитания). -/
theorem fd_extremes_sub_free (p b : ℕ) (hp1 : 1 < p) (hb : 0 < b) :
    ({0, p + b - 1} : Finset ℕ) ⊆ fd_free p b := by
  intro m hm
  rw [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm0 | hmt
  · rw [hm0]
    exact fd_zero_free_mem p b hp1
  · rw [hmt]
    exact fd_top_free_mem p b hp1 hb

/-- Внутренних свободных цифр ровно b−1 = b_f−1
(всего b+1, из них две крайние 0 и P+b−1). -/
theorem fd_inner_free_card (p b : ℕ) (hp1 : 1 < p) (hb : 0 < b) :
    (fd_inner_free p b).card = b - 1 := by
  unfold fd_inner_free
  rw [Finset.card_sdiff]
  have hint : ({0, p + b - 1} : Finset ℕ) ∩ fd_free p b = ({0, p + b - 1} : Finset ℕ) :=
    (Finset.inter_eq_left.mpr (fd_extremes_sub_free p b hp1 hb))
  rw [hint]
  have hc2 : ({0, p + b - 1} : Finset ℕ).card = 2 := by
    have hne : 0 ≠ p + b - 1 := by omega
    simp [hne]
  rw [hc2]
  rw [fd_free_card p b hp1 hb]
  omega

-- ============================================================
-- 8. ПОРЯДОК (1): b_u = P+b_f ≡ b_f (mod P) ⟹ ord_P(b_u) = ord_P(b_f)
-- ============================================================

/-- Каст: unfolded база P+b и folded база b — один элемент ZMod P
(P+b ≡ b mod P). -/
lemma fd_cast_unfold (p b : ℕ) : ((p + b : ℕ) : ZMod p) = (b : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff' (p + b) b p).mpr (by
    calc
      (p + b) % p = (p % p + b % p) % p := by rw [Nat.add_mod]
      _ = (0 + b % p) % p := by rw [Nat.mod_self]
      _ = b % p := by simp)

/-- (1, лемма): порядки равны — orderOf (b_u : ZMod P) = orderOf (b_f : ZMod P)
(равенство элементов мультипликативной группы ZMod P). -/
theorem fd_order_same (p b : ℕ) :
    orderOf ((p + b : ℕ) : ZMod p) = orderOf (b : ZMod p) := by
  rw [fd_cast_unfold]

/-- (1): если b_f — примитивный корень mod P (orderOf (b_f : ZMod P) = P−1),
то и unfolded база b_u = P+b_f имеет порядок P−1. -/
theorem fd_ord_unfold (p b : ℕ) (hord : orderOf (b : ZMod p) = p - 1) :
    orderOf ((p + b : ℕ) : ZMod p) = p - 1 := by
  rw [fd_order_same p b]
  exact hord

-- ============================================================
-- 9. МОСТ К ПЕРИОДУ 1/P (для интерпретации «свободная = не в периоде»)
-- ============================================================

/-- Если простое p не делит b, то p не делит ни одну степень b^i.
[копия osy_prime_not_dvd_pow, rc=0] -/
theorem fd_prime_not_dvd_pow {p b i : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ b) :
    ¬ p ∣ b ^ i := by
  intro hbi
  induction i with
  | zero =>
      have hp1 : p ∣ 1 := by simpa using hbi
      have : p = 1 := Nat.dvd_one.mp hp1
      have h1p : 1 < p := hp.one_lt
      omega
  | succ i ih =>
      have hfac : p ∣ b ^ i * b := by
        simpa [pow_succ] using hbi
      rcases (Nat.Prime.dvd_mul hp).mp hfac with hpbi | hpb
      · exact ih hpbi
      · exact h hpb

/-- (b, P) = 1 ⟹ P ∤ b (P простое). -/
theorem fd_b_not_dvd (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) : ¬ p ∣ b := by
  intro hb
  have hg : p ∣ Nat.gcd b p := Nat.dvd_gcd hb (dvd_refl p)
  have hg1 : Nat.gcd b p = 1 := hcop.gcd_eq_one
  have hp1 : p = 1 := (Nat.dvd_one.mp (by simpa [hg1] using hg))
  have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  omega

/-- Остаток периода меньше P. -/
lemma fd_r_lt (p b i : ℕ) (hp : 0 < p) : fd_r p b i < p := by
  unfold fd_r
  exact Nat.mod_lt (b ^ i) hp

/-- Остаток периода ненулевой: P простое, (b,P)=1 ⟹ p ∤ b^i ⟹ r_i ≠ 0
(остатки периода лежат в 1..P−1). -/
theorem fd_r_ne_zero (p b i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    fd_r p b i ≠ 0 := by
  unfold fd_r
  intro hz
  have hpd : p ∣ b ^ i := Nat.dvd_of_mod_eq_zero hz
  exact (fd_prime_not_dvd_pow (Fact.out : p.Prime) (fd_b_not_dvd p b hcop)) hpd

/-- Цифра периода d_i = f(r_i) использована (r_i ∈ 1..P−1, а использованные
суть f(1..P−1)). Верно для любой позиции i. -/
theorem fd_d_in_used (p b i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    fd_d p b i ∈ fd_used p b := by
  unfold fd_d fd_used
  rw [Finset.mem_image]
  have hne : fd_r p b i ≠ 0 := fd_r_ne_zero p b i hcop
  have hpos : 0 < fd_r p b i := Nat.pos_of_ne_zero hne
  have hp1 : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  have hlt : fd_r p b i < p := fd_r_lt p b i (by omega)
  refine ⟨fd_r p b i - 1, ?_, ?_⟩
  · rw [Finset.mem_range]
    omega
  · exact congrArg (fd_f p b) (by omega)

/-- Равенство множеств «цифры периода» = «использованные» при покрытии
остатков: если остатки (b^i) % P за i < P−1 пробегают все 1..P−1
(hsurj — выполнено для примитивного корня b_f, т.к. период полный),
то множества цифр периода и fd_used совпадают. -/
theorem fd_used_eq_digits (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hsurj : ∀ r : ℕ, 0 < r → r < p →
      ∃ i : ℕ, i < p - 1 ∧ fd_r p b i = r) :
    fd_used p b = (Finset.range (p - 1)).image (fun i : ℕ => fd_d p b i) := by
  unfold fd_used
  ext m
  constructor
  · intro hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨r, hr, rfl⟩
    rw [Finset.mem_image]
    have hpos : 0 < r + 1 := Nat.succ_pos r
    have hp1 : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    have hrp : r + 1 < p := by
      have hle : r + 1 ≤ p - 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
      omega
    rcases hsurj (r + 1) hpos hrp with ⟨i, hi, hri⟩
    refine ⟨i, ?_, ?_⟩
    · exact Finset.mem_range.mpr hi
    · unfold fd_d
      rw [hri]
  · intro hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨i, hi, hm⟩
    rw [Finset.mem_image]
    have hne : fd_r p b i ≠ 0 := fd_r_ne_zero p b i hcop
    have hpos : 0 < fd_r p b i := Nat.pos_of_ne_zero hne
    have hp1 : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    have hlt : fd_r p b i < p := fd_r_lt p b i (by omega)
    refine ⟨fd_r p b i - 1, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · unfold fd_d at hm
      rw [← hm]
      exact congrArg (fd_f p b) (by omega)

-- ============================================================
-- 10. СВОДНЫЕ ФОРМУЛИРОВКИ ТЕОРЕМЫ 14o
-- ============================================================

/-- Сводка (2)+(3): |свободных| = b+1, 0 и P+b−1 свободны,
внутренних свободных b−1. -/
theorem fd_free_main (p b : ℕ) (hp1 : 1 < p) (hb : 0 < b) :
    (fd_free p b).card = b + 1 ∧ 0 ∈ fd_free p b ∧ p + b - 1 ∈ fd_free p b
      ∧ (fd_inner_free p b).card = b - 1 := by
  constructor
  · exact fd_free_card p b hp1 hb
  constructor
  · exact fd_zero_free_mem p b hp1
  constructor
  · exact fd_top_free_mem p b hp1 hb
  exact fd_inner_free_card p b hp1 hb

/-- ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ 2 (14o, свободные цифры unfolded-слоя):
P простое, b_f = b < P — folded full-база (примитивный корень:
orderOf (b : ZMod P) = P−1), unfolded база b_u = P+b. Тогда:
(1) ord_P(b_u) = P−1 (та же residue-класса, что у b_f);
(2) свободных цифр (не входящих в период 1/P в базе b_u) ровно b_f+1;
(3) 0 и b_u−1 = P+b−1 свободны всегда.
(АП-критерий (4) — см. комментарий в конце файла.) -/
theorem fd_user2 (p b : ℕ) [Fact p.Prime] (hord : orderOf (b : ZMod p) = p - 1)
    (hb_pos : 0 < b) (_hb_lt : b < p) :
    orderOf ((p + b : ℕ) : ZMod p) = p - 1
      ∧ (fd_free p b).card = b + 1
      ∧ 0 ∈ fd_free p b
      ∧ p + b - 1 ∈ fd_free p b
      ∧ (fd_inner_free p b).card = b - 1 := by
  have hp1 : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  constructor
  · exact fd_ord_unfold p b hord
  · exact fd_free_main p b hp1 hb_pos

-- ============================================================
-- 11. ОТКРЫТАЯ ЦЕЛЬ: АП-КРИТЕРИЙ (4)
-- ============================================================
-- Свободные цифры образуют арифметическую прогрессию
--   {j·(b_u−1)/b_f : 0 ≤ j ≤ b_f} = {j·((p+b−1)/b) : 0 ≤ j ≤ b}
-- тогда и только тогда, когда b_f | (P−1) (проверено 156/156 против
-- 0/7913 пар). В терминах настоящего файла (шаг s = (p+b−1)/b корректен
-- ⟺ b | p−1, т.к. p+b−1 ≡ p−1 (mod b)):
--   fd_ap_free p b := (Finset.range (b + 1)).image (fun j : ℕ => j * ((p + b - 1) / b))
--   НЕ ДОКАЗАНО:  (b ∣ p - 1) → fd_free p b = fd_ap_free p b
-- и обратно. Математическая суть: при b | p−1 (p−1 = k·b) шаг s = k+1,
-- и f(r) = r + ⌊b·r/p⌋ пробегает ровно все не-кратные (k+1) числа
-- из [1, p+b−2]; при b ∤ p−1 хотя бы один «скачок» частного ⌊b·r/p⌋
-- сдвигает дырку с кратной позиции (свободные ≠ АП). Требует аккуратного
-- разбора значений ⌊b·r/p⌋ на интервалах r ∈ [q·p/b, (q+1)·p/b) —
-- оставлено на будущую итерацию (здесь rc=0 на пунктах (1)–(3)).

end FreeDigits
