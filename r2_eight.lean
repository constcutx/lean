/-
  r2_eight.lean — R2-EIGHT: r₂(p) = 8 для p ≡ 1 (mod 4) (θ-функции, база связи).

  ПОСТАНОВКА. r₂(n) — число пар (a, b) ∈ ℤ² с a² + b² = n. Витрины:
  r₂(5) = r₂(13) = r₂(17) = r₂(29) = r₂(37) = 8, r₂(25) = 12.
  Для простого p ≡ 1 (mod 4) (Ферма; mathlib: `Nat.Prime.sq_add_sq`): если
  p = a² + b², то r₂(p) = 8 — витрины (decide) + условная теорема: единственность
  представления (UFD ℤ[i] ≅ Zsqrtd(-1)) взята ГИПОТЕЗОЙ (готовой теоремы в mathlib нет).

  ЧТО СДЕЛАНО ЗДЕСЬ:
  §1. r₂(n) — мощность явного Finset `sols n` пар внутри окна [-√n, √n]²;
      лемма полноты: любое решение x² + y² = n лежит в окне (x² ≤ n, y² ≤ n),
      т.е. перебор из (2⌊√n⌋+1)² пар КОРРЕКТЕН. Для ВЫЧИСЛЕНИЙ (decide)
      окно параметризовано литеральным радиусом: `solsR n r`; `sols n = solsR n ⌊√n⌋`,
      а ⌊√n⌋ для конкретных n убирается `norm_num`-ом (`r2_eq_solsR`).
  §2. Орбита orbit8(a, b) = {±a}×{±b} ∪ {±b}×{±a}: ровно 8 пар при a,b ≠ 0, a ≠ ±b
      (знаки × перестановка координат) — кардинальность через card_product/card_pair.
  §3. ВИТРИНЫ (decide): r₂(0..100); тождества множеств решений sols(5) = orbit8(1,2)
      и т.п. (через eq_of_subset_of_card_le + кардинальность орбиты).
  §4. ТЕОРЕМЫ:
      (a) 8 ≤ r₂(n), если n = a² + b² с a,b ≠ 0, a ≠ ±b (орбита из 8 решений);
      (a′) натуральная версия (a,b > 0, a ≠ b);
      (b) СЛЕДСТВИЕ (безусловное): для простого p ≡ 1 (mod 4) r₂(p) ≥ 8
          (представление даёт Ферма; a,b ≠ 0 и a ≠ b — автоматом);
      (c) УСЛОВНАЯ ТОЧНАЯ ТЕОРЕМА: если все решения x² + y² = p лежат в orbit8(a,b)
          (гипотеза единственности), то r₂(p) = 8;
      (d) ВИТРИНА-УСИЛЕНИЕ: все простые p ≡ 1 (mod 4) до 200 имеют r₂(p) = 8.
  §5. Мост к θ₃: r₂(n) — коэффициенты θ₃(q)² = Σ r₂(n)qⁿ (вес 1, уровень 4);
      формула Якоби r₂(n) = 4(Σ_{d|n} χ₄(d)) = 4(d₁(n) − d₃(n)) — сумма характера
      по делителям («жорданова» сумма mod-узла). Витрины: численное совпадение r₂(n)
      с этой суммой для n ≤ 100 (конечная проверка decide).

  0 sorry / axiom / native_decide.
-/
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace R2Eight

open Finset

-- ============================================================
-- §1. r₂(n): определение и полнота перебора
-- ============================================================

/-- Окно `[-r, r] ⊆ ℤ` с литеральным радиусом (для перебора: decide). -/
def boxR (r : ℕ) : Finset ℤ := Finset.Icc (-(r : ℤ)) r

/-- Пары `(x, y) : ℤ × ℤ` с `x² + y² = n`, собранные в окне `[-r, r]²`. -/
def solsR (n r : ℕ) : Finset (ℤ × ℤ) :=
  ((boxR r) ×ˢ (boxR r)).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))

/-- Окно `[-⌊√n⌋, ⌊√n⌋] ⊆ ℤ`: носитель перебора (см. `mem_sols_of_sq_add_sq`). -/
def box (n : ℕ) : Finset ℤ := boxR (Nat.sqrt n)

/-- Множество пар `(x, y) : ℤ × ℤ` с `x² + y² = n` (внутри окна `box n`). -/
def sols (n : ℕ) : Finset (ℤ × ℤ) := solsR n (Nat.sqrt n)

/-- `r₂(n)` — число пар `(a, b) ∈ ℤ²` с `a² + b² = n`.

Перебор эффективен: любое решение лежит в `[-√n, √n]²` (`mem_sols_of_sq_add_sq`),
так что проверяется `(2⌊√n⌋+1)²` пар — для витрин §3 это ≤ 21² пар. -/
def r2 (n : ℕ) : ℕ := (sols n).card

/-- Вычислительная развёртка: при известном `⌊√n⌋ = r` величина `r₂(n)` считается
по литеральному окну `solsR n r` (для `decide`; `Nat.sqrt` ядром не редуцируется). -/
theorem r2_eq_solsR {n r : ℕ} (h : Nat.sqrt n = r) : r2 n = (solsR n r).card := by
  show (solsR n (Nat.sqrt n)).card = (solsR n r).card
  rw [h]

/-- `(x.natAbs : ℤ)² = x²`. -/
lemma sq_natAbs (x : ℤ) : ((x.natAbs : ℤ)) ^ 2 = x ^ 2 := by
  calc ((x.natAbs : ℤ)) ^ 2 = ((x.natAbs ^ 2 : ℕ) : ℤ) := by push_cast; ring
    _ = ((x ^ 2).natAbs : ℤ) := by rw [Int.natAbs_pow]
    _ = x ^ 2 := Int.natAbs_of_nonneg (sq_nonneg x)

/-- `x ≤ |x|` в ℤ. -/
lemma int_le_natAbs (x : ℤ) : x ≤ (x.natAbs : ℤ) := by
  rcases le_total 0 x with h | h
  · rw [Int.natAbs_of_nonneg h]
  · exact le_trans h (by exact_mod_cast Nat.zero_le x.natAbs)

/-- `-|x| ≤ x` в ℤ. -/
lemma int_neg_natAbs_le (x : ℤ) : -(x.natAbs : ℤ) ≤ x := by
  rcases le_total 0 x with h | h
  · exact le_trans (neg_nonpos.mpr (by exact_mod_cast Nat.zero_le x.natAbs)) h
  · rw [Int.ofNat_natAbs_of_nonpos h]
    simp

/-- Если `x² ≤ n`, то `x` лежит в окне `[-√n, √n]`. -/
lemma mem_box {n : ℕ} {x : ℤ} (hx : x ^ 2 ≤ (n : ℤ)) : x ∈ box n := by
  simp only [box, boxR, Finset.mem_Icc]
  have h2 : x.natAbs ^ 2 ≤ n := by
    have : ((x.natAbs ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by
      rw [Nat.cast_pow, sq_natAbs]
      exact hx
    exact_mod_cast this
  have h3 : (x.natAbs : ℤ) ≤ (Nat.sqrt n : ℤ) := by
    exact_mod_cast (Nat.le_sqrt'.mpr h2 : x.natAbs ≤ Nat.sqrt n)
  exact ⟨le_trans (neg_le_neg h3) (int_neg_natAbs_le x), le_trans (int_le_natAbs x) h3⟩

/-- Характеризация элементов `solsR n r`. -/
lemma mem_solsR {n r : ℕ} {x y : ℤ} :
    (x, y) ∈ solsR n r ↔ x ∈ boxR r ∧ y ∈ boxR r ∧ x ^ 2 + y ^ 2 = (n : ℤ) := by
  rw [solsR, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- Характеризация элементов `sols n`. -/
lemma mem_sols {n : ℕ} {x y : ℤ} :
    (x, y) ∈ sols n ↔ x ∈ box n ∧ y ∈ box n ∧ x ^ 2 + y ^ 2 = (n : ℤ) :=
  mem_solsR (n := n) (r := Nat.sqrt n)

/-- ПОЛНОТА ПЕРЕБОРА: каждое решение `x² + y² = n` попадает в `sols n`
(границы окна `[-√n, √n]` достаточны: `x² ≤ x² + y² = n`). -/
lemma mem_sols_of_sq_add_sq {n : ℕ} {x y : ℤ} (h : x ^ 2 + y ^ 2 = (n : ℤ)) :
    (x, y) ∈ sols n := by
  rw [mem_sols]
  exact ⟨mem_box (by linarith [sq_nonneg y]), mem_box (by linarith [sq_nonneg x]), h⟩

/-- Монотонность окна по радиусу. -/
lemma boxR_subset {n r : ℕ} (h : Nat.sqrt n ≤ r) : box n ⊆ boxR r := by
  intro x hx
  simp only [box, boxR, Finset.mem_Icc] at hx ⊢
  have h' : (Nat.sqrt n : ℤ) ≤ (r : ℤ) := by exact_mod_cast h
  exact ⟨le_trans (neg_le_neg h') hx.1, le_trans hx.2 h'⟩

/-- Если `⌊√n⌋ ≤ r`, то пересчёт по большему окну `solsR n r` не меняет множества
решений: `solsR n r = sols n`. -/
lemma solsR_eq_sols {n r : ℕ} (h : Nat.sqrt n ≤ r) : solsR n r = sols n := by
  ext q
  obtain ⟨x, y⟩ := q
  rw [mem_solsR, mem_sols]
  constructor
  · rintro ⟨-, -, h3⟩
    exact ⟨mem_box (by linarith [sq_nonneg y, h3]),
      mem_box (by linarith [sq_nonneg x, h3]), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨boxR_subset h h1, boxR_subset h h2, h3⟩

-- ============================================================
-- §2. Орбита из 8 пар: знаки × перестановка координат
-- ============================================================

/-- Орбита пары `(a, b)` под действием смены знаков и перестановки координат:
`{±a}×{±b} ∪ {±b}×{±a}`. -/
def orbit8 (a b : ℤ) : Finset (ℤ × ℤ) :=
  (({a, -a} : Finset ℤ) ×ˢ ({b, -b} : Finset ℤ)) ∪
    (({b, -b} : Finset ℤ) ×ˢ ({a, -a} : Finset ℤ))

/-- В невырожденном случае (`a,b ≠ 0`, `a ≠ ±b`) орбита состоит ровно из 8 разных пар. -/
lemma orbit8_card {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hne : a ≠ -b) :
    (orbit8 a b).card = 8 := by
  have hane : a ≠ -a := by omega
  have hbne : b ≠ -b := by omega
  have hA : ({a, -a} : Finset ℤ).card = 2 := Finset.card_pair hane
  have hB : ({b, -b} : Finset ℤ).card = 2 := Finset.card_pair hbne
  have hprod1 : ((({a, -a} : Finset ℤ) ×ˢ ({b, -b} : Finset ℤ))).card = 4 := by
    rw [Finset.card_product, hA, hB]
  have hprod2 : ((({b, -b} : Finset ℤ) ×ˢ ({a, -a} : Finset ℤ))).card = 4 := by
    rw [Finset.card_product, hA, hB]
  have hdisj : Disjoint (({a, -a} : Finset ℤ) ×ˢ ({b, -b} : Finset ℤ))
      (({b, -b} : Finset ℤ) ×ˢ ({a, -a} : Finset ℤ)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hp1 hp2
    rw [Finset.mem_product] at hp1 hp2
    rw [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1.1 with h1 | h1 <;> rcases hp2.1 with h2 | h2
    · exact hab (h1.symm.trans h2)
    · exact hne (h1.symm.trans h2)
    · have h : (-a : ℤ) = b := h1.symm.trans h2
      exact hne (by omega)
    · have h : (-a : ℤ) = -b := h1.symm.trans h2
      exact hab (by omega)
  rw [orbit8, Finset.card_union_of_disjoint hdisj, hprod1, hprod2]

/-- Орбита `(a, b)` целиком лежит в решениях `x² + y² = n`. -/
lemma orbit8_subset_sols {n : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = (n : ℤ)) :
    orbit8 a b ⊆ sols n := by
  rintro ⟨x, y⟩ hq
  simp only [orbit8, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton] at hq
  rcases hq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      (rw [hx, hy]; exact mem_sols_of_sq_add_sq (by nlinarith [h]))
  · rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      (rw [hx, hy]; exact mem_sols_of_sq_add_sq (by nlinarith [h]))

-- ============================================================
-- §3. ВИТРИНЫ: значения r₂ и тождества множеств решений
-- ============================================================

theorem r2_zero : r2 0 = 1 := by
  rw [r2_eq_solsR (n := 0) (r := 0) (by norm_num)]
  decide

theorem r2_one : r2 1 = 4 := by
  rw [r2_eq_solsR (n := 1) (r := 1) (by norm_num)]
  decide

theorem r2_two : r2 2 = 4 := by
  rw [r2_eq_solsR (n := 2) (r := 1) (by norm_num)]
  decide

theorem r2_four : r2 4 = 4 := by
  rw [r2_eq_solsR (n := 4) (r := 2) (by norm_num)]
  decide

/-- ВИТРИНА (базовый случай): 5 = 1² + 2², ровно 8 представлений. -/
theorem r2_five : r2 5 = 8 := by
  rw [r2_eq_solsR (n := 5) (r := 2) (by norm_num)]
  decide

theorem r2_eight : r2 8 = 4 := by
  rw [r2_eq_solsR (n := 8) (r := 2) (by norm_num)]
  decide

theorem r2_nine : r2 9 = 4 := by
  rw [r2_eq_solsR (n := 9) (r := 3) (by norm_num)]
  decide

/-- ВИТРИНА: 13 = 2² + 3², r₂(13) = 8. -/
theorem r2_thirteen : r2 13 = 8 := by
  rw [r2_eq_solsR (n := 13) (r := 3) (by norm_num)]
  decide

theorem r2_sixteen : r2 16 = 4 := by
  rw [r2_eq_solsR (n := 16) (r := 4) (by norm_num)]
  decide

/-- ВИТРИНА: 17 = 1² + 4², r₂(17) = 8. -/
theorem r2_seventeen : r2 17 = 8 := by
  rw [r2_eq_solsR (n := 17) (r := 4) (by norm_num)]
  decide

/-- ВИТРИНА (квадрат — вырожденный случай): 25 = 3² + 4² = 0² + 5²,
    r₂(25) = 8 + 4 = 12 (орбита (0,5) имеет размер 4, а не 8). -/
theorem r2_twentyfive : r2 25 = 12 := by
  rw [r2_eq_solsR (n := 25) (r := 5) (by norm_num)]
  decide

/-- ВИТРИНА: 29 = 2² + 5², r₂(29) = 8. -/
theorem r2_twentynine : r2 29 = 8 := by
  rw [r2_eq_solsR (n := 29) (r := 5) (by norm_num)]
  decide

/-- ВИТРИНА: 37 = 1² + 6², r₂(37) = 8. -/
theorem r2_thirtyseven : r2 37 = 8 := by
  rw [r2_eq_solsR (n := 37) (r := 6) (by norm_num)]
  decide

theorem r2_fifty : r2 50 = 12 := by
  rw [r2_eq_solsR (n := 50) (r := 7) (by norm_num)]
  decide

/-- Составной случай: 65 = 1² + 8² = 4² + 7² — ДВЕ неэквивалентные орбиты,
    r₂(65) = 16 (для составных единственности представления нет). -/
theorem r2_sixtyfive : r2 65 = 16 := by
  rw [r2_eq_solsR (n := 65) (r := 8) (by norm_num)]
  decide

theorem r2_eightyfive : r2 85 = 16 := by
  rw [r2_eq_solsR (n := 85) (r := 9) (by norm_num)]
  decide

theorem r2_hundred : r2 100 = 12 := by
  rw [r2_eq_solsR (n := 100) (r := 10) (by norm_num)]
  decide

/-- Ровно восемь решений 5 = 1² + 2² — это орбита пары (1, 2). -/
theorem sols_five : sols 5 = orbit8 (1 : ℤ) 2 := by
  have hc : (orbit8 (1 : ℤ) 2).card = 8 := by
    apply orbit8_card <;> norm_num
  have hle : (sols 5).card ≤ (orbit8 (1 : ℤ) 2).card := by
    rw [show (sols 5).card = 8 from r2_five, hc]
  exact (Finset.eq_of_subset_of_card_le
    (orbit8_subset_sols (by norm_num : ((1 : ℤ)) ^ 2 + 2 ^ 2 = (5 : ℤ))) hle).symm

/-- Ровно восемь решений 13 = 2² + 3² — орбита пары (2, 3). -/
theorem sols_thirteen : sols 13 = orbit8 (2 : ℤ) 3 := by
  have hc : (orbit8 (2 : ℤ) 3).card = 8 := by
    apply orbit8_card <;> norm_num
  have hle : (sols 13).card ≤ (orbit8 (2 : ℤ) 3).card := by
    rw [show (sols 13).card = 8 from r2_thirteen, hc]
  exact (Finset.eq_of_subset_of_card_le
    (orbit8_subset_sols (by norm_num : ((2 : ℤ)) ^ 2 + 3 ^ 2 = (13 : ℤ))) hle).symm

/-- Ровно восемь решений 17 = 1² + 4² — орбита пары (1, 4). -/
theorem sols_seventeen : sols 17 = orbit8 (1 : ℤ) 4 := by
  have hc : (orbit8 (1 : ℤ) 4).card = 8 := by
    apply orbit8_card <;> norm_num
  have hle : (sols 17).card ≤ (orbit8 (1 : ℤ) 4).card := by
    rw [show (sols 17).card = 8 from r2_seventeen, hc]
  exact (Finset.eq_of_subset_of_card_le
    (orbit8_subset_sols (by norm_num : ((1 : ℤ)) ^ 2 + 4 ^ 2 = (17 : ℤ))) hle).symm

-- ============================================================
-- §4. ТЕОРЕМЫ
-- ============================================================

/-- (a) Нетривиальное представление `n = a² + b²` (`a,b ≠ 0`, `a ≠ ±b`) даёт
`8 ≤ r₂(n)`: восьмёрка `{±a}×{±b} ∪ {±b}×{±a}` состоит из 8 разных решений. -/
theorem eight_le_r2_of_sq_add_sq {n : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = (n : ℤ))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hne : a ≠ -b) : 8 ≤ r2 n := by
  calc 8 = (orbit8 a b).card := (orbit8_card ha hb hab hne).symm
    _ ≤ (sols n).card := Finset.card_le_card (orbit8_subset_sols h)
    _ = r2 n := rfl

/-- (a′) Натуральная версия: `n = a² + b²`, `a, b > 0`, `a ≠ b` ⟹ `8 ≤ r₂(n)`. -/
theorem eight_le_r2_of_sq_add_sq_nat {n a b : ℕ} (h : a ^ 2 + b ^ 2 = n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : 8 ≤ r2 n := by
  apply eight_le_r2_of_sq_add_sq (a := (a : ℤ)) (b := (b : ℤ))
  · exact_mod_cast h
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hab
  · intro hc
    omega

/-- Существование представления: простое `p ≡ 1 (mod 4)` есть сумма двух квадратов
(Ферма; mathlib: `Nat.Prime.sq_add_sq`). -/
theorem exists_sq_add_sq_of_prime_mod_four_one {p : ℕ} [hp : Fact p.Prime]
    (h4 : p % 4 = 1) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  Nat.Prime.sq_add_sq (p := p) (by omega)

/-- (b) БЕЗУСЛОВНАЯ нижняя оценка: для простого `p ≡ 1 (mod 4)` имеем `8 ≤ r₂(p)`.

Представление `p = a² + b²` существует (Ферма); автоматически `a,b ≠ 0`
(иначе `p` — квадрат) и `a ≠ b` (иначе `p = 2a²` чётно, а `p ≡ 1 (mod 4)`). -/
theorem eight_le_r2_of_prime_mod_four_one {p : ℕ} [hp : Fact p.Prime] (h4 : p % 4 = 1) :
    8 ≤ r2 p := by
  have h2p : 2 ≤ p := hp.out.two_le
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_of_prime_mod_four_one (p := p) h4
  refine eight_le_r2_of_sq_add_sq_nat hab ?_ ?_ ?_
  · rintro rfl
    have hb2 : b ^ 2 = p := by simpa using hab
    have hbdvd : b ∣ p := by rw [← hb2]; simpa [pow_two] using dvd_mul_right b b
    rcases hp.out.eq_one_or_self_of_dvd b hbdvd with h1 | hbp
    · rw [h1] at hb2
      norm_num at hb2
      omega
    · rw [hbp] at hb2
      have hineq : p * p ≤ p * 1 := by nlinarith [hb2]
      have hle1 : p ≤ 1 := Nat.le_of_mul_le_mul_left hineq hp.out.pos
      omega
  · rintro rfl
    have ha2 : a ^ 2 = p := by simpa using hab
    have hadvd : a ∣ p := by rw [← ha2]; simpa [pow_two] using dvd_mul_right a a
    rcases hp.out.eq_one_or_self_of_dvd a hadvd with h1 | hap
    · rw [h1] at ha2
      norm_num at ha2
      omega
    · rw [hap] at ha2
      have hineq : p * p ≤ p * 1 := by nlinarith [ha2]
      have hle1 : p ≤ 1 := Nat.le_of_mul_le_mul_left hineq hp.out.pos
      omega
  · rintro rfl
    have h2 : p = 2 * a ^ 2 := by rw [← hab]; ring
    have hdvd : 2 ∣ p := ⟨a ^ 2, h2⟩
    rcases hp.out.eq_two_or_odd' with h2eq | hodd
    · rw [h2eq] at h4
      norm_num at h4
    · exact hodd.not_two_dvd_nat hdvd

/-- (c) УСЛОВНАЯ ТОЧНАЯ ТЕОРЕМА (посылки витрин §3 подтверждены для 5, 13, 17, 29, 37).

Если `p = a² + b²` и ВСЕ целочисленные решения `x² + y² = p` лежат в орбите
`orbit8(a,b) = {±a}×{±b} ∪ {±b}×{±a}` (гипотеза единственности представления —
её даёт UFD-структура ℤ[i] ≅ Zsqrtd(-1); готовой теоремы в mathlib нет),
то `r₂(p) = 8`. -/
theorem r2_eq_eight_of_unique {p : ℕ} {a b : ℤ} (h : a ^ 2 + b ^ 2 = (p : ℤ))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hne : a ≠ -b)
    (huniq : ∀ x y : ℤ, x ^ 2 + y ^ 2 = (p : ℤ) → ((x, y) : ℤ × ℤ) ∈ orbit8 a b) :
    r2 p = 8 := by
  have hss : sols p = orbit8 a b := by
    refine Finset.Subset.antisymm ?_ (orbit8_subset_sols h)
    intro q hq
    rw [mem_sols] at hq
    exact huniq q.1 q.2 hq.2.2
  calc r2 p = (sols p).card := rfl
    _ = (orbit8 a b).card := by rw [hss]
    _ = 8 := orbit8_card ha hb hab hne

/-- (d) ВИТРИНА-УСИЛЕНИЕ (конечная проверка): для ВСЕХ простых `p ≡ 1 (mod 4)`
до 200 выполнено `r₂(p) = 8`. Радиус 14 ≥ ⌊√p⌋ покрывает все p < 200. -/
theorem primes_one_mod_four_lt_200_r2 :
    ∀ p ∈ Finset.range 200, Nat.Prime p → p % 4 = 1 → r2 p = 8 := by
  have hmain : ∀ p ∈ Finset.range 200, Nat.Prime p → p % 4 = 1 →
      (solsR p 14).card = 8 := by decide
  intro p hp hprime h4
  have hsqrt : Nat.sqrt p ≤ 14 := by
    have h := Nat.sqrt_le_sqrt (show p ≤ 199 by have := Finset.mem_range.mp hp; omega)
    rwa [show Nat.sqrt 199 = 14 by norm_num] at h
  change (sols p).card = 8
  rw [← solsR_eq_sols (n := p) (r := 14) hsqrt]
  exact hmain p hp hprime h4

-- ============================================================
-- §5. Мост к θ-функциям: коэффициенты θ₃² и сумма характера χ₄
-- ============================================================
--
-- θ₃(q) = Σ_{k∈ℤ} q^{k²} — тета-ряд (в mathlib — `jacobiTheta`); квадрат
-- θ₃(q)² = Σ_{n≥0} r₂(n) qⁿ: число представлений — в точности коэффициенты θ₃².
-- Это модулярная форма веса 1 уровня 4 (θ₃ — вес 1/2, θ₃² — вес 1), её
-- эйзенштейнова часть задаётся характером χ₄ (единственный нечётный характер mod 4):
--        r₂(n) = 4·Σ_{d|n} χ₄(d) = 4·(d₁(n) − d₃(n))          (Якоби),
-- где d₁, d₃ — числа делителей n в классах 1 и 3 mod 4. Для простого p ≡ 1 (4)
-- делители — 1 и p (оба ≡ 1): r₂(p) = 4(2−0) = 8; для p ≡ 3 (4): 4(1−1) = 0.
-- «Mod-узел» связи: суммирование характера по делителям — та же mod-4-градация
-- (жорданова/рамануджанова сумма характера), что и в λ-инвариантах проекта.

/-- Жакоби-сумма `4·Σ_{d|n} χ₄(d) = 4·(#d≡1 (4) − #d≡3 (4))` — коэффициент
Эйзенштейна формы θ₃² (вес 1). -/
def jacobiCount (n : ℕ) : ℕ :=
  4 * ((n.divisors.filter (fun d => d % 4 = 1)).card -
      (n.divisors.filter (fun d => d % 4 = 3)).card)

theorem jacobi_five : jacobiCount 5 = 8 := by decide

theorem jacobi_thirteen : jacobiCount 13 = 8 := by decide

theorem jacobi_seventeen : jacobiCount 17 = 8 := by decide

theorem jacobi_twentyfive : jacobiCount 25 = 12 := by decide

theorem jacobi_sixtyfive : jacobiCount 65 = 16 := by decide

/-- ВИТРИНА МОСТА (формула Якоби, конечная проверка): r₂(n) = 4·Σ_{d|n} χ₄(d)
для всех `1 ≤ n ≤ 100`. Радиус 10 ≥ ⌊√n⌋ покрывает все решения (n ≤ 100). -/
theorem jacobi_r2_check : ∀ n ∈ Finset.Icc 1 100, r2 n = jacobiCount n := by
  have hmain : ∀ n ∈ Finset.Icc 1 100, (solsR n 10).card = jacobiCount n := by decide
  intro n hn
  have h10 : n ≤ 100 := (Finset.mem_Icc.mp hn).2
  have hsqrt : Nat.sqrt n ≤ 10 := by
    have h := Nat.sqrt_le_sqrt h10
    rwa [show Nat.sqrt 100 = 10 by norm_num] at h
  change (sols n).card = jacobiCount n
  rw [← solsR_eq_sols (n := n) (r := 10) hsqrt]
  exact hmain n hn

end R2Eight
