/-
================================================================================
ramanujan_sterneck.lean — ФОН ШТЕРНЕК ДЛЯ ОБЩЕГО q (LEANIFY §56, агент A5)
================================================================================

ЗАДАЧА (пункт №56 плана LEANIFY; статус 🟡 — был закрыт только квадратсвободный q).
Для сумм Рамануджана
    c_q(n) = Σ_{d | gcd(q,n)} d·μ(q/d)      (форма Клюйвера; ramanujan_sums2.lean)
требуется форма фон Штернека (1902) для ВСЕХ q (не только квадратсвободных):
    c_q(n) = μ(q/g)·φ(q)/φ(q/g),             g = gcd(q,n).

Квадратсвободный случай — `RamanujanSums2.vonSterneck_squarefree` (rc=0).
Здесь закрывается ОБЩИЙ случай: слой простых степеней + мультипликативность.

СТРАТЕГИЯ (всё machine-checked; 0 sorry/axiom/admit/native_decide):
  1. Мультипликативность q ↦ c_q(n) по q: c_q(n) = (μ * ind_n)(q) — свёртка
     Дирихле μ и индикатора ind_n(d) = d·[d | n] (Клюйвер как свёртка);
     произведение мультипликативных функций мультипликативно (mathlib).
  2. Три мультипликативные (по q) функции:
       K(q) = c_q(n),   T(q) = φ(q/gcd(q,n)),   S(q) = μ(q/gcd(q,n))·φ(q).
     Мультипликативность T и S — из gcd(a·b,n) = gcd(a,n)·gcd(b,n) при a ⟂ b
     (`Nat.Coprime.gcd_mul`) и мультипликативности μ и φ.
  3. Простые степени q = p^i: c_{p^i}(n) равно φ(p^i), если p^i | n;
     −p^(i−1), если p^i ∤ n, но p^(i−1) | n; 0 иначе. Тождество K·T = S
     на q = p^i проверяется в этих трёх случаях напрямую.
  4. `ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers`: две
     мультипликативные функции равны, если равны на всех простых степенях.
     Отсюда УМНОЖЕННАЯ форма: c_q(n)·φ(q/g) = μ(q/g)·φ(q) для ВСЕХ q.
  5. Деление на T = φ(q/g): при q ≠ 0 имеем T | φ(q) (`Nat.totient_dvd_of_dvd`,
     так как q/g | q), деление точное — форма фон Штернека с ℕ-делением.

ИТОГ (см. §6–§7): `vonSterneck_div`, `vonSterneck_mul`,
`ramanujanSum_mul_of_coprime`, `ramanujanSum_prime_pow`; витрины 8/4, 27/9, 9/3
(сверка с прямыми вычислениями из `ramanujan_sums2.lean`).
================================================================================
-/
import Mathlib
import ramanujan_sums2

noncomputable section

open Finset Nat
open scoped BigOperators

namespace RamanujanSterneck

open RamanujanSums2

-- ============================================================
-- §1. МУЛЬТИПЛИКАТИВНОСТЬ c_q(n) ПО q (Клюйвер как свёртка)
-- ============================================================

/-- q ↦ c_q(n) как арифметическая функция (значение в 0 равно 0). -/
def kluyverAF (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun q => ramanujanSum q n, by simp [RamanujanSums2.ramanujanSum_zero_left]⟩

/-- Индикатор «d | n», взвешенный d: d ↦ d·[d | n] (мультипликативен по d). -/
def indAF (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => (d : ℤ) * if d ∣ n then 1 else 0, by simp⟩

theorem indAF_isMultiplicative (n : ℕ) : (indAF n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · change (1 : ℤ) * (if (1 : ℕ) ∣ n then 1 else 0) = 1
    simp
  · intro a b ha hb hab
    change ((a * b : ℕ) : ℤ) * (if a * b ∣ n then (1 : ℤ) else 0) =
      ((a : ℤ) * (if a ∣ n then (1 : ℤ) else 0)) *
        ((b : ℤ) * (if b ∣ n then (1 : ℤ) else 0))
    by_cases h1 : a ∣ n
    · by_cases h2 : b ∣ n
      · have h3 : a * b ∣ n := hab.mul_dvd_of_dvd_of_dvd h1 h2
        rw [ite_eq_left h3, ite_eq_left h1, ite_eq_left h2]
        push_cast
        ring
      · have h3 : ¬ a * b ∣ n := fun h3 => h2 (dvd_trans (Nat.dvd_mul_left b a) h3)
        rw [ite_eq_right h3, ite_eq_left h1, ite_eq_right h2]
        ring
    · have h3 : ¬ a * b ∣ n := fun h3 => h1 (dvd_trans (Nat.dvd_mul_right a b) h3)
      rw [ite_eq_right h3, ite_eq_right h1]
      ring

/-- Форма Клюйвера есть свёртка Дирихле μ * ind_n. -/
theorem kluyverAF_eq (n : ℕ) : kluyverAF n = ArithmeticFunction.moebius * indAF n := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · rw [ArithmeticFunction.map_zero, ArithmeticFunction.map_zero]
  · show ramanujanSum q n = ∑ x ∈ q.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * indAF n x.2
    rw [← RamanujanSums2.sum_divisorsAntidiagonal_kluyver q n hq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul]
    simp [indAF]

/-- МУЛЬТИПЛИКАТИВНОСТЬ по q: q ↦ c_q(n) мультипликативна. -/
theorem kluyverAF_isMultiplicative (n : ℕ) : (kluyverAF n).IsMultiplicative := by
  rw [kluyverAF_eq]
  exact ArithmeticFunction.isMultiplicative_moebius.mul (indAF_isMultiplicative n)

/-- Мультипликативность в развёрнутой форме: для a ⟂ b
c_{ab}(n) = c_a(n)·c_b(n). -/
theorem ramanujanSum_mul_of_coprime (n a b : ℕ) (hab : a.Coprime b) :
    ramanujanSum (a * b) n = ramanujanSum a n * ramanujanSum b n := by
  have h := (kluyverAF_isMultiplicative n).map_mul_of_coprime hab
  simpa [kluyverAF] using h

-- ============================================================
-- §2. ГОТОВЫЕ КИРПИЧИ ДЛЯ q = p^i
-- ============================================================

/-- Слагаемое вспомогательных сумм: p^t·μ(p^(i−t)). -/
def sterneckTerm (p i t : ℕ) : ℤ :=
  ((p ^ t : ℕ) : ℤ) * ArithmeticFunction.moebius (p ^ (i - t))

/-- Реиндексация суммы по делителям простой степени:
Σ_{d | p^k} F d = Σ_{0 ≤ t ≤ k} F (p^t). -/
lemma sum_divisors_prime_pow (p k : ℕ) (hp : p.Prime) (F : ℕ → ℤ) :
    (∑ d ∈ (p ^ k).divisors, F d) = ∑ t ∈ Finset.range (k + 1), F (p ^ t) := by
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]

/-- Переиндексация: p^i / p^t = p^(i−t) при t ≤ i. -/
lemma sum_range_div_eq (p i N : ℕ) (hp : p.Prime) (hN : N ≤ i + 1) :
    (∑ t ∈ Finset.range N, ((p ^ t : ℕ) : ℤ) * ArithmeticFunction.moebius (p ^ i / p ^ t)) =
      ∑ t ∈ Finset.range N, sterneckTerm p i t := by
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < N := Finset.mem_range.mp ht
  rw [Nat.pow_div (show t ≤ i by omega) hp.pos, sterneckTerm]

/-- Сумма Σ_{0 ≤ t ≤ i} p^t·μ(p^(i−t)) = p^i − p^(i−1) (= φ(p^i)). -/
lemma sum_range_moebius_full (p i : ℕ) (hp : p.Prime) (hi : 1 ≤ i) :
    (∑ t ∈ Finset.range (i + 1), sterneckTerm p i t) =
      ((p ^ i : ℕ) : ℤ) - ((p ^ (i - 1) : ℕ) : ℤ) := by
  have hsplit1 : (∑ t ∈ Finset.range (i + 1), sterneckTerm p i t) =
      (∑ t ∈ Finset.range i, sterneckTerm p i t) + sterneckTerm p i i :=
    Finset.sum_range_succ (fun t => sterneckTerm p i t) i
  have hsplit2 : (∑ t ∈ Finset.range i, sterneckTerm p i t) =
      (∑ t ∈ Finset.range (i - 1), sterneckTerm p i t) + sterneckTerm p i (i - 1) := by
    rw [show Finset.range i = Finset.range ((i - 1) + 1) from
      congrArg Finset.range (Nat.sub_add_cancel hi).symm]
    rw [Finset.sum_range_succ]
  have hzero : (∑ t ∈ Finset.range (i - 1), sterneckTerm p i t) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t < i - 1 := Finset.mem_range.mp ht
    have hne0 : i - t ≠ 0 := by omega
    have hne1 : i - t ≠ 1 := by omega
    rw [sterneckTerm, ArithmeticFunction.moebius_apply_prime_pow hp hne0, ite_eq_right hne1,
      mul_zero]
  have hfi : sterneckTerm p i i = ((p ^ i : ℕ) : ℤ) := by
    rw [sterneckTerm, Nat.sub_self, pow_zero, ArithmeticFunction.moebius_apply_one, mul_one]
  have hfi1 : sterneckTerm p i (i - 1) = -((p ^ (i - 1) : ℕ) : ℤ) := by
    have hsub : i - (i - 1) = 1 := by omega
    rw [sterneckTerm, hsub, pow_one, ArithmeticFunction.moebius_apply_prime hp, mul_neg, mul_one]
  rw [hsplit1, hsplit2, hzero, zero_add, hfi, hfi1]
  ring

/-- Сумма Σ_{0 ≤ t < i} p^t·μ(p^(i−t)) = −p^(i−1). -/
lemma sum_range_moebius_cut (p i : ℕ) (hp : p.Prime) (hi : 1 ≤ i) :
    (∑ t ∈ Finset.range i, sterneckTerm p i t) = -((p ^ (i - 1) : ℕ) : ℤ) := by
  have hsplit : (∑ t ∈ Finset.range i, sterneckTerm p i t) =
      (∑ t ∈ Finset.range (i - 1), sterneckTerm p i t) + sterneckTerm p i (i - 1) := by
    rw [show Finset.range i = Finset.range ((i - 1) + 1) from
      congrArg Finset.range (Nat.sub_add_cancel hi).symm]
    rw [Finset.sum_range_succ]
  have hzero : (∑ t ∈ Finset.range (i - 1), sterneckTerm p i t) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t < i - 1 := Finset.mem_range.mp ht
    have hne0 : i - t ≠ 0 := by omega
    have hne1 : i - t ≠ 1 := by omega
    rw [sterneckTerm, ArithmeticFunction.moebius_apply_prime_pow hp hne0, ite_eq_right hne1,
      mul_zero]
  have hfi1 : sterneckTerm p i (i - 1) = -((p ^ (i - 1) : ℕ) : ℤ) := by
    have hsub : i - (i - 1) = 1 := by omega
    rw [sterneckTerm, hsub, pow_one, ArithmeticFunction.moebius_apply_prime hp, mul_neg, mul_one]
  rw [hsplit, hzero, zero_add, hfi1]

/-- Сумма Σ_{0 ≤ t ≤ j} p^t·μ(p^(i−t)) = 0, если j + 2 ≤ i
(все μ(p^(i−t)) = 0, так как i − t ≥ 2). -/
lemma sum_range_moebius_small (p i j : ℕ) (hp : p.Prime) (hj : j + 2 ≤ i) :
    (∑ t ∈ Finset.range (j + 1), sterneckTerm p i t) = 0 := by
  refine Finset.sum_eq_zero fun t ht => ?_
  have ht' : t ≤ j := by have := Finset.mem_range.mp ht; omega
  have hne0 : i - t ≠ 0 := by omega
  have hne1 : i - t ≠ 1 := by omega
  rw [sterneckTerm, ArithmeticFunction.moebius_apply_prime_pow hp hne0, ite_eq_right hne1,
    mul_zero]

/-- gcd(p^i, m) = p^(i−1), если p^i ∤ m, но p^(i−1) | m (i ≥ 1). -/
lemma gcd_prime_pow_eq_pred (p i m : ℕ) (hp : p.Prime) (h1 : ¬ p ^ i ∣ m)
    (h2 : p ^ (i - 1) ∣ m) : (p ^ i).gcd m = p ^ (i - 1) := by
  obtain ⟨j, hjle, hgj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ i) m)
  have hjlow : i - 1 ≤ j := by
    have hd : p ^ (i - 1) ∣ (p ^ i).gcd m :=
      Nat.dvd_gcd (Nat.pow_dvd_pow p (Nat.sub_le i 1)) h2
    rw [hgj] at hd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
  have hjne : j ≠ i := by
    intro hji
    have gj : (p ^ i).gcd m = p ^ i := by rw [hgj, hji]
    exact h1 (gj ▸ Nat.gcd_dvd_right (p ^ i) m)
  rw [hgj, show j = i - 1 by omega]

/-- gcd(p^i, m) = p^j с j + 2 ≤ i, если ни p^i, ни p^(i−1) не делят m. -/
lemma gcd_prime_pow_low (p i m : ℕ) (hp : p.Prime) (_h1 : ¬ p ^ i ∣ m)
    (h2 : ¬ p ^ (i - 1) ∣ m) : ∃ j, j + 2 ≤ i ∧ (p ^ i).gcd m = p ^ j := by
  obtain ⟨j, hjle, hgj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ i) m)
  have hj2 : j + 2 ≤ i := by
    by_contra hcon
    have hji : i - 1 ≤ j := by omega
    have hd : p ^ (i - 1) ∣ m := by
      have h1d : p ^ (i - 1) ∣ p ^ j := Nat.pow_dvd_pow p hji
      rw [← hgj] at h1d
      exact dvd_trans h1d (Nat.gcd_dvd_right (p ^ i) m)
    exact h2 hd
  exact ⟨j, hj2, hgj⟩

/-- ЗНАЧЕНИЯ c_{p^i}(n) (слой простых степеней, i ≥ 1). -/
theorem ramanujanSum_prime_pow (p i : ℕ) (hp : p.Prime) (hi : 1 ≤ i) (m : ℕ) :
    ramanujanSum (p ^ i) m =
      if p ^ i ∣ m then (((p ^ i).totient : ℕ) : ℤ)
      else if p ^ (i - 1) ∣ m then -(((p ^ (i - 1) : ℕ)) : ℤ) else 0 := by
  rw [RamanujanSums2.ramanujanSum]
  by_cases h1 : p ^ i ∣ m
  · rw [Nat.gcd_eq_left h1,
      sum_divisors_prime_pow p i hp (fun d => (d : ℤ) * ArithmeticFunction.moebius (p ^ i / d)),
      ite_eq_left h1]
    rw [sum_range_div_eq p i (i + 1) hp (le_refl _), sum_range_moebius_full p i hp hi,
      Nat.totient_prime_pow hp hi]
    have hAi : ((p ^ (i - 1) * (p - 1) : ℕ) : ℤ) =
        (p : ℤ) ^ (i - 1) * ((p : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hAi, Nat.cast_pow, Nat.cast_pow]
    have hpk : (p : ℤ) ^ i = (p : ℤ) ^ (i - 1) * (p : ℤ) := by
      conv_lhs => rw [show i = (i - 1) + 1 from (Nat.sub_add_cancel hi).symm]
      rw [pow_succ]
    rw [hpk]
    ring
  · by_cases h2 : p ^ (i - 1) ∣ m
    · have hg : (p ^ i).gcd m = p ^ (i - 1) := gcd_prime_pow_eq_pred p i m hp h1 h2
      rw [ite_eq_right h1, ite_eq_left h2, hg,
        sum_divisors_prime_pow p (i - 1) hp
          (fun d => (d : ℤ) * ArithmeticFunction.moebius (p ^ i / d)),
        Nat.sub_add_cancel hi]
      rw [sum_range_div_eq p i i hp (by omega), sum_range_moebius_cut p i hp hi]
    · obtain ⟨j, hj2, hgj⟩ := gcd_prime_pow_low p i m hp h1 h2
      rw [ite_eq_right h1, ite_eq_right h2, hgj,
        sum_divisors_prime_pow p j hp (fun d => (d : ℤ) * ArithmeticFunction.moebius (p ^ i / d))]
      rw [sum_range_div_eq p i (j + 1) hp (by omega), sum_range_moebius_small p i j hp hj2]

-- ============================================================
-- §3. МУЛЬТИПЛИКАТИВНОСТЬ φ(q/g) И μ(q/g)·φ(q) ПО q
-- ============================================================

/-- Кирпич мультипликативности: при a ⟂ b (a, b ≠ 0), m фиксировано,
g = gcd(·, m): gcd(a·b, m) = gcd(a,m)·gcd(b,m), кофакторы перемножаются,
и кофакторы взаимно просты. -/
lemma gcd_mul_cofactors (m a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    (a * b).gcd m = a.gcd m * b.gcd m ∧
      (a * b) / (a * b).gcd m = (a / a.gcd m) * (b / b.gcd m) ∧
      (a / a.gcd m).Coprime (b / b.gcd m) := by
  have hg : (a * b).gcd m = a.gcd m * b.gcd m := by
    rw [Nat.gcd_comm (a * b) m, hab.gcd_mul m, Nat.gcd_comm m a, Nat.gcd_comm m b]
  have ha1 : a.gcd m * (a / a.gcd m) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a m)
  have hb1 : b.gcd m * (b / b.gcd m) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b m)
  have hga : 0 < a.gcd m := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a m) (Nat.pos_of_ne_zero ha)
  have hgb : 0 < b.gcd m := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left b m) (Nat.pos_of_ne_zero hb)
  have hmul : a * b = (a / a.gcd m) * (b / b.gcd m) * (a.gcd m * b.gcd m) := by
    calc a * b = (a.gcd m * (a / a.gcd m)) * (b.gcd m * (b / b.gcd m)) := by
          rw [ha1, hb1]
      _ = (a / a.gcd m) * (b / b.gcd m) * (a.gcd m * b.gcd m) := by ring
  have hdiv : (a * b) / (a.gcd m * b.gcd m) = (a / a.gcd m) * (b / b.gcd m) :=
    Nat.div_eq_of_eq_mul_left (mul_pos hga hgb) hmul
  have huv : (a / a.gcd m).Coprime (b / b.gcd m) :=
    (hab.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left b m))).coprime_dvd_left
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a m))
  exact ⟨hg, by rw [hg]; exact hdiv, huv⟩

/-- q ↦ φ(q / gcd(q,m)) как арифметическая функция. -/
def cofactorPhi (m : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun q => ((q / q.gcd m).totient : ℤ),
    by rw [Nat.zero_div, Nat.totient_eq_zero.mpr rfl]; rfl⟩

/-- q ↦ μ(q / gcd(q,m))·φ(q) как арифметическая функция. -/
def sterneckNum (m : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun q => ArithmeticFunction.moebius (q / q.gcd m) * (q.totient : ℤ),
    by rw [Nat.zero_div, ArithmeticFunction.map_zero, zero_mul]⟩

theorem cofactorPhi_isMultiplicative (m : ℕ) : (cofactorPhi m).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · change ((1 : ℕ) / (1 : ℕ).gcd m).totient = (1 : ℤ)
    simp
  · intro a b ha hb hab
    obtain ⟨_, hdiv, huv⟩ := gcd_mul_cofactors m a b ha hb hab
    change (((a * b) / (a * b).gcd m).totient : ℤ) =
      ((a / a.gcd m).totient : ℤ) * ((b / b.gcd m).totient : ℤ)
    rw [hdiv, Nat.totient_mul huv, Nat.cast_mul]

theorem sterneckNum_isMultiplicative (m : ℕ) : (sterneckNum m).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · change ArithmeticFunction.moebius (1 / (1 : ℕ).gcd m) * ((1 : ℕ).totient : ℤ) = 1
    simp [Nat.totient_one]
  · intro a b ha hb hab
    obtain ⟨_, hdiv, huv⟩ := gcd_mul_cofactors m a b ha hb hab
    change ArithmeticFunction.moebius ((a * b) / (a * b).gcd m) * (((a * b).totient : ℕ) : ℤ) =
      (ArithmeticFunction.moebius (a / a.gcd m) * ((a.totient : ℕ) : ℤ)) *
        (ArithmeticFunction.moebius (b / b.gcd m) * ((b.totient : ℕ) : ℤ))
    rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime huv,
      Nat.totient_mul hab]
    push_cast
    ring

-- ============================================================
-- §4. ТОЧЕЧНОЕ ПРОИЗВЕДЕНИЕ МУЛЬТИПЛИКАТИВНЫХ ФУНКЦИЙ
-- ============================================================

/-- Точечное произведение арифметических функций (не свёртка!). -/
def ptw (f g : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun q => f q * g q, by simp⟩

theorem ptw_isMultiplicative {f g : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (ptw f g).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · change f 1 * g 1 = 1
    rw [hf.map_one, hg.map_one, mul_one]
  · intro a b ha hb hab
    change f (a * b) * g (a * b) = f a * g a * (f b * g b)
    rw [hf.map_mul_of_coprime hab, hg.map_mul_of_coprime hab]
    ring

-- ============================================================
-- §5. СОГЛАСОВАНИЕ K·T = S НА ПРОСТЫХ СТЕПЕНЯХ
-- ============================================================

/-- K(p^i)·T(p^i) = S(p^i) для всех простых p и всех i. -/
theorem key_pp (m p i : ℕ) (hp : p.Prime) :
    ptw (kluyverAF m) (cofactorPhi m) (p ^ i) = sterneckNum m (p ^ i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · change ramanujanSum 1 m * ((1 / (1 : ℕ).gcd m).totient : ℤ) =
      ArithmeticFunction.moebius (1 / (1 : ℕ).gcd m) * ((1 : ℕ).totient : ℤ)
    simp [RamanujanSums2.ramanujanSum_one_left]
  · have hc := ramanujanSum_prime_pow p i hp hi m
    by_cases h1 : p ^ i ∣ m
    · change ramanujanSum (p ^ i) m * (((p ^ i) / (p ^ i).gcd m).totient : ℤ) =
        ArithmeticFunction.moebius ((p ^ i) / (p ^ i).gcd m) * (((p ^ i).totient : ℕ) : ℤ)
      rw [hc, ite_eq_left h1, Nat.gcd_eq_left h1, Nat.div_self (pow_pos hp.pos i),
        Nat.totient_one, ArithmeticFunction.moebius_apply_one]
      ring
    · by_cases h2 : p ^ (i - 1) ∣ m
      · have hg : (p ^ i).gcd m = p ^ (i - 1) := gcd_prime_pow_eq_pred p i m hp h1 h2
        change ramanujanSum (p ^ i) m * (((p ^ i) / (p ^ i).gcd m).totient : ℤ) =
          ArithmeticFunction.moebius ((p ^ i) / (p ^ i).gcd m) * (((p ^ i).totient : ℕ) : ℤ)
        rw [hc, ite_eq_right h1, ite_eq_left h2, hg, Nat.pow_div (Nat.sub_le i 1) hp.pos,
          show i - (i - 1) = 1 by omega, pow_one, Nat.totient_prime hp,
          ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime_pow hp hi]
        push_cast
        ring
      · obtain ⟨j, hj2, hgj⟩ := gcd_prime_pow_low p i m hp h1 h2
        change ramanujanSum (p ^ i) m * (((p ^ i) / (p ^ i).gcd m).totient : ℤ) =
          ArithmeticFunction.moebius ((p ^ i) / (p ^ i).gcd m) * (((p ^ i).totient : ℕ) : ℤ)
        have hjle : j ≤ i := by omega
        have hge : 2 ≤ i - j := by omega
        rw [hc, ite_eq_right h1, ite_eq_right h2, hgj, Nat.pow_div hjle hp.pos,
          ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i - j ≠ 0),
          ite_eq_right (by omega : ¬ (i - j = 1))]
        ring

/-- УМНОЖЕННАЯ ФОРМА ФОН ШТЕРНЕКА для ВСЕХ q:
c_q(m)·φ(q/gcd(q,m)) = μ(q/gcd(q,m))·φ(q). -/
theorem key_eq (m : ℕ) :
    ptw (kluyverAF m) (cofactorPhi m) = sterneckNum m := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (ptw (kluyverAF m) (cofactorPhi m)) ?_ (sterneckNum m) ?_).mpr ?_
  · exact ptw_isMultiplicative (kluyverAF_isMultiplicative m) (cofactorPhi_isMultiplicative m)
  · exact sterneckNum_isMultiplicative m
  · intro p i hp
    exact key_pp m p i hp

-- ============================================================
-- §6. ГЛАВНЫЕ ТЕОРЕМЫ (§56)
-- ============================================================

/-- Умноженная форма (без деления): c_q(m)·φ(q/g) = μ(q/g)·φ(q), g = gcd(q,m). -/
theorem vonSterneck_mul (q m : ℕ) :
    ramanujanSum q m * ((q / q.gcd m).totient : ℤ) =
      ArithmeticFunction.moebius (q / q.gcd m) * (q.totient : ℤ) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f q) (key_eq m)
  simpa [ptw, kluyverAF, cofactorPhi, sterneckNum] using h

/-- ФОРМА ФОН ШТЕРНЕКА (общий q ≠ 0), точная запись с ℕ-делением:
c_q(m) = μ(q/g)·φ(q)/φ(q/g),  g = gcd(q,m).
Делимость φ(q/g) | φ(q) обеспечена тем, что q/g | q (`Nat.totient_dvd_of_dvd`). -/
theorem vonSterneck_div (q m : ℕ) (hq : q ≠ 0) :
    ramanujanSum q m =
      ArithmeticFunction.moebius (q / q.gcd m) *
        ((q.totient / (q / q.gcd m).totient : ℕ) : ℤ) := by
  have hmul := vonSterneck_mul q m
  have hdvd : (q / q.gcd m).totient ∣ q.totient :=
    Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q m))
  have hh0 : q / q.gcd m ≠ 0 := by
    intro h0
    exact hq (by rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left q m), h0, mul_zero])
  have hTpos : 0 < (q / q.gcd m).totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh0)
  have hT : ((q / q.gcd m).totient : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hTpos)
  have hcast : (q.totient : ℤ) =
      ((q.totient / (q / q.gcd m).totient : ℕ) : ℤ) * ((q / q.gcd m).totient : ℤ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [hcast] at hmul
  have h2 : ramanujanSum q m * ((q / q.gcd m).totient : ℤ) =
      (ArithmeticFunction.moebius (q / q.gcd m) *
        ((q.totient / (q / q.gcd m).totient : ℕ) : ℤ)) * ((q / q.gcd m).totient : ℤ) := by
    rw [hmul]
    ring
  exact mul_right_cancel₀ hT h2

-- ============================================================
-- §7. ВИТРИНЫ: СВЕРКА С ПРЯМЫМИ ВЫЧИСЛЕНИЯМИ
-- ============================================================

/-- Независимая сверка: c_8(4) = −4 напрямую по Клюйверу. -/
theorem kluyver_witness_8_4 : ramanujanSum 8 4 = -4 := by
  have h8 : ArithmeticFunction.moebius 8 = 0 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
      ArithmeticFunction.moebius_apply_prime_pow (by norm_num : Nat.Prime 2)
        (by norm_num : (3 : ℕ) ≠ 0)]
    norm_num
  rw [RamanujanSums2.ramanujanSum, show Nat.gcd 8 4 = 4 from by decide,
    show (4 : ℕ).divisors = {1, 2, 4} from by decide]
  norm_num [Finset.sum_insert, Finset.sum_singleton, h8,
    RamanujanSums2.moebius_four, RamanujanSums2.moebius_two]

/-- Независимая сверка: c_27(9) = −9 напрямую по Клюйверу. -/
theorem kluyver_witness_27_9 : ramanujanSum 27 9 = -9 := by
  have h27 : ArithmeticFunction.moebius 27 = 0 := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num,
      ArithmeticFunction.moebius_apply_prime_pow (by norm_num : Nat.Prime 3)
        (by norm_num : (3 : ℕ) ≠ 0)]
    norm_num
  rw [RamanujanSums2.ramanujanSum, show Nat.gcd 27 9 = 9 from by decide,
    RamanujanSums2.divisors_nine]
  norm_num [Finset.sum_insert, Finset.sum_singleton, h27,
    RamanujanSums2.moebius_nine, RamanujanSums2.moebius_three]

/-- Витрина теоремы: формула фон Штернека при (q, m) = (8, 4) даёт −4. -/
theorem vonSterneck_witness_8_4 : ramanujanSum 8 4 = -4 := by
  rw [vonSterneck_div 8 4 (by norm_num)]
  rw [show Nat.gcd 8 4 = 4 from by decide,
    show (8 : ℕ) / 4 = 2 from by norm_num,
    show (8 : ℕ).totient = 4 from by decide,
    show (2 : ℕ).totient = 1 from by decide,
    RamanujanSums2.moebius_two]
  norm_num

/-- Витрина теоремы: формула фон Штернека при (q, m) = (27, 9) даёт −9. -/
theorem vonSterneck_witness_27_9 : ramanujanSum 27 9 = -9 := by
  rw [vonSterneck_div 27 9 (by norm_num)]
  rw [show Nat.gcd 27 9 = 9 from by decide,
    show (27 : ℕ) / 9 = 3 from by norm_num,
    show (27 : ℕ).totient = 18 from by decide,
    show (3 : ℕ).totient = 2 from by decide,
    RamanujanSums2.moebius_three]
  norm_num

/-- Витрина-согласование с базовым файлом: c_9(3) = −3
(там значение получено напрямую из определения; здесь — по формуле). -/
theorem vonSterneck_witness_9_3 : ramanujanSum 9 3 = -3 := by
  rw [vonSterneck_div 9 3 (by norm_num)]
  rw [show Nat.gcd 9 3 = 3 from by decide,
    show (9 : ℕ) / 3 = 3 from by norm_num,
    show (9 : ℕ).totient = 6 from by decide,
    show (3 : ℕ).totient = 2 from by decide,
    RamanujanSums2.moebius_three]
  norm_num

end RamanujanSterneck
