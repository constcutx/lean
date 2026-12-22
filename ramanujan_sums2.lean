import Mathlib

-- ============================================================
-- ramanujan_sums2.lean — СУММЫ РАМАНУДЖАНА c_q(n) В ОБЩЕМ СЛУЧАЕ
-- (план LEANIFY §55–57, агент A5; namespace RamanujanSums2)
--
-- МАТЕМАТИКА (Рамануджан 1918; Клюйвер 1906; фон Штернек 1902).
-- Классическое определение (через примитивные q-е корни из единицы):
--     c_q(n) = Σ_{a ∈ (Z/q)^*} e^{2πi a n / q}.
-- Эквивалентная арифметическая форма (Клюйвер):
--     c_q(n) = Σ_{d | gcd(q,n)} d·μ(q/d)          (здесь — ОПРЕДЕЛЕНИЕ c_q).
-- Форма фон Штернека (g = gcd(q,n)):
--     c_q(n) = μ(q/g)·φ(q)/φ(q/g).
-- δ-идентичность:
--     Σ_{d | q} c_d(n) = q·[q | n].
--
-- В mathlib (снапшот @5aedf732) сумм Рамануджана нет; определение вводится
-- ниже. Все доказательства — machine-checked, без sorry/axiom/native_decide.
--
-- СОСТАВ (1 def + 43 theorem):
--   §2 (§55): базовые свойства c_q: c_q(0) = φ(q) (свёртка id * μ = φ, ядро —
--      sum_divisors_id_moebius), c_q(1) = μ(q), c_1(n) = 1, c_0(n) = 0,
--      c_q(n) = c_q(gcd(q,n)), периодичность n ↦ n + q, c_p(n) = p−1 / −1;
--   §3 (§57): δ-идентичность Σ_{d|q} c_d(n) = q·[q | n] (теорема
--      sum_ramanujanSum_divisors + два следствия) — через инверсию Мёбиуса
--      (sum_divisorsAntidiagonal_kluyver: форма Клюйвера на divisorsAntidiagonal);
--   §4 (§56): фон Штернек для квадратсвободного q:
--      c_q(n) = μ(q/g)·φ(g) = μ(q/g)·φ(q)/φ(q/g), g = gcd(q,n)
--      (ramanujanSum_squarefree_eq, vonSterneck_squarefree);
--   §5: витрины — значения c_q(n) для (9,1),(9,3),(9,9),(4,2),(6,4),(12,6),
--      простое q, δ-витрина (q = 7, 8, 9, 12; n = 8..12), сверка
--      Клюйвер = фон Штернек на (10,4) (два независимых доказательства
--      crosscheck_10_4 / crosscheck_10_4').
--
-- TODO (честно не формализовано):
--   (1) экспоненциальная форма c_q(n) = Σ_{a ∈ (Z/q)^*} e^{2πi a n / q}:
--       в mathlib есть ZMod.stdAddChar (exp(2πi j/q)) и ортогональность
--       (AddChar.sum_eq_zero_of_ne_one, Fourier/ZMod.dft) — формализуемо, но
--       требует индикатора единиц через μ в ZMod и переиндексации сумм;
--   (2) фон Штернек для НЕквадратсвободного q: нужны простые степени
--       (Kluyver: c_{p^k}(n) = p^k − p^{k−1}, −p^{k−1}, 0 по v_p(g));
--   (3) мультипликативность c_q(n) по q, критерий c_q(n) ≠ 0, DFT-дуальность
--       (§58) — вне этой подзадачи.
-- ============================================================

noncomputable section

open Finset Nat
open scoped ArithmeticFunction.Moebius BigOperators

namespace RamanujanSums2

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ (форма Клюйвера)
-- ============================================================

/-- Сумма Рамануджана c_q(n) в арифметической форме Клюйвера (1906):
`c q n = Σ_{d | gcd(q,n)} d·μ(q/d)`, где μ — функция Мёбиуса mathlib
(`ArithmeticFunction.moebius`, значения в ℤ). -/
def ramanujanSum (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

-- ============================================================
-- §2. §55: БАЗОВЫЕ СВОЙСТВА c_q
-- ============================================================

/-- μ(0) = 0. -/
theorem moebius_zero : ArithmeticFunction.moebius 0 = 0 := by
  simp [ArithmeticFunction.moebius]

/-- μ(2) = −1 и т.п.: значения μ, используемые в витринах. -/
theorem moebius_two : ArithmeticFunction.moebius 2 = -1 :=
  ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem moebius_three : ArithmeticFunction.moebius 3 = -1 :=
  ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow (p := 2) (k := 2)
    (by norm_num) (by norm_num)
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, h]
  norm_num

theorem moebius_five : ArithmeticFunction.moebius 5 = -1 :=
  ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (m := 2) (n := 3) (by norm_num : Nat.gcd 2 3 = 1)
  rw [show (6 : ℕ) = 2 * 3 by norm_num, h, moebius_two, moebius_three]
  norm_num

theorem moebius_nine : ArithmeticFunction.moebius 9 = 0 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow (p := 3) (k := 2)
    (by norm_num) (by norm_num)
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, h]
  norm_num

theorem moebius_ten : ArithmeticFunction.moebius 10 = 1 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (m := 2) (n := 5) (by norm_num : Nat.gcd 2 5 = 1)
  rw [show (10 : ℕ) = 2 * 5 by norm_num, h, moebius_two, moebius_five]
  norm_num

theorem moebius_twelve : ArithmeticFunction.moebius 12 = 0 := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (m := 4) (n := 3) (by norm_num : Nat.gcd 4 3 = 1)
  rw [show (12 : ℕ) = 4 * 3 by norm_num, h, moebius_four, zero_mul]

/-- 6 = 2·3 и 10 = 2·5 квадратсвободны (доказуемо без Decidable-редукции
Squarefree, которая в ядре не срабатывает). -/
theorem squarefree_six : Squarefree 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  exact Nat.squarefree_mul_iff.mpr
    ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree,
      (by norm_num : Nat.Prime 3).squarefree⟩

theorem squarefree_ten : Squarefree 10 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num]
  exact Nat.squarefree_mul_iff.mpr
    ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree,
      (by norm_num : Nat.Prime 5).squarefree⟩

/-- Переиндексация divisorsAntidiagonal → divisors для μ-свёртки:
Σ_{a·b = n} μ(a)·b = Σ_{d | n} d·μ(n/d) (d = b, a = n/d). -/
theorem sum_divisorsAntidiagonal_moebius_smul (n : ℕ) :
    (∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.fst • (x.snd : ℤ))
      = ∑ d ∈ n.divisors, (d : ℤ) * ArithmeticFunction.moebius (n / d) := by
  refine Finset.sum_bij (fun x _ => x.snd) ?_ ?_ ?_ ?_
  · intro x hx
    exact Nat.mem_divisors.mpr
      ⟨⟨x.fst, (Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans (mul_comm _ _)⟩,
        (Nat.mem_divisorsAntidiagonal.mp hx).2⟩
  · intro x hx y hy hxy
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have hy' := Nat.mem_divisorsAntidiagonal.mp hy
    have hx2 : x.snd ≠ 0 := (mul_ne_zero_iff.mp (by rw [hx'.1]; exact hx'.2)).2
    have hy2 : y.snd ≠ 0 := (mul_ne_zero_iff.mp (by rw [hy'.1]; exact hy'.2)).2
    have hxf : n / x.snd = x.fst := by
      rw [← hx'.1, mul_comm x.fst x.snd,
        Nat.mul_div_cancel_left x.fst (Nat.pos_of_ne_zero hx2)]
    have hyf : n / y.snd = y.fst := by
      rw [← hy'.1, mul_comm y.fst y.snd,
        Nat.mul_div_cancel_left y.fst (Nat.pos_of_ne_zero hy2)]
    exact Prod.ext (by rw [← hxf, hxy, hyf]) hxy
  · intro d hd
    refine ⟨(n / d, d), ?_, rfl⟩
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩
  · intro x hx
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have hx2 : x.snd ≠ 0 := (mul_ne_zero_iff.mp (by rw [hx'.1]; exact hx'.2)).2
    have hxf : n / x.snd = x.fst := by
      rw [← hx'.1, mul_comm x.fst x.snd,
        Nat.mul_div_cancel_left x.fst (Nat.pos_of_ne_zero hx2)]
    rw [hxf]
    simp [mul_comm]

/-- Σ_{d | n} d·μ(n/d) = φ(n) — «свёртка id * μ = φ» (ср. Σ_{d|n} φ(d) = n). -/
theorem sum_divisors_id_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, (d : ℤ) * ArithmeticFunction.moebius (n / d) = (n.totient : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℤ)
      (f := fun m : ℕ => (m.totient : ℤ)) (g := fun m : ℕ => (m : ℤ))).mp
      (fun m _ => by exact_mod_cast Nat.sum_totient m) n hn
  rw [sum_divisorsAntidiagonal_moebius_smul] at h
  exact h

/-- c_q(0) = φ(q): сумма по всем единицам ℤ/q. -/
theorem ramanujanSum_zero_right (q : ℕ) : ramanujanSum q 0 = (q.totient : ℤ) := by
  simp only [ramanujanSum, Nat.gcd_zero_right]
  exact sum_divisors_id_moebius q

/-- c_q(1) = μ(q). -/
theorem ramanujanSum_one_right (q : ℕ) :
    ramanujanSum q 1 = ArithmeticFunction.moebius q := by
  simp [ramanujanSum]

/-- c_1(n) = 1 (единственная единица ℤ/1). -/
theorem ramanujanSum_one_left (n : ℕ) : ramanujanSum 1 n = 1 := by
  simp [ramanujanSum]

/-- c_q зависит только от gcd(q,n): c_q(n) = c_q(gcd(q,n)). -/
theorem ramanujanSum_gcd (q n : ℕ) : ramanujanSum q (Nat.gcd q n) = ramanujanSum q n := by
  simp only [ramanujanSum]
  rw [Nat.gcd_eq_right (Nat.gcd_dvd_left q n)]

/-- Периодичность по n с периодом q: c_q(n + q) = c_q(n). -/
theorem ramanujanSum_period (q n : ℕ) : ramanujanSum q (n + q) = ramanujanSum q n := by
  simp only [ramanujanSum]
  rw [Nat.gcd_add_self_right]

/-- c_0(n) = 0 (q = 0 не имеет единиц; μ(0) = 0). -/
theorem ramanujanSum_zero_left (n : ℕ) : ramanujanSum 0 n = 0 := by
  simp only [ramanujanSum, Nat.gcd_zero_left]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Nat.zero_div, moebius_zero, mul_zero]

/-- c_p(n) для простого p: p−1 при p | n и −1 иначе. -/
theorem ramanujanSum_prime (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ramanujanSum p n = if p ∣ n then (p : ℤ) - 1 else -1 := by
  have hg : Nat.gcd p n = 1 ∨ Nat.gcd p n = p := by
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p n) with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hg with h | h
  · have hpn : ¬ p ∣ n := by
      intro hd
      have : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl hd
      rw [h] at this
      exact hp.not_dvd_one this
    have hsum : ramanujanSum p n = -1 := by
      simp [ramanujanSum, h, ArithmeticFunction.moebius_apply_prime hp]
    rw [hsum]
    simp [hpn]
  · have hpn : p ∣ n := Nat.gcd_eq_left_iff_dvd.mp h
    have hsum : ramanujanSum p n = (p : ℤ) - 1 := by
      rw [ramanujanSum, h, hp.divisors,
        Finset.sum_insert (s := {p}) (a := 1)
          (by simpa [Finset.mem_singleton] using hp.ne_one.symm),
        Finset.sum_singleton]
      rw [Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_one,
        ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [hsum]
    simp [hpn]

-- ============================================================
-- §3. §57: КОНЕЧНАЯ δ-ИДЕНТИЧНОСТЬ Σ_{d | q} c_d(n) = q·[q | n]
-- ============================================================

/-- Вспомогательное тождество (форма Клюйвера на divisorsAntidiagonal):
Σ_{a·b = m} μ(a)·b·[b | n] = c_m(n). Для b | m условие b | n равносильно
b | gcd(m,n) (обе стороны — конечная запись Клюйвера). -/
theorem sum_divisorsAntidiagonal_kluyver (m n : ℕ) (hm : m ≠ 0) :
    (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.fst •
          ((x.snd : ℤ) * (if x.snd ∣ n then 1 else 0))) = ramanujanSum m n := by
  have hstep : (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.fst •
          ((x.snd : ℤ) * (if x.snd ∣ n then 1 else 0)))
      = ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) •
          ((d : ℤ) * (if d ∣ n then 1 else 0)) := by
    refine Finset.sum_bij (fun x _ => x.snd) ?_ ?_ ?_ ?_
    · intro x hx
      exact Nat.mem_divisors.mpr
        ⟨⟨x.fst, (Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans (mul_comm _ _)⟩, hm⟩
    · intro x hx y hy hxy
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have hy' := Nat.mem_divisorsAntidiagonal.mp hy
      have hx2 : x.snd ≠ 0 := (mul_ne_zero_iff.mp (by rw [hx'.1]; exact hm)).2
      have hy2 : y.snd ≠ 0 := (mul_ne_zero_iff.mp (by rw [hy'.1]; exact hm)).2
      have hxf : m / x.snd = x.fst := by
        rw [← hx'.1, mul_comm x.fst x.snd,
          Nat.mul_div_cancel_left x.fst (Nat.pos_of_ne_zero hx2)]
      have hyf : m / y.snd = y.fst := by
        rw [← hy'.1, mul_comm y.fst y.snd,
          Nat.mul_div_cancel_left y.fst (Nat.pos_of_ne_zero hy2)]
      exact Prod.ext (by rw [← hxf, hxy, hyf]) hxy
    · intro d hd
      refine ⟨(m / d, d), ?_, rfl⟩
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1, hm⟩
    · intro x hx
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : x.snd ≠ 0 := (mul_ne_zero_iff.mp (by rw [hx'.1]; exact hm)).2
      have hxf : m / x.snd = x.fst := by
        rw [← hx'.1, mul_comm x.fst x.snd,
          Nat.mul_div_cancel_left x.fst (Nat.pos_of_ne_zero hx2)]
      rw [hxf]
  rw [hstep]
  have h1 : (∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) •
        ((d : ℤ) * (if d ∣ n then 1 else 0)))
      = ∑ d ∈ m.divisors.filter (fun d => d ∣ n),
          ArithmeticFunction.moebius (m / d) • (d : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hdn : d ∣ n
    · simp [hdn]
    · simp [hdn]
  have h2 : (∑ d ∈ m.divisors.filter (fun d => d ∣ n),
        ArithmeticFunction.moebius (m / d) • (d : ℤ)) = ramanujanSum m n := by
    have hf : m.divisors.filter (fun d => d ∣ n) = (Nat.gcd m n).divisors := by
      rw [show m.divisors.filter (fun d => d ∣ n)
            = m.divisors.filter (fun d => d ∣ Nat.gcd m n) from ?_,
        Nat.divisors_filter_dvd_of_dvd hm (Nat.gcd_dvd_left m n)]
      apply Finset.filter_congr
      intro d hd
      exact ⟨fun hdn => Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn,
        fun hdg => hdg.trans (Nat.gcd_dvd_right m n)⟩
    rw [hf, ramanujanSum]
    exact Finset.sum_congr rfl fun d _ => by simp [mul_comm]
  rw [h1, h2]

/-- δ-ИДЕНТИЧНОСТЬ (Рамануджан): Σ_{d | q} c_d(n) = q·[q | n]. -/
theorem sum_ramanujanSum_divisors (q n : ℕ) :
    ∑ d ∈ q.divisors, ramanujanSum d n = if q ∣ n then (q : ℤ) else 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℤ)
      (f := fun d : ℕ => ramanujanSum d n)
      (g := fun d : ℕ => (d : ℤ) * (if d ∣ n then 1 else 0))).mpr
      (fun m hm => sum_divisorsAntidiagonal_kluyver m n hm.ne') q hq
  rw [key]
  by_cases h : q ∣ n
  · simp [h]
  · simp [h]

/-- Случай q | n: Σ_{d | q} c_d(n) = q. -/
theorem sum_ramanujanSum_divisors_of_dvd (q n : ℕ) (h : q ∣ n) :
    ∑ d ∈ q.divisors, ramanujanSum d n = (q : ℤ) := by
  rw [sum_ramanujanSum_divisors]
  simp [h]

/-- Случай q ∤ n: Σ_{d | q} c_d(n) = 0 (ортогональность характеров). -/
theorem sum_ramanujanSum_divisors_of_not_dvd (q n : ℕ) (h : ¬ q ∣ n) :
    ∑ d ∈ q.divisors, ramanujanSum d n = 0 := by
  rw [sum_ramanujanSum_divisors]
  simp [h]

-- ============================================================
-- §4. §56: ФОРМА ФОН ШТЕРНЕКА (квадратсвободный q)
-- ============================================================

/-- КЛЮЙВЕР ⟺ ФОН ШТЕРНЕК (квадратсвободный q), «φ(g)-форма»:
для квадратсвободного q и g = gcd(q,n) выполнено
c_q(n) = μ(q/g)·φ(g). -/
theorem ramanujanSum_squarefree_eq (q : ℕ) (hq : Squarefree q) (n : ℕ) :
    ramanujanSum q n =
      ArithmeticFunction.moebius (q / Nat.gcd q n) * ((Nat.gcd q n).totient : ℤ) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact not_squarefree_zero hq
  have hgh : Nat.gcd q n * (q / Nat.gcd q n) = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hcop : (Nat.gcd q n).Coprime (q / Nat.gcd q n) :=
    Nat.coprime_of_squarefree_mul (hgh.symm ▸ hq)
  have hgne : Nat.gcd q n ≠ 0 := by
    intro h0
    exact hq0 (by rw [← hgh, h0, zero_mul])
  unfold ramanujanSum
  have h1 : (∑ d ∈ (Nat.gcd q n).divisors,
        (d : ℤ) * ArithmeticFunction.moebius (q / d))
      = ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℤ) * (ArithmeticFunction.moebius ((Nat.gcd q n) / d) *
            ArithmeticFunction.moebius (q / Nat.gcd q n)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ Nat.gcd q n := (Nat.mem_divisors.mp hd).1
    have hgd : Nat.gcd q n = d * (Nat.gcd q n / d) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hgne)
    have hmul : (Nat.gcd q n / d) * (q / Nat.gcd q n) * d = q := by
      calc (Nat.gcd q n / d) * (q / Nat.gcd q n) * d
          = (d * (Nat.gcd q n / d)) * (q / Nat.gcd q n) := by ring
        _ = Nat.gcd q n * (q / Nat.gcd q n) := by rw [← hgd]
        _ = q := hgh
    have hdiv : q / d = (Nat.gcd q n / d) * (q / Nat.gcd q n) :=
      Nat.div_eq_of_eq_mul_left hdpos hmul.symm
    rw [hdiv]
    congr 1
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd))
  rw [h1]
  have h2 : (∑ d ∈ (Nat.gcd q n).divisors,
        (d : ℤ) * (ArithmeticFunction.moebius ((Nat.gcd q n) / d) *
          ArithmeticFunction.moebius (q / Nat.gcd q n)))
      = ArithmeticFunction.moebius (q / Nat.gcd q n) *
          ∑ d ∈ (Nat.gcd q n).divisors,
            (d : ℤ) * ArithmeticFunction.moebius ((Nat.gcd q n) / d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [h2, sum_divisors_id_moebius]

/-- ФОРМА ФОН ШТЕРНЕКА (точная литературная запись, квадратсвободный q):
c_q(n) = μ(q/g)·φ(q)/φ(q/g), g = gcd(q,n). Для квадратсвободного q
отношение φ(q)/φ(q/g) целое и равно φ(g). -/
theorem vonSterneck_squarefree (q : ℕ) (hq : Squarefree q) (n : ℕ) :
    ramanujanSum q n =
      ArithmeticFunction.moebius (q / Nat.gcd q n) *
        ((q.totient / (q / Nat.gcd q n).totient : ℕ) : ℤ) := by
  rw [ramanujanSum_squarefree_eq q hq n]
  congr 1
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact not_squarefree_zero hq
  have hgh : Nat.gcd q n * (q / Nat.gcd q n) = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hcop : (Nat.gcd q n).Coprime (q / Nat.gcd q n) :=
    Nat.coprime_of_squarefree_mul (hgh.symm ▸ hq)
  have ht : q.totient = (Nat.gcd q n).totient * (q / Nat.gcd q n).totient := by
    conv_lhs => rw [← hgh]
    exact Nat.totient_mul hcop
  have hh0 : q / Nat.gcd q n ≠ 0 := by
    intro h0
    exact hq0 (by rw [← hgh, h0, mul_zero])
  rw [ht]
  rw [Nat.div_eq_of_eq_mul_left (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh0)) rfl]

/-- Следствие фон Штернека: если q квадратсвободно и q | n, то c_q(n) = φ(q)
(в форме Клюйвера это c_q(0)). -/
theorem ramanujanSum_squarefree_of_dvd (q : ℕ) (hq : Squarefree q) (n : ℕ)
    (h : q ∣ n) : ramanujanSum q n = (q.totient : ℤ) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact not_squarefree_zero hq
  rw [ramanujanSum_squarefree_eq q hq n, Nat.gcd_eq_left h,
    Nat.div_self (Nat.pos_of_ne_zero hq0),
    ArithmeticFunction.moebius_apply_one, one_mul]

-- ============================================================
-- §5. ВИТРИНЫ: ЗНАЧЕНИЯ c_q(n), δ-ТАБЛИЦА, СВЕРКА ФОРМУЛ
-- ============================================================

theorem divisors_two : (2 : ℕ).divisors = {1, 2} := by decide

theorem divisors_three : (3 : ℕ).divisors = {1, 3} := by decide

theorem divisors_six : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide

theorem divisors_nine : (9 : ℕ).divisors = {1, 3, 9} := by decide

theorem divisors_twelve : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide

/-- c₉(1) = μ(9) = 0. -/
theorem ramanujanSum_9_1 : ramanujanSum 9 1 = 0 := by
  rw [ramanujanSum, show Nat.gcd 9 1 = 1 from by decide, Nat.divisors_one,
    Finset.sum_singleton]
  norm_num [moebius_nine]

/-- c₉(3) = μ(9) + 3·μ(3) = −3. -/
theorem ramanujanSum_9_3 : ramanujanSum 9 3 = -3 := by
  rw [ramanujanSum, show Nat.gcd 9 3 = 3 from by decide, divisors_three]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_nine, moebius_three]

/-- c₉(9) = μ(9) + 3·μ(3) + 9·μ(1) = 6. -/
theorem ramanujanSum_9_9 : ramanujanSum 9 9 = 6 := by
  rw [ramanujanSum, show Nat.gcd 9 9 = 9 from by decide, divisors_nine]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_nine, moebius_three,
    ArithmeticFunction.moebius_apply_one]

/-- c₄(2) = μ(4) + 2·μ(2) = −2. -/
theorem ramanujanSum_4_2 : ramanujanSum 4 2 = -2 := by
  rw [ramanujanSum, show Nat.gcd 4 2 = 2 from by decide, divisors_two]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_four, moebius_two]

/-- c₆(4) = μ(6) + 2·μ(3) = −1 (значение и по Клюйверу, и по фон Штернеку). -/
theorem ramanujanSum_6_4 : ramanujanSum 6 4 = -1 := by
  rw [ramanujanSum, show Nat.gcd 6 4 = 2 from by decide, divisors_two]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_six, moebius_three]

/-- c₁₂(6) = μ(12) + 2·μ(6) + 3·μ(4) + 6·μ(2) = −4. -/
theorem ramanujanSum_12_6 : ramanujanSum 12 6 = -4 := by
  rw [ramanujanSum, show Nat.gcd 12 6 = 6 from by decide, divisors_six]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_twelve, moebius_six,
    moebius_four, moebius_two]

/-- СВЕРКА ФОРМ (Клюйвер = фон Штернек) на примере (q,n) = (10,4):
Клюйвер: μ(10) + 2·μ(5) = 1 − 2 = −1; фон Штернек: μ(5)·φ(10)/φ(5) = −1. -/
theorem crosscheck_10_4 : ramanujanSum 10 4 = -1 := by
  rw [vonSterneck_squarefree 10 squarefree_ten 4,
    show Nat.gcd 10 4 = 2 from by decide,
    show Nat.totient 10 = 4 from by decide,
    show Nat.totient 5 = 4 from by decide,
    moebius_five]
  norm_num

/-- Та же точка (10,4) напрямую по Клюйверу (независимая проверка). -/
theorem crosscheck_10_4' : ramanujanSum 10 4 = -1 := by
  rw [ramanujanSum, show Nat.gcd 10 4 = 2 from by decide, divisors_two]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_ten, moebius_five]

/-- Витрина простого q: c_p(n) = p−1 при p | n, −1 иначе (p = 2, 5). -/
theorem ramanujanSum_prime_showcase :
    ramanujanSum 2 1 = -1 ∧ ramanujanSum 2 2 = 1 ∧ ramanujanSum 5 10 = 4 := by
  have h21 : ¬ 2 ∣ 1 := by decide
  have h510 : 5 ∣ 10 := ⟨2, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [ramanujanSum_prime 2 (by norm_num)]
    simp [h21]
  · rw [ramanujanSum_prime 2 (by norm_num)]
    simp
  · rw [ramanujanSum_prime 5 (by norm_num)]
    simp [h510]

/-- δ-ТАБЛИЦА (витрина §57): суммы Σ_{d|q} c_d(n) для конкретных q, n. -/
theorem delta_showcase :
    (∑ d ∈ (12 : ℕ).divisors, ramanujanSum d 12) = 12 ∧
      (∑ d ∈ (12 : ℕ).divisors, ramanujanSum d 6) = 0 ∧
      (∑ d ∈ (8 : ℕ).divisors, ramanujanSum d 8) = 8 ∧
      (∑ d ∈ (7 : ℕ).divisors, ramanujanSum d 10) = 0 ∧
      (∑ d ∈ (9 : ℕ).divisors, ramanujanSum d 9) = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_ramanujanSum_divisors_of_dvd 12 12 dvd_rfl]
    norm_num
  · rw [sum_ramanujanSum_divisors_of_not_dvd 12 6 (by decide)]
  · rw [sum_ramanujanSum_divisors_of_dvd 8 8 dvd_rfl]
    norm_num
  · rw [sum_ramanujanSum_divisors_of_not_dvd 7 10 (by decide)]
  · rw [sum_ramanujanSum_divisors_of_dvd 9 9 dvd_rfl]
    norm_num

/-- Витрина фон Штернека для квадратсвободного q = 6 (n = 4): φ-форма. -/
theorem vonSterneck_showcase_6_4 :
    ramanujanSum 6 4 = ArithmeticFunction.moebius (6 / Nat.gcd 6 4) *
      ((Nat.gcd 6 4).totient : ℤ) :=
  ramanujanSum_squarefree_eq 6 squarefree_six 4

end RamanujanSums2
