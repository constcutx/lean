/-
  ath/lean/alt2015_conditional.lean — УСЛОВНАЯ формализация Theorem 1 из:
    K. Girstmair, «Congruences mod 4 for the alternating digit sum»
    (arXiv:1501.00655v1; журнальная версия: Int. J. Number Theory 12 (2016), no. 1, 93–96,
    «…alternating sum of the partial quotients»). Namespace: Alt2015.

  План «а» из ath/docs/papers/REVIEW_ALTDIGITSUM_2015.md §5.2 (условная формализация).

  =====================================================================================
  §0. ЧТО ЗДЕСЬ ДОКАЗАНО (0 sorry)
  =====================================================================================
  Theorem 1 статьи (точные формулировки, §Theorem 1 текста; см. REVIEW §1.2):
    (1) если a ≡ 1 (mod 4) или a* ≡ 1 (mod 4), то  T(a,b) ≡ b − k (mod 4);
    (2) если a ≡ 3 (mod 4) или a* ≡ 3 (mod 4), то  T(a,b) ≡ 2 + k − b (mod 4);
    (3) если a ≡ 2 (mod 4) или a* ≡ 2 (mod 4), то  D(a,b) ≡ (b − k)/2 (mod 2);
    Corollary 1: если a или a* нечётно, то  D(a,b) ≡ b − k (mod 2),
  где 0 < a < b, gcd(a,b) = 1, a* — обратный к a mod b, aa* = 1 + k·b,
  T(a,b) = Σ (−1)^{j−1}·a_j (неполные частные при НЕЧЁТНОМ n),
  D(a,b) = Σ a_j.

  Цепочка доказательства статьи (§Proof of Theorem 1), формализуемая ниже:
    (i)   BHK:        12·s(a,b) = T(a,b) + (a + a*)/b − 3;
    (ii)  Мейер:      12·b·s(a,b) = −4·I(a,b) + (b−1)(b−2);
    (iii) Сали:       4a·I(a,b) ≡ (a−1)(b−1)(a+b−1) (mod 4b);
    (iv)  (i)+(ii) → b·T + 4·I = (b−1)(b−2) − (a+a*) + 3b; умножаем на a,
          подставляем (iii) и aa* = 1 + kb  ⟹
                  a·T(a,b) ≡ −a² + 3a − 2 + b − k   (mod 4)      — «ключевая конгруэнция» (K);
    (v)   mod-4 case analysis: a ≡ 1 ⟹ T ≡ b − k;  a ≡ 3 ⟹ T ≡ 2 + k − b;
          a ≡ 2 ⟹ 2T ≡ b − k (mod 4) ⟹ T ≡ D ≡ (b−k)/2 (mod 2);
    (vi)  симметрия a ↔ a*:  s(a,b) = s(a*,b) (Rademacher–Grosswald) и (a*)* = a,
          BHK дважды  ⟹  T(a,b) = T(a*,b)                          — «симметрия» (S).

  ЗАФИКСИРОВАННЫЕ ДОСТАТОЧНЫЕ УСЛОВИЯ (п. 5 задания; гипотезы — def-цели
  BHKClaim/MeyerClaim/SalieClaim из ath/lean/bkh_formula.lean, здесь скопированы
  дословно — импорт невозможен: olean bkh_formula в LEAN_PATH отсутствует):
    (C1) [пакет пары (a,b)]:  BHKClaim a b,  MeyerClaim a b,  SalieClaim a b;
    (C2) [пакет пары (a*,b)]: BHKClaim a* b, MeyerClaim a* b, SalieClaim a* b;
    (инварианты: aa* = 1 + kb (haa), (a*)* = a (hinv2), a* ∈ (0,b): hstar_pos);
    (S)  T(a,b) = T(a*,b) (hsym; в §5 ниже ВЫВЕДЕНА из BHK-пары и s-симметрии —
         теорема symm_of_BHK, т.е. это следствие, а не независимая гипотеза).
  Ровно ДВА следствия нужны финальной логике:
    (K) — ключевая конгруэнция (теорема key_congruence, из (C1));
    (S) — симметрия (теорема symm_of_BHK);
  ветви «a*» применяют ту же (K) к паре (a*,b) (из (C2), k тот же — см. haa').

  Полностью доказанные (безусловные) части:
    * T ≡ D (mod 2) — инвариант знаков: Tcf_modEq_Ddigits;
    * mod-4 арифметика случая (K): mod4_case_one / mod4_case_three / mod4_case_two;
    * «деление на 2»: mod2_ediv_of_two_mul; сокращение множителя b: modEq_cancel_left;
    * вывод (K) из (C1) в ℚ/ℤ: key_congruence;
    * вывод (S) из BHK-пары и s-симметрии: symm_of_BHK;
    * главная условная теорема alt2015_thm1 (§4) и Corollary 1 (alt2015_cor1, §4);
    * витрины (§6): (37,40), (3,7), (2,5), (3,5), (2,9) — гипотезы проверены native_decide.

  НЕ сделано (см. REVIEW §5.3): доказательства самих BHKClaim/MeyerClaim/SalieClaim
  (BHK — research-level, недели; Мейер/Сали — отдельные проекты). Они — гипотезы.
  =====================================================================================
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset

namespace Alt2015

/-! ## 1. Определения (дословная копия ath/lean/bkh_formula.lean, namespace BKH → Alt2015)

  Копия, а не импорт: файл bkh_formula.lean не собран в olean внутри LEAN_PATH
  (`lake env lean` видит только mathlib/.lake; ср. остальные файлы проекта — они тоже
  самодостаточны). Семантика определений идентична: пилообразная функция Радемахера, s(a,b),
  неполные частные, T (n-нечётная нормализация), a* = invMod, I(a,b), def-цели
  BHKClaim/MeyerClaim/SalieClaim. -/

/-- `saw n a = ((a/n))` — пилообразная функция Радемахера. -/
def saw (n : ℕ) (a : ℤ) : ℚ :=
  if a % (n : ℤ) = 0 then 0 else ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) - 1 / 2

/-- Дедекиндова сумма `s(a,b) = Σ_{r=1}^{b−1} ((r/b))·((a·r/b))`. -/
def dsum (a b : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 (b - 1), saw b (r : ℤ) * saw b ((a : ℤ) * (r : ℤ))

/-- Топливная реализация неполных частных алгоритма Евклида. -/
def cfDigitsFuel : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | 0, _, _ => []
  | f + 1, a + 1, b => b / (a + 1) :: cfDigitsFuel f (b % (a + 1)) (a + 1)

/-- Неполные частные `a/b` (каноническая цепная дробь). -/
def cfDigits (a b : ℕ) : List ℕ := cfDigitsFuel (a + 1) a b

/-- Знакопеременная сумма цифр. -/
def altSumAux : Bool → List ℕ → ℤ
  | _, [] => 0
  | true, x :: xs => (x : ℤ) + altSumAux false xs
  | false, x :: xs => -(x : ℤ) + altSumAux true xs

/-- `altSum l = Σ_j (−1)^{j−1} l_j`. -/
def altSum (l : List ℕ) : ℤ := altSumAux true l

/-- `T(a,b)` — знакопеременная сумма неполных частных при нечётном n
(для чётного канонического списка — нормализация Girstmair, поправка +2). -/
def Tcf (a b : ℕ) : ℤ :=
  let l := cfDigits a b
  if l.length % 2 = 1 then altSum l else altSum l + 2

/-- `a* mod b` — обратный к `a` по модулю `b` (наименьший неотрицательный вычет). -/
def invMod (a b : ℕ) : ℤ := a.gcdA b % (b : ℤ)

/-- Натуральный представитель `a*` (для формулировок про «пару (a*,b)»). -/
def invNat (a b : ℕ) : ℕ := (invMod a b).toNat

/-- Число инверсий списка. -/
def invCountList : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (x > y)) + invCountList xs

/-- `I(a,b)` — число инверсий перестановки `x ↦ a·x` на `ℤ/bℤ`. -/
def Icount (a b : ℕ) : ℕ :=
  invCountList ((List.range (b - 1)).map (fun i => a * (i + 1) % b))

/-- `D(a,b) = Σ a_j` — полная (незнаковая) сумма неполных частных. Нормализация
n-нечётности сумму цифр не меняет, поэтому это в точности D из статьи. -/
def Ddigits (a b : ℕ) : ℤ := ((cfDigits a b).map (fun x : ℕ => (x : ℤ))).sum

/-- Правая часть BHK. -/
def bkhRHS (a b : ℕ) : ℚ :=
  (Tcf a b : ℚ) + ((((a : ℤ) + invMod a b) : ℤ) : ℚ) / (b : ℚ) - 3

/-- **BHK-утверждение** (def-цель): `12·s(a,b) = T(a,b) + (a+a*)/b − 3`. -/
def BHKClaim (a b : ℕ) : Prop := 12 * dsum a b = bkhRHS a b

/-- **Мейер** (def-цель): `I(a,b) = −3b·s(a,b) + (b−1)(b−2)/4`. -/
def MeyerClaim (a b : ℕ) : Prop :=
  (Icount a b : ℚ) = -3 * (b : ℚ) * dsum a b + ((((b - 1) * (b - 2) : ℕ)) : ℚ) / 4

/-- **Сали** (def-цель): `4a·I(a,b) + 4b·I(b,a) = (a−1)(b−1)(a+b−1)` (точно). -/
def SalieClaim (a b : ℕ) : Prop :=
  4 * a * Icount a b + 4 * b * Icount b a = (a - 1) * (b - 1) * (a + b - 1)

/-! ## 2. Общие леммы: modEq ↔ делимость, T ≡ D (mod 2) -/

/-- `n ∣ x − y ⟹ x ≡ y (mod n)`. -/
lemma modEq_of_dvd_sub {n x y : ℤ} (h : n ∣ x - y) : x ≡ y [ZMOD n] := by
  rw [Int.modEq_iff_dvd]
  simpa [neg_sub] using dvd_neg.mpr h

/-- Натуральный вычет → целая конгруэнция mod 4. -/
lemma int_modEq_of_nat_mod4 {a r : ℕ} (h : a % 4 = r) (_hr : r % 4 = r) :
    (a : ℤ) ≡ r [ZMOD 4] := by
  have hlt : r < 4 := by
    have := Nat.mod_lt r (by norm_num : 0 < 4)
    omega
  have haZ : (a : ℤ) % 4 = (r : ℤ) := by
    have h1 : (a : ℤ) % 4 = ((a % 4 : ℕ) : ℤ) := by
      have h2 := Int.natCast_emod a 4
      rw [h2]
      norm_num
    rw [h1, h]
  have hrZ : (r : ℤ) % 4 = (r : ℤ) := by
    apply Int.emod_eq_of_lt
    · exact_mod_cast Nat.zero_le r
    · exact_mod_cast hlt
  show (a : ℤ) % 4 = (r : ℤ) % 4
  rw [haZ, hrZ]

/-- Целый вычет → конгруэнция mod 4. -/
lemma int_modEq_of_mod4 {x r : ℤ} (h : x % 4 = r) (hr : r % 4 = r) : x ≡ r [ZMOD 4] := by
  show x % 4 = r % 4
  rw [h, hr]

/-- `(invNat a b : ℤ) = invMod a b` при `b > 0` (invMod — наименьший неотрицательный). -/
lemma invNat_cast (a b : ℕ) (hb : 0 < b) : (invNat a b : ℤ) = invMod a b := by
  unfold invNat
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hb)))

/-- Знакопеременная сумма ≡ полная сумма цифр (mod 2): знаки ±1 тривиальны mod 2. -/
lemma altSumAux_modEq_sum : ∀ (c : Bool) (l : List ℕ),
    altSumAux c l ≡ (l.map (fun x : ℕ => (x : ℤ))).sum [ZMOD 2]
  | true, [] => by simp [altSumAux]
  | false, [] => by simp [altSumAux]
  | true, x :: xs => by
      have ih := altSumAux_modEq_sum false xs
      simp only [altSumAux, List.map_cons, List.sum_cons]
      exact (Int.ModEq.refl (x : ℤ)).add ih
  | false, x :: xs => by
      have ih := altSumAux_modEq_sum true xs
      have hneg : -(x : ℤ) ≡ (x : ℤ) [ZMOD 2] :=
        (modEq_of_dvd_sub (show (2 : ℤ) ∣ (x : ℤ) - -(x : ℤ) from ⟨x, by ring⟩)).symm
      simp only [altSumAux, List.map_cons, List.sum_cons]
      exact hneg.add ih

/-- **T ≡ D (mod 2)** для n-нечётной нормализации (поправка +2 исчезает mod 2). -/
theorem Tcf_modEq_Ddigits (a b : ℕ) : Tcf a b ≡ Ddigits a b [ZMOD 2] := by
  dsimp only [Tcf, Ddigits]
  split
  · exact altSumAux_modEq_sum true (cfDigits a b)
  · have h := altSumAux_modEq_sum true (cfDigits a b)
    have h2 : (2 : ℤ) ≡ 0 [ZMOD 2] := by decide
    simpa [altSum] using h.add h2

/-! ## 3. Арифметическое ядро mod 4 (шаг (v) статьи), чистая логика над ℤ -/

/-- Случай `a ≡ 1 (mod 4)`: `T ≡ b − k`. -/
lemma mod4_case_one (a b T k : ℤ)
    (h : a * T ≡ -(a^2) + 3*a - 2 + b - k [ZMOD 4]) (ha : a ≡ 1 [ZMOD 4]) :
    T ≡ b - k [ZMOD 4] := by
  have h1 : a * T ≡ T [ZMOD 4] := by
    have h0 := ha.mul (Int.ModEq.refl T)
    simpa using h0
  have h2 : -(a^2) + 3*a - 2 ≡ 0 [ZMOD 4] := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 1 - 4*m := by
      obtain ⟨m, hm⟩ := ha.dvd
      exact ⟨m, by linarith⟩
    rw [hm]
    exact modEq_of_dvd_sub ⟨-m - 4*m^2, by ring⟩
  have h3 : -(a^2) + 3*a - 2 + b - k ≡ b - k [ZMOD 4] := by
    have h5 := h2.add (Int.ModEq.refl (b - k))
    convert h5 using 1 <;> ring
  exact h1.symm.trans (h.trans h3)

/-- Случай `a ≡ 2 (mod 4)`: `2T ≡ b − k (mod 4)`. -/
lemma mod4_case_two (a b T k : ℤ)
    (h : a * T ≡ -(a^2) + 3*a - 2 + b - k [ZMOD 4]) (ha : a ≡ 2 [ZMOD 4]) :
    2 * T ≡ b - k [ZMOD 4] := by
  have h1 : a * T ≡ 2 * T [ZMOD 4] := by
    have h0 := ha.mul (Int.ModEq.refl T)
    simpa using h0
  have h2 : -(a^2) + 3*a - 2 ≡ 0 [ZMOD 4] := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 2 - 4*m := by
      obtain ⟨m, hm⟩ := ha.dvd
      exact ⟨m, by linarith⟩
    rw [hm]
    exact modEq_of_dvd_sub ⟨m - 4*m^2, by ring⟩
  have h3 : -(a^2) + 3*a - 2 + b - k ≡ b - k [ZMOD 4] := by
    have h5 := h2.add (Int.ModEq.refl (b - k))
    convert h5 using 1 <;> ring
  exact h1.symm.trans (h.trans h3)

/-- Случай `a ≡ 3 (mod 4)`: `T ≡ 2 + k − b (mod 4)`. -/
lemma mod4_case_three (a b T k : ℤ)
    (h : a * T ≡ -(a^2) + 3*a - 2 + b - k [ZMOD 4]) (ha : a ≡ 3 [ZMOD 4]) :
    T ≡ 2 + k - b [ZMOD 4] := by
  have h1 : a * T ≡ 3 * T [ZMOD 4] := by
    have h0 := ha.mul (Int.ModEq.refl T)
    simpa using h0
  have h2 : -(a^2) + 3*a - 2 ≡ -2 [ZMOD 4] := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 3 - 4*m := by
      obtain ⟨m, hm⟩ := ha.dvd
      exact ⟨m, by linarith⟩
    rw [hm]
    exact modEq_of_dvd_sub ⟨3*m - 4*m^2, by ring⟩
  have h3 : -(a^2) + 3*a - 2 + b - k ≡ b - k - 2 [ZMOD 4] := by
    have h5 := h2.add (Int.ModEq.refl (b - k))
    convert h5 using 1 <;> ring
  have h3T : 3 * T ≡ b - k - 2 [ZMOD 4] := h1.symm.trans (h.trans h3)
  have hT9 : 3 * (3 * T) ≡ 3 * (b - k - 2) [ZMOD 4] := (Int.ModEq.refl (3:ℤ)).mul h3T
  have h9T : 3 * (3 * T) ≡ T [ZMOD 4] := by
    have h9 : (9:ℤ) * T ≡ (1:ℤ) * T [ZMOD 4] :=
      (by norm_num : (9:ℤ) ≡ 1 [ZMOD 4]).mul (Int.ModEq.refl T)
    convert h9 using 1 <;> ring
  have hfin : 3 * (b - k - 2) ≡ 2 + k - b [ZMOD 4] :=
    modEq_of_dvd_sub ⟨b - k - 2, by ring⟩
  exact (h9T.symm.trans hT9).trans hfin

/-- Деление на 2: `2T ≡ n (mod 4) ⟹ T ≡ n/2 (mod 2)` (n автоматически чётно). -/
lemma mod2_ediv_of_two_mul (T n : ℤ) (h : 2 * T ≡ n [ZMOD 4]) : T ≡ n / 2 [ZMOD 2] := by
  have hd : (4 : ℤ) ∣ n - 2 * T := h.dvd
  obtain ⟨c, hc⟩ := hd
  have hn : n = 2 * (T + 2*c) := by linarith
  have hq : n / 2 = T + 2*c := by
    rw [hn]
    exact Int.mul_ediv_cancel_left (T + 2*c) (by norm_num)
  rw [hq]
  exact modEq_of_dvd_sub ⟨-c, by ring⟩

/-- Сокращение множителя: `b·X ≡ b·Y (mod 4b) ⟹ X ≡ Y (mod 4)` при `b ≠ 0`. -/
lemma modEq_cancel_left {X Y c : ℤ} (hc : c ≠ 0) (h : c * X ≡ c * Y [ZMOD 4 * c]) :
    X ≡ Y [ZMOD 4] := by
  have hd : (4 * c) ∣ c * Y - c * X := h.dvd
  have hd' : (4:ℤ) * c ∣ c * (Y - X) := by
    rwa [← mul_sub] at hd
  have h4 : (4:ℤ) ∣ Y - X := by
    have hc4 : (c * 4 : ℤ) ∣ c * (Y - X) := by rwa [mul_comm (4:ℤ) c] at hd'
    exact (mul_dvd_mul_iff_left hc).mp hc4
  exact (Int.modEq_iff_dvd).mpr h4

/-! ## 4. Главный шаг (iv): из BHK + Мейера + Сали выводится ключевая конгруэнция -/

/-- **(K): ключевая конгруэнция** (вывод (iv) статьи). Из BHKClaim, MeyerClaim, SalieClaim
для пары (a,b) и соотношения aa* = 1 + k·b:
`a·T(a,b) ≡ −a² + 3a − 2 + b − k (mod 4)`.
Это единственное следствие трёх claim'ов, нужное mod-4 арифметике (шаг (v)). -/
theorem key_congruence (a b : ℕ) (k : ℤ) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hBHK : BHKClaim a b) (hMeyer : MeyerClaim a b) (hSalie : SalieClaim a b)
    (haa : (a : ℤ) * invMod a b = 1 + k * (b : ℤ)) :
    (a : ℤ) * Tcf a b ≡ -(a : ℤ)^2 + 3*(a : ℤ) - 2 + (b : ℤ) - k [ZMOD 4] := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (by omega : 0 < b))
  have hBHK' : (12 : ℚ) * dsum a b = bkhRHS a b := hBHK
  have hMey' : (Icount a b : ℚ)
      = -3 * (b : ℚ) * dsum a b + ((((b - 1) * (b - 2) : ℕ)) : ℚ) / 4 := hMeyer
  have hSal' : 4 * a * Icount a b + 4 * b * Icount b a = (a - 1) * (b - 1) * (a + b - 1) :=
    hSalie
  -- (i) BHK × b:  12·b·s = b·T + (a + a*) − 3b
  have h1 : (12 : ℚ) * (b : ℚ) * dsum a b
      = (b : ℚ) * (Tcf a b : ℚ) + ((a : ℚ) + (invMod a b : ℚ)) - 3 * (b : ℚ) := by
    have hmul : ((12 : ℚ) * dsum a b) * (b : ℚ) = bkhRHS a b * (b : ℚ) := by rw [hBHK']
    unfold bkhRHS at hmul
    rw [show (12 : ℚ) * (b : ℚ) * dsum a b = ((12 : ℚ) * dsum a b) * (b : ℚ) by ring]
    rw [hmul]
    field_simp
    push_cast
    ring
  -- (ii) Мейер (умноженный на 4):  12·b·s = −4·I + (b−1)(b−2)
  have h2 : (12 : ℚ) * (b : ℚ) * dsum a b
      = -4 * (Icount a b : ℚ) + (((b - 1) * (b - 2) : ℕ) : ℚ) := by
    linarith
  -- (iii) объединение:  b·T + 4·I = (b−1)(b−2) − (a + a*) + 3b
  have h3 : (b : ℚ) * (Tcf a b : ℚ) + 4 * (Icount a b : ℚ)
      = (((b - 1) * (b - 2) : ℕ) : ℚ) - ((a : ℚ) + (invMod a b : ℚ)) + 3 * (b : ℚ) := by
    linarith
  -- то же тождество в ℤ
  have h3Z : (b : ℤ) * Tcf a b + 4 * (Icount a b : ℤ)
      = (((b - 1) * (b - 2) : ℕ) : ℤ) - ((a : ℤ) + invMod a b) + 3 * (b : ℤ) := by
    have h4 : (((b : ℤ) * Tcf a b + 4 * (Icount a b : ℤ) : ℤ) : ℚ)
        = (((((b - 1) * (b - 2) : ℕ) : ℤ) - ((a : ℤ) + invMod a b)
            + 3 * (b : ℤ) : ℤ) : ℚ) := by
      push_cast
      push_cast at h3
      exact h3
    exact_mod_cast h4
  -- (iv.a) умножаем на a:  a·b·T = −4·a·I + a·C − a·(a+a*) + 3·a·b
  have h5 : (a : ℤ) * (b : ℤ) * Tcf a b
      = -4 * (a : ℤ) * (Icount a b : ℤ)
        + ((a : ℤ) * (((b - 1) * (b - 2) : ℕ) : ℤ)
          - (a : ℤ) * ((a : ℤ) + invMod a b) + 3 * (a : ℤ) * (b : ℤ)) := by
    linear_combination (norm := ring) (a : ℤ) * h3Z
  -- (iv.b) Сали: 4a·I ≡ (a−1)(b−1)(a+b−1) (mod 4b)
  have hsal : (4 : ℤ) * (a : ℤ) * (Icount a b : ℤ)
      ≡ (((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ) [ZMOD 4 * (b : ℤ)] := by
    have hS : (4 : ℤ) * (a : ℤ) * (Icount a b : ℤ) + 4 * (b : ℤ) * (Icount b a : ℤ)
        = (((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ) := by
      have hcast : ((4 * a * Icount a b + 4 * b * Icount b a : ℕ) : ℤ)
          = (((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ) := by rw [hSal']
      push_cast at hcast
      exact hcast
    exact modEq_of_dvd_sub
      ⟨-(Icount b a : ℤ), by linarith [hS]⟩
  -- (iv.c) подстановка Сали в (iv.a)
  have h7 : (a : ℤ) * (b : ℤ) * Tcf a b
      ≡ -(((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ)
        + ((a : ℤ) * (((b - 1) * (b - 2) : ℕ) : ℤ)
          - (a : ℤ) * ((a : ℤ) + invMod a b) + 3 * (a : ℤ) * (b : ℤ))
        [ZMOD 4 * (b : ℤ)] := by
    have hneg : -4 * (a : ℤ) * (Icount a b : ℤ)
        ≡ -(((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ) [ZMOD 4 * (b : ℤ)] := by
      have h0 := hsal.neg
      rw [show -(4 * (a : ℤ) * (Icount a b : ℤ))
          = -4 * (a : ℤ) * (Icount a b : ℤ) by ring] at h0
      exact h0
    have h8 : -4 * (a : ℤ) * (Icount a b : ℤ)
        + ((a : ℤ) * (((b - 1) * (b - 2) : ℕ) : ℤ)
          - (a : ℤ) * ((a : ℤ) + invMod a b) + 3 * (a : ℤ) * (b : ℤ))
        ≡ -(((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ)
          + ((a : ℤ) * (((b - 1) * (b - 2) : ℕ) : ℤ)
            - (a : ℤ) * ((a : ℤ) + invMod a b) + 3 * (a : ℤ) * (b : ℤ))
          [ZMOD 4 * (b : ℤ)] :=
      hneg.add (Int.ModEq.refl _)
    rw [← h5] at h8
    exact h8
  -- (iv.d) подстановка aa* = 1 + kb
  have haa' : (a : ℤ) * ((a : ℤ) + invMod a b) = (a : ℤ)^2 + 1 + k * (b : ℤ) := by
    linear_combination (norm := ring) haa
  have h9 : (a : ℤ) * (b : ℤ) * Tcf a b
      ≡ -(((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ)
        + ((a : ℤ) * (((b - 1) * (b - 2) : ℕ) : ℤ)
          - ((a : ℤ)^2 + 1 + k * (b : ℤ)) + 3 * (a : ℤ) * (b : ℤ))
        [ZMOD 4 * (b : ℤ)] := by
    rw [haa'] at h7
    exact h7
  -- (iv.e) точные Nat-подстановки (нужны 1 ≤ a, 2 ≤ b)
  have hS_eq : (((a - 1) * (b - 1) * (a + b - 1) : ℕ) : ℤ)
      = ((a : ℤ) - 1) * ((b : ℤ) - 1) * ((a : ℤ) + (b : ℤ) - 1) := by
    have h1' : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by
      rw [Nat.cast_sub ha, Nat.cast_one]
    have h2' : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have h3' : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a + b), Nat.cast_add, Nat.cast_one]
    push_cast
    rw [h1', h2', h3']
  have hC_eq : (((b - 1) * (b - 2) : ℕ) : ℤ) = ((b : ℤ) - 1) * ((b : ℤ) - 2) := by
    have h1' : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have h2' : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by
      rw [Nat.cast_sub hb]
      norm_num
    push_cast
    rw [h1', h2']
  -- (iv.f) полиномиальное тождество
  have h10 : (a : ℤ) * (b : ℤ) * Tcf a b
      ≡ (b : ℤ) * (-((a : ℤ)^2) + 3*(a : ℤ) - 2 + (b : ℤ) - k) [ZMOD 4 * (b : ℤ)] := by
    have h9' := h9
    rw [hS_eq, hC_eq] at h9'
    have hpoly : -(((a : ℤ) - 1) * ((b : ℤ) - 1) * ((a : ℤ) + (b : ℤ) - 1))
        + ((a : ℤ) * (((b : ℤ) - 1) * ((b : ℤ) - 2))
          - ((a : ℤ)^2 + 1 + k * (b : ℤ)) + 3 * (a : ℤ) * (b : ℤ))
        = (b : ℤ) * (-((a : ℤ)^2) + 3*(a : ℤ) - 2 + (b : ℤ) - k) := by ring
    rw [hpoly] at h9'
    exact h9'
  -- (iv.g) сокращаем b (mod 4b → mod 4)
  have hfin : (b : ℤ) * ((a : ℤ) * Tcf a b)
      ≡ (b : ℤ) * (-((a : ℤ)^2) + 3*(a : ℤ) - 2 + (b : ℤ) - k) [ZMOD 4 * (b : ℤ)] := by
    rw [show (a : ℤ) * (b : ℤ) * Tcf a b = (b : ℤ) * ((a : ℤ) * Tcf a b) by ring] at h10
    exact h10
  exact modEq_cancel_left (by omega : (b : ℤ) ≠ 0) hfin

/-! ## 5. Симметрия (S): T(a,b) = T(a*,b) — из BHK для обеих пар и s(a,b) = s(a*,b) -/

/-- **(S): симметрия** (шаг (vi) статьи): из BHKClaim для пары (a,b), BHKClaim для пары
(a*,b), симметрии дедекиндовых сумм `s(a,b) = s(a*,b)` (Rademacher–Grosswald, [4, p. 26])
и соотношения `(a*)* = a`. Аналитическая часть (s-симметрия) не формализуется —
берётся как гипотеза `hs` (ср. REVIEW §5.2, п. 5). -/
theorem symm_of_BHK (a b : ℕ) (hb : 0 < b)
    (hBHK : BHKClaim a b) (hBHKs : BHKClaim (invNat a b) b)
    (hs : dsum (invNat a b) b = dsum a b)
    (hinv2 : invMod (invNat a b) b = (a : ℤ)) :
    Tcf (invNat a b) b = Tcf a b := by
  have hvv : (invNat a b : ℤ) = invMod a b := invNat_cast a b hb
  have h1 : (12 : ℚ) * dsum a b
      = (Tcf a b : ℚ) + ((((a : ℤ) + invMod a b : ℤ)) : ℚ) / (b : ℚ) - 3 := hBHK
  have h2 : (12 : ℚ) * dsum a b
      = (Tcf (invNat a b) b : ℚ) + ((((invMod a b) + (a : ℤ) : ℤ)) : ℚ) / (b : ℚ) - 3 := by
    have h := hBHKs
    unfold BHKClaim bkhRHS at h
    rw [hs, hinv2, hvv] at h
    exact h
  have hcomm : ((((a : ℤ) + invMod a b : ℤ)) : ℚ) = ((((invMod a b) + (a : ℤ) : ℤ)) : ℚ) := by
    push_cast
    ring
  have hT : (Tcf a b : ℚ) = (Tcf (invNat a b) b : ℚ) := by
    rw [hcomm] at h1
    linarith
  exact_mod_cast hT.symm

/-! ## 6. Главная условная теорема: Theorem 1 (все три случая) и Corollary 1 -/

/-- **Theorem 1 Girstmair (2015), условная форма.** При фиксированных условиях
(см. §0 файла): пакеты (C1) для (a,b) и (C2) для (a*,b), симметрия (S) = hsym и
инварианты (aa* = 1+kb, (a*)* = a, a* ∈ (0,b)):
    (1) a ≡ 1 или a* ≡ 1 (mod 4)  ⟹  T(a,b) ≡ b − k (mod 4);
    (2) a ≡ 3 или a* ≡ 3 (mod 4)  ⟹  T(a,b) ≡ 2 + k − b (mod 4);
    (3) a ≡ 2 или a* ≡ 2 (mod 4)  ⟹  D(a,b) ≡ (b − k)/2 (mod 2).
Ветви «a» используют (K) из (C1); ветви «a*» — ту же (K) для пары (a*,b) (из (C2))
плюс симметрию hsym. -/
theorem alt2015_thm1 (a b : ℕ) (k : ℤ)
    (ha : 1 ≤ a) (hstar_pos : 1 ≤ invNat a b) (hb : 2 ≤ b)
    (hBHK : BHKClaim a b) (hMeyer : MeyerClaim a b) (hSalie : SalieClaim a b)
    (hBHKs : BHKClaim (invNat a b) b) (hMeyers : MeyerClaim (invNat a b) b)
    (hSalies : SalieClaim (invNat a b) b)
    (hsym : Tcf a b = Tcf (invNat a b) b)
    (hinv2 : invMod (invNat a b) b = (a : ℤ))
    (haa : (a : ℤ) * invMod a b = 1 + k * (b : ℤ)) :
    ((a % 4 = 1 ∨ invMod a b % 4 = 1) → Tcf a b ≡ (b : ℤ) - k [ZMOD 4]) ∧
    ((a % 4 = 3 ∨ invMod a b % 4 = 3) → Tcf a b ≡ 2 + k - (b : ℤ) [ZMOD 4]) ∧
    ((a % 4 = 2 ∨ invMod a b % 4 = 2) → Ddigits a b ≡ ((b : ℤ) - k) / 2 [ZMOD 2]) := by
  have hK := key_congruence a b k ha hb hBHK hMeyer hSalie haa
  have hvv : (invNat a b : ℤ) = invMod a b := invNat_cast a b (by omega)
  have haa' : (invNat a b : ℤ) * invMod (invNat a b) b = 1 + k * (b : ℤ) := by
    rw [hvv, hinv2, mul_comm (invMod a b) (a : ℤ)]
    exact haa
  have hKs := key_congruence (invNat a b) b k hstar_pos hb hBHKs hMeyers hSalies haa'
  have hKs' : invMod a b * Tcf (invNat a b) b
      ≡ -(invMod a b)^2 + 3*(invMod a b) - 2 + (b : ℤ) - k [ZMOD 4] := by
    rw [hvv] at hKs
    exact hKs
  refine ⟨?_, ?_, ?_⟩
  · intro hcase
    rcases hcase with h1 | h1
    · exact mod4_case_one (a : ℤ) (b : ℤ) (Tcf a b) k hK
        (int_modEq_of_nat_mod4 h1 (by norm_num))
    · have hm : invMod a b ≡ 1 [ZMOD 4] := int_modEq_of_mod4 h1 (by norm_num)
      have hres := mod4_case_one (invMod a b) (b : ℤ) (Tcf (invNat a b) b) k hKs' hm
      rw [← hsym] at hres
      exact hres
  · intro hcase
    rcases hcase with h1 | h1
    · exact mod4_case_three (a : ℤ) (b : ℤ) (Tcf a b) k hK
        (int_modEq_of_nat_mod4 h1 (by norm_num))
    · have hm : invMod a b ≡ 3 [ZMOD 4] := int_modEq_of_mod4 h1 (by norm_num)
      have hres := mod4_case_three (invMod a b) (b : ℤ) (Tcf (invNat a b) b) k hKs' hm
      rw [← hsym] at hres
      exact hres
  · intro hcase
    rcases hcase with h1 | h1
    · have hm : (a : ℤ) ≡ 2 [ZMOD 4] := int_modEq_of_nat_mod4 h1 (by norm_num)
      have h2T := mod4_case_two (a : ℤ) (b : ℤ) (Tcf a b) k hK hm
      have hhalf : Tcf a b ≡ ((b : ℤ) - k) / 2 [ZMOD 2] :=
        mod2_ediv_of_two_mul (Tcf a b) ((b : ℤ) - k) h2T
      exact (Tcf_modEq_Ddigits a b).symm.trans hhalf
    · have hm : invMod a b ≡ 2 [ZMOD 4] := int_modEq_of_mod4 h1 (by norm_num)
      have h2T := mod4_case_two (invMod a b) (b : ℤ) (Tcf (invNat a b) b) k hKs' hm
      have hhalf : Tcf (invNat a b) b ≡ ((b : ℤ) - k) / 2 [ZMOD 2] :=
        mod2_ediv_of_two_mul (Tcf (invNat a b) b) ((b : ℤ) - k) h2T
      have hhalf' : Tcf a b ≡ ((b : ℤ) - k) / 2 [ZMOD 2] := by
        rw [hsym]
        exact hhalf
      exact (Tcf_modEq_Ddigits a b).symm.trans hhalf'

/-- **Corollary 1 статьи.** Если a или a* нечётно, то `D(a,b) ≡ b − k (mod 2)`.
Выводится из (1)/(2) Theorem 1 (mod 4 → mod 2) и инварианта T ≡ D (mod 2). -/
theorem alt2015_cor1 (a b : ℕ) (k : ℤ)
    (ha : 1 ≤ a) (hstar_pos : 1 ≤ invNat a b) (hb : 2 ≤ b)
    (hBHK : BHKClaim a b) (hMeyer : MeyerClaim a b) (hSalie : SalieClaim a b)
    (hBHKs : BHKClaim (invNat a b) b) (hMeyers : MeyerClaim (invNat a b) b)
    (hSalies : SalieClaim (invNat a b) b)
    (hsym : Tcf a b = Tcf (invNat a b) b)
    (hinv2 : invMod (invNat a b) b = (a : ℤ))
    (haa : (a : ℤ) * invMod a b = 1 + k * (b : ℤ))
    (hcase : a % 2 = 1 ∨ invMod a b % 2 = 1) :
    Ddigits a b ≡ (b : ℤ) - k [ZMOD 2] := by
  have hT := alt2015_thm1 a b k ha hstar_pos hb hBHK hMeyer hSalie hBHKs hMeyers
    hSalies hsym hinv2 haa
  have hc3 : (2 : ℤ) + k - (b : ℤ) ≡ (b : ℤ) - k [ZMOD 2] :=
    modEq_of_dvd_sub ⟨1 + k - (b : ℤ), by ring⟩
  rcases hcase with h1 | h1
  · have h4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · have hc := hT.1 (Or.inl h4)
      have hc2 : Tcf a b ≡ (b : ℤ) - k [ZMOD 2] := hc.of_dvd (by norm_num : (2:ℤ) ∣ 4)
      exact (Tcf_modEq_Ddigits a b).symm.trans hc2
    · have hc := hT.2.1 (Or.inl h4)
      have hc2 : Tcf a b ≡ 2 + k - (b : ℤ) [ZMOD 2] := hc.of_dvd (by norm_num : (2:ℤ) ∣ 4)
      exact (Tcf_modEq_Ddigits a b).symm.trans (hc2.trans hc3)
  · have h4 : invMod a b % 4 = 1 ∨ invMod a b % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · have hc := hT.1 (Or.inr h4)
      have hc2 : Tcf a b ≡ (b : ℤ) - k [ZMOD 2] := hc.of_dvd (by norm_num : (2:ℤ) ∣ 4)
      exact (Tcf_modEq_Ddigits a b).symm.trans hc2
    · have hc := hT.2.1 (Or.inr h4)
      have hc2 : Tcf a b ≡ 2 + k - (b : ℤ) [ZMOD 2] := hc.of_dvd (by norm_num : (2:ℤ) ∣ 4)
      exact (Tcf_modEq_Ddigits a b).symm.trans (hc2.trans hc3)

/-! ## 7. Витрины: применение условной теоремы к конкретным числам
  (гипотезы проверены ядром через native_decide; ср. численную таблицу REVIEW §4) -/

/-! ### 7.1. Пара (37,40): a = 37, a* = 13, k = 12; T = −8, D = 16.
  Случай (1): 37 ≡ 1 (mod 4). Кросс-контроль с s(37,40) = −13/16 (Tsukerman). -/

theorem bkh_37_40 : BHKClaim 37 40 := by unfold BHKClaim; native_decide
theorem meyer_37_40 : MeyerClaim 37 40 := by unfold MeyerClaim; native_decide
theorem salie_37_40 : SalieClaim 37 40 := by unfold SalieClaim; native_decide
theorem bkhs_37_40 : BHKClaim (invNat 37 40) 40 := by unfold BHKClaim; native_decide
theorem meyers_37_40 : MeyerClaim (invNat 37 40) 40 := by unfold MeyerClaim; native_decide
theorem salies_37_40 : SalieClaim (invNat 37 40) 40 := by unfold SalieClaim; native_decide
theorem hsym_37_40 : Tcf 37 40 = Tcf (invNat 37 40) 40 := by native_decide
theorem hinv2_37_40 : invMod (invNat 37 40) 40 = (37 : ℤ) := by native_decide
theorem haa_37_40 : (37 : ℤ) * invMod 37 40 = 1 + 12 * (40 : ℤ) := by native_decide

/-- Витрина (37,40), случай (1): T(37,40) ≡ 40 − 12 = 28 ≡ 0 (mod 4); T = −8. -/
theorem thm1_37_40 : Tcf 37 40 ≡ (40 : ℤ) - 12 [ZMOD 4] :=
  (alt2015_thm1 37 40 12 (by norm_num) (by native_decide) (by norm_num)
    bkh_37_40 meyer_37_40 salie_37_40 bkhs_37_40 meyers_37_40 salies_37_40
    hsym_37_40 hinv2_37_40 haa_37_40).1 (Or.inl (by norm_num))

example : invNat 37 40 = 13 := by native_decide
example : Tcf 37 40 = -8 := by native_decide
example : Ddigits 37 40 = 16 := by native_decide
example : Tcf 37 40 % 4 = ((40 : ℤ) - 12) % 4 := by native_decide

/-! ### 7.2. Пара (3,7): a = 3, a* = 5, k = 2; T = 1, D = 5. Случай (2): 3 ≡ 3 (mod 4). -/

theorem bkh_3_7 : BHKClaim 3 7 := by unfold BHKClaim; native_decide
theorem meyer_3_7 : MeyerClaim 3 7 := by unfold MeyerClaim; native_decide
theorem salie_3_7 : SalieClaim 3 7 := by unfold SalieClaim; native_decide
theorem bkhs_3_7 : BHKClaim (invNat 3 7) 7 := by unfold BHKClaim; native_decide
theorem meyers_3_7 : MeyerClaim (invNat 3 7) 7 := by unfold MeyerClaim; native_decide
theorem salies_3_7 : SalieClaim (invNat 3 7) 7 := by unfold SalieClaim; native_decide
theorem hsym_3_7 : Tcf 3 7 = Tcf (invNat 3 7) 7 := by native_decide
theorem hinv2_3_7 : invMod (invNat 3 7) 7 = (3 : ℤ) := by native_decide
theorem haa_3_7 : (3 : ℤ) * invMod 3 7 = 1 + 2 * (7 : ℤ) := by native_decide

/-- Витрина (3,7), случай (2): T(3,7) ≡ 2 + 2 − 7 = −3 ≡ 1 (mod 4); T = 1. -/
theorem thm1_3_7 : Tcf 3 7 ≡ 2 + 2 - (7 : ℤ) [ZMOD 4] :=
  (alt2015_thm1 3 7 2 (by norm_num) (by native_decide) (by norm_num)
    bkh_3_7 meyer_3_7 salie_3_7 bkhs_3_7 meyers_3_7 salies_3_7
    hsym_3_7 hinv2_3_7 haa_3_7).2.1 (Or.inl (by norm_num))

example : Tcf 3 7 = 1 := by native_decide

/-! ### 7.3. Пара (2,5): a = 2, a* = 3, k = 1; T = 2, D = 4.
  Случай (3) по a: 2 ≡ 2 (mod 4)  ⟹  D ≡ (5−1)/2 = 2 (mod 2). -/

theorem bkh_2_5 : BHKClaim 2 5 := by unfold BHKClaim; native_decide
theorem meyer_2_5 : MeyerClaim 2 5 := by unfold MeyerClaim; native_decide
theorem salie_2_5 : SalieClaim 2 5 := by unfold SalieClaim; native_decide
theorem bkhs_2_5 : BHKClaim (invNat 2 5) 5 := by unfold BHKClaim; native_decide
theorem meyers_2_5 : MeyerClaim (invNat 2 5) 5 := by unfold MeyerClaim; native_decide
theorem salies_2_5 : SalieClaim (invNat 2 5) 5 := by unfold SalieClaim; native_decide
theorem hsym_2_5 : Tcf 2 5 = Tcf (invNat 2 5) 5 := by native_decide
theorem hinv2_2_5 : invMod (invNat 2 5) 5 = (2 : ℤ) := by native_decide
theorem haa_2_5 : (2 : ℤ) * invMod 2 5 = 1 + 1 * (5 : ℤ) := by native_decide

/-- Витрина (2,5), случай (3) по a: D(2,5) = 4 ≡ 2 = (5−1)/2 (mod 2). -/
theorem thm1_2_5 : Ddigits 2 5 ≡ ((5 : ℤ) - 1) / 2 [ZMOD 2] :=
  (alt2015_thm1 2 5 1 (by norm_num) (by native_decide) (by norm_num)
    bkh_2_5 meyer_2_5 salie_2_5 bkhs_2_5 meyers_2_5 salies_2_5
    hsym_2_5 hinv2_2_5 haa_2_5).2.2 (Or.inl (by norm_num))

example : Ddigits 2 5 = 4 := by native_decide

/-! ### 7.4. Пара (3,5): a = 3, a* = 2, k = 1; T = 2, D = 4.
  Случай (3) по a* (2 ≡ 2 mod 4) — ветвь «a*» с симметрией hsym. -/

theorem bkh_3_5 : BHKClaim 3 5 := by unfold BHKClaim; native_decide
theorem meyer_3_5 : MeyerClaim 3 5 := by unfold MeyerClaim; native_decide
theorem salie_3_5 : SalieClaim 3 5 := by unfold SalieClaim; native_decide
theorem bkhs_3_5 : BHKClaim (invNat 3 5) 5 := by unfold BHKClaim; native_decide
theorem meyers_3_5 : MeyerClaim (invNat 3 5) 5 := by unfold MeyerClaim; native_decide
theorem salies_3_5 : SalieClaim (invNat 3 5) 5 := by unfold SalieClaim; native_decide
theorem hsym_3_5 : Tcf 3 5 = Tcf (invNat 3 5) 5 := by native_decide
theorem hinv2_3_5 : invMod (invNat 3 5) 5 = (3 : ℤ) := by native_decide
theorem haa_3_5 : (3 : ℤ) * invMod 3 5 = 1 + 1 * (5 : ℤ) := by native_decide

/-- Витрина (3,5), случай (3) по a* = 2: D ≡ (5−1)/2 = 2 (mod 2); D = 4. -/
theorem thm1_3_5 : Ddigits 3 5 ≡ ((5 : ℤ) - 1) / 2 [ZMOD 2] :=
  (alt2015_thm1 3 5 1 (by norm_num) (by native_decide) (by norm_num)
    bkh_3_5 meyer_3_5 salie_3_5 bkhs_3_5 meyers_3_5 salies_3_5
    hsym_3_5 hinv2_3_5 haa_3_5).2.2 (Or.inr (by native_decide))

example : invNat 3 5 = 2 := by native_decide

/-! ### 7.5. Пара (2,9): a = 2, a* = 5, k = 1; T = 4, D = 6.
  Случай (1) по a* (5 ≡ 1 mod 4) — ветвь «a*» (ср. REVIEW §1.3, замечание о паре (2,9)). -/

theorem bkh_2_9 : BHKClaim 2 9 := by unfold BHKClaim; native_decide
theorem meyer_2_9 : MeyerClaim 2 9 := by unfold MeyerClaim; native_decide
theorem salie_2_9 : SalieClaim 2 9 := by unfold SalieClaim; native_decide
theorem bkhs_2_9 : BHKClaim (invNat 2 9) 9 := by unfold BHKClaim; native_decide
theorem meyers_2_9 : MeyerClaim (invNat 2 9) 9 := by unfold MeyerClaim; native_decide
theorem salies_2_9 : SalieClaim (invNat 2 9) 9 := by unfold SalieClaim; native_decide
theorem hsym_2_9 : Tcf 2 9 = Tcf (invNat 2 9) 9 := by native_decide
theorem hinv2_2_9 : invMod (invNat 2 9) 9 = (2 : ℤ) := by native_decide
theorem haa_2_9 : (2 : ℤ) * invMod 2 9 = 1 + 1 * (9 : ℤ) := by native_decide

/-- Витрина (2,9), случай (1) по a* = 5: T ≡ 9 − 1 = 8 ≡ 0 (mod 4); T = 4. -/
theorem thm1_2_9 : Tcf 2 9 ≡ (9 : ℤ) - 1 [ZMOD 4] :=
  (alt2015_thm1 2 9 1 (by norm_num) (by native_decide) (by norm_num)
    bkh_2_9 meyer_2_9 salie_2_9 bkhs_2_9 meyers_2_9 salies_2_9
    hsym_2_9 hinv2_2_9 haa_2_9).1 (Or.inr (by native_decide))

example : invNat 2 9 = 5 := by native_decide
example : Tcf 2 9 = 4 := by native_decide

/-! ### 7.6. Витрина Corollary 1: (37,40), a = 37 нечётно ⟹ D ≡ 40 − 12 = 28 ≡ 0 (mod 2). -/

/-- Corollary 1 на паре (37,40): D(37,40) = 16 ≡ 0 = 40 − 12 (mod 2). -/
theorem cor1_37_40 : Ddigits 37 40 ≡ (40 : ℤ) - 12 [ZMOD 2] :=
  alt2015_cor1 37 40 12 (by norm_num) (by native_decide) (by norm_num)
    bkh_37_40 meyer_37_40 salie_37_40 bkhs_37_40 meyers_37_40 salies_37_40
    hsym_37_40 hinv2_37_40 haa_37_40 (Or.inl (by norm_num))

/-! ## 8. Что осталось (карта проекта)

  1. Безусловные BHKClaim/MeyerClaim/SalieClaim — отдельные тяжёлые проекты
     (BHK: индукция Евклида + континуанты, оценка REVIEW §5.3 — «недели»); при их
     появлении `alt2015_thm1` вызывается без гипотез-claim'ов (сигнатура готова).
  2. Симметрия дедекиндовых сумм s(a,b) = s(a*,b) (Rademacher–Grosswald, [4, p.26]) —
     здесь гипотеза `hs` в symm_of_BHK.
  3. Свойства `invMod`: (a*)* = a (hinv2), 0 < a* < b — здесь гипотезы; для конкретных
     чисел проверены native_decide (§7).
  4. mod 8/24/72 (Tsukerman 1501.03544, Girstmair 2017) — вне этой волны (REVIEW §8). -/

end Alt2015
