/-
  ath/lean/bkh_formula.lean — BKH-ФОРМУЛА (Barkan–Hickerson–Knuth). Namespace: BKH.

  Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732. Среда: `lake env lean bkh_formula.lean`.

  =====================================================================================
  §0. ТОЧНАЯ ФОРМА BHK (не угадывать!)
  =====================================================================================
  Источник (цитата из ath/docs/references/girstmair_altdigitsum_2015.txt,
  K. Girstmair, arXiv:1501.00655, §«Proof of Theorem 1»; см. также разбор
  ath/docs/papers/REVIEW_ALTDIGITSUM_2015.md §2.1):

     «The Barkan-Hickerson-Knuth-formula says

          12·s(a,b) = T(a,b) + (a + a*)/b − 3

      (see [1, 2, 3]; observe that n is odd).»

  Точные конвенции:
    * 0 < a < b, gcd(a,b) = 1;  s(a,b) = Σ_{j=1}^{b} ((j/b))((aj/b)) — классическая
      дедекиндова сумма (пилообразная функция Радемахера ((·)));
    * a/b = [0; a_1, …, a_n] — регулярная цепная дробь, где **n нечётно**
      (нормализация: если n чётно и a_n ≥ 2, пишем [0; a_1, …, a_n − 1, 1]);
    * T(a,b) = Σ_{j=1}^{n} (−1)^{j−1}·a_j — знакопеременная сумма неполных частных
      (именно с нечётным n!);
    * a* — обратный к a mod b: 0 < a* < b, a·a* ≡ 1 (mod b).
  Первоисточники: Ph. Barkan (C. R. Acad. Sci. Paris 284 (1977) A923–A926);
  D. Hickerson (J. reine angew. Math. 290 (1977) 113–116);
  D. E. Knuth (Acta Arith. 33 (1977) 297–325).

  ЭКВИВАЛЕНТНЫЕ/СОСЕДНИЕ ФОРМЫ (те же источники; используются в цепочке Girstmair 2015):
    * n-чётная конвенция (a_n ≥ 2, n чётно): T_odd(a,b) = T_canon(a,b) + 2
      (замечание Girstmair после (1); НЕЛЬЗЯ использовать T_canon без поправки — см. §8);
    * C. Meyer:     I(a,b) = −3b·s(a,b) + (b−1)(b−2)/4   (точно; I — число инверсий
      перестановки x ↦ a·x на ℤ/bℤ, см. Tsukerman arXiv:1408.3225, Th. 1.2);
    * H. Salié:     4a·I(a,b) + 4b·I(b,a) = (a−1)(b−1)(a+b−1)  (точно; ibid., Th. 1.3);
    * точное тождество Цукермана (Tsukerman arXiv:1501.03544):
      a·T(a,b) = 4·I(b,a) + b − k − a² + 3a − 2,   где aa* = 1 + k·b.
  В самом деле, из BHK + Мейера + Сали выводится (mod 4) теорема Girstmair 2015 о T(a,b).

  ЧИСЛЕННАЯ ВЕРИФИКАЦИЯ (эта волна, python3.10/Fraction, полный перебор всех взаимно
  простых 0 < a < b ≤ 120 — 4385 пар; независимо от REVIEW):
    * BHK (n-нечётная конвенция):             0 расхождений / 4385;
    * то же с n-чётной (канонической) T:      2192 расхождения / 4385
      (подтверждает: поправка «+2» обязательна; форма с T_canon НЕВЕРНА в общем случае);
    * T(a,b) = T(a*,b) (симметрия из статьи): 0 расхождений;
    * Мейер, Сали, точное тождество Цукермана: 0 расхождений каждое;
    * ОПРОВЕРГНУТА «правдоподобная» чисто алгебраическая форма
        s(a,k) = ((a−k)(a*−k) + k² + 1 − 3k)/(12k)
      (её подсказывала постановка): она НЕВЕРНА — совпала лишь на 1 паре из 4385
      ((a,b) = (1,2), случайное совпадение). Правильная форма — только BHK через
      цифры цепной дроби (альтернативы в литературе нет).
    * Кросс-контроль с опубликованным примером: s(37,40) = −13/16
      (Tsukerman arXiv:1408.3225, Example 2.2) — совпало точно (dsum_37_40 ниже).
    * REVIEW (b ≤ 150, 6857 пар): BHK, Мейер, Сали, точное тождество — везде 0 расхождений.

  СТАТУС В ЭТОМ ФАЙЛЕ (0 sorry, rc=0).
  ★ ПОЛНОЕ ДОКАЗАТЕЛЬСТВО BHK ЗАВЕРШЕНО (эта волна, §13–§17):
      theorem BHKClaim_all : ∀ a b, 0 < a → a < b → Nat.Coprime a b → BHKClaim a b.
  Структура (индукция по Евклиду, три рекурсии + взаимность из dedekind_start):
    §13  cfDigitsFuel_eq_of_lt, cfDigits_eq_cons — cfDigits a b = b/a :: cfDigits (b%a) a;
    §14  altSumAux_neg, altSum_cons, TcfL_cons, Tcf_rec — T(a,b) + T(b%a,a) = b/a + 2;
    §15  invMod_ne_zero, invMod_dvd, invMod_spec, invMod_one, invMod_rec —
         a·a*_b + b·(b%a)*_a = ab + 1;
    §16  saw_eq_dedekindSaw, dsum_eq_dedekindSum, dsum_step —
         12·s(a,b) = −12·s(b%a,a) − 3 + (a²+b²+1)/(ab);
    §17  BHKClaim_all — сильная индукция по b (база a = 1), шаг — композиция §14–§16;
    §18  независимые выводы инстансов из BHKClaim_all (без native_decide).
  Прежние результаты сохранены:
    (1) ПОЛНЫЕ определения всех объектов BHK (saw/dsum, цифры цепной дроби, T, обратный a*);
    (2) ДОКАЗАННЫЕ общие теоремы: dsum_one (s(1,b) = (b−1)(b−2)/(12b) — копия из
        dedekind_start §4), BHK_one (BHK при a = 1 для всех b ≥ 1) и BHK_pred
        (BHK при a = b−1 для всех b ≥ 3);
    (3) kernel-проверенные ИНСТАНСЫ BHK (native_decide) для сетки пар, включая (37,40);
    (4) инстансы Мейера/Сали (native_decide) и витрины s(2,3), s(1,5), s(37,40), …
  Эмпирика перед формализацией (python3.10/Fraction, независимо):
    * рекурсии T и a*: 0 расхождений на всех взаимно простых 0 < a < b ≤ 800;
    * BHK: 0/4385 (b ≤ 120), 0/6857 (b ≤ 150, REVIEW), случайная выборка до b ≤ 6000 —
      без расхождений; Мейер/Сали/Цукерман — 0 расхождений.
  Компиляция (импорт dedekind_start требует рабочей директории в пути):
    `LEAN_PATH=. lake env lean bkh_formula.lean`  (rc=0), или полный путь к lake elan.

  СВЯЗЬ С НАШИМИ ФАЙЛАМИ: dedekind_start.lean содержит ПОЛНУЮ взаимность дедекиндовых
  сумм (s(m,n)+s(n,m) = −1/4 + (m²+n²+1)/(12mn)); BHK — следующий мост
  «дедекиндовы суммы ↔ цепные дроби», база статей Girstmair 2015/Tsukerman 2014–2015
  (см. ath/docs/papers/REVIEW_ALTDIGITSUM_2015.md §2–3).
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import dedekind_start

open Finset

namespace BKH

/-! ## 1. Пилообразная функция Радемахера и дедекиндова сумма -/

/-- `saw n a = ((a/n))` — пилообразная функция Радемахера через вычет `Int.emod`
(то же определение, что `DedekindStart.saw`). -/
def saw (n : ℕ) (a : ℤ) : ℚ :=
  if a % (n : ℤ) = 0 then 0 else ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) - 1 / 2

/-- Дедекиндова сумма `s(a,b) = Σ_{r=1}^{b−1} ((r/b))·((a·r/b))` (то же, что
`DedekindStart.dedekindSum a b`, переписанное на натуральные аргументы). -/
def dsum (a b : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 (b - 1), saw b (r : ℤ) * saw b ((a : ℤ) * (r : ℤ))

/-! ## 2. Цифры цепной дроби `a/b` и знакопеременная сумма `T`

`cfDigits a b` — неполные частные алгоритма Евклида для `a/b` (каноническая запись,
последняя цифра ≥ 2). Реализация с «топливом» `f`: каждое рекурсивное обращение строго
уменьшает первый аргумент (`b % a < a`), поэтому `f = a + 1` заведомо достаточно —
см. `cfDigits a b := cfDigitsFuel (a+1) a b`. Порядок образцов выбран так, чтобы при
`a = 0` список немедленно заканчивался (это делает вычисление замкнутым при символьном
топливе в леммах `cfDigits_*`). -/

def cfDigitsFuel : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | 0, _, _ => []
  | f + 1, a + 1, b => b / (a + 1) :: cfDigitsFuel f (b % (a + 1)) (a + 1)

/-- Неполные частные `a/b` (каноническая цепная дробь; `[]` при `a = 0`). -/
def cfDigits (a b : ℕ) : List ℕ := cfDigitsFuel (a + 1) a b

/-- Знакопеременная сумма цифр: `altSumAux true [d1,…,dn] = d1 − d2 + d3 − …`. -/
def altSumAux : Bool → List ℕ → ℤ
  | _, [] => 0
  | true, x :: xs => (x : ℤ) + altSumAux false xs
  | false, x :: xs => -(x : ℤ) + altSumAux true xs

/-- `altSum l = Σ_j (−1)^{j−1} l_j` (первый знак +). -/
def altSum (l : List ℕ) : ℤ := altSumAux true l

/-- `T(a,b)` из BHK — знакопеременная сумма неполных частных при **нечётном n**:
если канонический список имеет чётную длину, применяется нормализация Girstmair
(замена последней цифры `a_n ↦ (a_n − 1, 1)`), что даёт `T_odd = T_canon + 2`. -/
def Tcf (a b : ℕ) : ℤ :=
  let l := cfDigits a b
  if l.length % 2 = 1 then altSum l else altSum l + 2

/-! ## 3. Обратный элемент `a* mod b` (через коэффициент Бэзу `Nat.gcdA`) -/

/-- `invMod a b = a* mod b` — наименьший неотрицательный обратный к `a` по модулю `b`
(при `Nat.Coprime a b` лежит в `(0, b)`; проверено на инстансах ниже). -/
def invMod (a b : ℕ) : ℤ := a.gcdA b % (b : ℤ)

/-! ## 4. Инверсии `I(a,b)` (Мейер/Сали): число инверсий перестановки `x ↦ a·x` на `ℤ/bℤ` -/

/-- Число инверсий списка (пары `i < j` со `l[i] > l[j]`). -/
def invCountList : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (x > y)) + invCountList xs

/-- `I(a,b)` — число инверсий последовательности `(a·1 % b, a·2 % b, …, a·(b−1) % b)`
(элемент 0 перестановки `x ↦ ax` на `{0,…,b−1}` инверсий не добавляет). -/
def Icount (a b : ℕ) : ℕ :=
  invCountList ((List.range (b - 1)).map (fun i => a * (i + 1) % b))

/-! ## 5. Формулировки BHK / Мейер / Сали как Prop-цели (def-цели для будущих волн) -/

/-- Правая часть BHK: `T(a,b) + (a + a*)/b − 3` (в ℚ). -/
def bkhRHS (a b : ℕ) : ℚ :=
  (Tcf a b : ℚ) + ((((a : ℤ) + invMod a b) : ℤ) : ℚ) / (b : ℚ) - 3

/-- **BHK-утверждение** (def-цель): `12·s(a,b) = T(a,b) + (a+a*)/b − 3`
для `0 < a < b`, `gcd(a,b) = 1`. Полное доказательство — тяжёлый отдельный проект
(индукция Евклида); инстансы ниже доказаны `native_decide`. -/
def BHKClaim (a b : ℕ) : Prop := 12 * dsum a b = bkhRHS a b

/-- **Мейер** (def-цель): `I(a,b) = −3b·s(a,b) + (b−1)(b−2)/4` (точно). -/
def MeyerClaim (a b : ℕ) : Prop :=
  (Icount a b : ℚ) = -3 * (b : ℚ) * dsum a b + ((((b - 1) * (b - 2) : ℕ)) : ℚ) / 4

/-- **Сали** (def-цель): `4a·I(a,b) + 4b·I(b,a) = (a−1)(b−1)(a+b−1)` (точно). -/
def SalieClaim (a b : ℕ) : Prop :=
  4 * a * Icount a b + 4 * b * Icount b a = (a - 1) * (b - 1) * (a + b - 1)

/-! ## 6. Вспомогательные леммы (суммы квадратов; значения saw) -/

/-- `Σ_{k=1}^{m} k = m(m+1)/2` в ℚ. -/
lemma sum_range_succ_val (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℚ) + 1) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `Σ_{k=1}^{m} k² = m(m+1)(2m+1)/6` в ℚ. -/
lemma sum_range_succ_sq (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℚ) + 1) ^ 2
      = (m : ℚ) * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `Σ_{j=0}^{n−2} ((j+1)/n − 1/2)² = (n−1)(n−2)/(12n)`. -/
lemma sum_range_centered_sq (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n - 1), (((j : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2
      = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hsucc : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by rw [hsub]; ring
  calc ∑ j ∈ Finset.range (n - 1), (((j : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2
      = ∑ j ∈ Finset.range (n - 1), ((1 / (n : ℚ)) ^ 2 * ((j : ℚ) + 1) ^ 2
          - (1 / (n : ℚ)) * ((j : ℚ) + 1) + 1 / 4) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = (1 / (n : ℚ)) ^ 2 * (∑ j ∈ Finset.range (n - 1), ((j : ℚ) + 1) ^ 2)
        - (1 / (n : ℚ)) * (∑ j ∈ Finset.range (n - 1), ((j : ℚ) + 1))
        + ((n - 1 : ℕ) : ℚ) * (1 / 4) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
        rw [sum_range_succ_sq, sum_range_succ_val, hsucc, hsub]
        field_simp
        ring

/-- Значение `saw` на интервале `0 < a < n`: `((a/n)) = a/n − 1/2`. -/
lemma saw_eq_of_pos_lt (n : ℕ) {a : ℤ} (ha0 : 0 < a) (han : a < (n : ℤ)) :
    saw n a = (a : ℚ) / (n : ℚ) - 1 / 2 := by
  unfold saw
  rw [Int.emod_eq_of_lt ha0.le han]
  simp [ne_of_gt ha0]

/-- `Σ_{k=1}^{m}`-версия: сдвиг на кратное `n`: `((a + n·j)/n)) = ((a/n))`. -/
lemma saw_add_mul (n : ℕ) (a j : ℤ) : saw n (a + (n : ℤ) * j) = saw n a := by
  unfold saw
  rw [Int.add_mul_emod_self_left]

/-- Нечётность пилообразной функции: `((−a/n)) = −((a/n))` (для `0 < n`). -/
lemma saw_neg (n : ℕ) (hn : 0 < n) (a : ℤ) : saw n (-a) = - saw n a := by
  unfold saw
  by_cases h : a % (n : ℤ) = 0
  · have hneg : (-a) % (n : ℤ) = 0 :=
      Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr (Int.dvd_iff_emod_eq_zero.mpr h))
    simp only [h, hneg, ↓reduceIte]
    norm_num
  · have hneg : (-a) % (n : ℤ) ≠ 0 := fun hc =>
      h (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mp (Int.dvd_iff_emod_eq_zero.mpr hc)))
    have hdvd : ¬ (n : ℤ) ∣ a := fun hd =>
      hneg (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr hd))
    simp only [h, hneg, ↓reduceIte]
    rw [Int.neg_emod, ite_eq_right hdvd, Int.natAbs_natCast]
    push_cast
    rw [sub_div, div_self]
    · ring
    · exact_mod_cast (ne_of_gt hn)

/-! ## 7. Главная формула для `m = 1`: `s(1,b) = (b−1)(b−2)/(12b)` -/

/-- `dsum 1 b = (b−1)(b−2)/(12b)` для всех `b : ℕ` (при `b = 0` обе части 0).
Дословный перенос `DedekindStart.dedekindSum_basic` на нашу `dsum`. -/
theorem dsum_one (b : ℕ) :
    dsum 1 b = ((b : ℚ) - 1) * ((b : ℚ) - 2) / (12 * (b : ℚ)) := by
  rcases Nat.eq_zero_or_pos b with hb0 | hb
  · rw [hb0]
    norm_num [dsum, saw]
  · have hI : Finset.Icc 1 (b - 1) = Finset.Ico 1 b := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      exact ⟨fun h => ⟨h.1, (Nat.le_sub_one_iff_lt hb).mp h.2⟩,
             fun h => ⟨h.1, (Nat.le_sub_one_iff_lt hb).mpr h.2⟩⟩
    have hcalc : dsum 1 b
        = ∑ k ∈ Finset.range (b - 1), (((k : ℚ) + 1) / (b : ℚ) - 1 / 2) ^ 2 := by
      unfold dsum
      rw [hI, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : 1 + k < b := by
        have := Finset.mem_range.mp hk
        omega
      have h1 : (0 : ℤ) < ((1 + k : ℕ) : ℤ) := by positivity
      have h2 : ((1 + k : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast hk'
      have hm : ((↑(1 : ℕ) : ℤ)) * ((1 + k : ℕ) : ℤ) = ((1 + k : ℕ) : ℤ) := by ring
      rw [hm, saw_eq_of_pos_lt b h1 h2]
      push_cast
      ring
    rw [hcalc, sum_range_centered_sq b hb]

/-- `T(1,b) = b` (цифры `1/b = [b]`: одна цифра, длина 1 нечётна). -/
theorem Tcf_one (b : ℕ) : Tcf 1 b = (b : ℤ) := by
  have h : cfDigits 1 b = [b] := by simp [cfDigits, cfDigitsFuel, Nat.mod_one]
  simp [Tcf, h, altSum, altSumAux]

/-- **BHK при `a = 1`** (общий случай, все `b ≥ 1`; здесь `a* = 1`):
`12·s(1,b) = b + 2/b − 3`. Это в точности BHK, т.к. T(1,b) = b и invMod 1 b = 1. -/
theorem BHK_one (b : ℕ) (hb : 1 ≤ b) :
    12 * dsum 1 b = (Tcf 1 b : ℚ) + (((1 : ℤ) + 1 : ℤ) : ℚ) / (b : ℚ) - 3 := by
  have hT : Tcf 1 b = (b : ℤ) := Tcf_one b
  rw [dsum_one b, hT]
  push_cast
  have hb0 : ((b : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 by omega)
  field_simp [hb0]
  ring

/-! ## 8. Случай `a = b − 1` (т.е. `a = k+1`, `b = k+2` при `k ≥ 1`) -/

/-- Единственная лемма о `dsum`-отражении: `dsum (b−1) b = −dsum 1 b`. -/
lemma dsum_pred_neg (b : ℕ) (hb : 1 ≤ b) :
    dsum (b - 1) b = -∑ r ∈ Finset.Icc 1 (b - 1), saw b (r : ℤ) ^ 2 := by
  unfold dsum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hcast : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
    rw [Nat.cast_sub hb, Nat.cast_one]
  have hprod : (((b - 1 : ℕ) : ℤ)) * ((r : ℕ) : ℤ)
      = -((r : ℕ) : ℤ) + (b : ℤ) * ((r : ℕ) : ℤ) := by
    rw [hcast]; ring
  rw [hprod, saw_add_mul, saw_neg b (by omega) (r : ℤ)]
  ring

/-- `dsum 1 b` как сумма квадратов `saw`. -/
lemma dsum_one_sq (b : ℕ) :
    dsum 1 b = ∑ r ∈ Finset.Icc 1 (b - 1), saw b (r : ℤ) ^ 2 := by
  unfold dsum
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hm : ((↑(1 : ℕ) : ℤ)) * ((r : ℕ) : ℤ) = ((r : ℕ) : ℤ) := by ring
  rw [hm]
  ring

/-- `dsum (b−1) b = −dsum 1 b`. -/
lemma dsum_pred (b : ℕ) (hb : 1 ≤ b) : dsum (b - 1) b = - dsum 1 b := by
  rw [dsum_pred_neg b hb, dsum_one_sq b]

/-- k-форма: `dsum (k+1) (k+2) = −dsum 1 (k+2)`. -/
lemma dsum_pred_succ (k : ℕ) : dsum (k + 1) (k + 2) = - dsum 1 (k + 2) := by
  have h := dsum_pred (k + 2) (by omega : 1 ≤ k + 2)
  have hk : k + 2 - 1 = k + 1 := by omega
  rwa [hk] at h

/-- Цифры `(k+1)/(k+2) = [1, k+1]` при `k ≥ 1` (каноническая, длина 2 — чётная). -/
lemma cfDigits_pred_succ (k : ℕ) (hk : 1 ≤ k) : cfDigits (k + 1) (k + 2) = [1, k + 1] := by
  have hdiv : (k + 2) / (k + 1) = 1 := by
    have h2 : k + 2 = (k + 1) * 1 + 1 := by omega
    rw [h2, Nat.mul_add_div (by omega : 0 < k + 1) 1 1,
      Nat.div_eq_of_lt (by omega : 1 < k + 1)]
  have hmod : (k + 2) % (k + 1) = 1 := by
    have h_eq : k + 2 = 1 + 1 * (k + 1) := by omega
    rw [h_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
  unfold cfDigits
  simp only [cfDigitsFuel, hdiv, hmod, Nat.zero_add, Nat.div_one, Nat.mod_one]

/-- `T(k+1, k+2) = 4 − (k+2) = 2 − k` при `k ≥ 1` (n-нечётная нормализация: [1,k+1,?] → +2). -/
lemma Tcf_pred_succ (k : ℕ) (hk : 1 ≤ k) : Tcf (k + 1) (k + 2) = (2 : ℤ) - k := by
  have h : cfDigits (k + 1) (k + 2) = [1, k + 1] := cfDigits_pred_succ k hk
  have hlen0 : [1, k + 1].length % 2 = 0 := by simp
  unfold Tcf
  simp only [h, hlen0, show ¬ ((0 : ℕ) = 1) from by omega, ↓reduceIte,
    altSum, altSumAux]
  push_cast
  ring

/-- **BHK при `a = b − 1`** (общий случай, все `b ≥ 3`; здесь `a* = b−1`):
`12·s(b−1,b) = (2−k) + 2(b−1)/b − 3`, где `k = b − 2`. Неразборчиво — а это ровно
`−12·s(1,b)` слева и `(4−b) + (2b−2)/b − 3` справа. -/
theorem BHK_pred (b : ℕ) (hb : 3 ≤ b) :
    12 * dsum (b - 1) b
      = (Tcf (b - 1) b : ℚ)
        + ((((b - 1 : ℕ) : ℤ) + ((b - 1 : ℕ) : ℤ) : ℤ) : ℚ) / (b : ℚ) - 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub, dsum_pred_succ k, Tcf_pred_succ k hk, dsum_one (k + 2)]
  push_cast
  have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show k + 2 ≠ 0 by omega)
  field_simp [hk2]
  ring

/-! ## 9. Витрины: значения s, T, a* на контрольных парах (kernel: native_decide) -/

example : invMod 2 3 = 2 := by native_decide
example : invMod 1 5 = 1 := by native_decide
example : invMod 37 40 = 13 := by native_decide

example : cfDigits 2 3 = [1, 2] := by native_decide
example : cfDigits 3 7 = [2, 3] := by native_decide
example : cfDigits 4 15 = [3, 1, 3] := by native_decide
example : cfDigits 37 40 = [1, 12, 3] := by native_decide

example : Tcf 2 3 = 1 := by native_decide
example : Tcf 3 7 = 1 := by native_decide
example : Tcf 4 15 = 5 := by native_decide
example : Tcf 37 40 = -8 := by native_decide

example : dsum 2 3 = -1 / 18 := by native_decide
example : dsum 1 5 = 1 / 5 := by native_decide
example : dsum 3 7 = -1 / 14 := by native_decide
example : dsum 4 15 = 19 / 90 := by native_decide
example : dsum 37 40 = -13 / 16 := by native_decide

example : Icount 2 5 = 3 := by native_decide
example : Icount 2 3 = 1 := by native_decide

/-! ## 10. Инстансы BHK для сетки пар (kernel: native_decide)

Табличная сверка (python, b ≤ 120): все пары ниже — из зоны 0 расхождений BHK.
Особо: (37,40) — кросс-контроль с опубликованным примером Цукермана s(37,40) = −13/16. -/

theorem bkh_1_2 : BHKClaim 1 2 := by unfold BHKClaim; native_decide
theorem bkh_1_5 : BHKClaim 1 5 := by unfold BHKClaim; native_decide
theorem bkh_2_3 : BHKClaim 2 3 := by unfold BHKClaim; native_decide
theorem bkh_3_4 : BHKClaim 3 4 := by unfold BHKClaim; native_decide
theorem bkh_2_5 : BHKClaim 2 5 := by unfold BHKClaim; native_decide
theorem bkh_3_5 : BHKClaim 3 5 := by unfold BHKClaim; native_decide
theorem bkh_3_7 : BHKClaim 3 7 := by unfold BHKClaim; native_decide
theorem bkh_4_5 : BHKClaim 4 5 := by unfold BHKClaim; native_decide
theorem bkh_5_6 : BHKClaim 5 6 := by unfold BHKClaim; native_decide
theorem bkh_5_12 : BHKClaim 5 12 := by unfold BHKClaim; native_decide
theorem bkh_4_15 : BHKClaim 4 15 := by unfold BHKClaim; native_decide
theorem bkh_6_7 : BHKClaim 6 7 := by unfold BHKClaim; native_decide
theorem bkh_10_13 : BHKClaim 10 13 := by unfold BHKClaim; native_decide
theorem bkh_37_40 : BHKClaim 37 40 := by unfold BHKClaim; native_decide

/-! ## 11. Инстансы Мейера и Сали (те же контрольные пары) -/

theorem meyer_2_3 : MeyerClaim 2 3 := by unfold MeyerClaim; native_decide
theorem meyer_2_5 : MeyerClaim 2 5 := by unfold MeyerClaim; native_decide
theorem meyer_3_7 : MeyerClaim 3 7 := by unfold MeyerClaim; native_decide
theorem meyer_5_12 : MeyerClaim 5 12 := by unfold MeyerClaim; native_decide
theorem meyer_4_15 : MeyerClaim 4 15 := by unfold MeyerClaim; native_decide
theorem meyer_37_40 : MeyerClaim 37 40 := by unfold MeyerClaim; native_decide

theorem salie_2_3 : SalieClaim 2 3 := by unfold SalieClaim; native_decide
theorem salie_2_5 : SalieClaim 2 5 := by unfold SalieClaim; native_decide
theorem salie_3_7 : SalieClaim 3 7 := by unfold SalieClaim; native_decide
theorem salie_5_12 : SalieClaim 5 12 := by unfold SalieClaim; native_decide
theorem salie_4_15 : SalieClaim 4 15 := by unfold SalieClaim; native_decide
theorem salie_37_40 : SalieClaim 37 40 := by unfold SalieClaim; native_decide

/-! ## 12. КАРТА ПОЛНОГО ДОКАЗАТЕЛЬСТВА BHKClaim (РЕАЛИЗОВАНА в §13–§17)

  Полное доказательство `∀ a b, 0 < a → a < b → Nat.Coprime a b → BHKClaim a b`
  выполнено в §13–§17 (теорема `BHKClaim_all`). Структура:

  1. Рекурсия цифр: `cfDigits a b = b/a :: cfDigits (b%a) a` (§13);
  2. Рекурсия `T`: `T(a,b) + T(b%a,a) = b/a + 2` (§14, кейс-анализ по чётности длины);
  3. Рекурсия обратного: `a·a*_b + b·(b%a)*_a = ab + 1` (§15; каноничность `a* ∈ (0,b)`
     из `1 = a·gcdA + b·gcdB`, затем делимость `ab ∣ (a·a* + b·(b%a)*) − 1` и оценки);
  4. Рекурсия дедекиндовой суммы `12·s(a,b) = −12·s(b%a,a) − 3 + (a²+b²+1)/(ab)` —
     следствие взаимности из `dedekind_start.lean` (`dedekindSum_reciprocity`, 0 sorry) (§16);
  5. Индукция по `b`; база `a = 1` — `BHK_one` + `invMod_one` (§17).
  Численно каждая рекурсия и сама BHK подтверждены (0 расхождений; см. §13–§16). -/

/-! ## 13. РЕКУРСИЯ ЦИФР ЦЕПНОЙ ДРОБИ ПО ШАГУ ЕВКЛИДА

Для `0 < a < b`: `cfDigits a b = b/a :: cfDigits (b % a) a` — цифры Евклида.
Это — основа рекурсии `T(a,b) + T(b%a, a) = b/a + 2` (§14-эмпирика, python: 0 расхождений
для всех взаимно простых пар `b ≤ 200`). -/

/-- Лишнее топливо не меняет результат: если `r < f`, то вычисление с топливом `f`
даёт канонический список (топливо `r+1`). -/
lemma cfDigitsFuel_eq_of_lt (r : ℕ) : ∀ (f a : ℕ), r < f →
    cfDigitsFuel f r a = cfDigits r a := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro f a h
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      rcases f with _ | f
      · omega
      · rfl
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hmod : a % (r' + 1) < r' + 1 := Nat.mod_lt _ (by omega)
      have hfuel : a % (r' + 1) < f' := by omega
      have h1 : cfDigitsFuel (f' + 1) (r' + 1) a
          = a / (r' + 1) :: cfDigitsFuel (r' + 1) (a % (r' + 1)) (r' + 1) := by
        show a / (r' + 1) :: cfDigitsFuel f' (a % (r' + 1)) (r' + 1) = _
        rw [ih (a % (r' + 1)) hmod f' (r' + 1) hfuel,
          ← ih (a % (r' + 1)) hmod (r' + 1) (r' + 1) (by omega)]
      have h2 : cfDigits (r' + 1) a
          = a / (r' + 1) :: cfDigitsFuel (r' + 1) (a % (r' + 1)) (r' + 1) := rfl
      rw [h1, h2]

/-- Главная рекурсия цифр по шагу Евклида: `cfDigits a b = b/a :: cfDigits (b%a) a`. -/
lemma cfDigits_eq_cons (a b : ℕ) (ha : 0 < a) :
    cfDigits a b = b / a :: cfDigits (b % a) a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hunf : cfDigitsFuel (a' + 1 + 1) (a' + 1) b
      = b / (a' + 1) :: cfDigitsFuel (a' + 1) (b % (a' + 1)) (a' + 1) := rfl
  show cfDigitsFuel (a' + 1 + 1) (a' + 1) b = b / (a' + 1) :: cfDigits (b % (a' + 1)) (a' + 1)
  rw [hunf, cfDigitsFuel_eq_of_lt (b % (a' + 1)) (a' + 1) (a' + 1) (Nat.mod_lt _ (by omega))]

/-! ## 14. Рекурсия `T` (знакопеременная сумма цифр) -/

/-- Инверсия знака при смене первой позиции: `altSumAux b l = −altSumAux (!b) l`. -/
lemma altSumAux_neg (b : Bool) (l : List ℕ) : altSumAux b l = -altSumAux (!b) l := by
  induction l generalizing b with
  | nil => cases b <;> simp [altSumAux]
  | cons x xs ih =>
      cases b
      · have h : altSumAux false xs = -altSumAux true xs := by simpa using ih false
        simp only [Bool.not_false, altSumAux, h]
        ring
      · have h : altSumAux true xs = -altSumAux false xs := by simpa using ih true
        simp only [Bool.not_true, altSumAux, h]
        ring

/-- Рекурсия знакопеременной суммы по голове: `altSum (x :: xs) = x − altSum xs`. -/
lemma altSum_cons (x : ℕ) (xs : List ℕ) : altSum (x :: xs) = (x : ℤ) - altSum xs := by
  have h : altSumAux false xs = -altSumAux true xs := by simpa using altSumAux_neg false xs
  unfold altSum
  simp only [altSumAux, h]
  ring

/-- `T`-функция BHK как функция списка цифр (двойник `Tcf` для удобства рекурсии). -/
def TcfL (l : List ℕ) : ℤ := if l.length % 2 = 1 then altSum l else altSum l + 2

lemma Tcf_eq_TcfL (a b : ℕ) : Tcf a b = TcfL (cfDigits a b) := rfl

/-- Рекурсия `TcfL` по голове списка: `TcfL (q :: L) = q + 2 − TcfL L`
(в форме суммы: `TcfL (q :: L) + TcfL L = q + 2`). -/
lemma TcfL_cons (q : ℕ) (L : List ℕ) : TcfL (q :: L) + TcfL L = (q : ℤ) + 2 := by
  have hlen : (q :: L).length % 2 = (L.length % 2 + 1) % 2 := by
    rw [List.length_cons, Nat.add_mod]
  unfold TcfL
  rw [hlen]
  rcases Nat.mod_two_eq_zero_or_one L.length with h | h
  · rw [h]
    norm_num
    rw [altSum_cons]
    ring
  · rw [h]
    norm_num
    rw [altSum_cons]
    ring

/-- **Рекурсия `T`**: `T(a,b) + T(b % a, a) = b/a + 2` при `0 < a` (любое `b`).
(Численно проверено для всех взаимно простых `0 < a < b ≤ 800`.) -/
lemma Tcf_rec (a b : ℕ) (ha : 0 < a) :
    Tcf a b + Tcf (b % a) a = ((b / a : ℕ) : ℤ) + 2 := by
  have hdig := cfDigits_eq_cons a b ha
  have h1 : Tcf a b = TcfL (b / a :: cfDigits (b % a) a) := by rw [Tcf_eq_TcfL, hdig]
  have h2 : Tcf (b % a) a = TcfL (cfDigits (b % a) a) := Tcf_eq_TcfL _ _
  rw [h1, h2]
  exact TcfL_cons _ _

/-! ## 15. Обратный элемент `a*` и его рекурсия по шагу Евклида

Численно (python, все взаимно простые `0 < a < b ≤ 200`): `a·a*_b + b·(b%a)*_a = ab + 1`.
Это — третья (и последняя) рекурсия BHK. -/

/-- `b` не делит `invMod a b` при `gcd(a,b)=1`, `b ≥ 2`: иначе из
`1 = a·gcdA + b·gcdB` следует `b ∣ 1`. -/
lemma invMod_ne_zero (a b : ℕ) (hcop : Nat.Coprime a b) (hb : 2 ≤ b) :
    invMod a b ≠ 0 := by
  intro h0
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hg : (1 : ℤ) = (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have hdvd : (b : ℤ) ∣ a.gcdA b := Int.dvd_of_emod_eq_zero h0
  have hb1 : (b : ℤ) ∣ 1 := by
    rw [hg]
    exact dvd_add (dvd_mul_of_dvd_right hdvd (a : ℤ)) (dvd_mul_right (b : ℤ) (a.gcdB b))
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) hb1
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  omega

/-- Спецификация `invMod`: `b ∣ a·a* − 1` (при `gcd(a,b) = 1`). -/
lemma invMod_dvd (a b : ℕ) (hcop : Nat.Coprime a b) :
    (b : ℤ) ∣ (a : ℤ) * invMod a b - 1 := by
  have hg : (1 : ℤ) = (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have h1 : (b : ℤ) ∣ (a : ℤ) * a.gcdA b - 1 := ⟨-(a.gcdB b), by linarith [hg]⟩
  have hdec : a.gcdA b = (b : ℤ) * (a.gcdA b / (b : ℤ)) + a.gcdA b % (b : ℤ) := by
    linarith [Int.mul_ediv_add_emod (a.gcdA b) (b : ℤ)]
  have h2 : (b : ℤ) ∣ (a : ℤ) * a.gcdA b - (a : ℤ) * (a.gcdA b % (b : ℤ)) := by
    have hsub : (b : ℤ) ∣ a.gcdA b - a.gcdA b % (b : ℤ) :=
      ⟨a.gcdA b / (b : ℤ), by linarith [hdec]⟩
    have := dvd_mul_of_dvd_right hsub (a : ℤ)
    simpa [mul_sub] using this
  have h3 : (b : ℤ) ∣ (a : ℤ) * (a.gcdA b % (b : ℤ)) - 1 := by
    have := Int.dvd_sub h1 h2
    have he : ((a : ℤ) * a.gcdA b - 1) - ((a : ℤ) * a.gcdA b - (a : ℤ) * (a.gcdA b % (b : ℤ)))
        = (a : ℤ) * (a.gcdA b % (b : ℤ)) - 1 := by ring
    rwa [he] at this
  exact h3

/-- Полная спецификация `invMod`: `0 < a* < b` и `b ∣ a·a* − 1`. -/
lemma invMod_spec (a b : ℕ) (hcop : Nat.Coprime a b) (hb : 2 ≤ b) :
    0 < invMod a b ∧ invMod a b < (b : ℤ) ∧ (b : ℤ) ∣ (a : ℤ) * invMod a b - 1 := by
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  exact ⟨lt_of_le_of_ne (Int.emod_nonneg _ (ne_of_gt hbI))
      (Ne.symm (invMod_ne_zero a b hcop hb)),
    Int.emod_lt_of_pos _ hbI, invMod_dvd a b hcop⟩

/-- `invMod 1 b = 1` для `b ≥ 2` (случай базы индукции BHK). -/
lemma invMod_one (b : ℕ) (hb : 2 ≤ b) : invMod 1 b = 1 := by
  have hcop : Nat.Coprime 1 b := Nat.coprime_one_left b
  obtain ⟨hpos, hlt, hspec⟩ := invMod_spec 1 b hcop hb
  have hdvd : (b : ℤ) ∣ (1 : ℤ) * invMod 1 b - 1 := hspec
  have hdvd' : (b : ℤ) ∣ invMod 1 b - 1 := by simpa using hdvd
  obtain ⟨k, hk⟩ := hdvd'
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hlow : (0 : ℤ) ≤ invMod 1 b - 1 := by omega
  have hhigh : invMod 1 b - 1 < (b : ℤ) := by omega
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hneg | hz | hpos'
    · nlinarith [hk, hlow, hbI, hneg]
    · exact hz
    · nlinarith [hk, hhigh, hbI, hpos']
  rw [hk0, mul_zero] at hk
  omega

/-- **Рекурсия обратного элемента**: `a·a*_b + b·(b%a)*_a = ab + 1`
для `gcd(a,b) = 1`, `2 ≤ a < b`. -/
lemma invMod_rec (a b : ℕ) (hcop : Nat.Coprime a b) (ha : 2 ≤ a) (hb : a < b) :
    (a : ℤ) * invMod a b + (b : ℤ) * invMod (b % a) a = (a : ℤ) * (b : ℤ) + 1 := by
  have hb2 : 2 ≤ b := by omega
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨hxpos, hxlt, hxspec⟩ := invMod_spec a b hcop hb2
  have hcop' : Nat.Coprime (b % a) a := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec a b, hcop.gcd_eq_one]
  have hrpos : 0 < b % a := by
    rcases Nat.eq_zero_or_pos (b % a) with h | h
    · exfalso
      have hd : a ∣ b := Nat.dvd_of_mod_eq_zero h
      have h1 : a ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl a) hd
        rwa [hcop.gcd_eq_one] at this
      have h2 : a = 1 := Nat.dvd_one.mp h1
      omega
    · exact h
  obtain ⟨hypos, hylt, hyspec⟩ := invMod_spec (b % a) a hcop' ha
  have hrlt : b % a < a := Nat.mod_lt _ (by omega)
  set N : ℤ := (a : ℤ) * invMod a b + (b : ℤ) * invMod (b % a) a with hN
  have hbdv : (b : ℤ) ∣ N - 1 := by
    have h : (b : ℤ) ∣ ((a : ℤ) * invMod a b - 1) + (b : ℤ) * invMod (b % a) a :=
      dvd_add hxspec (dvd_mul_right _ _)
    have he : ((a : ℤ) * invMod a b - 1) + (b : ℤ) * invMod (b % a) a = N - 1 := by
      rw [hN]; ring
    rwa [he] at h
  have hadv : (a : ℤ) ∣ N - 1 := by
    have hdiff : (a : ℤ) ∣ (b : ℤ) - ((b % a : ℕ) : ℤ) := by
      refine ⟨(b / a : ℕ), ?_⟩
      have hcast : ((b : ℤ)) = (a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod b a).symm
      linarith [hcast]
    have hbrid : (a : ℤ) ∣ (b : ℤ) * invMod (b % a) a - ((b % a : ℕ) : ℤ) * invMod (b % a) a := by
      have := dvd_mul_of_dvd_right hdiff (invMod (b % a) a)
      simpa [mul_sub, mul_comm] using this
    have hyspec' : (a : ℤ) ∣ ((b % a : ℕ) : ℤ) * invMod (b % a) a - 1 := hyspec
    have hsum2 := Int.dvd_add hbrid hyspec'
    have he2 : ((b : ℤ) * invMod (b % a) a - ((b % a : ℕ) : ℤ) * invMod (b % a) a)
        + (((b % a : ℕ) : ℤ) * invMod (b % a) a - 1)
        = (b : ℤ) * invMod (b % a) a - 1 := by ring
    have hby : (a : ℤ) ∣ (b : ℤ) * invMod (b % a) a - 1 := by
      rwa [he2] at hsum2
    have h : (a : ℤ) ∣ (a : ℤ) * invMod a b + ((b : ℤ) * invMod (b % a) a - 1) :=
      dvd_add (dvd_mul_right (a : ℤ) (invMod a b)) hby
    have he : (a : ℤ) * invMod a b + ((b : ℤ) * invMod (b % a) a - 1) = N - 1 := by
      rw [hN]; ring
    rwa [he] at h
  have hcopz : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hcop
  have hAb : ((a : ℤ) * (b : ℤ)) ∣ N - 1 := IsCoprime.mul_dvd hcopz hadv hbdv
  have hNpos : 1 ≤ N - 1 := by
    have h1 : (1 : ℤ) ≤ invMod a b := by omega
    have h2 : (1 : ℤ) ≤ invMod (b % a) a := by omega
    have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hb2' : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb2
    have hNge : (2 : ℤ) ≤ N := by rw [hN]; nlinarith
    rw [hN]
    omega
  have hNlt : N - 1 < 2 * ((a : ℤ) * (b : ℤ)) := by
    have haI : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (show 0 < a from by omega)
    have hx : (a : ℤ) * invMod a b < (a : ℤ) * (b : ℤ) :=
      mul_lt_mul_of_pos_left hxlt haI
    have hy : (b : ℤ) * invMod (b % a) a < (b : ℤ) * (a : ℤ) :=
      mul_lt_mul_of_pos_left hylt hbI
    have hNl : N < 2 * ((a : ℤ) * (b : ℤ)) := by rw [hN]; linarith
    linarith
  obtain ⟨k, hk⟩ := hAb
  have habpos : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by nlinarith [hbI]
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k ≤ 0 := by omega
    have hle : (a : ℤ) * (b : ℤ) * k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt habpos) hk0'
    rw [← hk] at hle
    omega
  have hklt : k < 2 := by
    have h2 : (a : ℤ) * (b : ℤ) * k < (a : ℤ) * (b : ℤ) * 2 := by
      rw [← hk]
      linarith [hNlt]
    nlinarith [h2]
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  rw [hN] at hk
  linarith [hk]

/-! ## 16. Рекурсия дедекиндовой суммы (через взаимность из `dedekind_start`)

`s(a,b) = −s(b,a) − 1/4 + (a²+b²+1)/(12ab)`, и `s(b,a) = s(b%a, a)` по периодичности,
откуда `12·s(a,b) = −12·s(b%a,a) − 3 + (a²+b²+1)/(ab)`. -/

/-- `BKH.saw` — то же, что `DedekindStart.saw` (дословно совпадающие определения). -/
lemma saw_eq_dedekindSaw (n : ℕ) (a : ℤ) : saw n a = DedekindStart.saw n a := rfl

/-- `BKH.dsum` — то же, что `DedekindStart.dedekindSum` на натуральных аргументах. -/
lemma dsum_eq_dedekindSum (a b : ℕ) :
    dsum a b = DedekindStart.dedekindSum (a : ℤ) (b : ℤ) := by
  unfold dsum DedekindStart.dedekindSum
  rw [Int.toNat_natCast]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [saw_eq_dedekindSaw, saw_eq_dedekindSaw]

/-- **Рекурсия дедекиндовой суммы** (следствие взаимности):
`12·s(a,b) = −12·s(b%a,a) − 3 + (a²+b²+1)/(ab)` для `0 < a < b`, `gcd(a,b) = 1`. -/
theorem dsum_step (a b : ℕ) (ha : 0 < a) (hb : a < b) (hcop : Nat.Coprime a b) :
    12 * dsum a b = -12 * dsum (b % a) a - 3
      + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ)) := by
  have hb0 : 0 < b := lt_trans ha hb
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb0)
  have hcopz : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hcop
  have hrec := DedekindStart.dedekindSum_reciprocity (a : ℤ) (b : ℤ)
    (by exact_mod_cast ha) (by exact_mod_cast hb0) hcopz
  have hper : DedekindStart.dedekindSum (b : ℤ) (a : ℤ)
      = DedekindStart.dedekindSum ((b % a : ℕ) : ℤ) (a : ℤ) := by
    rw [Int.natCast_emod b a]
    exact (DedekindStart.dedekindSum_mod (b : ℤ) (a : ℤ)).symm
  rw [hper] at hrec
  have h3 : (12 : ℚ) * (DedekindStart.dedekindSum (a : ℤ) (b : ℤ)
        + DedekindStart.dedekindSum ((b % a : ℕ) : ℤ) (a : ℤ))
      = -3 + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ)) := by
    rw [hrec]
    field_simp [haq, hbq]
    push_cast
    ring
  rw [dsum_eq_dedekindSum a b, dsum_eq_dedekindSum (b % a) a]
  linarith [h3]

/-! ## 17. ГЛАВНАЯ ТЕОРЕМА: BHKClaim для всех `0 < a < b`, `gcd(a,b) = 1`

Индукция по `b` (сильная). База `a = 1` — `BHK_one` + `invMod_one`.
Шаг: при `2 ≤ a < b` переходим к паре `(b % a, a)` (второй аргумент строго меньше),
пользуясь тремя рекурсиями:
  * `dsum_step` (§16): `12·s(a,b) = −12·s(b%a,a) − 3 + (a²+b²+1)/(ab)`;
  * `Tcf_rec`   (§14): `T(a,b) = b/a + 2 − T(b%a, a)`;
  * `invMod_rec` (§15): `a·a*_b + b·(b%a)*_a = ab + 1`.
Алгебра шага: с учётом индукционной гипотезы
`12·s(b%a,a) = T(b%a,a) + ((b%a) + (b%a)*)/a − 3`
остаётся тождество
`(a+x)/b + (r+y)/a = q − 1 + (a²+b²+1)/(ab)`  (q = b/a, r = b%a, x = a*_b, y = r*_a),
которое после умножения на `ab` сводится к `a·x + b·y = ab + 1` и `b = a·q + r`. -/

/-- **BHK (Barkan–Hickerson–Knuth), полная формулировка**:
`12·s(a,b) = T(a,b) + (a + a*)/b − 3` для `0 < a < b`, `gcd(a,b) = 1`.
Kernel-сертификат: `#print axioms BKHClaim_all` даёт только
`[propext, Classical.choice, Quot.sound]` (никаких sorryAx). -/
theorem BHKClaim_all (a b : ℕ) (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b) :
    BHKClaim a b := by
  revert a
  refine Nat.strong_induction_on b ?_
  intro b ih a ha hab hcop
  rcases eq_or_lt_of_le (show 1 ≤ a from ha) with h1 | ha2
  · -- база: a = 1
    have hb1 : 1 ≤ b := by omega
    have hb2 : 2 ≤ b := by omega
    rw [← h1]
    unfold BHKClaim bkhRHS
    rw [invMod_one b hb2]
    simpa using BHK_one b hb1
  · -- шаг: 2 ≤ a < b, переход к (b % a, a)
    have ha2' : 2 ≤ a := by omega
    have hb0 : 0 < b := lt_trans ha hab
    have hcop' : Nat.Coprime (b % a) a := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec a b, hcop.gcd_eq_one]
    have hrpos : 0 < b % a := by
      rcases Nat.eq_zero_or_pos (b % a) with h | h
      · exfalso
        have hd : a ∣ b := Nat.dvd_of_mod_eq_zero h
        have h1 : a ∣ 1 := by
          have := Nat.dvd_gcd (dvd_refl a) hd
          rwa [hcop.gcd_eq_one] at this
        have h2 : a = 1 := Nat.dvd_one.mp h1
        omega
      · exact h
    have hrlt : b % a < a := Nat.mod_lt _ (by omega)
    have hIH : BHKClaim (b % a) a := ih a hab (b % a) hrpos hrlt hcop'
    have hstep := dsum_step a b ha hab hcop
    have hT := Tcf_rec a b ha
    have hC := invMod_rec a b hcop ha2' hab
    set q : ℕ := b / a with hq
    set r : ℕ := b % a with hr
    unfold BHKClaim bkhRHS at hIH ⊢
    push_cast at hIH
    push_cast at ⊢
    -- обозначения: q = b/a, r = b%a, x = invMod a b, y = invMod r a
    have hA : 12 * dsum a b
        = -(Tcf r a : ℚ) - (((r : ℚ) + (invMod r a : ℚ)) / (a : ℚ))
          + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ)) := by
      linarith [hstep, hIH]
    have hB : (Tcf a b : ℚ) = (q : ℚ) + 2 - (Tcf r a : ℚ) := by
      have hz : Tcf a b = (q : ℤ) + 2 - Tcf r a := by linarith [hT]
      have h := congrArg (fun z : ℤ => (z : ℚ)) hz
      push_cast at h
      exact h
    have hCq : (a : ℚ) * (invMod a b : ℚ) + (b : ℚ) * (invMod r a : ℚ)
        = (a : ℚ) * (b : ℚ) + 1 := by
      have h := congrArg (fun z : ℤ => (z : ℚ)) hC
      push_cast at h
      linarith
    have hdivq : (a : ℚ) * (q : ℚ) + (r : ℚ) = (b : ℚ) := by
      have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.div_add_mod b a)
      push_cast at h
      simpa only [← hq, ← hr] using h
    have hK : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ))
        = (q : ℚ) - 1 + ((a : ℚ) + (invMod a b : ℚ)) / (b : ℚ)
          + (((r : ℚ) + (invMod r a : ℚ)) / (a : ℚ)) := by
      have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb0)
      have hnum : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1
          = (q : ℚ) * ((a : ℚ) * (b : ℚ)) - (a : ℚ) * (b : ℚ)
            + (a : ℚ) * ((a : ℚ) + (invMod a b : ℚ))
            + (b : ℚ) * ((r : ℚ) + (invMod r a : ℚ)) := by
        linear_combination -hCq - (b : ℚ) * hdivq
      rw [hnum]
      field_simp [haq, hbq]
      try ring
    linarith [hA, hB, hK]

/-! ## 18. Независимые выводы инстансов из общей теоремы (без native_decide)

Ранее инстансы ниже проверялись `native_decide` (§10); теперь они выводятся из
`BHKClaim_all` — включая пару (113, 355) и большую пару (144, 233), где native_decide
на `dsum` был бы заметно дороже. -/

theorem bkh_all_1_2 : BHKClaim 1 2 := BHKClaim_all 1 2 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_2_3 : BHKClaim 2 3 := BHKClaim_all 2 3 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_3_7 : BHKClaim 3 7 := BHKClaim_all 3 7 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_4_15 : BHKClaim 4 15 := BHKClaim_all 4 15 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_5_12 : BHKClaim 5 12 := BHKClaim_all 5 12 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_10_13 : BHKClaim 10 13 := BHKClaim_all 10 13 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_37_40 : BHKClaim 37 40 := BHKClaim_all 37 40 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_113_355 : BHKClaim 113 355 :=
  BHKClaim_all 113 355 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_144_233 : BHKClaim 144 233 :=
  BHKClaim_all 144 233 (by norm_num) (by norm_num) (by decide)
theorem bkh_all_one (b : ℕ) (hb : 1 < b) : BHKClaim 1 b :=
  BHKClaim_all 1 b (by norm_num) hb (Nat.coprime_one_left b)

/-- BHK в развёрнутом виде (без `BHKClaim`/`bkhRHS`):
`12·s(a,b) = T(a,b) + (a + a*)/b − 3`. -/
theorem BHK_explicit (a b : ℕ) (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b) :
    12 * dsum a b
      = (Tcf a b : ℚ) + ((((a : ℤ) + invMod a b : ℤ)) : ℚ) / (b : ℚ) - 3 := by
  simpa only [BHKClaim, bkhRHS] using BHKClaim_all a b ha hab hcop

/-- BHK в форме `s(a,b) = (T(a,b) + (a + a*)/b − 3)/12`. -/
theorem BHK_explicit_div (a b : ℕ) (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b) :
    dsum a b
      = ((Tcf a b : ℚ) + ((((a : ℤ) + invMod a b : ℤ)) : ℚ) / (b : ℚ) - 3) / 12 := by
  have h := BHK_explicit a b ha hab hcop
  linarith

end BKH