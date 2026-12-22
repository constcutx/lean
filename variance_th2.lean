/-
# variance_th2.lean — VARIANCE-TH2: Теорема 2 статьи Girstmair, arXiv:2601.08416
  (дисперсия цифр периода 1/p в базе b, случай p ≡ 1 mod 4).

Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732.  Namespace VarianceTh2.

## Формула статьи (Theorem 2, формула (4))

Для простого p ≡ 1 (mod 4) и b с ord_p(b) = (p−1)/2:

    σ² = T(b,p) + (2b/(p−1))·Σ_{d|b} (χ(d)/φ(d))·Σ_{ψ∈X_d⁻} ψ̄(p)·B_{χψ}·B_{ψ̄},   (∗)

где χ = (−/p) — символ Лежандра (чётный характер mod p), X_d⁻ — нечётные
характеры mod d (d | b), а обобщённые числа Бернулли равны

    B_ψ = (1/b)·Σ_{k=1}^{b−1} ψ(k)·k,
    B_{χψ} = (1/(pb))·Σ_{k=1}^{pb−1} χψ(k)·k      (формула (4) статьи),

с пересчётом для импримитивных ψ по формуле (5) статьи:
B_ψ = Π_{l|d}(1−ψ′(l))·B_{ψ′},  B_{χψ} = Π_{l|d}(1−χψ′(l))·B_{χψ′}.

## Структура доказательства статьи (Theorem 2, §2)

1. −1 = b^((p−1)/4) mod p  ⟹  поразрядный комплемент ЧЕТВЕРТЕЙ периода:
   d_{j+(p−1)/4} = b − 1 − d_j;  отсюда среднее m = (b−1)/2 и (формула (6))
   σ² = S/q − m², q = (p−1)/2, S = Σ_{j<q} d_j².
2. S + S′ = 2b·s(p,b) + (b−1)(2bp−3b−p+3)/6  (формула (7); S′ — сумма по NQR),
   S − S′ = Σ_{k=0}^{b−1} δ_{b,k}k², δ_{b,k} = |Q∩I_k| − |N∩I_k|, I_k = (kp/b,(k+1)p/b).
3. δ_{b,k} = γ_{b,k+1} − γ_{b,k}, γ_{b,k} = Σ_{1≤r≤kp/b} χ(r), и
   Σ_{k=1}^{b−1} γ_{b,k}k = −b·Σ_{d|b}(χ(d)/φ(d))Σ_{ψ∈X_d⁻}ψ̄(p)B_{χψ}B_{ψ̄}  (формула (14)),
   Σ_{k=1}^{b−1} γ_{b,k} = 0  (формула (15)).
   Алгебра (9),(10),(11),(14),(15) даёт (∗).

Эквивалентная форма «на уровне S» (которую и берём за def-цель):

    S = q·T(b,p) + q(b−1)²/4 + b·corr(b,p),                             (∗∗)

    corr(b,p) = Σ_{d|b} (χ(d)/φ(d))·Σ_{ψ∈X_d⁻} ψ̄(p)·B_{χψ}·B_{ψ̄}.

## ЧТО ЗДЕСЬ ДОКАЗАНО БЕЗУСЛОВНО (0 sorry)

* §1 quarter-комплемент: b^((p−1)/4) = −1 (в ZMod p), r3_r/r3_d quarter-инварианты;
* §2 следствия: Σ цифр = q(b−1)/2, среднее = (b−1)/2,
      σ² = Q/q − ((b−1)/2)²  (уже выведено в variance_start.variance_even_of_complement;
      здесь — в форме через digitSum/digitMean), и разложение цифровой суммы квадратов
      по четвертям Q = 2Q′ − 2(b−1)S′ + q4·(b−1)²;
* §3 тождество (7) статьи: Asum p b (= S+S′) = 2b·s(p,b) + (b−1)(2bp−3b−p+3)/6
      (из уже доказанной VarianceTh1Q.Asum_formula + взаимности Дедекинда);
* §4 def-цель th2S_goal(corr) — точная форма (∗∗) с честным интерфейсом
      corr : ℕ → ℕ → ℚ для характерной поправки, и РЕДУКЦИЯ
      variance_th2_goal_of_S : th2S_goal corr → VarianceStart.variance_th2_goal corr
      (безусловная алгебра «S-форма ⟹ σ²-форма»);
* §5 СЛУЧАЙ b = 2 ПОЛНОСТЬЮ: X_1⁻ = X_2⁻ = ∅, поправка тождественно нулевая,
      σ² = T(2,p) = 1/4 для всех простых p ≡ 1 mod 4 с ord_p(2) = (p−1)/2;
* §6 численные витрины (native_decide, сверено python3/Fraction):
      p=373,b=10: σ²=3205/372, T=1019/124, corr=37/5 (числа статьи!);
      p=233,b=15: σ²=1185/58, T=539/29, corr=214/15 (числа статьи!);
      p=13,b=10:  σ²=115/12,  T=29/4,   corr=7/5;
      и S-формы (∗∗) для этих витрин.
* §7 обобщённые числа Бернулли `B_ψ`, `B_{χψ}`, `B_χ` (формулы (4) статьи),
      вычислимая модель числа классов `hReduced` и связь с ней:
      b=2: B_ψ = 1/2; тривиальный характер (b простое): B = (b−1)/2;
      B_{ψ₃} = −1/3; табличное ψ₅: B = (−3−i)/5;
      p=37, b=3: B_{χψ₃} = −8 = −h(−111), corr₃ = 4/3 = h(−111)/6,
      σ²(1/37, база 3) = 8/9 = T(3,37) + 2/9, S-форма: Q = 34.

## ЧТО ОСТАЛОСЬ (честно)

Характерная сумма corr(b,p) в общем виде НЕ формализована: нужны характеры
Дирихле mod d, обобщённые числа Бернулли B_ψ, B_{χψ} (комплексные/круговые
значения), формула (5) для импримитивных характеров.  В §4 она оформлена как
ЧЕСТНЫЙ ИНТЕРФЕЙС (параметр corr).  Численная сверка (∗) с точной дробно-гауссовой арифметикой (python3/Fraction;
скрипты-разведки удалены после сверки) подтверждена для 25 пар (p,b):
b = 2, 3, 5, 10, 15 и подходящие p < 300 (0 расхождений; сверялись также
тождество (7) статьи и комплемент четвертей).  §7 добавляет ОПРЕДЕЛЕНИЯ B_ψ/B_{χψ} и точечные витрины (b=2;
b=3, p=37 — включая связь B_{χψ₃} = −h(−3p) через вычислимую модель hReduced
и явную поправку corr₃ = 4/3).  Общая сумма corr(b,p) по X_d⁻ по-прежнему НЕ
формализована: нет библиотеки характеров Дирихле mod d и множеств X_d⁻;
связь B_{χψ} = −h(−kp) доказана только для p=37 (b=3) и подтверждена
эмпирически (b=15: h(−3p), h(−15p)); для b=5 характер ψ₅ задан таблицей
(мультипликативность не обёрнута в MulChar).

## LEAN_PATH-каскад

Файл компилируется поверх olean-ов variance_th1q / variance_final /
variance_start (импорт `variance_th1q` тянет весь variance-аппарат).
-/

import Mathlib
import variance_start
import variance_final
import variance_th1q

noncomputable section

open scoped BigOperators

namespace VarianceTh2

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-! ## §0. Обозначения и элементарные следствия -/

/-- `q4 p = (p−1)/4` — четверть периода (`p ≡ 1 mod 4`). -/
def q4 (p : ℕ) : ℕ := (p - 1) / 4

/-- Ненулевость каста `b` в `ZMod p` при `p ∤ b`. -/
lemma hb0_of_coprime {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (b : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hz
  have h1 : p ∣ Nat.gcd b p := Nat.dvd_gcd hd (dvd_refl p)
  rw [hcop.gcd_eq_one] at h1
  have h2 : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1
  have h3 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- `1 ≤ b` при `Nat.Coprime b p` и простом `p`. -/
lemma one_le_of_coprime {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) : 1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have h := hcop.gcd_eq_one
    rw [Nat.gcd_zero_left] at h
    have := (Fact.out : p.Prime).two_le
    omega
  · exact hb

/-- `a = c` из совпадения классов в `ZMod p` при `a < p`, `c < p`. -/
lemma eq_of_zmod_eq_of_lt {p a c : ℕ} [Fact p.Prime] (ha : a < p) (hc : c < p)
    (h : (a : ZMod p) = (c : ZMod p)) : a = c := by
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hc] at hval

/-- `p ≥ 5` для простого `p ≡ 1 (mod 4)`. -/
lemma five_le_of_prime_mod4 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) : 5 ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-! ## §1. Четверть-комплемент: `b^((p−1)/4) = −1` -/

/-- **Ключевой факт Th2:** при `p ≡ 1 (mod 4)` и `ord_p(b) = (p−1)/2`
имеем `b^((p−1)/4) = −1` в `ZMod p`.
(В циклической группе `⟨b⟩` порядка `(p−1)/2` есть единственный элемент
порядка 2; `−1` имеет порядок 2 и лежит в `⟨b⟩`, так как `p ≡ 1 mod 4`.) -/
theorem pow_quarter_eq_neg_one {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (_hb0 : (b : ZMod p) ≠ 0) :
    (b : ZMod p) ^ ((p - 1) / 4) = -1 := by
  set x : ZMod p := (b : ZMod p) ^ ((p - 1) / 4) with hx
  have hsq : x ^ 2 = 1 := by
    rw [hx, sq, ← pow_add]
    rw [show (p - 1) / 4 + (p - 1) / 4 = (p - 1) / 2 by omega, ← hord]
    exact pow_orderOf_eq_one _
  have hne : x ≠ 1 := by
    intro h1
    have hdvd : orderOf (b : ZMod p) ∣ (p - 1) / 4 :=
      orderOf_dvd_iff_pow_eq_one.mpr (by rw [← hx]; exact h1)
    rw [hord] at hdvd
    have hpos : 0 < (p - 1) / 4 := by
      have := five_le_of_prime_mod4 hp4
      omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hx2 : (x - 1) * (x + 1) = 0 := by
    calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hsq]; ring
  rcases mul_eq_zero.mp hx2 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · have hxneg : x = -1 := add_eq_zero_iff_eq_neg.mp h
    rwa [hx] at hxneg

/-- Модульная форма: `b^((p−1)/4) mod p = p − 1`. -/
theorem pow_quarter_mod_eq {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hcop : Nat.Coprime b p) :
    b ^ ((p - 1) / 4) % p = p - 1 := by
  have hp := (Fact.out : p.Prime)
  have h1 : ((b ^ ((p - 1) / 4) % p : ℕ) : ZMod p) = -1 := by
    rw [ConvS3Real.r3_zmod_mod_natCast, Nat.cast_pow,
      pow_quarter_eq_neg_one hp4 hord (hb0_of_coprime hcop)]
  have h2 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp0 : ((p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
    rw [hp0, zero_sub]
  exact eq_of_zmod_eq_of_lt (Nat.mod_lt _ hp.pos) (by omega) (h1.trans h2.symm)

/-- `r3_r p b j ≠ 0` (при `p ∤ b`). -/
lemma r3_r_pos {p b j : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    1 ≤ ConvS3Real.r3_r p b j := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos (ConvS3Real.r3_r p b j) with h | h
  · exfalso
    have hd : p ∣ b ^ j := Nat.dvd_of_mod_eq_zero (by
      unfold ConvS3Real.r3_r at h
      exact h)
    have hbd : p ∣ b := hp.dvd_of_dvd_pow hd
    have h1 : p ∣ Nat.gcd b p := Nat.dvd_gcd hbd (dvd_refl p)
    rw [hcop.gcd_eq_one] at h1
    have h2 : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    have h3 : 2 ≤ p := hp.two_le
    omega
  · exact h

/-- **Четверть-комплемент остатков:** `r_{j+(p−1)/4} = p − r_j`. -/
theorem r3_r_quarter {p b j : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hcop : Nat.Coprime b p) :
    ConvS3Real.r3_r p b (j + (p - 1) / 4) = p - ConvS3Real.r3_r p b j := by
  have hp := (Fact.out : p.Prime)
  have hq := pow_quarter_mod_eq (p := p) (b := b) hp4 hord hcop
  have hleft : ConvS3Real.r3_r p b (j + (p - 1) / 4)
      = (ConvS3Real.r3_r p b j * (p - 1)) % p := by
    unfold ConvS3Real.r3_r
    rw [pow_add, Nat.mul_mod, hq]
  have hA1 : 1 ≤ ConvS3Real.r3_r p b j := r3_r_pos hcop
  have hAlt : ConvS3Real.r3_r p b j < p := Nat.mod_lt _ hp.pos
  have hval : (ConvS3Real.r3_r p b j * (p - 1)) % p = p - ConvS3Real.r3_r p b j := by
    have hp0 : ((p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
    have h1 : (((ConvS3Real.r3_r p b j * (p - 1)) % p : ℕ) : ZMod p)
        = -((ConvS3Real.r3_r p b j : ℕ) : ZMod p) := by
      rw [ConvS3Real.r3_zmod_mod_natCast]
      push_cast
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, hp0, zero_sub, mul_neg, mul_one]
    have h2 : ((p - ConvS3Real.r3_r p b j : ℕ) : ZMod p)
        = -((ConvS3Real.r3_r p b j : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : ConvS3Real.r3_r p b j ≤ p), hp0, zero_sub]
    exact eq_of_zmod_eq_of_lt (Nat.mod_lt _ hp.pos) (by omega) (h1.trans h2.symm)
  rw [hleft, hval]

/-- Комплементарность цифр на уровне ℕ: `(b·(p−A))/p = b − 1 − (b·A)/p`
для `1 ≤ A ≤ p−1` (при `p ∤ b`). -/
lemma div_compl {p b A : ℕ} [Fact p.Prime] (hA1 : 1 ≤ A) (hA2 : A ≤ p - 1)
    (hcop : Nat.Coprime b p) :
    (b * (p - A)) / p = b - 1 - (b * A) / p := by
  have hp := (Fact.out : p.Prime)
  have hb1 : 1 ≤ b := one_le_of_coprime hcop
  have hAlt : A < p := by omega
  have hz : (b * A) % p ≠ 0 := by
    intro h
    have hd : p ∣ b * A := Nat.dvd_of_mod_eq_zero h
    rcases hp.dvd_mul.mp hd with hb | hA
    · have h1 : p ∣ Nat.gcd b p := Nat.dvd_gcd hb (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      have h2 : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1
      have h3 : 2 ≤ p := hp.two_le
      omega
    · have h0 : A = 0 := Nat.eq_zero_of_dvd_of_lt hA hAlt
      omega
  have hlt : (b * A) % p < p := Nat.mod_lt _ hp.pos
  have hqle : (b * A) / p ≤ b - 1 := by
    have hbr : b * A < b * p := Nat.mul_lt_mul_of_pos_left hAlt (by omega)
    have h := (Nat.div_lt_iff_lt_mul hp.pos).mpr hbr
    omega
  have hdecomp : ((p - (b * A) % p) + p * (b - 1 - (b * A) / p) : ℕ) = b * (p - A) := by
    have hbr : ((b * A : ℕ) : ℤ)
        = (((b * A) / p : ℕ) : ℤ) * (p : ℤ) + (((b * A) % p : ℕ) : ℤ) := by
      have h := Nat.div_add_mod (b * A) p
      have h' : (p : ℤ) * (((b * A) / p : ℕ) : ℤ) + (((b * A) % p : ℕ) : ℤ)
          = ((b * A : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    have hZp : (((p - (b * A) % p) + p * (b - 1 - (b * A) / p) : ℕ) : ℤ)
        = ((b * (p - A) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (le_of_lt hlt),
        Nat.cast_sub hqle, Nat.cast_sub hb1, Nat.cast_one]
      have h2 : ((b * (p - A) : ℕ) : ℤ) = (b : ℤ) * (p : ℤ) - (b : ℤ) * (A : ℤ) := by
        rw [Nat.mul_sub_left_distrib,
          Nat.cast_sub (Nat.mul_le_mul_left b (by omega : A ≤ p))]
        push_cast
        ring
      rw [h2]
      have h3 : (b : ℤ) * (A : ℤ)
          = (((b * A) / p : ℕ) : ℤ) * (p : ℤ) + (((b * A) % p : ℕ) : ℤ) := by
        rw [← hbr]
        push_cast
        ring
      rw [h3]
      push_cast
      ring
    exact_mod_cast hZp
  rw [← hdecomp]
  rw [Nat.add_mul_div_left (p - (b * A) % p) (b - 1 - (b * A) / p) hp.pos]
  rw [Nat.div_eq_of_lt (by omega : p - (b * A) % p < p)]
  omega

/-- **Четверть-комплемент цифр:** `d_{j+(p−1)/4} = b − 1 − d_j`. -/
theorem r3_d_quarter {p b j : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hcop : Nat.Coprime b p) :
    ConvS3Real.r3_d p b (j + (p - 1) / 4) = b - 1 - ConvS3Real.r3_d p b j := by
  have hA := r3_r_quarter (p := p) (b := b) (j := j) hp4 hord hcop
  have h1 : 1 ≤ ConvS3Real.r3_r p b j := r3_r_pos hcop
  have h2 : ConvS3Real.r3_r p b j ≤ p - 1 := by
    have h := Nat.mod_lt (b ^ j) (Fact.out : p.Prime).pos
    unfold ConvS3Real.r3_r
    omega
  unfold ConvS3Real.r3_d
  rw [hA]
  exact div_compl h1 h2 hcop

/-- Цифры не превосходят `b−1`. -/
lemma r3_d_le {p b j : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    ConvS3Real.r3_d p b j ≤ b - 1 := by
  have hp := (Fact.out : p.Prime)
  have hb1 : 1 ≤ b := one_le_of_coprime hcop
  have hlt : ConvS3Real.r3_r p b j < p := Nat.mod_lt _ hp.pos
  have h2 : b * ConvS3Real.r3_r p b j < b * p :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have h := (Nat.div_lt_iff_lt_mul hp.pos).mpr h2
  unfold ConvS3Real.r3_d
  omega

/-! ## §2. Следствия четверть-структуры: среднее и дисперсия -/

/-- **Сумма цифр половины периода:** `S = (b−1)(p−1)/4 = ((b−1)/2)·q`. -/
theorem digitSum_half {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hcop : Nat.Coprime b p) :
    VarianceStart.digitSum ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = ((b : ℚ) - 1) / 2 * (((p - 1) / 2 : ℕ) : ℚ) := by
  have hb1 : 1 ≤ b := one_le_of_coprime hcop
  have hm : 2 * ((p - 1) / 4) = (p - 1) / 2 := by omega
  rw [← hm]
  unfold VarianceStart.digitSum
  rw [two_mul, Finset.sum_range_add]
  have hcomp : ∀ j ∈ Finset.range ((p - 1) / 4),
      ((ConvS3Real.r3_d p b ((p - 1) / 4 + j) : ℕ) : ℚ)
        = ((b : ℚ) - 1) - ((ConvS3Real.r3_d p b j : ℕ) : ℚ) := by
    intro j _
    rw [show (p - 1) / 4 + j = j + (p - 1) / 4 by omega,
      r3_d_quarter (p := p) (b := b) (j := j) hp4 hord hcop,
      Nat.cast_sub (r3_d_le (p := p) (b := b) hcop (j := j)),
      Nat.cast_sub hb1, Nat.cast_one]
  rw [Finset.sum_congr rfl hcomp]
  have hexp : (∑ j ∈ Finset.range ((p - 1) / 4),
        (((b : ℚ) - 1) - ((ConvS3Real.r3_d p b j : ℕ) : ℚ)))
      = (((p - 1) / 4 : ℕ) : ℚ) * ((b : ℚ) - 1)
        - ∑ j ∈ Finset.range ((p - 1) / 4), ((ConvS3Real.r3_d p b j : ℕ) : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexp]
  push_cast
  ring

/-- **Среднее цифр периода:** `m = (b−1)/2` (формула (9) статьи). -/
theorem digitMean_half {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hcop : Nat.Coprime b p) :
    VarianceStart.digitMean ((p - 1) / 2) (ConvS3Real.r3_d p b) = ((b : ℚ) - 1) / 2 := by
  unfold VarianceStart.digitMean
  rw [digitSum_half (p := p) (b := b) hp4 hord hcop]
  have hl : (((p - 1) / 2 : ℕ) : ℚ) ≠ 0 := by
    have : 0 < (p - 1) / 2 := by
      have := five_le_of_prime_mod4 hp4
      omega
    exact_mod_cast (ne_of_gt this)
  rw [div_eq_iff hl]

/-- **Дисперсия при q = (p−1)/2 (p ≡ 1 mod 4):** `σ² = Q/q − ((b−1)/2)²`. -/
theorem variance_half_even {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hcop : Nat.Coprime b p) :
    VarianceStart.variance ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b)
          / (((p - 1) / 2 : ℕ) : ℚ)
        - (((b : ℚ) - 1) / 2) ^ 2 := by
  have hl : (((p - 1) / 2 : ℕ) : ℚ) ≠ 0 := by
    have : 0 < (p - 1) / 2 := by
      have := five_le_of_prime_mod4 hp4
      omega
    exact_mod_cast (ne_of_gt this)
  have hS : VarianceStart.digitSum ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = ((b : ℚ) - 1) / 2 * (((p - 1) / 2 : ℕ) : ℚ) :=
    digitSum_half (p := p) (b := b) hp4 hord hcop
  exact VarianceStart.variance_eq_of_mean ((p - 1) / 2) hl _ _ hS

/-- **Разложение Q по четвертям:**
`Q = 2Q′ − 2(b−1)S′ + q4·(b−1)²`, где `Q′ = Σ_{j<q4} d_j²`, `S′ = Σ_{j<q4} d_j`,
`q4 = (p−1)/4`.  Прямое следствие комплемента четвертей. -/
theorem digitSumSq_quarter {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (hcop : Nat.Coprime b p) :
    VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = 2 * (∑ j ∈ Finset.range ((p - 1) / 4), ((ConvS3Real.r3_d p b j : ℚ)) ^ 2)
        - 2 * ((b : ℚ) - 1)
            * (∑ j ∈ Finset.range ((p - 1) / 4), (ConvS3Real.r3_d p b j : ℚ))
        + (((p - 1) / 4 : ℕ) : ℚ) * ((b : ℚ) - 1) ^ 2 := by
  have hb1 : 1 ≤ b := one_le_of_coprime hcop
  have hm : 2 * ((p - 1) / 4) = (p - 1) / 2 := by omega
  rw [← hm]
  unfold VarianceStart.digitSumSq
  rw [two_mul, Finset.sum_range_add]
  have hcomp : ∀ j ∈ Finset.range ((p - 1) / 4),
      ((ConvS3Real.r3_d p b ((p - 1) / 4 + j) : ℚ)) ^ 2
        = (((b : ℚ) - 1) - (ConvS3Real.r3_d p b j : ℚ)) ^ 2 := by
    intro j _
    rw [show (p - 1) / 4 + j = j + (p - 1) / 4 by omega,
      r3_d_quarter (p := p) (b := b) (j := j) hp4 hord hcop,
      Nat.cast_sub (r3_d_le (p := p) (b := b) hcop (j := j)),
      Nat.cast_sub hb1, Nat.cast_one]
  rw [Finset.sum_congr rfl hcomp]
  have hexp : (∑ j ∈ Finset.range ((p - 1) / 4),
        (((b : ℚ) - 1) - (ConvS3Real.r3_d p b j : ℚ)) ^ 2)
      = (((p - 1) / 4 : ℕ) : ℚ) * ((b : ℚ) - 1) ^ 2
        - 2 * ((b : ℚ) - 1)
            * (∑ j ∈ Finset.range ((p - 1) / 4), (ConvS3Real.r3_d p b j : ℚ))
        + (∑ j ∈ Finset.range ((p - 1) / 4), ((ConvS3Real.r3_d p b j : ℚ)) ^ 2) := by
    calc (∑ j ∈ Finset.range ((p - 1) / 4),
          (((b : ℚ) - 1) - (ConvS3Real.r3_d p b j : ℚ)) ^ 2)
        = ∑ j ∈ Finset.range ((p - 1) / 4), (((b : ℚ) - 1) ^ 2
            - (2 * ((b : ℚ) - 1)) * (ConvS3Real.r3_d p b j : ℚ)
            + (ConvS3Real.r3_d p b j : ℚ) ^ 2) :=
          Finset.sum_congr rfl (fun j _ => by ring)
      _ = (((p - 1) / 4 : ℕ) : ℚ) * ((b : ℚ) - 1) ^ 2
            - 2 * ((b : ℚ) - 1)
                * (∑ j ∈ Finset.range ((p - 1) / 4), (ConvS3Real.r3_d p b j : ℚ))
            + (∑ j ∈ Finset.range ((p - 1) / 4), ((ConvS3Real.r3_d p b j : ℚ)) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexp]
  ring

/-! ## §3. Тождество (7) статьи: полная сумма квадратов цифр `S + S′` -/

/-- **Формула (7) статьи [A] в терминах Asum:**
`Σ_{k=1}^{p−1} ⌊bk/p⌋² = 2b·s(p,b) + (b−1)(2bp−3b−p+3)/6`,
где `s(p,b) = DedekindStart.dedekindSum p b` — сумма Дедекинда.
Вывод: классическая формула для `Asum` (доказана в `variance_th1q.lean`
для ВСЕХ простых p и взаимно простых b) + взаимность Дедекинда. -/
theorem Asum_paper7 {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    VarianceTh1Q.Asum p b
      = 2 * (b : ℚ) * DedekindStart.dedekindSum (p : ℤ) (b : ℤ)
        + ((b : ℚ) - 1) * (2 * (b : ℚ) * (p : ℚ) - 3 * (b : ℚ) - (p : ℚ) + 3) / 6 := by
  have hp := (Fact.out : p.Prime)
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbQ : (b : ℚ) ≠ 0 := by
    have hb1 : 1 ≤ b := one_le_of_coprime hcop
    exact_mod_cast (by omega : b ≠ 0)
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  have hrec : DedekindStart.dedekindSum (b : ℤ) (p : ℤ)
      = -1 / 4 + ((b : ℚ) ^ 2 + (p : ℚ) ^ 2 + 1) / (12 * (b : ℚ) * (p : ℚ))
        - DedekindStart.dedekindSum (p : ℤ) (b : ℤ) := by
    linarith [VarianceTh1Q.recip_step (p := p) (b := b) hcop]
  rw [VarianceTh1Q.Asum_formula (p := p) (b := b) hcop, hrec]
  field_simp [hpQ, hbQ, hp1]
  ring

/-! ## §4. Def-цель Th2 (S-форма) и редукция к σ²-форме -/

/-- **DEF-ЦЕЛЬ (Теорема 2 [A], эквивалентная S-форма (∗∗)):**
для простого `p ≡ 1 (mod 4)`, `p > 3`, и `b` с `ord_p(b) = (p−1)/2`

    `Q = q·T(b,p) + q(b−1)²/4 + b·corr(b,p)`,  `q = (p−1)/2`, `Q = Σ_{j<q} d_j²`,

где `corr(b,p) = Σ_{d|b} (χ(d)/φ(d))·Σ_{ψ∈X_d⁻} ψ̄(p)·B_{χψ}·B_{ψ̄}` —
характерная поправка Теоремы 2 статьи (честный интерфейс: её формализация
требует характеров Дирихле и обобщённых чисел Бернулли). -/
def th2S_goal (corr : ℕ → ℕ → ℚ) : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime], 3 < p → p % 4 = 1 → Nat.Coprime b p →
    orderOf (b : ZMod p) = (p - 1) / 2 →
    VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = (((p - 1) / 2 : ℕ) : ℚ) * VarianceStart.T b p
        + (((p - 1) / 2 : ℕ) : ℚ) * ((b : ℚ) - 1) ^ 2 / 4
        + (b : ℚ) * corr b p

/-- **РЕДУКЦИЯ (безусловная алгебра):** из S-формы (∗∗) следует σ²-форма
Теоремы 2: `σ² = T(b,p) + (2b/(p−1))·corr(b,p)`. -/
theorem variance_th2_goal_of_S (corr : ℕ → ℕ → ℚ) (h : th2S_goal corr) :
    VarianceStart.variance_th2_goal corr := by
  intro p b hprime hp3 hp4 hcop hord
  haveI : Fact p.Prime := hprime
  have hp := (Fact.out : p.Prime)
  have hl : (((p - 1) / 2 : ℕ) : ℚ) ≠ 0 := by
    have : 0 < (p - 1) / 2 := by
      have := five_le_of_prime_mod4 hp4
      omega
    exact_mod_cast (ne_of_gt this)
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  have hl2 : (((p - 1) / 2 : ℕ) : ℚ) = ((p : ℚ) - 1) / 2 := by
    have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast := congrArg (fun n : ℕ => (n : ℚ)) hnat
    push_cast at hcast
    have hp1' : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    linarith [hcast, hp1']
  have hvar := variance_half_even (p := p) (b := b) hp4 hord hcop
  have hS := h p b hp3 hp4 hcop hord
  rw [hvar, hS, hl2]
  field_simp [hp1, hl]
  ring

/-- Согласование с интерфейсом `VarianceStart.variance_th2_goal`:
наша def-цель даёт ровно формулу статьи (4) с той же поправкой. -/
theorem variance_th2_goal_iff (corr : ℕ → ℕ → ℚ) :
    th2S_goal corr → VarianceStart.variance_th2_goal corr :=
  variance_th2_goal_of_S corr

/-! ## §5. Случай b = 2: поправка нулевая, теорема доказана полностью

Для b = 2 делители d ∈ {1,2}: X_1⁻ = X_2⁻ = ∅ (у mod 1 и mod 2 нет нечётных
характеров), значит corr = 0 и по (∗) σ² = T(2,p).  Прямое доказательство:
цифры 1/p в базе 2 лежат в {0,1}; комплемент четвертей даёт S = Q = q/2,
откуда σ² = (q/2)/q − 1/4 = 1/4 = T(2,p). -/

/-- `s(m,2) = 0` (единственное слагаемое содержит `((1/2)) = 0`). -/
lemma dedekindSum_two (m : ℤ) : DedekindStart.dedekindSum m ((2 : ℕ) : ℤ) = 0 := by
  unfold DedekindStart.dedekindSum
  rw [show (((2 : ℕ) : ℤ).toNat) = 2 by decide]
  norm_num [Finset.Icc_self, Finset.sum_singleton, DedekindStart.saw]

/-- `T(2,p) = 1/4` для любого простого `p`. -/
theorem T_two (p : ℕ) [Fact p.Prime] : VarianceStart.T 2 p = 1 / 4 := by
  unfold VarianceStart.T
  rw [dedekindSum_two]
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  field_simp
  ring

/-- Цифры базы 2: `d_j ≤ 1`. -/
lemma r3_d_two_le_one {p j : ℕ} [Fact p.Prime] : ConvS3Real.r3_d p 2 j ≤ 1 := by
  have hp := (Fact.out : p.Prime)
  have hlt : ConvS3Real.r3_r p 2 j < p := Nat.mod_lt _ hp.pos
  have h2 : 2 * ConvS3Real.r3_r p 2 j < 2 * p :=
    Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
  have h := (Nat.div_lt_iff_lt_mul hp.pos).mpr h2
  unfold ConvS3Real.r3_d
  omega

/-- Для цифр со значениями ≤ 1 сумма квадратов равна сумме. -/
lemma digitSumSq_eq_digitSum_of_le_one {l : ℕ} {c : ℕ → ℕ}
    (h : ∀ j, j < l → c j ≤ 1) :
    VarianceStart.digitSumSq l c = VarianceStart.digitSum l c := by
  unfold VarianceStart.digitSumSq VarianceStart.digitSum
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hc : (c j : ℚ) ^ 2 = (c j : ℚ) := by
    have h1 := h j (Finset.mem_range.mp hj)
    interval_cases c j <;> norm_num
  rw [hc]

/-- **ТЕОРЕМА 2 ДЛЯ b = 2 (безусловно):** σ² = T(2,p) = 1/4 для всех простых
`p ≡ 1 (mod 4)` с `ord_p(2) = (p−1)/2` (характерная поправка исчезает:
`X_1⁻ = X_2⁻ = ∅`). -/
theorem variance_th2_b2 (p : ℕ) [Fact p.Prime] (_hp3 : 3 < p) (hp4 : p % 4 = 1)
    (hord : orderOf (2 : ZMod p) = (p - 1) / 2) :
    VarianceStart.variance ((p - 1) / 2) (ConvS3Real.r3_d p 2)
      = VarianceStart.T 2 p := by
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_two_left]
    exact (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [T_two]
  rw [variance_half_even (p := p) (b := 2) hp4 hord hcop]
  rw [digitSumSq_eq_digitSum_of_le_one (l := (p - 1) / 2)
    (fun j _ => r3_d_two_le_one)]
  rw [digitSum_half (p := p) (b := 2) hp4 hord hcop]
  have hl : (((p - 1) / 2 : ℕ) : ℚ) ≠ 0 := by
    have : 0 < (p - 1) / 2 := by omega
    exact_mod_cast (ne_of_gt this)
  field_simp
  ring

/-- S-форма (∗∗) для b = 2 (точечная версия `th2S_goal` с corr = 0). -/
theorem th2S_b2 (p : ℕ) [Fact p.Prime] (_hp3 : 3 < p) (hp4 : p % 4 = 1)
    (hord : orderOf (2 : ZMod p) = (p - 1) / 2) :
    VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p 2)
      = (((p - 1) / 2 : ℕ) : ℚ) * VarianceStart.T 2 p
        + (((p - 1) / 2 : ℕ) : ℚ) * ((2 : ℚ) - 1) ^ 2 / 4 + (2 : ℚ) * 0 := by
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_two_left]
    exact (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [T_two, digitSumSq_eq_digitSum_of_le_one (l := (p - 1) / 2)
    (fun j _ => r3_d_two_le_one), digitSum_half (p := p) (b := 2) hp4 hord hcop]
  ring

/-! ## §6. Численные витрины (native_decide; сверено python3/Fraction)

Точная дробно-гауссова проверка характерной суммы (∗) (python3/Fraction,
скрипты-разведки удалены после сверки):
для 25 пар (b, p) с b = 2, 3, 5, 10, 15 и подходящими p < 300 расхождений нет.
Значения ниже — ИЗ СТАТЬИ [A]:
  p = 373, b = 10: T = 1019/124, σ² = 3205/372, поправка 37/93 (= (2b/(p−1))·37/5);
  p = 233, b = 15: T = 539/29,  σ² = 1185/58,  поправка 107/58 (= (2b/(p−1))·214/15). -/

instance instPrimeTh2_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance instPrimeTh2_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance instPrimeTh2_233 : Fact (Nat.Prime 233) := ⟨by norm_num⟩
instance instPrimeTh2_373 : Fact (Nat.Prime 373) := ⟨by norm_num⟩

-- p = 373, b = 10 ------------------------------------------------------------

/-- `T(10,373) = 1019/124` (пример статьи). -/
theorem T_10_373 : VarianceStart.T 10 373 = 1019 / 124 := by native_decide

/-- `σ² = 3205/372` для 1/373 в базе 10 (пример статьи). -/
theorem v373_variance :
    VarianceStart.variance 186 (ConvS3Real.r3_d 373 10) = 3205 / 372 := by native_decide

/-- `Q = Σd² = 5369` для 1/373 в базе 10. -/
theorem v373_Q : VarianceStart.digitSumSq 186 (ConvS3Real.r3_d 373 10) = 5369 := by
  native_decide

/-- `S = Σd = 837 = (b−1)q/2` для 1/373 в базе 10. -/
theorem v373_S : VarianceStart.digitSum 186 (ConvS3Real.r3_d 373 10) = 837 := by
  native_decide

/-- **Th2-витрина p = 373, b = 10**: σ² = T(10,373) + (2b/(p−1))·corr, corr = 37/5. -/
theorem v373_th2 :
    VarianceStart.variance 186 (ConvS3Real.r3_d 373 10)
      = VarianceStart.T 10 373 + 2 * (10 : ℚ) / ((373 : ℚ) - 1) * (37 / 5) := by
  rw [v373_variance, T_10_373]
  norm_num

/-- **S-форма (∗∗) для p = 373, b = 10** (corr = 37/5). -/
theorem v373_S_form :
    VarianceStart.digitSumSq 186 (ConvS3Real.r3_d 373 10)
      = (186 : ℚ) * VarianceStart.T 10 373 + (186 : ℚ) * ((10 : ℚ) - 1) ^ 2 / 4
        + (10 : ℚ) * (37 / 5) := by
  rw [v373_Q, T_10_373]
  norm_num

-- p = 233, b = 15 ------------------------------------------------------------

/-- `T(15,233) = 539/29` (пример статьи). -/
theorem T_15_233 : VarianceStart.T 15 233 = 539 / 29 := by native_decide

/-- `σ² = 1185/58` для 1/233 в базе 15 (пример статьи). -/
theorem v233_variance :
    VarianceStart.variance 116 (ConvS3Real.r3_d 233 15) = 1185 / 58 := by native_decide

/-- `Q = 8054` для 1/233 в базе 15. -/
theorem v233_Q : VarianceStart.digitSumSq 116 (ConvS3Real.r3_d 233 15) = 8054 := by
  native_decide

/-- `S = 812 = (b−1)q/2` для 1/233 в базе 15. -/
theorem v233_S : VarianceStart.digitSum 116 (ConvS3Real.r3_d 233 15) = 812 := by
  native_decide

/-- **Th2-витрина p = 233, b = 15**: σ² = T(15,233) + (2b/(p−1))·corr, corr = 214/15. -/
theorem v233_th2 :
    VarianceStart.variance 116 (ConvS3Real.r3_d 233 15)
      = VarianceStart.T 15 233 + 2 * (15 : ℚ) / ((233 : ℚ) - 1) * (214 / 15) := by
  rw [v233_variance, T_15_233]
  norm_num

/-- **S-форма (∗∗) для p = 233, b = 15** (corr = 214/15). -/
theorem v233_S_form :
    VarianceStart.digitSumSq 116 (ConvS3Real.r3_d 233 15)
      = (116 : ℚ) * VarianceStart.T 15 233 + (116 : ℚ) * ((15 : ℚ) - 1) ^ 2 / 4
        + (15 : ℚ) * (214 / 15) := by
  rw [v233_Q, T_15_233]
  norm_num

-- p = 13, b = 10 -------------------------------------------------------------

/-- `T(10,13) = 29/4`. -/
theorem T_10_13 : VarianceStart.T 10 13 = 29 / 4 := by native_decide

/-- `σ² = 115/12` для 1/13 в базе 10 (S = 27, Q = 179). -/
theorem v13_variance :
    VarianceStart.variance 6 (ConvS3Real.r3_d 13 10) = 115 / 12 := by native_decide

/-- `Q = 179` для 1/13 в базе 10. -/
theorem v13_Q : VarianceStart.digitSumSq 6 (ConvS3Real.r3_d 13 10) = 179 := by
  native_decide

/-- **Th2-витрина p = 13, b = 10**: σ² = T(10,13) + (2b/(p−1))·corr, corr = 7/5. -/
theorem v13_th2 :
    VarianceStart.variance 6 (ConvS3Real.r3_d 13 10)
      = VarianceStart.T 10 13 + 2 * (10 : ℚ) / ((13 : ℚ) - 1) * (7 / 5) := by
  rw [v13_variance, T_10_13]
  norm_num

/-- **S-форма (∗∗) для p = 13, b = 10** (corr = 7/5). -/
theorem v13_S_form :
    VarianceStart.digitSumSq 6 (ConvS3Real.r3_d 13 10)
      = (6 : ℚ) * VarianceStart.T 10 13 + (6 : ℚ) * ((10 : ℚ) - 1) ^ 2 / 4
        + (10 : ℚ) * (7 / 5) := by
  rw [v13_Q, T_10_13]
  norm_num

-- p = 17, b = 15 (минимальный случай с b = 15) -----------------------------

/-- `T(15,17) = 35/2`. -/
theorem T_15_17 : VarianceStart.T 15 17 = 35 / 2 := by native_decide

/-- `σ² = 101/4` для 1/17 в базе 15 (ord_17(15) = 8 = (17−1)/2). -/
theorem v17_15_variance :
    VarianceStart.variance 8 (ConvS3Real.r3_d 17 15) = 101 / 4 := by native_decide

/-- **Th2-витрина p = 17, b = 15**: σ² = T(15,17) + (2b/(p−1))·corr, corr = 62/15. -/
theorem v17_15_th2 :
    VarianceStart.variance 8 (ConvS3Real.r3_d 17 15)
      = VarianceStart.T 15 17 + 2 * (15 : ℚ) / ((17 : ℚ) - 1) * (62 / 15) := by
  rw [v17_15_variance, T_15_17]
  norm_num

-- тождество (7) статьи численно ---------------------------------------------

/-- Тождество (7) [A] при p = 373, b = 10: `Asum = 2b·s(p,b) + ...`. -/
theorem Asum_373_10_paper7 :
    VarianceTh1Q.Asum 373 10
      = 2 * (10 : ℚ) * DedekindStart.dedekindSum (373 : ℤ) (10 : ℤ)
        + ((10 : ℚ) - 1) * (2 * (10 : ℚ) * (373 : ℚ) - 3 * (10 : ℚ) - (373 : ℚ) + 3) / 6 := by
  native_decide

-- b = 2: витрина общей теоремы (p = 17) --------------------------------------

/-- `ord_17(2) = 8 = (17−1)/2`. -/
theorem orderOf_2_17 : orderOf (2 : ZMod 17) = 8 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 8)]
  constructor
  · decide
  · intro m hm8 hm0
    interval_cases m <;> decide

/-- Теорема 2 для p = 17, b = 2 через общую теорему `variance_th2_b2`. -/
theorem v17_b2 :
    VarianceStart.variance 8 (ConvS3Real.r3_d 17 2) = VarianceStart.T 2 17 :=
  variance_th2_b2 17 (by norm_num) (by norm_num) orderOf_2_17

/-- То же число явно: σ² = 1/4 = T(2,17). -/
theorem v17_b2_value :
    VarianceStart.variance 8 (ConvS3Real.r3_d 17 2) = 1 / 4 := by
  rw [v17_b2, T_two]

/-! ## §7. Обобщённые числа Бернулли `B_ψ`, `B_{χψ}` (формулы (4)) и поправка `corr`

Определения статьи [A] (формула (4)):
* `B_ψ    = (1/b)·Σ_{k=1}^{b−1} ψ(k)·k`;
* `B_{χψ} = (1/(p·b))·Σ_{k=1}^{pb−1} (χψ)(k)·k`,  где `χψ(k) = χ(k mod p)·ψ(k mod b)`
  — характер-произведение mod `p·b` (CRT-отождествление `ZMod (p·b) ≅ ZMod p × ZMod b`).

Для импримитивных ψ эти прямые суммы автоматически удовлетворяют формуле (5) статьи
(`B_ψ = Π_{l|d}(1−ψ′(l))·B_{ψ′}` и аналогу для `B_{χψ}`) — проверено численно
(точные гауссовы рациональные числа, python3): поправка
`corr(b,p) = Σ_{d|b} (χ(d)/φ(d))·Σ_{ψ∈X_d⁻} ψ̄(p)·B_{χψ}·B_{ψ̄}` с этими определениями
воспроизводит `(σ²−T(b,p))·(p−1)/(2b)` ТОЧНО для пар (b,p): (2,17), (3,37),
(3,157), (5,41), (5,61), (10,13), (10,373), (15,17), (15,233) — 9 пар,
0 расхождений (включая все витрины §6; согласуется с 25-парной сверкой §6).

Численные факты о связи с числами классов (то же вычисление):
* b = 3: `B_{χψ₃} = −h(−3p)` (p=37: −8 = −h(−111); p=157: −16 = −h(−471)),
  откуда `corr(3,p) = h(−3p)/6` при `p ≡ 1 mod 4`, `ord_p(3) = (p−1)/2`
  (в частности p=37: corr = 4/3);
* b = 15: `B_{χψ₃} = −h(−3p)`, `B_{χψ₁₅} = −h(−15p)` (p=233: −10 = −h(−699),
  −36 = −h(−3495); ср. Кор. 2 статьи [A]);
* b = 5: ψ₅ — характер порядка 4, и `B_{χψ₅}` не равно −h(−5p): p=41: −4
  (= −h(−205)/2, h(−205) = 8); p=61: −4i.  Вещественная связь «B = −h(−kp)»
  имеется только для квадратичных (вещественных) характеров ψ.
-/

instance instPrimeTh2_37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- **`B_ψ`** (формула (4) статьи [A]): `B_ψ = (1/b)·Σ_{k=1}^{b−1} ψ(k)·k`. -/
def Bpsi (b : ℕ) (ψ : MulChar (ZMod b) ℂ) : ℂ :=
  (b : ℂ)⁻¹ * ∑ k ∈ (Finset.Icc 1 (b - 1) : Finset ℕ), (k : ℂ) * ψ (k : ZMod b)

/-- Функциональная версия `B_ψ`: аргумент — любая функция `ℕ → ℂ` (не обязательно
мультипликативная); используется для табличных характеров (см. `psi5fun`). -/
def BpsiFun (b : ℕ) (f : ℕ → ℂ) : ℂ :=
  (b : ℂ)⁻¹ * ∑ k ∈ (Finset.Icc 1 (b - 1) : Finset ℕ), (k : ℂ) * f k

/-- `B_ψ` через функциональную версию — по определению (rfl). -/
theorem Bpsi_eq_fun (b : ℕ) (ψ : MulChar (ZMod b) ℂ) :
    Bpsi b ψ = BpsiFun b (fun k => ψ (k : ZMod b)) := rfl

/-- **`B_{χψ}`** (формула (4) статьи [A]): `(1/(p·b))·Σ_{k=1}^{pb−1} χ(k)ψ(k)·k`,
где `χ(k) = χ (k : ZMod p)`, `ψ(k) = ψ (k : ZMod b)` (CRT-произведение). -/
def BchiPsi (p b : ℕ) (χ : MulChar (ZMod p) ℂ) (ψ : MulChar (ZMod b) ℂ) : ℂ :=
  ((p * b : ℕ) : ℂ)⁻¹ *
    ∑ k ∈ (Finset.Icc 1 (p * b - 1) : Finset ℕ),
      (k : ℂ) * (χ (k : ZMod p) * ψ (k : ZMod b))

/-- `B_χ` (ср. формулу (7) статьи [B]; случай `b = 1`): `(1/p)·Σ_{k=1}^{p−1} χ(k)·k`. -/
def Bchi (p : ℕ) (χ : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ k ∈ (Finset.Icc 1 (p - 1) : Finset ℕ), (k : ℂ) * χ (k : ZMod p)

/-- `2·Σ_{k=1}^{b−1} k = b(b−1)` (в `ℂ`) — элементарная сумма для `B_ψ`. -/
lemma two_mul_sum_Icc_one (b : ℕ) (hb : 1 ≤ b) :
    2 * (∑ k ∈ (Finset.Icc 1 (b - 1) : Finset ℕ), (k : ℂ)) = (b : ℂ) * ((b : ℂ) - 1) := by
  have hset : (Finset.range b : Finset ℕ) = insert 0 (Finset.Icc 1 (b - 1)) := by
    ext r
    constructor
    · intro hmem
      have hrp : r < b := Finset.mem_range.mp hmem
      by_cases hr : r = 0
      · subst r; simp
      · simp [hr]; omega
    · intro hmem
      rw [Finset.mem_range]
      rcases Finset.mem_insert.mp hmem with h0mem | hicc
      · subst r; omega
      · rw [Finset.mem_Icc] at hicc; omega
  have h1 : (∑ k ∈ (Finset.Icc 1 (b - 1) : Finset ℕ), (k : ℂ)) = ∑ k ∈ Finset.range b, (k : ℂ) := by
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [h1, ← Nat.cast_sum]
  calc 2 * ((∑ k ∈ Finset.range b, k : ℕ) : ℂ)
      = ((2 * ∑ k ∈ Finset.range b, k : ℕ) : ℂ) := by push_cast; ring
    _ = (((∑ k ∈ Finset.range b, k) * 2 : ℕ) : ℂ) := by rw [Nat.mul_comm]
    _ = ((b * (b - 1) : ℕ) : ℂ) := by rw [Finset.sum_range_id_mul_two b]
    _ = (b : ℂ) * ((b : ℂ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub hb, Nat.cast_one]

/-- **b = 2:** `B_ψ = 1/2` для любого характера mod 2 (сумма из одного слагаемого
`k = 1`, `ψ(1) = 1`); ср. §5: `X_1⁻ = X_2⁻ = ∅`. -/
theorem Bpsi_two (ψ : MulChar (ZMod 2) ℂ) : Bpsi 2 ψ = 1 / 2 := by
  have h : (∑ k ∈ (Finset.Icc 1 (2 - 1) : Finset ℕ), (k : ℂ) * ψ (k : ZMod 2)) = 1 := by
    rw [show (Finset.Icc 1 (2 - 1) : Finset ℕ) = {1} by decide]
    simp
  rw [Bpsi, h]
  norm_num

/-- **Тривиальный характер (b простое):** `B_1 = (b−1)/2`.  (Для составного `b`
тривиальный `MulChar` обнуляется на необратимых, и значение иное.) -/
theorem Bpsi_trivial (b : ℕ) [Fact b.Prime] :
    Bpsi b (1 : MulChar (ZMod b) ℂ) = ((b : ℂ) - 1) / 2 := by
  have hb1 : 1 ≤ b := (Fact.out : b.Prime).one_le
  have hsum : (∑ k ∈ (Finset.Icc 1 (b - 1) : Finset ℕ),
      (k : ℂ) * (1 : MulChar (ZMod b) ℂ) (k : ZMod b))
      = ∑ k ∈ (Finset.Icc 1 (b - 1) : Finset ℕ), (k : ℂ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    have hunit : IsUnit (k : ZMod b) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
      exact (Fact.out : b.Prime).coprime_iff_not_dvd.mpr (fun hd => by
        have hle := Nat.le_of_dvd (by omega : 0 < k) hd
        omega)
    rw [MulChar.one_apply hunit, mul_one]
  have hval : (∑ k ∈ (Finset.Icc 1 (b - 1) : Finset ℕ), (k : ℂ))
      = (b : ℂ) * ((b : ℂ) - 1) / 2 := by
    have h2 := two_mul_sum_Icc_one b hb1
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm]
    exact h2
  rw [Bpsi, hsum, hval]
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : b.Prime).ne_zero
  field_simp

/-- Квадратичный (лежандров) характер mod p со значениями в ℂ. -/
def chiQ (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ where
  toFun a := (quadraticChar (ZMod p) a : ℂ)
  map_one' := by simp
  map_mul' a b := by
    show (quadraticChar (ZMod p) (a * b) : ℂ)
      = (quadraticChar (ZMod p) a : ℂ) * (quadraticChar (ZMod p) b : ℂ)
    rw [map_mul]
    push_cast
    ring
  map_nonunit' a ha := by
    show (quadraticChar (ZMod p) a : ℂ) = 0
    rw [MulChar.map_nonunit (quadraticChar (ZMod p)) ha]
    norm_num

/-- **b = 3:** `B_{ψ₃} = −1/3` для нетривиального (квадратичного) характера mod 3. -/
theorem Bpsi_three : Bpsi 3 (chiQ 3) = -1 / 3 := by
  have h2 : chiQ 3 (2 : ZMod 3) = -1 := by
    have h : (quadraticChar (ZMod 3) (2 : ZMod 3) : ℤ) = -1 := by native_decide
    change (quadraticChar (ZMod 3) (2 : ZMod 3) : ℂ) = -1
    rw [h]
    norm_num
  have hsum : (∑ k ∈ (Finset.Icc 1 (3 - 1) : Finset ℕ), (k : ℂ) * chiQ 3 (k : ZMod 3)) = -1 := by
    rw [show (Finset.Icc 1 (3 - 1) : Finset ℕ) = {1, 2} by decide]
    simp [h2]
    norm_num
  rw [Bpsi, hsum]
  norm_num

/-- Табличная функция ψ₅: значения нечётного характера порядка 4 mod 5
(`ψ₅(2) = i`).  Мультипликативность в `MulChar` не обёрнута (значения — ровно
значения ψ₅, так что `BpsiFun` для неё даёт `B_{ψ₅}`). -/
def psi5fun (k : ℕ) : ℂ :=
  match k % 5 with
  | 0 => 0
  | 1 => 1
  | 2 => Complex.I
  | 3 => -Complex.I
  | _ => -1

/-- **b = 5:** `B_{ψ₅} = (−3−i)/5` (табличная версия). -/
theorem BpsiFun_five : BpsiFun 5 psi5fun = (-3 - Complex.I) / 5 := by
  have h : (∑ k ∈ (Finset.Icc 1 (5 - 1) : Finset ℕ), (k : ℂ) * psi5fun k) = -3 - Complex.I := by
    rw [show (Finset.Icc 1 (5 - 1) : Finset ℕ) = {1, 2, 3, 4} by decide]
    simp [psi5fun]
    ring
  rw [BpsiFun, h]
  ring_nf

/-- **`B_{χψ₃}` при p = 37:** прямая сумма `(1/111)·Σ_{k=1}^{110} χ(k)ψ₃(k)·k = −8`. -/
theorem BchiPsi_37_3 : BchiPsi 37 3 (chiQ 37) (chiQ 3) = -8 := by
  rw [BchiPsi]
  have hZ : (∑ k ∈ (Finset.Icc 1 (37 * 3 - 1) : Finset ℕ),
      (quadraticChar (ZMod 37) (k : ZMod 37) * quadraticChar (ZMod 3) (k : ZMod 3)) * (k : ℤ)) = -888 := by
    native_decide
  have hC : (∑ k ∈ (Finset.Icc 1 (37 * 3 - 1) : Finset ℕ),
        (k : ℂ) * (chiQ 37 (k : ZMod 37) * chiQ 3 (k : ZMod 3))) = ((-888 : ℤ) : ℂ) := by
    rw [← hZ]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    change (k : ℂ) * ((quadraticChar (ZMod 37) (k : ZMod 37) : ℂ)
        * (quadraticChar (ZMod 3) (k : ZMod 3) : ℂ))
      = (quadraticChar (ZMod 37) (k : ZMod 37) : ℂ)
        * (quadraticChar (ZMod 3) (k : ZMod 3) : ℂ) * (k : ℂ)
    ring
  rw [hC]
  norm_num

/-- **Поправка `corr` для b = 3:** вклад `d = 3` формулы (4) —
`(χ(3)/2)·ψ̄₃(p)·B_{χψ₃}·B_{ψ̄₃}` (при `d = 1` нечётных характеров нет). -/
def corr3 (p : ℕ) [Fact p.Prime] : ℂ :=
  chiQ p (3 : ZMod p) / 2 * (chiQ 3 ((p : ℕ) : ZMod 3) * BchiPsi p 3 (chiQ p) (chiQ 3) * Bpsi 3 (chiQ 3))

/-- **`corr(3,37) = 4/3`** (χ(3)=1, ψ₃(37)=1, B_{χψ₃}=−8, B_{ψ₃}=−1/3). -/
theorem corr3_37 : corr3 37 = 4 / 3 := by
  have h3 : chiQ 37 (3 : ZMod 37) = 1 := by
    have h : (quadraticChar (ZMod 37) (3 : ZMod 37) : ℤ) = 1 := by native_decide
    change (quadraticChar (ZMod 37) (3 : ZMod 37) : ℂ) = 1
    rw [h]; norm_num
  have hp3 : chiQ 3 ((37 : ℕ) : ZMod 3) = 1 := by
    have h : ((37 : ℕ) : ZMod 3) = (1 : ZMod 3) := by decide
    rw [h]
    exact map_one (chiQ 3)
  simp only [corr3, BchiPsi_37_3, Bpsi_three, h3, hp3]
  norm_num

/-- **Вычислимая модель числа классов:** число приведённых примитивных
положительных бинарных квадратичных форм дискриминанта `D < 0` (для
фундаментальных `D` это в точности `h(D)`). -/
def hReduced (D : ℤ) : ℕ :=
  (((Finset.Icc 1 D.natAbs).product (Finset.Icc (-(D.natAbs : ℤ)) (D.natAbs : ℤ))).filter
    (fun ab : ℕ × ℤ =>
      let a : ℤ := (ab.1 : ℤ)
      let b : ℤ := ab.2
      let c : ℤ := (b * b - D) / (4 * a)
      4 * a ∣ b * b - D ∧ 1 ≤ c ∧ a ≤ c ∧ |b| ≤ a ∧ (b < 0 → |b| < a ∧ a < c) ∧
        Int.gcd (Int.gcd a b) c = 1)).card

/-- `h(−111) = 8` (поле `ℚ(√−111)`, дискриминант −111 = −3·37). -/
theorem hReduced_neg111 : hReduced (-111) = 8 := by native_decide

/-- **Связь с числом классов при p = 37:** `B_{χψ₃} = −h(−3p) = −h(−111)` —
численный экземпляр утверждения статьи [A] `B_{χψ₃} = −h(−3p)`
(через вычислимую модель `hReduced`). -/
theorem BchiPsi_37_3_eq_h : BchiPsi 37 3 (chiQ 37) (chiQ 3) = -((hReduced (-111) : ℕ) : ℂ) := by
  rw [hReduced_neg111, BchiPsi_37_3]
  norm_num

/-- `T(3,37) = 2/3`. -/
theorem T_3_37 : VarianceStart.T 3 37 = 2 / 3 := by native_decide

/-- `σ² = 8/9` для 1/37 в базе 3 (период из 18 цифр). -/
theorem v37_b3_variance : VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) = 8 / 9 := by native_decide

/-- `Q = Σd² = 34` для 1/37 в базе 3. -/
theorem v37_b3_Q : VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 3) = 34 := by native_decide

/-- **`corr(3,37) = h(−111)/6`**. -/
theorem corr3_37_eq_h : corr3 37 = ((hReduced (-111) : ℕ) : ℂ) / 6 := by
  rw [corr3_37, hReduced_neg111]
  norm_num

/-- **Теорема 2 для p = 37, b = 3** (численная витрина формулы (4)):
`σ² = T(3,37) + (2b/(p−1))·corr₃`. -/
theorem th2_b3_p37 :
    (VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) : ℂ)
      = (VarianceStart.T 3 37 : ℂ) + 2 * (3 : ℂ) / ((37 : ℂ) - 1) * corr3 37 := by
  rw [v37_b3_variance, T_3_37, corr3_37]
  norm_num

/-- **S-форма (∗∗) для p = 37, b = 3:** `Q = 34 = 18·T(3,37) + 18·(3−1)²/4 + 3·(4/3)`. -/
theorem th2S_b3_p37 :
    VarianceStart.digitSumSq 18 (ConvS3Real.r3_d 37 3)
      = (18 : ℚ) * VarianceStart.T 3 37 + (18 : ℚ) * ((3 : ℚ) - 1) ^ 2 / 4 + (3 : ℚ) * (4 / 3) := by
  rw [v37_b3_Q, T_3_37]
  norm_num

end VarianceTh2
