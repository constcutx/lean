/-
# wieferich_kaprekar.lean — интерфейс q_p / Виферих + Kaprekar + Weak Wieferich
(план LEANIFY §8, §10, §13, §16; агент A2 WIEFERICH-KAPREKAR; машина M2; 13.09.2026)

ЧТО ЗАКРЫТО В ЭТОМ ФАЙЛЕ (0 sorry / 0 axiom / без native_decide — только
norm_num, decide и rw; компиляция m2_compile.py rc = 0, --olean):

  §1  (§8) ПРЕДИКАТ `Wieferich b p` (p² ∣ b^{p−1} − 1) с аккуратными краями
      (p ≤ 1 — тривиально, wieferich_of_le_one) и мост к ZMod
      (wieferich_iff_zmod: Wieferich ⟺ (b : ZMod (p·p))^{p−1} = 1 при b ≥ 1).
      ВИТРИНЫ: база 10 (p = 3, 487 — переиспользуют доказанные витрины
      weiferich_witnesses.lean: ww_3_sq, ww_487_sq; НЕ дублируются) и
      база 2 (p = 1093, 3511 — ww_1093_sq, ww_3511_sq). База 10 p = 56598313
      (третья пара Вифериха базы 10) закрыта в §5 БЕЗ native_decide —
      кернельно-чистой лестницей квадратов (22 шага norm_num + сборка).

  §2  (§10) ИНТЕРФЕЙС q_p: def q_p b p := (b^{p−1}−1)/p, согласование
      q_p_eq_qP : q_p = Kaprekar.qP (rfl), точность деления q_p_mul и
      ГЛАВНАЯ ТЕОРЕМА q_p_modEq_zero_iff_wieferich:
        p ∣ b^{p−1}−1 ⟹ (q_p(b) ≡ 0 (mod p) ⟺ p² ∣ b^{p−1}−1).
      (Без гипотезы делимости эквивалентность ЛОЖНА: b = 6, p = 2, q_p = 2 ≡ 0,
      но 4 ∤ 5 — поэтому p ∣ … стоит гипотезой, как и в Kaprekar.qP_wieferich_iff.)

  §3  (§16) ПРЕДИКАТ `WeakWieferich b p` (q_p(b) ≡ 1 (mod p)) и две формы:
      weakWieferich_iff_modeq (⟺ b^{p−1} ≡ 1+p (mod p²), через
      Kaprekar.qP_wieferich_iff), weak_modeq_iff_zmod (⟺ ZMod-форма) и
      weakWieferich_iff_zsigLean (⟺ существующий ZsigLean.WeakWieferich).
      ВИТРИНЫ: p = 7, база 10 — слабое Вифериха (q_7 = 142857 ≡ 1 mod 7;
      и «142857 — Капрекар ⟺ WeakWieferich 10 7» — переиспользование
      Kaprekar.kaprekar_iff_qP_one); 7² ∤ 10⁶−1 (7 — слабое, но не сильное);
      p = 487 — q_487 ≡ 0 (mod 487), значит НЕ слабое (487 — сильное, но не
      слабое); тривиальная витрина p = 3, b = 2 (q_3(2) = 1).

  §4  (§13) ЛИОН В ord-ФОРМЕ («per(1/p²) = per(1/p)»):
      orderOf_eq_of_max — критерий порядка по максимальным делителям;
      orderOf_mul_self_eq_of_pow_eq_one — ord_{p²}(b) = ord_p(b), если
      b^{ord_p(b)} ≡ 1 (mod p²); orderOf_sq_eq_of_wieferich — версия при
      ord_p(b) = p−1 (full reptend) и Wieferich.
      ВИТРИНЫ: ord_{487}(10) = ord_{487²}(10) = 486 (= p−1, 487 full reptend
      базы 10) и ord_{1093}(2) = ord_{1093²}(2) = 364.
      ВАЖНАЯ ПОПРАВКА к формулировке задания: 2 — НЕ первообразный корень
      mod 1093; ord_1093(2) = 364 = 4·7·13 (1092 = 3·364 лишь кратен порядку:
      2^1092 ≡ 1 потому, что 364 ∣ 1092). Минимальность 364 проверена
      витринами 2^182 ≡ −1, 2^52 ≡ 27, 2^28 ≡ 121 (mod 1093).

  §5  (§8, дополнительно) p = 56598313, база 10: 10^{p−1} ≡ 1 (mod p²),
      N = p² = 3203369034445969. Лестница квадратов 10^{2^k} mod N (k ≤ 25),
      показатель p−1 = 56598312 = 2³+2⁵+2⁸+...+2²⁵, сборка через pow_add.
      Это kernel-clean замена запланированного native_decide-свидетеля
      (план §8: «последняя — native_decide, оговорить trust-compiler»).

ТЕХНИКА: norm_num не сокращает элементы ZMod по модулю (см. комментарий
weiferich_witnesses.lean), поэтому все ZMod-степени поднимаются из Nat-фактов
`a^e % n = c` через zmod_pow_eq_of_nat_mod (переупаковка ww_zmod_nat_of_mod),
а отрицания `≠ 1` — через zmod_pow_ne_one_of_nat_mod (Nat-остаток ≠ 1).

СБОРКА (cwd = ath/lean):
  python3 m2_compile.py wieferich_kaprekar.lean --olean
-/
import Mathlib
import weiferich_witnesses
import kaprekar_lean
import zsigmondy_lean

-- Порог вычисления больших степеней в norm_num (2^364, 10^486 и т.п.);
-- по умолчанию 256, из-за чего norm_num отказывается считать показатель.
set_option exponentiation.threshold 1000

namespace WieferichKaprekar

-- ============================================================
-- §0. ЛИФТИНГ-ЛЕММЫ: числовое сравнение `a^e % n = c` ⟶ ZMod
-- ============================================================

/-- `a^e % n = c ⟹ (a : ZMod n)^e = (c : ZMod n)` — переупаковка
`WeiferichWitnesses.ww_zmod_nat_of_mod` с `Nat.cast_pow` (чтобы не звать
`simpa` на больших нат-степенях, где simp рискует уйти в глубокую рекурсию). -/
lemma zmod_pow_eq_of_nat_mod {n a e c : ℕ} (h : a ^ e % n = c) :
    (a : ZMod n) ^ e = (c : ZMod n) := by
  have h' : ((a ^ e : ℕ) : ZMod n) = ((c : ℕ) : ZMod n) :=
    WeiferichWitnesses.ww_zmod_nat_of_mod h
  rwa [Nat.cast_pow] at h'

/-- `a^e % n = c`, `c % n ≠ 1` ⟹ `(a : ZMod n)^e ≠ 1` (отрицания для
минимальности порядка). -/
lemma zmod_pow_ne_one_of_nat_mod {n a e c : ℕ} (hn : 1 < n) (hc : c % n ≠ 1)
    (h : a ^ e % n = c) : (a : ZMod n) ^ e ≠ 1 := by
  intro h1
  have h2 : ((a ^ e : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    have h3 : (a : ZMod n) ^ e = ((1 : ℕ) : ZMod n) := by simpa using h1
    rwa [← Nat.cast_pow] at h3
  have hm : a ^ e % n = 1 % n := (ZMod.natCast_eq_natCast_iff (a ^ e) 1 n).mp h2
  rw [Nat.mod_eq_of_lt hn] at hm
  rw [h] at hm
  exact hc (by rw [hm, Nat.mod_eq_of_lt hn])

-- ============================================================
-- §1. (§8) ПРЕДИКАТ ВИФЕРИХА + ВИТРИНЫ БАЗ 10 И 2
-- ============================================================

/-- Пара Вифериха (b, p): p² ∣ b^{p−1} − 1.
Края: p = 0 даёт модуль 0 (0 ∣ b^0−1 = 0 — истина), p = 1 — модуль 1
(истина); содержательно при p ≥ 2, b ≥ 1 (см. wieferich_of_le_one). -/
def Wieferich (b p : ℕ) : Prop := p ^ 2 ∣ b ^ (p - 1) - 1

/-- Крайние случаи: при p ≤ 1 предикат выполняется (p=0: 0 ∣ 0; p=1: 1 ∣ всё). -/
theorem wieferich_of_le_one {b p : ℕ} (hp : p ≤ 1) : Wieferich b p := by
  interval_cases p <;> simp [Wieferich]

/-- Лифтинг: `(b : ZMod (p·p))^{p−1} = 1` (при 1 ≤ b) влечёт `Wieferich b p`. -/
lemma wieferich_of_zmod {b p : ℕ} (hb : 1 ≤ b)
    (h : (b : ZMod (p * p)) ^ (p - 1) = 1) : Wieferich b p := by
  unfold Wieferich
  rw [show p ^ 2 = p * p by rw [pow_two]]
  exact ZsigLean.dvd_sub_of_pow_eq_one (p := p * p) (b := b) (e := p - 1) hb h

/-- Мост «делимость ⟷ ZMod»: при b ≥ 1
`Wieferich b p ⟺ (b : ZMod (p·p))^{p−1} = 1`. -/
theorem wieferich_iff_zmod {b p : ℕ} (hb : 1 ≤ b) :
    Wieferich b p ↔ (b : ZMod (p * p)) ^ (p - 1) = 1 := by
  constructor
  · intro hw
    unfold Wieferich at hw
    rw [pow_two] at hw
    exact ZsigLean.zmod_pow_eq_one_of_dvd_sub (p := p * p) (b := b) (e := p - 1)
      (ZsigLean.one_le_pow_of_one_le hb) hw
  · exact wieferich_of_zmod hb

-- ------------------------------------------------------------
-- База 10. p = 487: 10⁴⁸⁶ ≡ 1 (mod 487² = 237169) — витрина соседа
-- (weiferich_witnesses.lean, ww_487 / ww_487_sq / ww_487_nat); здесь только
-- переупаковка в предикат Wieferich (без дублирования доказательства).
-- ------------------------------------------------------------

/-- §8 (база 10): пара Вифериха p = 487: 487² = 237169 ∣ 10⁴⁸⁶ − 1. -/
theorem wieferich_10_487 : Wieferich 10 487 := by
  refine wieferich_of_zmod (by norm_num) ?_
  have h := WeiferichWitnesses.ww_487_sq
  rw [show (487 : ℕ) ^ 2 = 487 * 487 by norm_num] at h
  exact h

/-- §8 (база 10): тривиальная пара p = 3: 3² = 9 ∣ 10² − 1 (10² mod 9 = 1). -/
theorem wieferich_10_3 : Wieferich 10 3 := by
  refine wieferich_of_zmod (by norm_num) ?_
  have h := WeiferichWitnesses.ww_3_sq
  rw [show (3 : ℕ) ^ 2 = 3 * 3 by norm_num] at h
  exact h

-- ------------------------------------------------------------
-- База 2. p = 1093, 3511 — первые две пары Вифериха базы 2
-- (ww_1093_sq, ww_3511_sq соседа; здесь — предикат Wieferich).
-- ------------------------------------------------------------

/-- §8/§9 (база 2): первая пара Вифериха: 1093² = 1194649 ∣ 2¹⁰⁹² − 1. -/
theorem wieferich_2_1093 : Wieferich 2 1093 := by
  refine wieferich_of_zmod (by norm_num) ?_
  have h := WeiferichWitnesses.ww_1093_sq
  rw [show (1093 : ℕ) ^ 2 = 1093 * 1093 by norm_num] at h
  exact h

/-- §8/§9 (база 2): вторая пара Вифериха: 3511² = 12327121 ∣ 2³⁵¹⁰ − 1. -/
theorem wieferich_2_3511 : Wieferich 2 3511 := by
  refine wieferich_of_zmod (by norm_num) ?_
  have h := WeiferichWitnesses.ww_3511_sq
  rw [show (3511 : ℕ) ^ 2 = 3511 * 3511 by norm_num] at h
  exact h

-- ============================================================
-- §2. (§10) ИНТЕРФЕЙС q_p(b): (b^{p−1}−1)/p  И  q_p ≡ 0 ⟺ Виферих
-- ============================================================

/-- Частное Ферма q_p(b) = (b^{p−1} − 1)/p (нат-деление; при p ∣ b^{p−1}−1
деление точное — см. q_p_mul). -/
def q_p (b p : ℕ) : ℕ := (b ^ (p - 1) - 1) / p

/-- Согласование с Kaprekar.qP: это одно и то же определение (rfl). -/
theorem q_p_eq_qP (b p : ℕ) : q_p b p = Kaprekar.qP b p := rfl

/-- Точность деления: при p ∣ b^{p−1}−1 выполнено q_p(b)·p = b^{p−1}−1. -/
theorem q_p_mul {b p : ℕ} (hdvd : p ∣ b ^ (p - 1) - 1) :
    q_p b p * p = b ^ (p - 1) - 1 := by
  unfold q_p
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel' hdvd

/-- §10 ГЛАВНАЯ ТЕОРЕМА ИНТЕРФЕЙСА (мост к kaprekar_lean, Kaprekar.qP_wieferich_iff):
при p > 0 и p ∣ b^{p−1}−1
    q_p(b) ≡ 0 (mod p)  ⟺  p² ∣ b^{p−1}−1  (т.е. ¬ q_p ≡ 0 ⟺ НЕ Виферих).
Доказательство: q = q_p(b), p·q = b^{p−1}−1 (q_p_mul); q ≡ 0 (mod p) ⟺ p ∣ q;
p ∣ q ⟺ p² ∣ p·q (сокращение множителя p) ⟺ p² ∣ b^{p−1}−1. ∎
Гипотеза делимости нужна: при b = 6, p = 2 имеем q_2(6) = 5/2 = 2 ≡ 0 (mod 2),
но 4 ∤ 5 — без p ∣ … эквивалентность ложна. -/
theorem q_p_modEq_zero_iff_wieferich {b p : ℕ} (hp : 0 < p)
    (hdvd : p ∣ b ^ (p - 1) - 1) :
    q_p b p ≡ 0 [MOD p] ↔ Wieferich b p := by
  have hq : p * q_p b p = b ^ (p - 1) - 1 := by
    have h := q_p_mul hdvd
    rwa [Nat.mul_comm] at h
  calc q_p b p ≡ 0 [MOD p] ↔ p ∣ q_p b p := Nat.modEq_zero_iff_dvd
    _ ↔ p * p ∣ p * q_p b p := (Nat.mul_dvd_mul_iff_left hp).symm
    _ ↔ p * p ∣ b ^ (p - 1) - 1 := by rw [hq]
    _ ↔ p ^ 2 ∣ b ^ (p - 1) - 1 := by rw [pow_two]

/-- Витрина арифметики q_p: q_7(10) = (10⁶−1)/7 = 999999/7 = 142857. -/
theorem q_p_10_7 : q_p 10 7 = 142857 := by norm_num [q_p]

/-- Витрина арифметики q_p (Kaprekar, §II Т.5): q_3(2) = (2²−1)/3 = 1. -/
theorem q_p_2_3 : q_p 2 3 = 1 := by norm_num [q_p]

-- ============================================================
-- §3. (§16) WEAK WIEFERICH (q_p ≡ 1 mod p) + ВИТРИНЫ p = 7, 487, 3
-- ============================================================

/-- Слабое Вифериха в q_p-форме: q_p(b) ≡ 1 (mod p). Эквивалентно
b^{p−1} ≡ 1+p (mod p²) при p ∣ b^{p−1}−1 (weakWieferich_iff_modeq); это ровно
условие Kaprekar-характеризации (theorems.md §II Т.5, п. (8) kaprekar_lean). -/
def WeakWieferich (b p : ℕ) : Prop := q_p b p ≡ 1 [MOD p]

/-- §16 (форма ModEq): q_p-форма слабого Вифериха ⟺ b^{p−1} ≡ 1+p (mod p²).
Переиспользует Kaprekar.qP_wieferich_iff через q_p = qP. -/
theorem weakWieferich_iff_modeq {b p : ℕ} (hb : 1 < b) (hp : 1 < p)
    (hdvd : p ∣ b ^ (p - 1) - 1) :
    WeakWieferich b p ↔ b ^ (p - 1) ≡ 1 + p [MOD p ^ 2] := by
  unfold WeakWieferich
  rw [q_p_eq_qP]
  exact Kaprekar.qP_wieferich_iff b p hb hp hdvd

/-- §16 (форма ZMod): b^{p−1} ≡ 1+p [MOD p²] ⟺
(b : ZMod (p·p))^{p−1} = (1+p : ZMod (p·p)) — мост Nat.ModEq ⟷ ZMod
(то же, что kaprekar_wieferich_bridge.modEq_wieferich_iff_zmod;
здесь выведен заново, чтобы не зависеть от неоткомпилированного моста). -/
theorem weak_modeq_iff_zmod (b p : ℕ) :
    b ^ (p - 1) ≡ 1 + p [MOD p ^ 2] ↔
      (b : ZMod (p * p)) ^ (p - 1) = (1 + p : ZMod (p * p)) := by
  rw [show p ^ 2 = p * p by rw [pow_two]]
  calc
    b ^ (p - 1) ≡ 1 + p [MOD p * p] ↔
        ((b ^ (p - 1) : ℕ) : ZMod (p * p)) = ((1 + p : ℕ) : ZMod (p * p)) :=
      (ZMod.natCast_eq_natCast_iff (a := b ^ (p - 1)) (b := 1 + p) (c := p * p)).symm
    _ ↔ (b : ZMod (p * p)) ^ (p - 1) = (1 + p : ZMod (p * p)) := by
      rw [Nat.cast_pow]
      rw [show ((1 + p : ℕ) : ZMod (p * p)) = (1 + p : ZMod (p * p)) by simp]

/-- §16 (согласование с существующим ZsigLean.WeakWieferich): наша q_p-форма
совпадает с его ZMod-определением (при p ∣ b^{p−1}−1, 1 < b, 1 < p). -/
theorem weakWieferich_iff_zsigLean {b p : ℕ} (hb : 1 < b) (hp : 1 < p)
    (hdvd : p ∣ b ^ (p - 1) - 1) :
    WeakWieferich b p ↔ ZsigLean.WeakWieferich p b := by
  rw [weakWieferich_iff_modeq hb hp hdvd]
  exact weak_modeq_iff_zmod b p

-- ------------------------------------------------------------
-- ВИТРИНА p = 7, b = 10 (единственное слабое Вифериха базы 10 при p ≤ 233;
-- оно же — Kaprekar-простое: 142857² = 20408|122449).
-- ------------------------------------------------------------

/-- §16 (p = 7, b = 10): q_7 ≡ 142857 ≡ 1 (mod 7) — слабое Вифериха. -/
theorem weak_wieferich_10_7 : WeakWieferich 10 7 := by
  unfold WeakWieferich
  rw [q_p_10_7]
  decide

/-- §16, вторая форма: 10⁶ ≡ 1+7 = 8 (mod 7² = 49). -/
theorem weak_10_7_modeq : 10 ^ (7 - 1) ≡ 1 + 7 [MOD 7 ^ 2] := by
  norm_num

/-- §16, ZsigLean-облик витрины: WeakWieferich 7 10. -/
theorem weak_wieferich_zsigLean_7_10 : ZsigLean.WeakWieferich 7 10 :=
  (weakWieferich_iff_zsigLean (by norm_num) (by norm_num) (by norm_num)).mp
    weak_wieferich_10_7

-- ВНИМАНИЕ: kaprekar_lean.olean СТАРШЕ исходника (в нём нет §(6)–(8):
-- cyclic_eq_qP, C_dvd_iff_qP_one, kaprekar_iff_qP_one, witness_kaprekar_qP_142857),
-- поэтому мост собирается из ДОСТУПНЫХ в olean kaprekar_iff_wieferich и
-- qP_wieferich_iff (те же эквивалентности, что и kaprekar_iff_qP_one ∘ (6)).

/-- §10 ∘ §16 (мост к Kaprekar): 142857 — число Капрекара (база 10, T = 6) ⟺
WeakWieferich 10 7. Сборка: Kaprekar.kaprekar_iff_wieferich ∘ weakWieferich_iff_modeq. -/
theorem witness_kaprekar_iff_weak :
    Kaprekar.kaprekar 142857 10 6 ↔ WeakWieferich 10 7 := by
  have h1 := Kaprekar.kaprekar_iff_wieferich (b := 10) (P := 7) (C := 142857)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := (weakWieferich_iff_modeq (b := 10) (p := 7)
    (by norm_num) (by norm_num) (by norm_num)).symm
  exact h1.trans h2

/-- §16 (контраст): p = 7 — НЕ (сильное) Вифериха: 7² = 49 ∤ 10⁶−1
(10⁶ = 49·20408 + 8). Вместе с weak_wieferich_10_7: слабое ⇏ сильное. -/
theorem not_wieferich_10_7 : ¬ Wieferich 10 7 := by
  unfold Wieferich
  decide

-- ------------------------------------------------------------
-- ВИТРИНА p = 487, b = 10: сильное Вифериха (wieferich_10_487), поэтому
-- q_487 ≡ 0 (mod 487) — и НЕ слабое.
-- ------------------------------------------------------------

/-- §16: q_487(10) ≡ 0 (mod 487) — напрямую из §10: 487 ∣ 10⁴⁸⁶−1 (следует из
487² ∣ 10⁴⁸⁶−1), значит q_487 ≡ 0. -/theorem q_p_10_487_modEq_zero : q_p 10 487 ≡ 0 [MOD 487] := by
  have hw : (487 : ℕ) ^ 2 ∣ 10 ^ (487 - 1) - 1 := wieferich_10_487
  have hdvd : 487 ∣ 10 ^ (487 - 1) - 1 :=
    dvd_trans (by norm_num : (487 : ℕ) ∣ 487 ^ 2) hw
  exact (q_p_modEq_zero_iff_wieferich (by norm_num) hdvd).mpr wieferich_10_487

/-- §16 (контраст): p = 487 — НЕ слабое Вифериха (q_487 ≡ 0 ≠ 1 mod 487).
Вместе с wieferich_10_487: сильное ⇏ слабое. -/
theorem not_weak_wieferich_10_487 : ¬ WeakWieferich 10 487 := by
  intro hw
  unfold WeakWieferich at hw
  have h01 : (0 : ℕ) ≡ 1 [MOD 487] := q_p_10_487_modEq_zero.symm.trans hw
  exact (by decide : ¬ ((0 : ℕ) ≡ 1 [MOD 487])) h01

-- ------------------------------------------------------------
-- Тривиальная витрина p = 3, b = 2 (Kaprekar, §II Т.5: C = 1).
-- ------------------------------------------------------------

/-- §16 (p = 3, b = 2): q_3(2) = 1 ≡ 1 (mod 3) — слабое Вифериха. -/
theorem weak_wieferich_2_3 : WeakWieferich 2 3 := by
  unfold WeakWieferich
  rw [q_p_2_3]

/-- §16 (p = 3, b = 2), вторая форма: 2² ≡ 1+3 = 4 (mod 9). -/
theorem weak_2_3_modeq : 2 ^ (3 - 1) ≡ 1 + 3 [MOD 3 ^ 2] := by
  norm_num

-- ============================================================
-- §4. (§13) ЛИОН В ord-ФОРМЕ: ord_{p²}(b) = ord_p(b) (per(1/p²) = per(1/p))
-- ============================================================

/-- Критерий порядка по максимальным делителям: если x^n = 1 и для каждого
простого q ∣ n выполнено x^{n/q} ≠ 1, то ord(x) = n.
(Стандартный факт: собственный делитель d ∣ n лежит в n/q для некоторого
простого q ∣ n; доказательство «от противного» ниже конструктивно.) -/
lemma orderOf_eq_of_max {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → x ^ (n / q) ≠ 1) :
    orderOf x = n := by
  have hdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
  have hdk : orderOf x * (n / orderOf x) = n := Nat.mul_div_cancel' hdvd
  by_contra hne
  have hk2 : 2 ≤ n / orderOf x := by
    have hk0 : n / orderOf x ≠ 0 := by
      intro h0
      rw [h0, Nat.mul_zero] at hdk
      omega
    have hk1 : n / orderOf x ≠ 1 := by
      intro h1
      rw [h1, Nat.mul_one] at hdk
      exact hne hdk
    have hkpos : 0 < n / orderOf x := Nat.pos_of_ne_zero hk0
    exact lt_of_le_of_ne hkpos (Ne.symm hk1)
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by omega : n / orderOf x ≠ 1)
  have hq_dvd_n : q ∣ n := hqk.trans ⟨orderOf x, (Nat.div_mul_cancel hdvd).symm⟩
  have hnq : n / q = orderOf x * (n / orderOf x / q) := by
    refine Nat.mul_left_cancel (Nat.Prime.pos hq) ?_
    rw [Nat.mul_div_cancel' hq_dvd_n]
    calc n = orderOf x * (n / orderOf x) := hdk.symm
      _ = orderOf x * (q * (n / orderOf x / q)) := by rw [Nat.mul_div_cancel' hqk]
      _ = q * (orderOf x * (n / orderOf x / q)) := by ring
  have hxq : x ^ (n / q) = 1 := by
    rw [hnq, pow_mul, pow_orderOf_eq_one, one_pow]
  exact hmax q hq hq_dvd_n hxq

/-- §13 (Лион, ord-форма, случай τ ≥ 1): если ord_p(b) = n и b^n ≡ 1 (mod p²),
то ord_{p²}(b) = n — период 1/p² (в базе b) не растёт относительно 1/p.
Идея: (ZMod p²)ˣ → (ZMod p)ˣ уменьшает порядок (ord_p(b) ∣ ord_{p²}(b)),
а b^n ≡ 1 (mod p²) даёт ord_{p²}(b) ∣ n = ord_p(b); антисимметрия. ∎ -/
lemma orderOf_mul_self_eq_of_pow_eq_one {p b n : ℕ}
    (hord : orderOf (b : ZMod p) = n)
    (h : (b : ZMod (p * p)) ^ n = 1) :
    orderOf (b : ZMod (p * p)) = n := by
  have hdvd : orderOf (b : ZMod (p * p)) ∣ n := orderOf_dvd_of_pow_eq_one h
  have hred : (b : ZMod p) ^ orderOf (b : ZMod (p * p)) = 1 := by
    have hbase : (ZMod.castHom (dvd_mul_right p p) (ZMod p)) (b : ZMod (p * p)) =
        (b : ZMod p) := by
      simp
    have hcast := congrArg (ZMod.castHom (dvd_mul_right p p) (ZMod p))
      (pow_orderOf_eq_one (b : ZMod (p * p)))
    rw [map_pow, map_one, hbase] at hcast
    exact hcast
  have hdvd2 : orderOf (b : ZMod p) ∣ orderOf (b : ZMod (p * p)) :=
    orderOf_dvd_of_pow_eq_one hred
  rw [hord] at hdvd2
  exact (Nat.dvd_antisymm hdvd2 hdvd).symm

/-- §13 (следствие): при ord_p(b) = p−1 (full reptend) и Виферихе (p² ∣ b^{p−1}−1)
порядок mod p² равен порядку mod p. -/
theorem orderOf_sq_eq_of_wieferich {b p : ℕ} (hb : 1 ≤ b)
    (hord : orderOf (b : ZMod p) = p - 1) (hw : Wieferich b p) :
    orderOf (b : ZMod (p * p)) = p - 1 :=
  orderOf_mul_self_eq_of_pow_eq_one hord ((wieferich_iff_zmod hb).mp hw)

-- ------------------------------------------------------------
-- ВИТРИНА p = 487, b = 10 (full reptend: ord = p−1 = 486; Виферих базы 10).
-- 486 = 2·3⁵: минимальность — 10²⁴³ ≡ −1 и 10¹⁶² ≡ 232 (mod 487).
-- ------------------------------------------------------------

/-- §13: ord_487(10) = 486 = 487−1 (10 — первообразный корень mod 487). -/
theorem ord_10_487 : orderOf (10 : ZMod 487) = 486 := by
  refine orderOf_eq_of_max (by norm_num) ?_ ?_
  · have h : 10 ^ 486 % 487 = 1 := by norm_num
    simpa using zmod_pow_eq_of_nat_mod (n := 487) (a := 10) (e := 486) (c := 1) h
  · intro q hq hqdvd
    have hq23 : q = 2 ∨ q = 3 := by
      have hfac : (486 : ℕ) = 2 * 3 ^ 5 := by norm_num
      rw [hfac] at hqdvd
      rcases hq.dvd_mul.mp hqdvd with h | h
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h with h1 | h2
        · have := hq.two_le
          omega
        · exact Or.inl h2
      · have h3dvd : q ∣ 3 := hq.dvd_of_dvd_pow h
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3dvd with h1 | h2
        · have := hq.two_le
          omega
        · exact Or.inr h2
    rcases hq23 with rfl | rfl
    · exact zmod_pow_ne_one_of_nat_mod (n := 487) (a := 10) (e := 486 / 2) (c := 486)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_nat_mod (n := 487) (a := 10) (e := 486 / 3) (c := 232)
        (by norm_num) (by norm_num) (by norm_num)

/-- §13 (Lyons, p = 487): ord_{487²}(10) = ord_{487}(10) = 486, т.е.
per(1/487²) = per(1/487) = 486 в базе 10 (487 — пара Вифериха базы 10). -/
theorem ord_10_487_sq : orderOf (10 : ZMod (487 * 487)) = 486 :=
  orderOf_sq_eq_of_wieferich (by norm_num) ord_10_487 wieferich_10_487

-- ------------------------------------------------------------
-- ВИТРИНА p = 1093, b = 2. ВНИМАНИЕ: 2 — НЕ первообразный корень mod 1093
-- (утверждение задания «ord_1093(2) = 1092 по примитивности» ЛОЖНО):
--   ord_1093(2) = 364 = 4·7·13,  1092 = 3·364.
-- Минимальность 364: 364 = 2²·7·13, максимальные делители 182, 52, 28;
-- 2¹⁸² ≡ −1, 2⁵² ≡ 27, 2²⁸ ≡ 121 (mod 1093); 2³⁶⁴ ≡ 1 (mod 1093).
-- ------------------------------------------------------------

/-- §13: ord_1093(2) = 364 (не 1092! 2 не примитивен mod 1093). -/
theorem ord_2_1093 : orderOf (2 : ZMod 1093) = 364 := by
  refine orderOf_eq_of_max (by norm_num) ?_ ?_
  · have h : 2 ^ 364 % 1093 = 1 := by norm_num
    simpa using zmod_pow_eq_of_nat_mod (n := 1093) (a := 2) (e := 364) (c := 1) h
  · intro q hq hqdvd
    have hqmem : q = 2 ∨ q = 7 ∨ q = 13 := by
      have hfac : (364 : ℕ) = 2 ^ 2 * 7 * 13 := by norm_num
      rw [hfac] at hqdvd
      rcases hq.dvd_mul.mp hqdvd with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · have h2dvd : q ∣ 2 := hq.dvd_of_dvd_pow h
          rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2dvd with h1 | h2
          · have := hq.two_le
            omega
          · exact Or.inl h2
        · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h with h1 | h7
          · have := hq.two_le
            omega
          · exact Or.inr (Or.inl h7)
      · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h with h1 | h13
        · have := hq.two_le
          omega
        · exact Or.inr (Or.inr h13)
    rcases hqmem with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_nat_mod (n := 1093) (a := 2) (e := 364 / 2) (c := 1092)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_nat_mod (n := 1093) (a := 2) (e := 364 / 7) (c := 27)
        (by norm_num) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one_of_nat_mod (n := 1093) (a := 2) (e := 364 / 13) (c := 121)
        (by norm_num) (by norm_num) (by norm_num)

/-- §13 (Lyons, p = 1093): ord_{1093²}(2) = ord_{1093}(2) = 364, т.е.
per(1/1093²) = per(1/1093) = 364 в базе 2 (1093 — первая пара Вифериха базы 2;
2³⁶⁴ ≡ 1 (mod 1093²), cр. ww_1093: 2¹⁰⁹² = (2³⁶⁴)³ ≡ 1). -/
theorem ord_2_1093_sq : orderOf (2 : ZMod (1093 * 1093)) = 364 := by
  refine orderOf_mul_self_eq_of_pow_eq_one (p := 1093) (b := 2) (n := 364) ord_2_1093 ?_
  have h : 2 ^ 364 % (1093 * 1093) = 1 := by norm_num
  simpa using zmod_pow_eq_of_nat_mod (n := 1093 * 1093) (a := 2) (e := 364) (c := 1) h

-- ============================================================
-- §5. (§8, дополнительно) БАЗА 10, p = 56598313 — третья пара Вифериха:
--     10^{56598312} ≡ 1 (mod 56598313²),  N = 56598313² = 3203369034445969.
--     Показатель: 56598312 = 2³ + 2⁵ + 2⁸ + 2⁹ + 2¹⁰ + 2¹¹ + 2¹² + 2¹⁵ +
--     2¹⁶ + 2¹⁷ + 2¹⁸ + 2¹⁹ + 2²⁰ + 2²² + 2²⁴ + 2²⁵.
--     Лестница квадратов 10^{2^k} mod N (k ≤ 25) — без native_decide.
-- ============================================================

theorem w10_56598313_pow2 : (10 : ZMod 3203369034445969) ^ 2 = 100 := by norm_num
theorem w10_56598313_pow4 : (10 : ZMod 3203369034445969) ^ 4 = 10000 := by norm_num
theorem w10_56598313_pow8 : (10 : ZMod 3203369034445969) ^ 8 = 100000000 := by
  norm_num

/-- 10^(2^4): 10¹⁶ = (10⁸)² ≡ 389892896662093 (mod N). -/
theorem w10_56598313_pow16 :
    (10 : ZMod 3203369034445969) ^ 16 = 389892896662093 := by
  calc (10 : ZMod 3203369034445969) ^ 16
      = ((10 : ZMod 3203369034445969) ^ 8) ^ 2 := by rw [← pow_mul]
    _ = (100000000 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow8]
    _ = 389892896662093 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow32 :
    (10 : ZMod 3203369034445969) ^ 32 = 288051069132563 := by
  calc (10 : ZMod 3203369034445969) ^ 32
      = ((10 : ZMod 3203369034445969) ^ 16) ^ 2 := by rw [← pow_mul]
    _ = (389892896662093 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow16]
    _ = 288051069132563 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow64 :
    (10 : ZMod 3203369034445969) ^ 64 = 649878504199654 := by
  calc (10 : ZMod 3203369034445969) ^ 64
      = ((10 : ZMod 3203369034445969) ^ 32) ^ 2 := by rw [← pow_mul]
    _ = (288051069132563 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow32]
    _ = 649878504199654 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow128 :
    (10 : ZMod 3203369034445969) ^ 128 = 1852174154010397 := by
  calc (10 : ZMod 3203369034445969) ^ 128
      = ((10 : ZMod 3203369034445969) ^ 64) ^ 2 := by rw [← pow_mul]
    _ = (649878504199654 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow64]
    _ = 1852174154010397 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow256 :
    (10 : ZMod 3203369034445969) ^ 256 = 2479347198630106 := by
  calc (10 : ZMod 3203369034445969) ^ 256
      = ((10 : ZMod 3203369034445969) ^ 128) ^ 2 := by rw [← pow_mul]
    _ = (1852174154010397 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow128]
    _ = 2479347198630106 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow512 :
    (10 : ZMod 3203369034445969) ^ 512 = 1403076840594571 := by
  calc (10 : ZMod 3203369034445969) ^ 512
      = ((10 : ZMod 3203369034445969) ^ 256) ^ 2 := by rw [← pow_mul]
    _ = (2479347198630106 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow256]
    _ = 1403076840594571 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow1024 :
    (10 : ZMod 3203369034445969) ^ 1024 = 2810612614324374 := by
  calc (10 : ZMod 3203369034445969) ^ 1024
      = ((10 : ZMod 3203369034445969) ^ 512) ^ 2 := by rw [← pow_mul]
    _ = (1403076840594571 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow512]
    _ = 2810612614324374 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow2048 :
    (10 : ZMod 3203369034445969) ^ 2048 = 1165983823776690 := by
  calc (10 : ZMod 3203369034445969) ^ 2048
      = ((10 : ZMod 3203369034445969) ^ 1024) ^ 2 := by rw [← pow_mul]
    _ = (2810612614324374 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow1024]
    _ = 1165983823776690 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow4096 :
    (10 : ZMod 3203369034445969) ^ 4096 = 151158390107453 := by
  calc (10 : ZMod 3203369034445969) ^ 4096
      = ((10 : ZMod 3203369034445969) ^ 2048) ^ 2 := by rw [← pow_mul]
    _ = (1165983823776690 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow2048]
    _ = 151158390107453 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow8192 :
    (10 : ZMod 3203369034445969) ^ 8192 = 888884730698901 := by
  calc (10 : ZMod 3203369034445969) ^ 8192
      = ((10 : ZMod 3203369034445969) ^ 4096) ^ 2 := by rw [← pow_mul]
    _ = (151158390107453 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow4096]
    _ = 888884730698901 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow16384 :
    (10 : ZMod 3203369034445969) ^ 16384 = 2114839946185669 := by
  calc (10 : ZMod 3203369034445969) ^ 16384
      = ((10 : ZMod 3203369034445969) ^ 8192) ^ 2 := by rw [← pow_mul]
    _ = (888884730698901 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow8192]
    _ = 2114839946185669 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow32768 :
    (10 : ZMod 3203369034445969) ^ 32768 = 2881478953687536 := by
  calc (10 : ZMod 3203369034445969) ^ 32768
      = ((10 : ZMod 3203369034445969) ^ 16384) ^ 2 := by rw [← pow_mul]
    _ = (2114839946185669 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow16384]
    _ = 2881478953687536 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow65536 :
    (10 : ZMod 3203369034445969) ^ 65536 = 978326520766444 := by
  calc (10 : ZMod 3203369034445969) ^ 65536
      = ((10 : ZMod 3203369034445969) ^ 32768) ^ 2 := by rw [← pow_mul]
    _ = (2881478953687536 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow32768]
    _ = 978326520766444 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow131072 :
    (10 : ZMod 3203369034445969) ^ 131072 = 1925965190366855 := by
  calc (10 : ZMod 3203369034445969) ^ 131072
      = ((10 : ZMod 3203369034445969) ^ 65536) ^ 2 := by rw [← pow_mul]
    _ = (978326520766444 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow65536]
    _ = 1925965190366855 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow262144 :
    (10 : ZMod 3203369034445969) ^ 262144 = 215900126004124 := by
  calc (10 : ZMod 3203369034445969) ^ 262144
      = ((10 : ZMod 3203369034445969) ^ 131072) ^ 2 := by rw [← pow_mul]
    _ = (1925965190366855 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow131072]
    _ = 215900126004124 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow524288 :
    (10 : ZMod 3203369034445969) ^ 524288 = 1373423106411907 := by
  calc (10 : ZMod 3203369034445969) ^ 524288
      = ((10 : ZMod 3203369034445969) ^ 262144) ^ 2 := by rw [← pow_mul]
    _ = (215900126004124 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow262144]
    _ = 1373423106411907 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow1048576 :
    (10 : ZMod 3203369034445969) ^ 1048576 = 1664084063977815 := by
  calc (10 : ZMod 3203369034445969) ^ 1048576
      = ((10 : ZMod 3203369034445969) ^ 524288) ^ 2 := by rw [← pow_mul]
    _ = (1373423106411907 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow524288]
    _ = 1664084063977815 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow2097152 :
    (10 : ZMod 3203369034445969) ^ 2097152 = 1102809673396470 := by
  calc (10 : ZMod 3203369034445969) ^ 2097152
      = ((10 : ZMod 3203369034445969) ^ 1048576) ^ 2 := by rw [← pow_mul]
    _ = (1664084063977815 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow1048576]
    _ = 1102809673396470 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow4194304 :
    (10 : ZMod 3203369034445969) ^ 4194304 = 790567047927601 := by
  calc (10 : ZMod 3203369034445969) ^ 4194304
      = ((10 : ZMod 3203369034445969) ^ 2097152) ^ 2 := by rw [← pow_mul]
    _ = (1102809673396470 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow2097152]
    _ = 790567047927601 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow8388608 :
    (10 : ZMod 3203369034445969) ^ 8388608 = 2532571012608870 := by
  calc (10 : ZMod 3203369034445969) ^ 8388608
      = ((10 : ZMod 3203369034445969) ^ 4194304) ^ 2 := by rw [← pow_mul]
    _ = (790567047927601 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow4194304]
    _ = 2532571012608870 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow16777216 :
    (10 : ZMod 3203369034445969) ^ 16777216 = 1377741462269295 := by
  calc (10 : ZMod 3203369034445969) ^ 16777216
      = ((10 : ZMod 3203369034445969) ^ 8388608) ^ 2 := by rw [← pow_mul]
    _ = (2532571012608870 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow8388608]
    _ = 1377741462269295 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

theorem w10_56598313_pow33554432 :
    (10 : ZMod 3203369034445969) ^ 33554432 = 1676366240425541 := by
  calc (10 : ZMod 3203369034445969) ^ 33554432
      = ((10 : ZMod 3203369034445969) ^ 16777216) ^ 2 := by rw [← pow_mul]
    _ = (1377741462269295 : ZMod 3203369034445969) ^ 2 := by rw [w10_56598313_pow16777216]
    _ = 1676366240425541 := WeiferichWitnesses.ww_zmod_sq_of_mod (by norm_num)

/-- Сборка показателя: 10^{56598312} ≡ 1 (mod 56598313²).
56598312 = 8 + 32 + 256 + 512 + 1024 + 2048 + 4096 + 32768 + 65536 + 131072 +
262144 + 524288 + 1048576 + 4194304 + 16777216 + 33554432. -/
theorem w10_56598313_exp : (10 : ZMod 3203369034445969) ^ 56598312 = 1 := by
  calc (10 : ZMod 3203369034445969) ^ 56598312
      = (10 : ZMod 3203369034445969) ^ 8 * (10 : ZMod 3203369034445969) ^ 32 *
          (10 : ZMod 3203369034445969) ^ 256 * (10 : ZMod 3203369034445969) ^ 512 *
          (10 : ZMod 3203369034445969) ^ 1024 * (10 : ZMod 3203369034445969) ^ 2048 *
          (10 : ZMod 3203369034445969) ^ 4096 * (10 : ZMod 3203369034445969) ^ 32768 *
          (10 : ZMod 3203369034445969) ^ 65536 * (10 : ZMod 3203369034445969) ^ 131072 *
          (10 : ZMod 3203369034445969) ^ 262144 * (10 : ZMod 3203369034445969) ^ 524288 *
          (10 : ZMod 3203369034445969) ^ 1048576 * (10 : ZMod 3203369034445969) ^ 4194304 *
          (10 : ZMod 3203369034445969) ^ 16777216 * (10 : ZMod 3203369034445969) ^ 33554432 := by
          rw [show (56598312 : ℕ) = 8 + 32 + 256 + 512 + 1024 + 2048 + 4096 + 32768 +
                65536 + 131072 + 262144 + 524288 + 1048576 + 4194304 + 16777216 +
                33554432 by norm_num,
            pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
            pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    _ = (100000000 : ZMod 3203369034445969) * (288051069132563 : ZMod 3203369034445969) *
          (2479347198630106 : ZMod 3203369034445969) * (1403076840594571 : ZMod 3203369034445969) *
          (2810612614324374 : ZMod 3203369034445969) * (1165983823776690 : ZMod 3203369034445969) *
          (151158390107453 : ZMod 3203369034445969) * (2881478953687536 : ZMod 3203369034445969) *
          (978326520766444 : ZMod 3203369034445969) * (1925965190366855 : ZMod 3203369034445969) *
          (215900126004124 : ZMod 3203369034445969) * (1373423106411907 : ZMod 3203369034445969) *
          (1664084063977815 : ZMod 3203369034445969) * (790567047927601 : ZMod 3203369034445969) *
          (1377741462269295 : ZMod 3203369034445969) * (1676366240425541 : ZMod 3203369034445969) := by
          rw [w10_56598313_pow8, w10_56598313_pow32, w10_56598313_pow256,
              w10_56598313_pow512, w10_56598313_pow1024, w10_56598313_pow2048,
              w10_56598313_pow4096, w10_56598313_pow32768, w10_56598313_pow65536,
              w10_56598313_pow131072, w10_56598313_pow262144, w10_56598313_pow524288,
              w10_56598313_pow1048576, w10_56598313_pow4194304,
              w10_56598313_pow16777216, w10_56598313_pow33554432]
    _ = ((100000000 * 288051069132563 * 2479347198630106 * 1403076840594571 *
          2810612614324374 * 1165983823776690 * 151158390107453 * 2881478953687536 *
          978326520766444 * 1925965190366855 * 215900126004124 * 1373423106411907 *
          1664084063977815 * 790567047927601 * 1377741462269295 * 1676366240425541
          : ℕ) : ZMod 3203369034445969) := by
          push_cast
          ring
    _ = 1 := WeiferichWitnesses.ww_zmod_nat_of_mod (by norm_num)

/-- §8 (база 10, третья пара): 10^{56598312} ≡ 1 (mod 56598313²) — предикат
Wieferich. Kernel-clean (без native_decide): лестница квадратов + norm_num. -/
theorem wieferich_10_56598313 : Wieferich 10 56598313 := by
  refine wieferich_of_zmod (by norm_num) ?_
  rw [show (56598313 : ℕ) * 56598313 = 3203369034445969 by norm_num,
      show 56598313 - 1 = 56598312 by norm_num]
  exact w10_56598313_exp

-- ============================================================
-- §6. ГРАНИЦЫ (честные заметки; это не TODO-заглушки Lean)
-- ============================================================
--  • Общая теорема Лиона (Lyons 2005, Th. 1.18) per(1/p^k) =
--    ℓ·p^{max(0, k−τ)}, τ = v_p(b^{p−1}−1), ℓ = per(1/p), НЕ формализована:
--    нужны p-адический показатель τ и теория периода позиционного разложения.
--    Здесь закрыт ровно случай k = 2 при τ ≥ 1 (§4: ord_{p²}(b) = ord_p(b));
--    для витрин 487/1093 это и есть «per(1/p²) = per(1/p)».
--  • Тождество per(1/n) = ord_n(b) («период = порядок») — стандартный факт,
--    но его формализация требует машинерии цифр/периодических разложений;
--    в §4 орд-равенства используются прямо как носители периода.
--  • §8: витрины базы 10 закрыты для p = 3, 487 (переупаковка соседа
--    weiferich_witnesses) и p = 56598313 (§5, kernel-clean). Аналогично база 2
--    (1093, 3511). Остальные пары WEIF-2 (b = 5, 19, 23, 25 при p ~ 10⁷)
--    вне §8 (там только база 10) и в файл не входят.
--  • §13: минимальность ord_{487}(10) = 486 и ord_{1093}(2) = 364 доказана
--    через orderOf_eq_of_max (проверяются только максимальные делители);
--    ошибка задания «ord_1093(2) = 1092 (примитивность 2 mod 1093)»
--    исправлена: 2 не примитивен mod 1093, ord = 364 = (p−1)/3.

end WieferichKaprekar
