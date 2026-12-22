import x_alt_master_all
import x_alt_master_cn
import witness_hminus2

/-!
# dft3_base2.lean — DFT-3 на базе b = 2: X_{T/2}(n/P) = −3·(n/p)·h₋(p)

Специализация machine-checked мастер-теоремы XAltMasterAll.xam_all
(x_alt_master_all.lean) на базу b = 2. Исходная формулировка (для
произвольного первообразного корня b):

    xam_all (p b n) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
        (hcop : Nat.Coprime b p) (hcopn : Nat.Coprime n p)
        (hord : orderOf (b : ZMod p) = p - 1) :
        XAltNumerator.xn_X p b n
          = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p

При b = 2: (b : ℤ) + 1 = 3, а условие hcop : Nat.Coprime 2 p выполняется
автоматически для простого p ≥ 7 (2 ⊥ p ⟺ p нечётно — лемма two_coprime),
поэтому оно снято. Итог (dft3_base2 — та же сигнатура, что у xam_all, с
b := 2, и без hcop):

    X_{T/2}(n/P) = −3·(n/p)·h₋(p)   для p ≡ 3 (mod 4), p ≥ 7,
                                      2 — первообразный корень mod p,

где X_{T/2}(n/P) = XAltNumerator.xn_X p 2 n = Σ_{i<p−1} (−1)^i·d_i —
знакопеременная сумма цифр полного периода дроби n/P в ДВОИЧНОЙ записи
(d_i = ⌊2·r_i/p⌋, r_i = (n·2^i) mod p), (n/p) — символ Лежандра,
h₋(p) = XAltHminus.hminus p — сумма Дирихле (= число классов ℚ(√−p) по
формуле Дирихле). Для n = 1 (dft3_base2_one): X_{T/2}(1/P) = −3·h₋(p),
что численно совпадает с −3·h(−p) из статьи 3 «Binary cyclic numbers».

Численные свидетели (прямое вычисление по определению + значения h₋ из
существующих свидетелей проекта):
  p = 11: X(1/11) = −3  (h₋(11) = 1,  XAltMasterCN.hminus11_eq_one);
  p = 19: X(1/19) = −3  (h₋(19) = 1,  XAltMasterCN.hminus19_eq_one);
  p = 59: X(1/59) = −9  (h₋(59) = 3,  WitnessHminus2.wh2_hminus59).
Все три — нечётные простые ≡ 3 (mod 4), для которых 2 — первообразный
корень (hord2_11 = XAltMasterCN.hord11, hord2_19, hord2_59).

Правило имён: только ПОЛНЫЕ имена. БЕЗ sorry/axiom/native_decide/unsafe.
-/

noncomputable section

open scoped BigOperators

namespace Dft3Base2

-- ============================================================
-- §1. Условие b ⊥ p при b = 2 выполняется автоматически
-- ============================================================

/-- 2 ⊥ p для простого p ≥ 7: p ≠ 2, т.е. p нечётно (Prime.odd_of_ne_two),
а Nat.Coprime 2 p ⟺ Odd p (Nat.coprime_two_left). Так при специализации
xam_all на b = 2 снимается гипотеза hcop : Nat.Coprime b p. -/
lemma two_coprime (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : Nat.Coprime 2 p := by
  rw [Nat.coprime_two_left]
  exact (Fact.out : p.Prime).odd_of_ne_two (by omega)

-- ============================================================
-- §2. ГЛАВНАЯ ТЕОРЕМА: специализация xam_all на b = 2
-- ============================================================

/-- DFT-3 при b = 2 (сигнатура xam_all с b := 2; hcop : 2 ⊥ p снят как
автоматический): p простое, p ≡ 3 (mod 4), p ≥ 7, n ⊥ p, 2 — первообразный
корень mod p (orderOf (2 : ZMod p) = p−1). Тогда

    X_{T/2}(n/P) = −3·(n/p)·h₋(p).

Доказательство: XAltMasterAll.xam_all (p, b = 2, n) ⟹ правая часть
−(n/p)·((2:ℤ)+1)·h₋(p) = −3·(n/p)·h₋(p). -/
theorem dft3_base2 (p n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcopn : Nat.Coprime n p) (hord : orderOf (2 : ZMod p) = p - 1) :
    XAltNumerator.xn_X p 2 n
      = -(legendreSym p (n : ℤ)) * 3 * XAltHminus.hminus p := by
  have hX := XAltMasterAll.xam_all (p := p) (b := 2) (n := n)
    hp7 hp4 (two_coprime p hp7) hcopn hord
  calc
    XAltNumerator.xn_X p 2 n
        = -(legendreSym p (n : ℤ)) * (((2 : ℕ) : ℤ) + 1)
            * XAltHminus.hminus p := hX
    _ = -(legendreSym p (n : ℤ)) * 3 * XAltHminus.hminus p := by norm_num

/-- Полная версия (без условия n ⊥ p): специализация xam_all_full на b = 2.
Для p ∣ n обе стороны равны 0 (цифры периода n/P нулевые, (n/p) = 0). -/
theorem dft3_base2_full (p n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    XAltNumerator.xn_X p 2 n
      = -(legendreSym p (n : ℤ)) * 3 * XAltHminus.hminus p := by
  have hX := XAltMasterAll.xam_all_full (p := p) (b := 2) (n := n)
    hp7 hp4 (two_coprime p hp7) hord
  calc
    XAltNumerator.xn_X p 2 n
        = -(legendreSym p (n : ℤ)) * (((2 : ℕ) : ℤ) + 1)
            * XAltHminus.hminus p := hX
    _ = -(legendreSym p (n : ℤ)) * 3 * XAltHminus.hminus p := by norm_num

/-- Вариант для n = 1 («X = −3·h₋(p)»): символ Лежандра (1/p) = 1, поэтому

    X_{T/2}(1/P) = −3·h₋(p).

Численно −3·h₋(p) = −3·h(−p) (статья 3 «Binary cyclic numbers»). -/
theorem dft3_base2_one (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    XAltNumerator.xn_X p 2 1 = -3 * XAltHminus.hminus p := by
  have h := dft3_base2_full p 1 hp7 hp4 hord
  rw [h]
  simp

-- ============================================================
-- §3. ПЕРВООБРАЗНЫЕ КОРНИ b = 2 ДЛЯ p = 11, 19, 59
-- ============================================================

/-- 2 — первообразный корень по модулю 19: 2¹⁸ = 1, а 2^d ≠ 1 (mod 19) для
всех собственных делителей d | 18 (d = 1, 2, 3, 6, 9). -/
lemma hord2_19 : orderOf (2 : ZMod 19) = 18 := by
  refine XAltMasterCN.orderOf_zmod_eq_of_pow (p := 19) (b := 2) (N := 18)
    (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- 2 — первообразный корень по модулю 59: 2⁵⁸ = 1 (58 = 2·29), а 2^d ≠ 1
(mod 59) для всех собственных делителей d | 58 (d = 1, 2, 29). -/
lemma hord2_59 : orderOf (2 : ZMod 59) = 58 := by
  refine XAltMasterCN.orderOf_zmod_eq_of_pow (p := 59) (b := 2) (N := 58)
    (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 29 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

-- ============================================================
-- §4. ЧИСЛЕННЫЕ СВИДЕТЕЛИ: X(1/p) при b = 2 (прямое вычисление)
-- ============================================================

/-- X(1/11) в базе 2: период 1/11 = 0.(0001011101)₂ (T = 10), знакопеременная
сумма цифр X = −3 (прямое вычисление по определению xn_X). -/
theorem witness_X11 : XAltNumerator.xn_X 11 2 1 = -3 := by
  norm_num [XAltNumerator.xn_X, XAltNumerator.xn_d, XAltNumerator.xn_r,
    XAltNumerator.xn_sgn]

/-- X(1/19) в базе 2: T = 18, X = −3 (прямое вычисление). -/
theorem witness_X19 : XAltNumerator.xn_X 19 2 1 = -3 := by
  norm_num [XAltNumerator.xn_X, XAltNumerator.xn_d, XAltNumerator.xn_r,
    XAltNumerator.xn_sgn]

/-- X(1/59) в базе 2: T = 58, X = −9 (прямое вычисление). -/
theorem witness_X59 : XAltNumerator.xn_X 59 2 1 = -9 := by
  norm_num [XAltNumerator.xn_X, XAltNumerator.xn_d, XAltNumerator.xn_r,
    XAltNumerator.xn_sgn]

/-- h₋(59) = 3: мост к численному свидетелю WitnessHminus2.wh2_hminus59
(определения h₋ в XAltHminus и WitnessHminus2 дефиниционно совпадают — rfl). -/
theorem hminus59_eq_three : XAltHminus.hminus 59 = 3 := by
  have hbr : XAltHminus.hminus 59 = WitnessHminus2.wh2_hminus 59 := rfl
  rw [hbr, WitnessHminus2.wh2_hminus59]

-- ============================================================
-- §5. ИНСТАНСЫ МАСТЕР-ТЕОРЕМЫ: значения −3·h₋(p) для p = 11, 19, 59
-- ============================================================

/-- p = 11, b = 2, n = 1: dft3_base2 даёт X = −(1/11)·3·h₋(11) = −3
(h₋(11) = 1 — XAltMasterCN.hminus11_eq_one; ср. witness_X11). -/
theorem dft3_base2_p11 : XAltNumerator.xn_X 11 2 1 = -3 := by
  have h := dft3_base2 (p := 11) (n := 1)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcopn := by norm_num)
    (hord := XAltMasterCN.hord11)
  rw [h]
  simp [XAltMasterCN.hminus11_eq_one]

/-- p = 19, b = 2, n = 1: X = −(1/19)·3·h₋(19) = −3 (h₋(19) = 1 —
XAltMasterCN.hminus19_eq_one; ср. witness_X19). -/
theorem dft3_base2_p19 : XAltNumerator.xn_X 19 2 1 = -3 := by
  have h := dft3_base2 (p := 19) (n := 1)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcopn := by norm_num)
    (hord := hord2_19)
  rw [h]
  simp [XAltMasterCN.hminus19_eq_one]

/-- p = 59, b = 2, n = 1: X = −(1/59)·3·h₋(59) = −9 (h₋(59) = 3 —
hminus59_eq_three; ср. witness_X59). -/
theorem dft3_base2_p59 : XAltNumerator.xn_X 59 2 1 = -9 := by
  have h := dft3_base2 (p := 59) (n := 1)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcopn := by norm_num)
    (hord := hord2_59)
  rw [h]
  simp [hminus59_eq_three]

-- ============================================================
-- §6. СВЯЗКА С ЧИСЛОМ КЛАССОВ: X = −3·h(−p) для p = 11, 19
-- ============================================================

/-- p = 11, b = 2: X_{T/2}(n/11) = −3·(n/11)·classNumber K11 (K11 =
ℚ[X]/(X²−X+3) ≅ ℚ(√−11), classNumber K11 = 1 безусловно, WitnessMore).
Сборка: dft3_base2 → hminus11_eq_one → WitnessMore.K11.witness11_classNumber_one. -/
theorem dft3_base2_cn11 (n : ℕ) (hcopn : Nat.Coprime n 11) :
    XAltNumerator.xn_X 11 2 n
      = -(legendreSym 11 (n : ℤ)) * 3
          * (NumberField.classNumber (WitnessMore.K11.K11) : ℤ) := by
  have h := dft3_base2 (p := 11) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) hcopn (hord := XAltMasterCN.hord11)
  calc
    XAltNumerator.xn_X 11 2 n
        = -(legendreSym 11 (n : ℤ)) * 3 * XAltHminus.hminus 11 := h
    _ = -(legendreSym 11 (n : ℤ)) * 3 * 1 := by rw [XAltMasterCN.hminus11_eq_one]
    _ = -(legendreSym 11 (n : ℤ)) * 3
          * (NumberField.classNumber (WitnessMore.K11.K11) : ℤ) := by
      rw [WitnessMore.K11.witness11_classNumber_one]
      norm_num

/-- p = 19, b = 2: X_{T/2}(n/19) = −3·(n/19)·classNumber K19 (K19 =
ℚ[X]/(X²−X+5) ≅ ℚ(√−19), classNumber K19 = 1 безусловно, WitnessP19).
Сборка: dft3_base2 → hminus19_eq_one → WitnessP19.witness19_classNumber_one. -/
theorem dft3_base2_cn19 (n : ℕ) (hcopn : Nat.Coprime n 19) :
    XAltNumerator.xn_X 19 2 n
      = -(legendreSym 19 (n : ℤ)) * 3
          * (NumberField.classNumber (WitnessP19.K19) : ℤ) := by
  have h := dft3_base2 (p := 19) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) hcopn (hord := hord2_19)
  calc
    XAltNumerator.xn_X 19 2 n
        = -(legendreSym 19 (n : ℤ)) * 3 * XAltHminus.hminus 19 := h
    _ = -(legendreSym 19 (n : ℤ)) * 3 * 1 := by rw [XAltMasterCN.hminus19_eq_one]
    _ = -(legendreSym 19 (n : ℤ)) * 3
          * (NumberField.classNumber (WitnessP19.K19) : ℤ) := by
      rw [WitnessP19.witness19_classNumber_one]
      norm_num

-- ЗАМЕТКА: для p = 59 безусловного classNumber-свидетеля в проекте нет —
-- есть только h₋(59) = 3 (WitnessHminus2.wh2_hminus59); связка с classNumber
-- K59 = 3 остаётся на будущее (аналог param_final.hminus_eq_classNumber_param).

end Dft3Base2
