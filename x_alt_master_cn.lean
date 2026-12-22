import x_alt_master
import witness_hminus
import witness_p7
import witness_p19
import witness_more
import p23_final_assemble

/-!
# x_alt_master_cn.lean — ЧИСЛЕННЫЕ ИНСТАНСЫ МАСТЕР-ТЕОРЕМЫ в classNumber-форме

Мост (M3): МАСТЕР-ТЕОРЕМА XAltMaster.xam_master
    X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p)      (h₋ = XAltHminus.hminus — сумма
Дирихле, равная числу классов ℚ(√−p))
соединяется с численными свидетелями h₋(p) = 1 и безусловными равенствами
classNumber K_p = 1 (WitnessP7 / WitnessP19). Итог для b = 10 ((b+1) = 11),
p = 7 и p = 19 (полные периоды 1/p при основании 10):

    master_cn7 :  X(n/7)  = −(n/7)·11·(classNumber K7  : ℤ)
    master_cn19 : X(n/19) = −(n/19)·11·(classNumber K19 : ℤ)

и, тем же способом, для других первообразных оснований (WitnessMore):
    master_cn11 : X(n/11) = −(n/11)·3·(classNumber K11 : ℤ)   (b = 2)
    master_cn43 : X(n/43) = −(n/43)·4·(classNumber K43 : ℤ)   (b = 3)
    master_cn67 : X(n/67) = −(n/67)·3·(classNumber K67 : ℤ)   (b = 2)

где X(n/P) = XAltNumerator.xn_X p b n — знакопеременная сумма цифр полного
периода дроби n/p в базе b, (n/p) = legendreSym p (n : ℤ).

Сборка на p = 7:
  • hord7: orderOf (10 : ZMod 7) = 6  (10 ≡ 3 (mod 7); 3⁶ = 1, 3¹,3²,3³ ≠ 1)
    — orderOf_zmod_eq_of_pow: b^N = 1 и ни одна собственная степень d | N,
    d < N не даёт 1 ⟹ orderOf b = N;
  • xam_master (p:=7, b:=10): xn_X 7 10 n = −(n/7)·11·h₋(7);
  • hminus7_eq_one: XAltHminus.hminus 7 = 1 (мост-``rfl'' к
    WitnessHminus.wh_hminus 7 + wh_hminus7);
  • WitnessP7.witness7_classNumber_one: classNumber K7 = 1.

Правило имён: только ПОЛНЫЕ имена (без open). БЕЗ sorry/axiom.
-/

noncomputable section

namespace XAltMasterCN

-- ============================================================
-- §0. Общая лемма: orderOf (b : ZMod p) = N по проверке степеней
-- ============================================================

/-- Если b^N = 1 (N ≠ 0) и для каждого собственного делителя d | N, d < N
степень b^d ≠ 1, то orderOf (b : ZMod p) = N. (Порядок b делит N по
orderOf_dvd_iff_pow_eq_one; если бы он был меньше N, то был бы собственным
делителем N и противоречил бы pow_orderOf_eq_one). -/
lemma orderOf_zmod_eq_of_pow {p b N : ℕ} (hN : N ≠ 0)
    (hpow : (b : ZMod p) ^ N = 1)
    (hne : ∀ d : ℕ, d ∣ N → d < N → (b : ZMod p) ^ d ≠ 1) :
    orderOf (b : ZMod p) = N := by
  have hdvd : orderOf (b : ZMod p) ∣ N :=
    (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpow
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · by_contra hlt
    have hord_ne : orderOf (b : ZMod p) ≠ N := by
      intro heq
      exact hlt (le_of_eq heq.symm)
    have hlt' : orderOf (b : ZMod p) < N :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hord_ne
    exact (hne (orderOf (b : ZMod p)) hdvd hlt') (pow_orderOf_eq_one (x := (b : ZMod p)))
-- ============================================================

/-- 10 mod 7 = 3 — первообразный корень: 3⁶ = 1, а 3¹, 3², 3³ ≠ 1 (mod 7). -/
lemma hord7 : orderOf (10 : ZMod 7) = 6 := by
  refine orderOf_zmod_eq_of_pow (p := 7) (b := 10) (N := 6) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- 10 — первообразный корень по модулю 19: 10¹⁸ = 1, а 10^d ≠ 1 (mod 19)
для всех собственных делителей d | 18 (d = 1, 2, 3, 6, 9). -/
lemma hord19 : orderOf (10 : ZMod 19) = 18 := by
  refine orderOf_zmod_eq_of_pow (p := 19) (b := 10) (N := 18) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide

/-- 2 — первообразный корень по модулю 11: 2¹⁰ = 1, а 2^d ≠ 1 (mod 11) для
всех собственных делителей d | 10 (d = 1, 2, 5). -/
lemma hord11 : orderOf (2 : ZMod 11) = 10 := by
  refine orderOf_zmod_eq_of_pow (p := 11) (b := 2) (N := 10) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 5 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- 3 — первообразный корень по модулю 43: 3⁴² = 1, а 3^d ≠ 1 (mod 43) для
всех собственных делителей d | 42 (d = 1, 2, 3, 6, 7, 14, 21). -/
lemma hord43 : orderOf (3 : ZMod 43) = 42 := by
  refine orderOf_zmod_eq_of_pow (p := 43) (b := 3) (N := 42) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 7 ∨ d = 14 ∨ d = 21 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- 2 — первообразный корень по модулю 67: 2⁶⁶ = 1, а 2^d ≠ 1 (mod 67) для
всех собственных делителей d | 66 (d = 1, 2, 3, 6, 11, 22, 33). -/
lemma hord67 : orderOf (2 : ZMod 67) = 66 := by
  refine orderOf_zmod_eq_of_pow (p := 67) (b := 2) (N := 66) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 11 ∨ d = 22 ∨ d = 33 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

-- ============================================================
-- §2. Мост h₋: XAltHminus.hminus p = WitnessHminus.wh_hminus p (rfl)
--     и численные значения h₋(7) = 1, h₋(19) = 1
-- ============================================================

/-- Определения h₋ в XAltHminus и WitnessHminus совпадают (для p = 7). -/
lemma hminus7_defeq : XAltHminus.hminus 7 = WitnessHminus.wh_hminus 7 := rfl

/-- h₋(7) = 1 (XAltHminus-версия; численный свидетель wh_hminus7). -/
lemma hminus7_eq_one : XAltHminus.hminus 7 = 1 := by
  rw [hminus7_defeq, WitnessHminus.wh_hminus7]

/-- Определения h₋ в XAltHminus и WitnessHminus совпадают (для p = 19). -/
lemma hminus19_defeq : XAltHminus.hminus 19 = WitnessHminus.wh_hminus 19 := rfl

/-- h₋(19) = 1 (XAltHminus-версия; численный свидетель wh_hminus19). -/
lemma hminus19_eq_one : XAltHminus.hminus 19 = 1 := by
  rw [hminus19_defeq, WitnessHminus.wh_hminus19]

-- ============================================================
-- §2b. Мост h₋ для p = 11, 43, 67 (WitnessMore.wm_hminus)
-- ============================================================

/-- Определения h₋ в XAltHminus и WitnessMore совпадают (для p = 11). -/
lemma hminus11_defeq : XAltHminus.hminus 11 = WitnessMore.wm_hminus 11 := rfl

/-- h₋(11) = 1 (XAltHminus-версия; численный свидетель wm_hminus11). -/
lemma hminus11_eq_one : XAltHminus.hminus 11 = 1 := by
  rw [hminus11_defeq, WitnessMore.wm_hminus11]

/-- Определения h₋ в XAltHminus и WitnessMore совпадают (для p = 43). -/
lemma hminus43_defeq : XAltHminus.hminus 43 = WitnessMore.wm_hminus 43 := rfl

/-- h₋(43) = 1 (XAltHminus-версия; численный свидетель wm_hminus43). -/
lemma hminus43_eq_one : XAltHminus.hminus 43 = 1 := by
  rw [hminus43_defeq, WitnessMore.wm_hminus43]

/-- Определения h₋ в XAltHminus и WitnessMore совпадают (для p = 67). -/
lemma hminus67_defeq : XAltHminus.hminus 67 = WitnessMore.wm_hminus 67 := rfl

/-- h₋(67) = 1 (XAltHminus-версия; численный свидетель wm_hminus67). -/
lemma hminus67_eq_one : XAltHminus.hminus 67 = 1 := by
  rw [hminus67_defeq, WitnessMore.wm_hminus67]

-- ============================================================
-- §3. МАСТЕР-ТЕОРЕМА в classNumber-форме: p = 7 и p = 19 (b = 10)
-- ============================================================

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма), p = 7, b = 10: для 1 ≤ n < 7
X_{T/2}(n/7) = −(n/7)·11·classNumber K7 (K7 = ℚ[X]/(X²−X+2) ≅ ℚ(√−7),
classNumber K7 = 1 — безусловно, WitnessP7).
Сборка: xam_master (p=7, b=10, hord7) → hminus7_eq_one (h₋(7) = 1) →
witness7_classNumber_one (classNumber K7 = 1). -/
theorem master_cn7 (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 7) :
    XAltNumerator.xn_X 7 10 n
      = -(legendreSym 7 (n : ℤ)) * 11 * (NumberField.classNumber (WitnessP7.K7) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 7) (b := 10) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord7) hn1 hnp
  calc
    XAltNumerator.xn_X 7 10 n
        = -(legendreSym 7 (n : ℤ)) * (((10 : ℕ) : ℤ) + 1) * XAltHminus.hminus 7 := hX
    _ = -(legendreSym 7 (n : ℤ)) * 11 * XAltHminus.hminus 7 := by norm_num
    _ = -(legendreSym 7 (n : ℤ)) * 11 * 1 := by rw [hminus7_eq_one]
    _ = -(legendreSym 7 (n : ℤ)) * 11 * (NumberField.classNumber (WitnessP7.K7) : ℤ) := by
      rw [WitnessP7.witness7_classNumber_one]
      norm_num

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма), p = 19, b = 10: для 1 ≤ n < 19
X_{T/2}(n/19) = −(n/19)·11·classNumber K19 (K19 = ℚ[X]/(X²−X+5) ≅ ℚ(√−19),
classNumber K19 = 1 — безусловно, Galois-Минковский, WitnessP19).
Сборка: xam_master (p=19, b=10, hord19) → hminus19_eq_one (h₋(19) = 1) →
witness19_classNumber_one (classNumber K19 = 1). -/
theorem master_cn19 (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 19) :
    XAltNumerator.xn_X 19 10 n
      = -(legendreSym 19 (n : ℤ)) * 11 * (NumberField.classNumber (WitnessP19.K19) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 19) (b := 10) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord19) hn1 hnp
  calc
    XAltNumerator.xn_X 19 10 n
        = -(legendreSym 19 (n : ℤ)) * (((10 : ℕ) : ℤ) + 1) * XAltHminus.hminus 19 := hX
    _ = -(legendreSym 19 (n : ℤ)) * 11 * XAltHminus.hminus 19 := by norm_num
    _ = -(legendreSym 19 (n : ℤ)) * 11 * 1 := by rw [hminus19_eq_one]
    _ = -(legendreSym 19 (n : ℤ)) * 11 * (NumberField.classNumber (WitnessP19.K19) : ℤ) := by
      rw [WitnessP19.witness19_classNumber_one]
      norm_num

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма), p = 11, b = 2: для 1 ≤ n < 11
X_{T/2}(n/11) = −(n/11)·(2+1)·classNumber K11 (K11 = ℚ[X]/(X²−X+3) ≅ ℚ(√−11),
classNumber K11 = 1 — безусловно, WitnessMore).
Сборка: xam_master (p=11, b=2, hord11) → hminus11_eq_one (h₋(11) = 1) →
WitnessMore.K11.witness11_classNumber_one. -/
theorem master_cn11 (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 11) :
    XAltNumerator.xn_X 11 2 n
      = -(legendreSym 11 (n : ℤ)) * 3 * (NumberField.classNumber (WitnessMore.K11.K11) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 11) (b := 2) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord11) hn1 hnp
  calc
    XAltNumerator.xn_X 11 2 n
        = -(legendreSym 11 (n : ℤ)) * (((2 : ℕ) : ℤ) + 1) * XAltHminus.hminus 11 := hX
    _ = -(legendreSym 11 (n : ℤ)) * 3 * XAltHminus.hminus 11 := by norm_num
    _ = -(legendreSym 11 (n : ℤ)) * 3 * 1 := by rw [hminus11_eq_one]
    _ = -(legendreSym 11 (n : ℤ)) * 3 * (NumberField.classNumber (WitnessMore.K11.K11) : ℤ) := by
      rw [WitnessMore.K11.witness11_classNumber_one]
      norm_num

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма), p = 43, b = 3: для 1 ≤ n < 43
X_{T/2}(n/43) = −(n/43)·(3+1)·classNumber K43 (K43 = ℚ[X]/(X²−X+11) ≅ ℚ(√−43),
classNumber K43 = 1 — безусловно, WitnessMore).
Сборка: xam_master (p=43, b=3, hord43) → hminus43_eq_one (h₋(43) = 1) →
WitnessMore.K43.witness43_classNumber_one. -/
theorem master_cn43 (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 43) :
    XAltNumerator.xn_X 43 3 n
      = -(legendreSym 43 (n : ℤ)) * 4 * (NumberField.classNumber (WitnessMore.K43.K43) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 43) (b := 3) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord43) hn1 hnp
  calc
    XAltNumerator.xn_X 43 3 n
        = -(legendreSym 43 (n : ℤ)) * (((3 : ℕ) : ℤ) + 1) * XAltHminus.hminus 43 := hX
    _ = -(legendreSym 43 (n : ℤ)) * 4 * XAltHminus.hminus 43 := by norm_num
    _ = -(legendreSym 43 (n : ℤ)) * 4 * 1 := by rw [hminus43_eq_one]
    _ = -(legendreSym 43 (n : ℤ)) * 4 * (NumberField.classNumber (WitnessMore.K43.K43) : ℤ) := by
      rw [WitnessMore.K43.witness43_classNumber_one]
      norm_num

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма), p = 67, b = 2: для 1 ≤ n < 67
X_{T/2}(n/67) = −(n/67)·(2+1)·classNumber K67 (K67 = ℚ[X]/(X²−X+17) ≅ ℚ(√−67),
classNumber K67 = 1 — безусловно, WitnessMore).
Сборка: xam_master (p=67, b=2, hord67) → hminus67_eq_one (h₋(67) = 1) →
WitnessMore.K67.witness67_classNumber_one. -/
theorem master_cn67 (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 67) :
    XAltNumerator.xn_X 67 2 n
      = -(legendreSym 67 (n : ℤ)) * 3 * (NumberField.classNumber (WitnessMore.K67.K67) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 67) (b := 2) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord67) hn1 hnp
  calc
    XAltNumerator.xn_X 67 2 n
        = -(legendreSym 67 (n : ℤ)) * (((2 : ℕ) : ℤ) + 1) * XAltHminus.hminus 67 := hX
    _ = -(legendreSym 67 (n : ℤ)) * 3 * XAltHminus.hminus 67 := by norm_num
    _ = -(legendreSym 67 (n : ℤ)) * 3 * 1 := by rw [hminus67_eq_one]
    _ = -(legendreSym 67 (n : ℤ)) * 3 * (NumberField.classNumber (WitnessMore.K67.K67) : ℤ) := by
      rw [WitnessMore.K67.witness67_classNumber_one]
      norm_num

/-- 5 — первообразный корень по модулю 23: 5²² = 1, а 5^d ≠ 1 (mod 23) для
всех собственных делителей d | 22 (d = 1, 2, 11). -/
lemma hord23 : orderOf (5 : ZMod 23) = 22 := by
  refine orderOf_zmod_eq_of_pow (p := 23) (b := 5) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

-- ============================================================
-- §2c. Мост h₋ для p = 23 (WitnessHminus.wh_hminus23 = 3)
-- ============================================================

/-- Определения h₋ в XAltHminus и WitnessHminus совпадают (для p = 23). -/
lemma hminus23_defeq : XAltHminus.hminus 23 = WitnessHminus.wh_hminus 23 := rfl

/-- h₋(23) = 3 (XAltHminus-версия; численный свидетель wh_hminus23). -/
lemma hminus23_eq_three : XAltHminus.hminus 23 = 3 := by
  rw [hminus23_defeq, WitnessHminus.wh_hminus23]

-- ============================================================
-- §3b. МАСТЕР-ТЕОРЕМА в classNumber-форме: p = 23 (b = 5)
-- ============================================================

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма), p = 23, b = 5: для 1 ≤ n < 23
X_{T/2}(n/23) = −(n/23)·(5+1)·classNumber K23 (K23 = ℚ[X]/(X²−X+6) ≅ ℚ(√−23);
класс-число равно 3, h₋(23) = 3 — A2: WitnessP23.classNumber_K23_eq_three и
WitnessHminus.wh_hminus23: обе величины совпадают (формула Дирихле + задача A2).
5 — первообразный корень по модулю 23 (5²² = 1, 5^d ≠ 1 для d | 22, d < 22).
Сборка: xam_master (p=23, b=5, hord23) → hminus23_eq_three (h₋(23) = 3) →
WitnessP23.classNumber_K23_eq_three (classNumber K23 = 3). -/
theorem master_cn23 (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 5 n
      = -(legendreSym 23 (n : ℤ)) * 6 * (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 23) (b := 5) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord23) hn1 hnp
  calc
    XAltNumerator.xn_X 23 5 n
        = -(legendreSym 23 (n : ℤ)) * (((5 : ℕ) : ℤ) + 1) * XAltHminus.hminus 23 := hX
    _ = -(legendreSym 23 (n : ℤ)) * 6 * XAltHminus.hminus 23 := by norm_num
    _ = -(legendreSym 23 (n : ℤ)) * 6 * 3 := by rw [hminus23_eq_three]
    _ = -(legendreSym 23 (n : ℤ)) * 6 * (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
      rw [WitnessP23.classNumber_K23_eq_three]
      norm_num

-- ============================================================
-- §3c. МАСТЕР-ТЕОРЕМА в classNumber-форме: p = 23 (b = 7)
-- ============================================================

/-- 7 — первообразный корень по модулю 23: 7²² = 1, а 7^d ≠ 1 (mod 23) для
всех собственных делителей d | 22 (d = 1, 2, 11): 7¹ = 7, 7² = 49 ≡ 3,
7¹¹ ≡ 22 ≡ −1 (mod 23). -/
lemma hord23_7 : orderOf (7 : ZMod 23) = 22 := by
  refine orderOf_zmod_eq_of_pow (p := 23) (b := 7) (N := 22) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
    have hcases : d = 1 ∨ d = 2 ∨ d = 11 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl
    · decide
    · decide
    · decide

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма), p = 23, b = 7: для 1 ≤ n < 23
X_{T/2}(n/23) = −(n/23)·(7+1)·classNumber K23 (K23 = ℚ[X]/(X²−X+6) ≅ ℚ(√−23);
класс-число равно 3, h₋(23) = 3 — A2: WitnessP23.classNumber_K23_eq_three и
WitnessHminus.wh_hminus23; второй первообразный корень b = 7, (b+1) = 8.
Сборка: xam_master (p=23, b=7, hord23_7) → hminus23_eq_three (h₋(23) = 3) →
WitnessP23.classNumber_K23_eq_three (classNumber K23 = 3). -/
theorem master_cn23_7 (n : ℕ) (hn1 : 1 ≤ n) (hnp : n < 23) :
    XAltNumerator.xn_X 23 7 n
      = -(legendreSym 23 (n : ℤ)) * 8 * (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  have hX := XAltMaster.xam_master (p := 23) (b := 7) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    (hord := hord23_7) hn1 hnp
  calc
    XAltNumerator.xn_X 23 7 n
        = -(legendreSym 23 (n : ℤ)) * (((7 : ℕ) : ℤ) + 1) * XAltHminus.hminus 23 := hX
    _ = -(legendreSym 23 (n : ℤ)) * 8 * XAltHminus.hminus 23 := by norm_num
    _ = -(legendreSym 23 (n : ℤ)) * 8 * 3 := by rw [hminus23_eq_three]
    _ = -(legendreSym 23 (n : ℤ)) * 8 * (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
      rw [WitnessP23.classNumber_K23_eq_three]
      norm_num

end XAltMasterCN
