import zsigmondy_full
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finite.Basic

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

-- ============================================================
-- orbit_companion.lean — ORB-COMPANION: КОМПАНЬОНЫ (Φ_T-ДЕЛИТЕЛИ) И
-- ОРБИТАЛЬНАЯ СТРУКТУРА ПЕРИОДОВ
-- (namespace OrbitCompanion; mathlib @5aedf732; 13.09.2026; 0 sorry/axiom/
-- native_decide)
--
-- ТЕРМИНОЛОГИЯ (ath/docs/theorems.md §VI; ath/paper/SECTION5_ORBITS_DRAFT.md
-- §5.7; SECTION8 §8.1: «companion (Φ_T-divisor) nesting»; п. 3 «Orbits and
-- period structure» — синий пункт орбитального блока):
--   • T = ord_Q(10) — период Q (длина периода 1/Q в базе 10);
--   • гнездо P (P full-reptend, T = P−1) — примитивные простые делители
--     Φ_T(10), т.е. Q с ord_Q(10) = T; по ZsigLean.companion_form такой Q
--     имеет вид Q = 1 + m·T, где m = (Q−1)/T — номер рептенда;
--     m = 1 — сам P, m ≥ 2 — компаньоны;
--   • «ВЛОЖЕННОСТЬ» (nesting) — Φ-семейство вложено мультипликативно:
--     Φ_d(10) ∣ Φ-произведение = 10^T − 1 при d ∣ T, а сам репьюнит
--     раскладывается как 10^T − 1 = ∏_{d | T} Φ_d(10); поэтому период
--     любого Φ_d-делителя делит d, и уровни периодов вложены по делимости.
--
-- СМЫСЛ «companion (Φ_T-divisor) nesting» (уточнён по источникам): это не
-- отдельная «вложенность гнёзд», а двусторонняя структура —
--   (а) КОМПАНЬОНЫ Φ_T-делителя: каждый примитивный простой делитель
--       Φ_T(10) есть Q = 1 + m·T (номер рептенда m), и наоборот;
--   (б) ВЛОЖЕННОСТЬ по T: при d | T значения Φ_d(10) делят 10^T − 1,
--       т.е. множество простых делителей Φ_d(10) вложено в множество
--       делителей репьюнита уровня T, а ord_Q(10) делит d | T;
--   (в) ОРБИТАЛЬНАЯ интерпретация: m = (Q−1)/T — число ⟨10⟩-орбит
--       (классов циклических сдвигов числителей n/Q) в (Z/Q)^*.
--
-- ЧТО ДОКАЗАНО (сводка; подробности — в отчёте
-- ath/research/orbit_companion_report.md):
--   §1  определения: Phi, IsPhiTDivisor, IsCompanion, reptendIndex,
--       IsFullReptendTen, IsCompanionOf;
--   §2  словарь компаньона: Q = 1 + (Q−1)/T·T (обратная форма
--       companion_form), m ≥ 1, m = 1 ⟺ Q = 1 + T; компаньон P (m ≥ 2);
--   §3  ВЛОЖЕННОСТЬ: Φ_T(10) ∣ 10^T − 1; Φ_d(10) ∣ 10^T − 1 при d | T;
--       период Φ_d-делителя делит d; компаньон уровня d при d | T делит
--       10^T − 1; ∏_{d | T} Φ_d(10) = 10^T − 1; критерий
--       Q ∣ 10^T − 1 ⟺ ord_Q(10) ∣ T; классическая лемма о примитивных
--       делителях (Q | Φ_T, Q ∤ T ⟹ ord_Q(10) = T) в словаре компаньонов;
--   §4  ОРБИТАЛЬНАЯ СТРУКТУРА: подгруппа ⟨10⟩ ⊆ (ZMod Q)ˣ (tenSubgroup),
--       |⟨10⟩| = T, индекс = m = reptendIndex Q T (число орбит),
--       T·m = Q − 1;
--   §5  витрины: 139 (T = 46, m = 3) и 2531 (T = 46, m = 55) гнезда P = 47;
--       9091 (T = 10, m = 909); малые 11 (T=2, m=5), 37 (T=3, m=12),
--       101 (T=4, m=25), 41/271 (T=5, m=8/54);
--   §6  НЕпримитивная граница: 3 ∣ Φ_9(10), но ord_3(10) = 1 ≠ 9 (3 | 9) —
--       условие Q ∤ T в примитивной лемме необходимо.
-- ============================================================

namespace OrbitCompanion

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Φ_T(10) — значение кругового многочлена Φ_T в точке 10 (реэкспорт
ZsigFull.cyclotomic10 под именем орбитального словаря). -/
noncomputable def Phi (T : ℕ) : ℤ := ZsigFull.cyclotomic10 T

/-- Q — простой Φ_T-делитель: простое Q, делящее Φ_T(10). -/
def IsPhiTDivisor (T Q : ℕ) : Prop := Q.Prime ∧ (Q : ℤ) ∣ Phi T

/-- Q — компаньон периода T: простое Q с ord_Q(10) = T (примитивный
делитель Φ_T(10)/10^T − 1; по companion_form Q = 1 + m·T). -/
def IsCompanion (T Q : ℕ) : Prop := Q.Prime ∧ orderOf (10 : ZMod Q) = T

/-- Номер рептенда Q: m = (Q−1)/T (= k_Q в theorems.md §VI). -/
def reptendIndex (Q T : ℕ) : ℕ := (Q - 1) / T

/-- P — full-reptend в базе 10: простое и 10 — первообразный корень mod P
(период T = P−1). -/
def IsFullReptendTen (P : ℕ) : Prop := P.Prime ∧ orderOf (10 : ZMod P) = P - 1

/-- Q — компаньон P в гнезде Φ_{P−1}(10): Q ≠ P — член гнезда периода P−1
(в theorems.md §VI это m ≥ 2; «образующий» P отвечает m = 1). -/
def IsCompanionOf (P Q : ℕ) : Prop :=
  IsFullReptendTen P ∧ IsCompanion (P - 1) Q ∧ Q ≠ P

-- ============================================================
-- §2. СЛОВАРЬ КОМПАНЬОНА: Q = 1 + m·T
-- ============================================================

/-- 10 ≠ 0 в ZMod Q, если ord_Q(10) = T ≠ 0 (иначе 10^T = 0 ≠ 1). -/
theorem ten_ne_zero_of_orderOf {Q T : ℕ} [Fact Q.Prime] (hT : 1 ≤ T)
    (hord : orderOf (10 : ZMod Q) = T) : (10 : ZMod Q) ≠ 0 := by
  intro h0
  have h1 : (10 : ZMod Q) ^ T = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have h0T : (10 : ZMod Q) ^ T = 0 := by
    rw [h0]
    exact zero_pow (by omega)
  have hz : (1 : ZMod Q) = 0 := h1.symm.trans h0T
  have hz' : ((1 : ℕ) : ZMod Q) = 0 := by
    rw [Nat.cast_one]
    exact hz
  have hd : Q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 Q).mp hz'
  have hle : Q ≤ 1 := Nat.le_of_dvd (by norm_num) hd
  have h2 : 2 ≤ Q := (Fact.out : Q.Prime).two_le
  omega

/-- «Структура компаньонов» в форме номера рептенда: Q = 1 + m·T, где
m = (Q−1)/T = reptendIndex Q T (обратная форма ZsigLean.companion_form). -/
theorem companion_eq_one_add_reptendIndex {Q T : ℕ} (h : IsCompanion T Q)
    (hT : 1 ≤ T) : Q = 1 + reptendIndex Q T * T := by
  haveI : Fact Q.Prime := ⟨h.1⟩
  obtain ⟨m, hm⟩ := ZsigLean.companion_form (q := Q) (b := 10) (T := T)
    (ten_ne_zero_of_orderOf hT h.2) h.2
  have hidx : reptendIndex Q T = m := by
    unfold reptendIndex
    have h1 : Q - 1 = m * T := by rw [hm, Nat.add_sub_cancel_left]
    rw [h1]
    exact Nat.mul_div_left m (by omega)
  rw [hidx, hm]

/-- Номер рептенда компаньона положителен (Q ≥ 2 ⟹ m ≥ 1). -/
theorem one_le_reptendIndex {Q T : ℕ} (h : IsCompanion T Q) (hT : 1 ≤ T) :
    1 ≤ reptendIndex Q T := by
  have hQ := companion_eq_one_add_reptendIndex h hT
  have h2 : 2 ≤ Q := h.1.two_le
  by_contra hcon
  have h0 : reptendIndex Q T = 0 := by omega
  rw [h0, zero_mul, add_zero] at hQ
  omega

/-- Уровень m = 1 — «образующий» P = 1 + T: m = 1 ⟺ Q = 1 + T. -/
theorem reptendIndex_eq_one_iff {Q T : ℕ} (h : IsCompanion T Q) (hT : 1 ≤ T) :
    reptendIndex Q T = 1 ↔ Q = 1 + T := by
  constructor
  · intro h1
    rw [companion_eq_one_add_reptendIndex h hT, h1, one_mul]
  · intro hQ
    have hm := companion_eq_one_add_reptendIndex h hT
    rw [hm] at hQ
    have h2 : reptendIndex Q T * T = 1 * T := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < T) h2

/-- Компаньон P (Q ≠ P) имеет номер рептенда m ≥ 2 (P отвечает m = 1). -/
theorem two_le_reptendIndex_of_companionOf {P Q : ℕ} (h : IsCompanionOf P Q) :
    2 ≤ reptendIndex Q (P - 1) := by
  obtain ⟨hPfull, hQ, hne⟩ := h
  have hP2 : 2 ≤ P := hPfull.1.two_le
  have hT1 : 1 ≤ P - 1 := by omega
  have hPidx : P = 1 + (P - 1) := by omega
  rcases Nat.lt_or_ge (reptendIndex Q (P - 1)) 2 with hlt | hge
  · have hm1 : reptendIndex Q (P - 1) = 1 := by
      have := one_le_reptendIndex hQ hT1
      omega
    have hQeq := companion_eq_one_add_reptendIndex hQ hT1
    rw [hm1, one_mul] at hQeq
    exact absurd (hQeq.trans hPidx.symm) hne
  · exact hge

/-- Сам P (full-reptend) — член гнезда: P ∣ Φ_{P−1}(10). -/
theorem fullReptend_dvd_Phi {P : ℕ} (h : IsFullReptendTen P) :
    (P : ℤ) ∣ Phi (P - 1) := by
  haveI : Fact P.Prime := ⟨h.1⟩
  have hP2 : 2 ≤ P := h.1.two_le
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := P - 1) (q := P) (by omega) h.2

/-- Компаньон Q гнезда P лежит в Φ_{P−1}: Q ∣ Φ_{P−1}(10). -/
theorem companionOf_dvd_Phi {P Q : ℕ} (h : IsCompanionOf P Q) :
    (Q : ℤ) ∣ Phi (P - 1) := by
  obtain ⟨hPfull, hQ, _⟩ := h
  haveI : Fact Q.Prime := ⟨hQ.1⟩
  have hP2 : 2 ≤ P := hPfull.1.two_le
  exact ZsigFull.dvd_cyclotomic10_of_orderOf (T := P - 1) (q := Q) (by omega) hQ.2

-- ============================================================
-- §3. ВЛОЖЕННОСТЬ (NESTING) Φ-ДЕЛИТЕЛЕЙ ПО УРОВНЮ T
-- ============================================================

/-- Φ_T(10) ∣ 10^T − 1 (вложение кругового значения в репьюнит). -/
theorem Phi_dvd_pow_sub_one (T : ℕ) : Phi T ∣ (10 : ℤ) ^ T - 1 := by
  rcases Polynomial.cyclotomic.dvd_X_pow_sub_one T ℤ with ⟨q, hq⟩
  refine ⟨q.eval 10, ?_⟩
  have h := congrArg (fun P : Polynomial ℤ => P.eval (10 : ℤ)) hq
  simpa [Phi, ZsigFull.cyclotomic10, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow] using h

/-- ВЛОЖЕННОСТЬ: при d | T значение Φ_d(10) делит 10^T − 1
(Φ-семейство вложено в репьюнит уровня T). -/
theorem Phi_dvd_pow_sub_one_of_dvd {d T : ℕ} (hd : d ∣ T) :
    Phi d ∣ (10 : ℤ) ^ T - 1 :=
  dvd_trans (Phi_dvd_pow_sub_one d) (dvd_pow_sub_one_of_dvd (r := (10 : ℤ)) hd)

/-- Вложенность «через простое»: если Q — делитель Φ_d(10) и d | T,
то Q делит 10^T − 1. -/
theorem dvd_pow_sub_one_of_dvd_Phi_of_dvd {d T Q : ℕ}
    (hdiv : (Q : ℤ) ∣ Phi d) (hd : d ∣ T) : (Q : ℤ) ∣ (10 : ℤ) ^ T - 1 :=
  dvd_trans hdiv (Phi_dvd_pow_sub_one_of_dvd hd)

/-- Вложенность периодов: период ord_Q(10) простого Φ_d-делителя делит d. -/
theorem orderOf_dvd_of_dvd_Phi {d Q : ℕ} [Fact Q.Prime] (hd : 1 ≤ d)
    (hdiv : (Q : ℤ) ∣ Phi d) : orderOf (10 : ZMod Q) ∣ d :=
  ZsigFull.orderOf_dvd_of_dvd_cyclotomic10 hd (by simpa [Phi] using hdiv)

/-- ГЛАВНАЯ ВЛОЖЕННОСТЬ: если Q — компаньон периода d и d | T, то
Q ∣ 10^T − 1 и ord_Q(10) = d ∣ T — уровень d вложен в уровень T. -/
theorem companion_nesting {d T Q : ℕ} (h : IsCompanion d Q) (hd : d ∣ T)
    (hd1 : 1 ≤ d) : (Q : ℤ) ∣ (10 : ℤ) ^ T - 1 ∧ orderOf (10 : ZMod Q) ∣ T := by
  haveI : Fact Q.Prime := ⟨h.1⟩
  have hdiv : (Q : ℤ) ∣ Phi d := ZsigFull.dvd_cyclotomic10_of_orderOf hd1 h.2
  constructor
  · exact dvd_pow_sub_one_of_dvd_Phi_of_dvd hdiv hd
  · rw [h.2]
    exact hd

/-- Произведение-вложение: 10^T − 1 = ∏_{d | T} Φ_d(10). -/
theorem prod_Phi_eq_pow_sub_one {T : ℕ} (hT : 1 ≤ T) :
    (10 : ℤ) ^ T - 1 = ∏ d ∈ Nat.divisors T, Phi d :=
  ZsigFull.ten_pow_sub_one_eq_prod_cyclotomic10 (by omega)

/-- Классическая лемма о примитивных делителях в словаре компаньонов:
Q | Φ_T(10), Q ∤ T ⟹ Q — компаньон периода T (ord_Q(10) = T). -/
theorem isCompanion_of_isPhiTDivisor_of_not_dvd {T Q : ℕ} (h : IsPhiTDivisor T Q)
    (hT : 1 ≤ T) (hQT : ¬ Q ∣ T) : IsCompanion T Q := by
  haveI : Fact Q.Prime := ⟨h.1⟩
  exact ⟨h.1, ZsigFull.orderOf_eq_T_of_dvd_cyclotomic10 hT hQT (by simpa [Phi] using h.2)⟩

/-- Компаньон ⟹ Φ_T-делитель: Q ∣ Φ_T(10) (обратная лемма; условие Q ∤ T
не нужно). -/
theorem isPhiTDivisor_of_isCompanion {T Q : ℕ} (h : IsCompanion T Q) (hT : 1 ≤ T) :
    IsPhiTDivisor T Q := by
  haveI : Fact Q.Prime := ⟨h.1⟩
  exact ⟨h.1, ZsigFull.dvd_cyclotomic10_of_orderOf hT h.2⟩

/-- Критерий «делитель репьюнита ⟺ период делит T»: Q ∣ 10^T − 1 ⟺
ord_Q(10) | T. -/
theorem dvd_ten_pow_sub_one_iff_orderOf_dvd {T Q : ℕ} :
    Q ∣ 10 ^ T - 1 ↔ orderOf (10 : ZMod Q) ∣ T := by
  constructor
  · intro h
    exact (orderOf_dvd_iff_pow_eq_one).mpr
      (ZsigLean.zmod_pow_eq_one_of_dvd_sub (Nat.one_le_pow T 10 (by norm_num)) h)
  · intro h
    exact ZsigLean.dvd_sub_of_pow_eq_one (by norm_num)
      ((orderOf_dvd_iff_pow_eq_one).mp h)

-- ============================================================
-- §4. ОРБИТАЛЬНАЯ СТРУКТУРА: m = ЧИСЛО ⟨10⟩-ОРБИТ
-- ============================================================

/-- Циклическая подгруппа ⟨10⟩ ⊆ (ZMod Q)ˣ (Q простого, 10 взаимно прост
с Q) — образующая орбитальной структуры компаньона. -/
def tenSubgroup (Q : ℕ) (h : Nat.Coprime 10 Q) : Subgroup (ZMod Q)ˣ :=
  Subgroup.zpowers (ZMod.unitOfCoprime 10 h)

/-- Порядок единицы unitOfCoprime 10 равен порядку 10 в ZMod Q. -/
theorem orderOf_unitOfCoprime_ten {Q : ℕ} (h : Nat.Coprime 10 Q) :
    orderOf (ZMod.unitOfCoprime 10 h) = orderOf (10 : ZMod Q) := by
  have hcoe : ((ZMod.unitOfCoprime 10 h : (ZMod Q)ˣ) : ZMod Q) = (10 : ZMod Q) :=
    ZMod.coe_unitOfCoprime 10 h
  rw [← orderOf_units (y := ZMod.unitOfCoprime 10 h), hcoe]

/-- МОЩНОСТЬ ОРБИТЫ: |⟨10⟩| = T (порядок 10 в ZMod Q = период T). -/
theorem tenSubgroup_card {Q T : ℕ} [Fact Q.Prime] (h : Nat.Coprime 10 Q)
    (hord : orderOf (10 : ZMod Q) = T) : Nat.card (tenSubgroup Q h) = T := by
  have h1 : orderOf (ZMod.unitOfCoprime 10 h) = T := by
    rw [orderOf_unitOfCoprime_ten h, hord]
  have h2 : Nat.card (Subgroup.zpowers (ZMod.unitOfCoprime 10 h))
      = orderOf (ZMod.unitOfCoprime 10 h) := Nat.card_zpowers _
  rw [tenSubgroup, h2, h1]

/-- ГЛАВНАЯ ОРБИТАЛЬНАЯ ТЕОРЕМА: индекс подгруппы ⟨10⟩ в (ZMod Q)ˣ равен
номеру рептенда m = (Q−1)/T — число ⟨10⟩-орбит (классов циклических
сдвигов числителей n/Q) у компаньона периода T. -/
theorem orbit_index_eq_reptendIndex {Q T : ℕ} [Fact Q.Prime] (h : Nat.Coprime 10 Q)
    (hord : orderOf (10 : ZMod Q) = T) (hT : 1 ≤ T) :
    (tenSubgroup Q h).index = reptendIndex Q T := by
  have h1 : orderOf (ZMod.unitOfCoprime 10 h) = T := by
    rw [orderOf_unitOfCoprime_ten h, hord]
  have hcard := Subgroup.card_mul_index (Subgroup.zpowers (ZMod.unitOfCoprime 10 h))
  rw [Nat.card_zpowers (ZMod.unitOfCoprime 10 h), h1] at hcard
  have hunits : Nat.card (ZMod Q)ˣ = Q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  rw [hunits] at hcard
  show (Subgroup.zpowers (ZMod.unitOfCoprime 10 h)).index = reptendIndex Q T
  unfold reptendIndex
  have hT0 : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
  exact Nat.eq_div_of_mul_eq_right (Nat.pos_iff_ne_zero.mp hT0) hcard

/-- Произведение периода и числа орбит: T · m = Q − 1. -/
theorem orbit_index_mul {Q T : ℕ} [Fact Q.Prime] (h : Nat.Coprime 10 Q)
    (hord : orderOf (10 : ZMod Q) = T) :
    T * (tenSubgroup Q h).index = Q - 1 := by
  have h1 : orderOf (ZMod.unitOfCoprime 10 h) = T := by
    rw [orderOf_unitOfCoprime_ten h, hord]
  have hcard := Subgroup.card_mul_index (Subgroup.zpowers (ZMod.unitOfCoprime 10 h))
  rw [Nat.card_zpowers (ZMod.unitOfCoprime 10 h), h1] at hcard
  rwa [Nat.card_eq_fintype_card, ZMod.card_units] at hcard

-- ============================================================
-- §5. ВИТРИНЫ
-- ============================================================

instance orbit_fact_prime_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance orbit_fact_prime_37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩
instance orbit_fact_prime_41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
instance orbit_fact_prime_47 : Fact (Nat.Prime 47) := ⟨by norm_num⟩
instance orbit_fact_prime_101 : Fact (Nat.Prime 101) := ⟨by norm_num⟩
instance orbit_fact_prime_139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩
instance orbit_fact_prime_271 : Fact (Nat.Prime 271) := ⟨by norm_num⟩
instance orbit_fact_prime_2531 : Fact (Nat.Prime 2531) := ⟨by norm_num⟩
instance orbit_fact_prime_9091 : Fact (Nat.Prime 9091) := ⟨by norm_num⟩

-- ---------- малые: T = 2, 3, 4, 5 ----------

/-- ord_11(10) = 2 (11 — «образующий» при T = 2, m = 5). -/
theorem orderOf_10_11 : orderOf (10 : ZMod 11) = 2 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 11) (b := 10) (N := 2) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 := by interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl
    decide

/-- ord_37(10) = 3 (37 ≈ Φ_3(10)/3 = 111/3, m = 12). -/
theorem orderOf_10_37 : orderOf (10 : ZMod 37) = 3 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 37) (b := 10) (N := 3) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 := by interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl
    decide

/-- ord_101(10) = 4 (Φ_4(10) = 101, m = 25). -/
theorem orderOf_10_101 : orderOf (10 : ZMod 101) = 4 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 101) (b := 10) (N := 4) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 := by interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl <;> decide

/-- ord_41(10) = 5 (Φ_5(10) = 11111 = 41·271). -/
theorem orderOf_10_41 : orderOf (10 : ZMod 41) = 5 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 41) (b := 10) (N := 5) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 := by interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl
    decide

/-- ord_271(10) = 5 (второй компаньон Φ_5, m = 54). -/
theorem orderOf_10_271 : orderOf (10 : ZMod 271) = 5 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 271) (b := 10) (N := 5) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 := by interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl
    decide

theorem companion_11 : IsCompanion 2 11 := ⟨by norm_num, orderOf_10_11⟩
theorem companion_37 : IsCompanion 3 37 := ⟨by norm_num, orderOf_10_37⟩
theorem companion_101 : IsCompanion 4 101 := ⟨by norm_num, orderOf_10_101⟩
theorem companion_41 : IsCompanion 5 41 := ⟨by norm_num, orderOf_10_41⟩
theorem companion_271 : IsCompanion 5 271 := ⟨by norm_num, orderOf_10_271⟩

theorem dvd_Phi2_11 : (11 : ℤ) ∣ Phi 2 :=
  (isPhiTDivisor_of_isCompanion companion_11 (by norm_num)).2

theorem dvd_Phi3_37 : (37 : ℤ) ∣ Phi 3 :=
  (isPhiTDivisor_of_isCompanion companion_37 (by norm_num)).2

theorem dvd_Phi4_101 : (101 : ℤ) ∣ Phi 4 :=
  (isPhiTDivisor_of_isCompanion companion_101 (by norm_num)).2

theorem dvd_Phi5_41 : (41 : ℤ) ∣ Phi 5 :=
  (isPhiTDivisor_of_isCompanion companion_41 (by norm_num)).2

theorem dvd_Phi5_271 : (271 : ℤ) ∣ Phi 5 :=
  (isPhiTDivisor_of_isCompanion companion_271 (by norm_num)).2

theorem reptendIndex_11 : reptendIndex 11 2 = 5 := by norm_num [reptendIndex]
theorem reptendIndex_37 : reptendIndex 37 3 = 12 := by norm_num [reptendIndex]
theorem reptendIndex_101 : reptendIndex 101 4 = 25 := by norm_num [reptendIndex]
theorem reptendIndex_41 : reptendIndex 41 5 = 8 := by norm_num [reptendIndex]
theorem reptendIndex_271 : reptendIndex 271 5 = 54 := by norm_num [reptendIndex]

theorem orbit_index_11 : (tenSubgroup 11 (by decide)).index = 5 := by
  rw [orbit_index_eq_reptendIndex (Q := 11) (T := 2) (by decide) orderOf_10_11 (by norm_num)]
  exact reptendIndex_11

theorem orbit_index_37 : (tenSubgroup 37 (by decide)).index = 12 := by
  rw [orbit_index_eq_reptendIndex (Q := 37) (T := 3) (by decide) orderOf_10_37 (by norm_num)]
  exact reptendIndex_37

theorem orbit_index_101 : (tenSubgroup 101 (by decide)).index = 25 := by
  rw [orbit_index_eq_reptendIndex (Q := 101) (T := 4) (by decide) orderOf_10_101 (by norm_num)]
  exact reptendIndex_101

theorem orbit_index_41 : (tenSubgroup 41 (by decide)).index = 8 := by
  rw [orbit_index_eq_reptendIndex (Q := 41) (T := 5) (by decide) orderOf_10_41 (by norm_num)]
  exact reptendIndex_41

theorem orbit_index_271 : (tenSubgroup 271 (by decide)).index = 54 := by
  rw [orbit_index_eq_reptendIndex (Q := 271) (T := 5) (by decide) orderOf_10_271 (by norm_num)]
  exact reptendIndex_271

-- ---------- головная витрина: P = 47, T = 46, Q = 139 (m = 3) ----------

/-- ord_47(10) = 46 (P = 47 — full-reptend гнезда Φ_46; ср. ZsigFull.hord_w46). -/
theorem orderOf_10_47 : orderOf (10 : ZMod 47) = 46 := ZsigFull.hord_w46

theorem isFullReptend_47 : IsFullReptendTen 47 := ⟨by norm_num, orderOf_10_47⟩

/-- ord_139(10) = 46 (139 = 1 + 3·46 — компаньон гнезда P = 47). -/
theorem orderOf_10_139 : orderOf (10 : ZMod 139) = 46 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 139) (b := 10) (N := 46) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 23 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

/-- ord_2531(10) = 46 (2531 = 1 + 55·46 — второй компаньон гнезда P = 47). -/
theorem orderOf_10_2531 : orderOf (10 : ZMod 2531) = 46 := by
  refine ZsigFull.orderOf_eq_of_pow_check (p := 2531) (b := 10) (N := 46) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 23 := by
      interval_cases d <;> norm_num at hd <;> decide
    rcases hcases with rfl | rfl | rfl <;> decide

theorem companion_139 : IsCompanion 46 139 := ⟨by norm_num, orderOf_10_139⟩
theorem companion_2531 : IsCompanion 46 2531 := ⟨by norm_num, orderOf_10_2531⟩

theorem companionOf_47_139 : IsCompanionOf 47 139 :=
  ⟨isFullReptend_47, companion_139, by norm_num⟩

theorem companionOf_47_2531 : IsCompanionOf 47 2531 :=
  ⟨isFullReptend_47, companion_2531, by norm_num⟩

theorem dvd_Phi46_47 : (47 : ℤ) ∣ Phi 46 := fullReptend_dvd_Phi isFullReptend_47

theorem dvd_Phi46_139 : (139 : ℤ) ∣ Phi 46 := companionOf_dvd_Phi companionOf_47_139

theorem dvd_Phi46_2531 : (2531 : ℤ) ∣ Phi 46 := companionOf_dvd_Phi companionOf_47_2531

theorem reptendIndex_139 : reptendIndex 139 46 = 3 := by norm_num [reptendIndex]
theorem reptendIndex_2531 : reptendIndex 2531 46 = 55 := by norm_num [reptendIndex]

/-- Уровень 139: m = 3 ≥ 2 (компаньон, не образующий). -/
theorem two_le_reptendIndex_139 : 2 ≤ reptendIndex 139 46 := by
  norm_num [reptendIndex]

/-- Уровень 2531: m = 55 ≥ 2. -/
theorem two_le_reptendIndex_2531 : 2 ≤ reptendIndex 2531 46 := by
  norm_num [reptendIndex]

theorem orbit_index_139 : (tenSubgroup 139 (by decide)).index = 3 := by
  rw [orbit_index_eq_reptendIndex (Q := 139) (T := 46) (by decide) orderOf_10_139
    (by norm_num)]
  exact reptendIndex_139

theorem orbit_index_2531 : (tenSubgroup 2531 (by decide)).index = 55 := by
  rw [orbit_index_eq_reptendIndex (Q := 2531) (T := 46) (by decide) orderOf_10_2531
    (by norm_num)]
  exact reptendIndex_2531

-- ---------- 9091 = Φ_10(10): гнездо из единственного простого (m = 909) ----------

/-- ord_9091(10) = 10 (ZsigFull §9; 9091 — примитивный делитель 10^10 − 1). -/
theorem orderOf_10_9091 : orderOf (10 : ZMod 9091) = 10 := ZsigFull.hord_w10

theorem companion_9091 : IsCompanion 10 9091 := ⟨by norm_num, orderOf_10_9091⟩

theorem dvd_Phi10_9091 : (9091 : ℤ) ∣ Phi 10 :=
  (isPhiTDivisor_of_isCompanion companion_9091 (by norm_num)).2

theorem reptendIndex_9091 : reptendIndex 9091 10 = 909 := by norm_num [reptendIndex]

theorem orbit_index_9091 : (tenSubgroup 9091 (by decide)).index = 909 := by
  rw [orbit_index_eq_reptendIndex (Q := 9091) (T := 10) (by decide) orderOf_10_9091
    (by norm_num)]
  exact reptendIndex_9091

-- ============================================================
-- §6. НЕПРИМИТИВНАЯ ГРАНИЦА: 3 | Φ_9(10), НО ord_3(10) = 1 ≠ 9
-- (условие Q ∤ T в §3 необходимо; theorems.md §VI: «непримитивный
-- малый делитель p | T», ср. 11 | Φ_22(10)).
-- ============================================================

/-- ord_3(10) = 1 (10 ≡ 1 mod 3). -/
theorem orderOf_10_3 : orderOf (10 : ZMod 3) = 1 := by
  have h : (10 : ZMod 3) = 1 := by decide
  rw [h, orderOf_one]

/-- 3 ∣ Φ_9(10) (из ZsigFull.nine_dvd_cyclotomic10_three_pow_sub_three при k = 2:
9 | Φ_9 − 3, значит 3 | Φ_9). -/
theorem three_dvd_Phi_nine : (3 : ℤ) ∣ Phi 9 := by
  have h9 := ZsigFull.nine_dvd_cyclotomic10_three_pow_sub_three (k := 2) (by norm_num)
  have h3 : (3 : ℤ) ∣ Phi 9 - 3 := dvd_trans (by norm_num : (3 : ℤ) ∣ (9 : ℤ)) h9
  have h := dvd_add h3 (dvd_refl (3 : ℤ))
  have hnorm : Phi 9 - 3 + 3 = Phi 9 := by ring
  rwa [hnorm] at h

/-- 3 — непримитивный Φ_9-делитель: ord_3(10) = 1 ≠ 9 (и 3 | 9), т.е.
3 не компаньон периода 9 — точность условия Q ∤ T в §3. -/
theorem three_not_companion_nine : ¬ IsCompanion 9 3 := by
  intro h
  have h1 : orderOf (10 : ZMod 3) = 1 := orderOf_10_3
  rw [h.2] at h1
  omega

/-- Сводка границы: 3 ∣ Φ_9(10), 3 ∣ 9, но ¬ IsCompanion 9 3. -/
theorem nonprimitive_three_exception :
    (3 : ℤ) ∣ Phi 9 ∧ (3 : ℕ) ∣ 9 ∧ ¬ IsCompanion 9 3 :=
  ⟨three_dvd_Phi_nine, by norm_num, three_not_companion_nine⟩

-- ============================================================
-- ИТОГ. Доказано (0 sorry/axiom/native_decide):
--   • словарь компаньона Q = 1 + m·T (m = reptendIndex Q T), m ≥ 1,
--     m = 1 ⟺ Q = 1 + T, компаньон P ⟹ m ≥ 2;
--   • вложенность: Φ_T(10) | 10^T − 1, Φ_d(10) | 10^T − 1 при d | T,
--     ord Φ_d-делителя делит d, компаньон уровня d делит 10^T−1 при d|T,
--     ∏_{d|T} Φ_d(10) = 10^T − 1, Q | 10^T − 1 ⟺ ord_Q(10) | T;
--     классическая лемма о примитивных делителях (Q|Φ_T, Q∤T ⟹ ord=T);
--   • орбитальная структура: |⟨10⟩| = T, [ (Z/Q)^* : ⟨10⟩ ] = m,
--     T·m = Q − 1;
--   • витрины 11, 37, 101, 41, 271, 139, 2531, 9091 (все — с δ-данными);
--   • граница: 3 | Φ_9, 3 | 9, ord_3(10) = 1 ≠ 9 (непримитивность).
-- ============================================================

end OrbitCompanion
