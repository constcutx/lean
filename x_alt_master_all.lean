import x_alt_master
import x_alt_master_cn

/-!
# x_alt_master_all.lean — МАСТЕР-ТЕОРЕМА ДЛЯ ВСЕХ ЧИСЛИТЕЛЕЙ: снятие условия n < p

Обобщение XAltMaster.xam_master (x_alt_master.lean) на ВСЕ n с gcd(n, p) = 1
(не только 1 ≤ n < p): период дроби n/P зависит от n только через n mod P,
поэтому для n ≥ p (n = p·(n//p) + n%p) целая часть на цифры не влияет:

    X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p)   для ЛЮБОГО n, p ∤ n   (p ≡ 3 mod 4,
p ≥ 7, b — первообразный корень mod p: orderOf (b : ZMod p) = p−1, b ⊥ p).

ЦЕЛЬ-ТЕОРЕМА (namespace XAltMasterAll):
    xam_all (p b n) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
        (hcop : Nat.Coprime b p) (hcopn : Nat.Coprime n p)
        (hord : orderOf (b : ZMod p) = p - 1) :
        xn_X p b n = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * hminus p

ДОКАЗАТЕЛЬСТВО (4 шага):
  (1) Цифры зависят от n mod p: остаток r_i(n) = (n·b^i) % p =
      ((n%p)·b^i) % p (xam_r_mod: (a·c)%p = ((a%p)·c)%p — Nat.mul_mod +
      mod_mod), цифра d_i = (b·r_i)/p — тоже (xam_d_mod), сумма X — тоже
      (xam_X_mod: X(n/P) = X((n%p)/P));
  (2) gcd(n,p) = 1 ⟹ p ∤ n ⟹ n % p ≠ 0 ⟹ 1 ≤ n % p (xam_n_mod_pos:
      если p | n, то p | gcd n p = 1, а p простое ≠ 1 — противоречие);
  (3) xam_master c n' = n % p: 1 ≤ n' (шаг 2) и n' < p (Nat.mod_lt);
  (4) символ Лежандра зависит от класса mod p: legendreSym p (n:ℤ) =
      legendreSym p ((n%p):ℤ) (xam_legendre_mod: легенда = квадратичный
      характер (quadraticChar (ZMod p)) от класса; (n:ZMod p) = (n%p:ZMod p)
      — xn_zmod_mod_natCast).
  СБОРКА: calc-цепочка. Численно: p=23, b=5, n=25: X(25/23) = X(2/23)
  = (2/23)·X(1/23) = 1·(−(5+1)·h₋(23)) = −6·3 = −18 (python ✓, §5).

Следствие для XAltMasterCN (x_alt_master_cn.lean): инстансы master_cn7/…/
master_cn23 освобождаются от hn1/hnp — достаточно hcopn (для n без
ограничения n < p); см. xam_all_cn23 (§6). Правило имён: только ПОЛНЫЕ
имена. БЕЗ sorry/axiom/admit/unsafe.
-/

noncomputable section

open scoped BigOperators

namespace XAltMasterAll

-- ============================================================
-- §1. ЦИФРЫ И X(n/P) ЗАВИСЯТ ОТ n ТОЛЬКО ЧЕРЕЗ n % p
-- ============================================================

/-- Остатки длинного деления: r_i(n) = (n·b^i) % p = ((n%p)·b^i) % p —
r_i зависит от n только через n mod p: (a·c) % p = ((a%p)·c) % p
(Nat.mul_mod + Nat.mod_mod; b^i не редуцируется: (a%p) в паре с (c%p)
снимается тем же Nat.mul_mod для a' = a%p, т.к. (a%p)%p = a%p). -/
lemma xam_r_mod (p b n i : ℕ) :
    XAltNumerator.xn_r p b n i = XAltNumerator.xn_r p b (n % p) i := by
  unfold XAltNumerator.xn_r
  calc
    (n * b ^ i) % p = ((n % p) * (b ^ i % p)) % p := by
      rw [Nat.mul_mod]
    _ = ((n % p) * b ^ i) % p := by
      rw [Nat.mul_mod (n % p) (b ^ i) p, Nat.mod_mod]

/-- Цифры: d_i(n) = (b·r_i(n))/p — тоже зависят от n только через n % p. -/
lemma xam_d_mod (p b n i : ℕ) :
    XAltNumerator.xn_d p b n i = XAltNumerator.xn_d p b (n % p) i := by
  unfold XAltNumerator.xn_d
  rw [xam_r_mod p b n i]

/-- X(n/P) = X((n%p)/P): знакопеременная сумма цифр периода дроби n/P
зависит от n только через остаток n mod p (поточечно по цифрам). -/
lemma xam_X_mod (p b n : ℕ) :
    XAltNumerator.xn_X p b n = XAltNumerator.xn_X p b (n % p) := by
  unfold XAltNumerator.xn_X
  apply Finset.sum_congr rfl
  intro i hi
  rw [xam_d_mod p b n i]

-- ============================================================
-- §2. gcd(n, p) = 1 ⟹ n % p ≠ 0 (⟹ 1 ≤ n % p)
-- ============================================================

/-- Из n ⊥ p следует p ∤ n, т.е. остаток n % p отличен от 0: иначе
p | n (Nat.dvd_of_mod_eq_zero), тогда p | gcd n p (Nat.dvd_gcd) = 1
(hcopn), а простое p ≠ 1. -/
lemma xam_n_mod_ne_zero (p n : ℕ) [Fact p.Prime] (hcopn : Nat.Coprime n p) :
    n % p ≠ 0 := by
  intro hz
  have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hz
  have hpg : p ∣ Nat.gcd n p := Nat.dvd_gcd hdvd dvd_rfl
  rw [hcopn] at hpg
  have hp1 : p = 1 := Nat.dvd_one.mp hpg
  exact (Nat.Prime.ne_one (Fact.out : p.Prime)) hp1

/-- 1 ≤ n % p: из n ⊥ p (xam_n_mod_ne_zero) и 0 < n%p. -/
lemma xam_n_mod_pos (p n : ℕ) [Fact p.Prime] (hcopn : Nat.Coprime n p) :
    1 ≤ n % p := by
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (xam_n_mod_ne_zero p n hcopn))

-- ============================================================
-- §3. СИМВОЛ ЛЕЖАНДРА ЗАВИСИТ ОТ КЛАССА mod p
-- ============================================================

/-- (n/p) = ((n%p)/p): символ Лежандра — квадратичный характер
(quadraticChar (ZMod p)) класса в ZMod p (legendreSym определён через
него), а классы (n : ZMod p) и (n%p : ZMod p) совпадают
(xn_zmod_mod_natCast). -/
lemma xam_legendre_mod (p n : ℕ) [Fact p.Prime] :
    legendreSym p (n : ℤ) = legendreSym p ((n % p : ℕ) : ℤ) := by
  unfold legendreSym
  congr 1
  calc
    ((n : ℤ) : ZMod p) = (n : ZMod p) := by simp
    _ = ((n % p : ℕ) : ZMod p) := by
      exact (XAltNumerator.xn_zmod_mod_natCast p n).symm
    _ = (((n % p : ℕ) : ℤ) : ZMod p) := by simp

-- ============================================================
-- §4. ФИНАЛ: МАСТЕР-ТЕОРЕМА ДЛЯ ВСЕХ n (снято условие n < p)
-- ============================================================

/-- МАСТЕР-ТЕОРЕМА (ВСЕ числители): p простое, p ≡ 3 (mod 4), p ≥ 7;
b — первообразный корень mod p (полный период дроби 1/p), b ⊥ p; и
gcd(n, p) = 1 (числитель не кратен p — иначе цифры периода все нулевые).
Тогда ДЛЯ ЛЮБОГО n : ℕ
    X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p),
где X = Σ_{i<p−1} (−1)^i·d_i — знакопеременная сумма цифр полного периода
дроби n/P (цифры периода n/P = (n//p) + (n%p)/P зависят лишь от n%p, целая
часть не влияет), (n/p) — символ Лежандра, h₋ — «сумма Дирихле».
Доказательство: X(n) = X(n%p) [xam_X_mod] → xam_master при n' = n%p
(1 ≤ n%p из n ⊥ p, n%p < p — mod_lt) → легенда: (n%p) = (n) [xam_legendre_mod]
→ ring/rfl. -/
theorem xam_all (p b n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hcopn : Nat.Coprime n p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    XAltNumerator.xn_X p b n
      = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := by
  have hm1 : 1 ≤ n % p := xam_n_mod_pos p n hcopn
  have hm2 : n % p < p := Nat.mod_lt n (Nat.Prime.pos (Fact.out : p.Prime))
  have hXm : XAltNumerator.xn_X p b (n % p)
      = -(legendreSym p (((n % p) : ℕ) : ℤ)) * ((b : ℤ) + 1)
          * XAltHminus.hminus p := by
    exact XAltMaster.xam_master (p := p) (b := b) (n := n % p) hp7 hp4 hcop hord hm1 hm2
  calc
    XAltNumerator.xn_X p b n
        = XAltNumerator.xn_X p b (n % p) := xam_X_mod p b n
    _ = -(legendreSym p (((n % p) : ℕ) : ℤ)) * ((b : ℤ) + 1)
          * XAltHminus.hminus p := hXm
    _ = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := by
      rw [← xam_legendre_mod p n]

-- ============================================================
-- §5. ЧИСЛЕННЫЕ ПРОВЕРКИ (n ≥ p: целая часть не влияет на цифры)
-- ============================================================

/-- X(25/23) = X(2/23): 25 = 23·1 + 2, цифры 25/23 и 2/23 совпадают
(25 > 23 — целая часть 1 на цифры не влияет). -/
example : XAltNumerator.xn_X 23 5 25 = XAltNumerator.xn_X 23 5 2 := by
  norm_num [XAltNumerator.xn_X, XAltNumerator.xn_d, XAltNumerator.xn_r,
    XAltNumerator.xn_sgn]

/-- X(25/23) = −18: (2/23) = 1 (23 ≡ 7 mod 8), −(b+1)·h₋(23) = −6·3 = −18. -/
example : XAltNumerator.xn_X 23 5 25 = -18 := by
  norm_num [XAltNumerator.xn_X, XAltNumerator.xn_d, XAltNumerator.xn_r,
    XAltNumerator.xn_sgn]

/-- X(48/23) = −18: 48 = 23·2 + 2 — снова остаток 2 (mod 23). -/
example : XAltNumerator.xn_X 23 5 48 = -18 := by
  norm_num [XAltNumerator.xn_X, XAltNumerator.xn_d, XAltNumerator.xn_r,
    XAltNumerator.xn_sgn]

-- ============================================================
-- §6. ПРИМЕНЕНИЕ: classNumber-ФОРМА БЕЗ hn1/hnp (для XAltMasterCN)
-- ============================================================

/-- МАСТЕР-ТЕОРЕМА (classNumber-форма, p = 23, b = 5) для ВСЕХ n ⊥ 23:
X_{T/2}(n/23) = −(n/23)·6·classNumber K23 — БЕЗ условий 1 ≤ n, n < 23
(ср. XAltMasterCN.master_cn23: там требовались hn1/hnp; здесь достаточно
hcopn — остаток n%23 попадает в 1..22, и xam_all снимает ограничение).
Сборка: xam_all (p=23, b=5, hord23 — XAltMasterCN.hord23) →
hminus23_eq_three (h₋(23) = 3) → classNumber_K23_eq_three (classNumber = 3). -/
theorem xam_all_cn23 (n : ℕ) (hcopn : Nat.Coprime n 23) :
    XAltNumerator.xn_X 23 5 n
      = -(legendreSym 23 (n : ℤ)) * 6 * (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  have hX := xam_all (p := 23) (b := 5) (n := n)
    (hp7 := by norm_num) (hp4 := by norm_num) (hcop := by norm_num)
    hcopn (hord := XAltMasterCN.hord23)
  calc
    XAltNumerator.xn_X 23 5 n
        = -(legendreSym 23 (n : ℤ)) * (((5 : ℕ) : ℤ) + 1) * XAltHminus.hminus 23 := hX
    _ = -(legendreSym 23 (n : ℤ)) * 6 * XAltHminus.hminus 23 := by norm_num
    _ = -(legendreSym 23 (n : ℤ)) * 6 * 3 := by rw [XAltMasterCN.hminus23_eq_three]
    _ = -(legendreSym 23 (n : ℤ)) * 6 * (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
      rw [WitnessP23.classNumber_K23_eq_three]
      norm_num

/-- Конкретика: n = 25 > 23 = p в classNumber-форме: X(25/23)
= −(25/23)·6·classNumber K23, где (25/23) = (2/23) = 1, classNumber = 3
(в правой части после подстановок стоит −18; численно проверено в §5). -/
example (hcopn : Nat.Coprime 25 23) :
    XAltNumerator.xn_X 23 5 25
      = -(legendreSym 23 (25 : ℤ)) * 6 * (NumberField.classNumber (WitnessP23.K23) : ℤ) := by
  exact xam_all_cn23 25 hcopn

-- ============================================================
-- §7. ВЫРОЖДЕННЫЙ СЛУЧАЙ p ∣ n: ЦИФРЫ ПЕРИОДА n/P НУЛЕВЫЕ
--      (n кратно p ⟹ X(n/P) = 0; используется для xam_all_full §8)
-- ============================================================

/-- Остаток длинного деления r_i(n) = (n·b^i) % p равен 0, если p ∣ n:
p | n·b^i (p ∣ n и n ∣ n·b^i — Nat.dvd_mul_right), остаток по модулю p
числа, кратного p, равен 0 (Nat.mod_eq_zero_of_dvd). -/
lemma xn_r_zero_of_dvd (p b n i : ℕ) (hpdiv : p ∣ n) :
    XAltNumerator.xn_r p b n i = 0 := by
  unfold XAltNumerator.xn_r
  exact Nat.mod_eq_zero_of_dvd (dvd_trans hpdiv (Nat.dvd_mul_right n (b ^ i)))

/-- Цифра d_i(n) = (b·r_i(n))/p = 0 при p ∣ n (остаток r_i = 0
⟹ (b·0)/p = 0). -/
lemma xn_d_zero_of_dvd (p b n i : ℕ) (hpdiv : p ∣ n) :
    XAltNumerator.xn_d p b n i = 0 := by
  unfold XAltNumerator.xn_d
  rw [xn_r_zero_of_dvd p b n i hpdiv]
  simp

/-- Символ Лежандра (n/p) = 0 при p ∣ n: legendreSym.eq_zero_iff — символ
равен 0 тогда и только тогда, когда класс (n : ZMod p) нулевой. -/
lemma xam_legendre_zero_of_dvd (p n : ℕ) [Fact p.Prime] (hpdiv : p ∣ n) :
    legendreSym p (n : ℤ) = 0 := by
  rw [legendreSym.eq_zero_iff]
  have hcast : ((n : ℤ) : ZMod p) = (n : ZMod p) := by simp
  rw [hcast]
  exact (ZMod.natCast_eq_zero_iff n p).mpr hpdiv

/-- ВЫРОЖДЕННЫЙ СЛУЧАЙ мастер-теоремы при p ∣ n (числитель кратен периоду):
все остатки r_i(n) = (n·b^i) % p равны 0 (xn_r_zero_of_dvd), все цифры
d_i(n) = (b·r_i)/p равны 0 (xn_d_zero_of_dvd), поэтому знакопеременная
сумма X(n/P) = Σ sgn·0 = 0. Это согласуется с правой частью xam_all_full,
где (n/p) = 0 для p | n (см. §8). Параметры hp4/hord сохраняются для
единообразия с xam_all (в доказательстве не используются — цифры обнуляются
поточечно без предположений о b). -/
theorem xam_p_dvd (p b n : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hord : orderOf (b : ZMod p) = p - 1) (hpdiv : p ∣ n) :
    XAltNumerator.xn_X p b n = 0 := by
  -- hp4/hord фиксированы сигнатурой ради единообразия с xam_all; цифры
  -- обнуляются поточечно и без них — ссылаемся формально:
  have _h4 : p % 4 = 3 := hp4
  have _ho : orderOf (b : ZMod p) = p - 1 := hord
  unfold XAltNumerator.xn_X
  apply Finset.sum_eq_zero
  intro i hi
  rw [xn_d_zero_of_dvd p b n i hpdiv]
  simp
-- ============================================================
-- §8. ПОЛНАЯ БЕЗУСЛОВНАЯ МАСТЕР-ТЕОРЕМА (для ВСЕХ n, БЕЗ gcd(n, p) = 1)
-- ============================================================

/-- МАСТЕР-ТЕОРЕМА, ПОЛНАЯ версия (ВСЕ n : ℕ, без условия n ⊥ p):
p простое, p ≡ 3 (mod 4), p ≥ 7; b — первообразный корень mod p (hord),
b ⊥ p (hcop). Тогда ДЛЯ ЛЮБОГО числителя n
    X_{T/2}(n/P) = −(n/p)·(b+1)·h₋(p),
включая вырожденный случай p ∣ n: обе стороны равны 0 (X = 0 — все цифры
периода нулевые [xam_p_dvd]; (n/p) = 0 [xam_legendre_zero_of_dvd]).
Доказательство: разбор по p ∣ n; в ветви ¬ p ∣ n простое p даёт
gcd(n, p) = 1 (Nat.Prime.coprime_iff_not_dvd) → xam_all. -/
theorem xam_all_full (p b n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    XAltNumerator.xn_X p b n
      = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := by
  by_cases h : p ∣ n
  · have hX : XAltNumerator.xn_X p b n = 0 := XAltMasterAll.xam_p_dvd p b n hp4 hord h
    have hL : legendreSym p (n : ℤ) = 0 := XAltMasterAll.xam_legendre_zero_of_dvd p n h
    rw [hX, hL]
    simp
  · have hcopn : Nat.Coprime n p := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 h
    exact XAltMasterAll.xam_all p b n hp7 hp4 hcop hcopn hord

end XAltMasterAll
