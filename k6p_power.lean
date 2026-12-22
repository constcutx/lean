import k6p_basis_close
import param_power

/-!
# k6p_power.lean — UFD-МЕХАНИКА PowerCoeff И ЛОКАЛЬНЫЕ χ-ФОРМУЛЫ для K6p = ℚ(√−6p)
(namespace `K6pPower`; пятый файл K6p-конвейера; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

ПОРТ `k5p_power.lean`/`k2p_power.lean` на T2-шаблон K6p = ℚ(√−6p) (ω² = −6p,
f6 = X² + 6p, 𝓞 = ℤ[ω], tr ω = 0): счёт идеалов aK(K6p, n) = #{I : absNorm I = n}
и локальные χ_{−24p}-формулы для ζ_{K6p}(s) = ζ(s)·L(s, χ_{−24p}),
χ_{−24p}(a) = χ₄(a)·χ₈(a)·(a/3)·(a/p) = `K6pGround.chi6p p a`.

МЕХАНИЗМ (важно): общий UFD-слой (`ParamPower.PowerCoeff`: aK_inert_pow_general,
aK_inert_pow_odd_general, aK_split_pow_general, aK_ramified_pow_general,
zetaCoeff_inert_pow_general, aK_mul_of_coprime_general) уже ПАРАМЕТРИЧЕСКИЙ по
произвольному `[Field K] [NumberField K]`; поэтому порт на K6p = ИНСТАНЦИРОВАНИЕ
при K := K6P p (0 новой математики); файл даёт K6p-имена/типы (aK6p, *_pow-формулы)
и ДОКАЗЫВАЕТ локальные χ-формулы, инстанцируя готовые KD-данные k6p_kd.

ОТЛИЧИЕ K6p (vs k5p/k2p): ТРИ разветвлённых простых — 2, 3 и p (в k5p/k2p — два),
и p = 3 исключён конвейером (6·3 = 18 не бесквадратно, ℤ[√−18] ≠ 𝓞(ℚ(√−2))):
KD-слой k6p_kd (экспонента exponent(ω) = 1) применим только при p ≠ 3, поэтому
все инстанциации §3 и главная теорема §4 несут `hp3' : p ≠ 3` (как k6p_kd/
k6p_basis_close: публичные обёртки принимают hp3' явным аргументом).

  §1 `aK6p`            : счёт идеалов нормы n для K6p (= aK (K6P p));
      `aK6p_zero/one`  : aK(0) = aK(1) = 1 (нужны для мультипликативности без
                         гипотез о ненулевых сомножителях);
  §2 общие формулы     : aK6p_inert_pow(inert, N(P)=q², чётные), aK6p_inert_pow_odd,
      aK6p_split_pow (split, N(A)=N(B)=q), aK6p_ramified_pow (ramified, N(P)=q),
      zetaCoeff6p_inert_pow, aK6p_mul_of_coprime;
  §3 ПОЛНЫЕ инстанциации по KD-классификации k6p_kd (без свободных данных):
      aK6p_two_pow   : aK (2^k) = 1  (𝔭₂ = PramTwoKD, N = 2, primesOver_two_eq);
      aK6p_three_pow : aK (3^k) = 1  (𝔭₃ = PramThreeKD, N = 3 — «слой тройки»);
      aK6p_p_pow     : aK (p^k) = 1  (𝔭_p = PramPKD,   N = p, primesOver_p_eq);
      aK6p_split_of_root    (корень f6 mod q, q ∉ {2,3,p}): aK (q^k) = k+1;
      aK6p_inert[_odd]_of_no_root (корней нет): aK (q^{2j}) = 1, aK (q^{2j+1}) = 0;
  §4 ЛОКАЛЬНЫЕ χ-формулы: `local_power_goal_K6p_proved`:
        ∀ q простое, k: zetaCoeff (K6P p) (q^k) = Σ_{i=0}^{k} χ_{−24p}(q)^i,
      где локальные значения дают МОСТЫ k6p_qr/k6p_kd:
        q = 2      : χ = 0 (chi6p_two),   aK = 1   (разветвление, §3);
        q = 3      : χ = 0 (chi6p_three), aK = 1   (разветвление, §3; НОВОЕ vs k2p);
        q = p      : χ = 0 (chi6p_self),  aK = 1   (разветвление, §3);
        корень есть: χ = +1 (root_iff_chi6p), aK = k+1     (расщепление);
        корней нет : χ = −1 (no_root_iff_chi6p_neg), aK = (1+(−1)^k)/2 (инерция);
  §5 ЦЕЛИ k6p_identity (`local_power_goal_K6p` ЗАКРЫТА):
      `aK_mul_goal_K6p` def + `aK_mul_goal_K6p_proved` (безусловная форма:
      ∀ m n, Coprime m n ⟹ ...; случаи нулей — через aK(0) = aK(1) = 1);
      `coeff_identity_goal_K6p` def: ∀ n ≠ 0: zetaCoeff (K6P p) n =
      Σ_{d|n} χ_{−24p}(d) — ОСТАТОК для k6p_identity, см. `coeff_identity_reduction_goal_K6p`
      и сводку в конце файла.
  §6 ВИТРИНЫ p = 7: aK(0) = 1, aK(1) = 1, aK(2) = 1, aK(3) = 1, aK(4) = 1,
      aK(5) = 0 (5 инертно), aK(7) = 1, aK(13) = 2 (13 расщепляется), aK(25) = 1,
      aK(26) = 2 (мультипликативность 2·13); p = 11: aK(3) = 1, aK(5) = 2;
      p = 23: aK(5) = 0 (5 инертно).

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k6p_power --olean
-/

set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticFactor
open K6pGround

namespace K6pPower

-- =====================================================================
-- §0. ЭЛЕМЕНТАРНЫЕ СУММЫ (χ = 0 / χ = 1 / χ = −1 в локальных формулах)
-- =====================================================================

/-- Σ_{i=0}^{k} 1^i = k+1 (расщепление: χ(q) = 1). -/
lemma sum_one_pow_range (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (1 : ℂ) ^ i) = (k + 1 : ℂ) := by
  simp

/-- Σ_{i=0}^{k} 0^i = 1 (разветвление: χ(q) = 0; 0^0 = 1). -/
lemma sum_zero_pow_range (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (0 : ℂ) ^ i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp

-- =====================================================================
-- §1. aK ДЛЯ K6p: ОПРЕДЕЛЕНИЕ (СЧЁТ ИДЕАЛОВ НОРМЫ n) И БАЗА
-- =====================================================================

/-- aK6p p n = число целых идеалов 𝓞(K6p) нормы n (K6p = ℚ(√−6p)):
инстанцирование общего `AnalyticFactor.aK` при K := K6P p — аналог `aK K7`/
`aK K11` конвейеров, но поле параметрическое. -/
abbrev aK6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (n : ℕ) : ℕ :=
  aK (K6P p) n

/-- aK6p 0 = 1: единственный идеал нормы 0 — нулевой (⊥). -/
lemma aK6p_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    aK (K6P p) 0 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊥, Ideal.absNorm_bot⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hI)

/-- aK6p 1 = 1: единственный идеал нормы 1 — единичный (⊤). -/
lemma aK6p_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    aK (K6P p) 1 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊤, Ideal.absNorm_top⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI)

-- =====================================================================
-- §2. ОБЩИЕ ФОРМУЛЫ ПРОСТЫХ СТЕПЕНЕЙ (инстанцирование ParamPower.PowerCoeff
--     при K := K6P p; данные о q передаются гипотезами, как в param_power)
-- =====================================================================

/-- порт `PowerCoeff.aK_inert_pow_general`: инертное q (единственный простой P
над (q), N(P) = q²) ⟹ aK6p (q^{2j}) = 1 (единственный идеал P^j). -/
theorem aK6p_inert_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K6P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K6P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K6P p) (q ^ (2 * j)) = 1 :=
  ParamPower.PowerCoeff.aK_inert_pow_general (K := K6P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_inert_pow_odd_general`: при инертном q идеалов нормы
q^{2j+1} нет. -/
theorem aK6p_inert_pow_odd (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K6P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K6P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K6P p) (q ^ (2 * j + 1)) = 0 :=
  ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K6P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_split_pow_general`: расщеплённое q (A ≠ B простые над
(q), N(A) = N(B) = q) ⟹ aK6p (q^k) = k+1 (идеалы A^i·B^{k−i}). -/
theorem aK6p_split_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (A B : Ideal (𝓞 (K6P p)))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 (K6P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) (k : ℕ) :
    aK (K6P p) (q ^ k) = k + 1 :=
  ParamPower.PowerCoeff.aK_split_pow_general (K := K6P p) hq A B hAnorm hBnorm
    hAB hApr hBpr hcover k

/-- порт `PowerCoeff.aK_ramified_pow_general`: разветвлённое q (единственный
простой P над (q), N(P) = q) ⟹ aK6p (q^k) = 1 (единственный идеал P^k). -/
theorem aK6p_ramified_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K6P p)))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 (K6P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK (K6P p) (q ^ k) = 1 :=
  ParamPower.PowerCoeff.aK_ramified_pow_general (K := K6P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.zetaCoeff_inert_pow_general`: ζ-форма инерции
zetaCoeff (K6P p) (q^k) = (1+(−1)^k)/2. -/
theorem zetaCoeff6p_inert_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K6P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K6P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff (K6P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K6P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.aK_mul_of_coprime_general`: мультипликативность aK6p по
взаимно простым сомножителям (m, n ≠ 0). -/
theorem aK6p_mul_of_coprime (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    aK (K6P p) (m * n) = aK (K6P p) m * aK (K6P p) n :=
  ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K6P p) hm hn hcop

-- =====================================================================
-- §3. ПОЛНЫЕ ИНСТАНЦИАЦИИ ПО KD-КЛАССИФИКАЦИИ k6p_kd
--     (нормы q/q²/2/3/p; данные о q берутся из PsplitA/B, PinertKD,
--      PramTwoKD, PramThreeKD, PramPKD — свободных гипотез не остаётся;
--      всё при p ≠ 3: экспоненциальный слой k6p_kd требует 𝓞 = ℤ[ω])
-- =====================================================================

/-- РАЗВЕТВЛЕНИЕ 2: aK (2^k) = 1 (𝔭₂ = PramTwoKD, N(𝔭₂) = 2,
единственность — `primesOver_two_eq`); 2 | D = −24p. -/
theorem aK6p_two_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (k : ℕ) :
    aK (K6P p) (2 ^ k) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K6P p) (q := 2)
    (by norm_num : Nat.Prime 2)
    (P := ((K6pKD.PramTwoKD (p := p) : K6pKD.OverQ p 2) : Ideal (𝓞 (K6P p))))
    (K6pKD.PramTwoKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K6pKD.primesOver_two_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАЗВЕТВЛЕНИЕ 3 («слой тройки», НОВОЕ vs k2p): aK (3^k) = 1
(𝔭₃ = PramThreeKD, N(𝔭₃) = 3, единственность — `primesOver_three_eq`). -/
theorem aK6p_three_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (k : ℕ) :
    aK (K6P p) (3 ^ k) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K6P p) (q := 3)
    (by norm_num : Nat.Prime 3)
    (P := ((K6pKD.PramThreeKD (p := p) : K6pKD.OverQ p 3) : Ideal (𝓞 (K6P p))))
    (K6pKD.PramThreeKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K6pKD.primesOver_three_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАЗВЕТВЛЕНИЕ p: aK (p^k) = 1 (𝔭_p = PramPKD, N(𝔭_p) = p,
единственность — `primesOver_p_eq`). -/
theorem aK6p_p_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (k : ℕ) :
    aK (K6P p) (p ^ k) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K6P p) (q := p)
    (Fact.out : p.Prime)
    (P := ((K6pKD.PramPKD (p := p) : K6pKD.OverQ p p) : Ideal (𝓞 (K6P p))))
    (K6pKD.PramPKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K6pKD.primesOver_p_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАСЩЕПЛЕНИЕ q ∉ {2,3,p} (корень f6 mod q есть): aK (q^k) = k+1
(A = PsplitA, B = PsplitB — нормы q, A ≠ B; покрытие — `primesOver_split_eq`). -/
theorem aK6p_split_of_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p)
    {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    aK (K6P p) (q ^ k) = k + 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  let A : Ideal (𝓞 (K6P p)) :=
    ((K6pKD.PsplitA (p := p) (q := q) hx : K6pKD.OverQ p q) : Ideal (𝓞 (K6P p)))
  let B : Ideal (𝓞 (K6P p)) :=
    ((K6pKD.PsplitB (p := p) (q := q) hx : K6pKD.OverQ p q) : Ideal (𝓞 (K6P p)))
  have hAnorm : Ideal.absNorm A = q := K6pKD.PsplitA_norm (p := p) (q := q) hx
  have hBnorm : Ideal.absNorm B = q := K6pKD.PsplitB_norm (p := p) (q := q) hx
  have hAB : A ≠ B := K6pKD.PsplitA_ne_PsplitB (p := p) (q := q) hq2 hq3 hpq hx
  have hApr : A.IsPrime := (K6pKD.PsplitA (p := p) (q := q) hx : K6pKD.OverQ p q).2.1
  have hBpr : B.IsPrime := (K6pKD.PsplitB (p := p) (q := q) hx : K6pKD.OverQ p q).2.1
  have hcover : ∀ (Q : Ideal (𝓞 (K6P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B := by
    intro Q hQpr hQlies
    rcases K6pKD.primesOver_split_eq (p := p) (q := q) hx ⟨Q, hQpr, hQlies⟩ with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  exact ParamPower.PowerCoeff.aK_split_pow_general (K := K6P p) (q := q)
    (Fact.out : q.Prime) A B hAnorm hBnorm hAB hApr hBpr hcover k

/-- ИНЕРЦИЯ q ∉ {2,3,p} (корней f6 mod q нет), чётная степень: aK (q^{2j}) = 1
(P = PinertKD, N(P) = q², единственность — `primesOver_inert_eq`). -/
theorem aK6p_inert_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) (j : ℕ) :
    aK (K6P p) (q ^ (2 * j)) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_inert_pow_general (K := K6P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K6pKD.PinertKD (p := p) (q := q) hnroot : K6pKD.OverQ p q) :
      Ideal (𝓞 (K6P p))))
    (K6pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K6pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ q ∉ {2,3,p} (корней нет), нечётная степень: идеалов нормы q^{2j+1} нет. -/
theorem aK6p_inert_odd_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) (j : ℕ) :
    aK (K6P p) (q ^ (2 * j + 1)) = 0 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K6P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K6pKD.PinertKD (p := p) (q := q) hnroot : K6pKD.OverQ p q) :
      Ideal (𝓞 (K6P p))))
    (K6pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K6pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ в форме `if Even k then 1 else 0` (порт `ParamPower.aK_pow_inert`). -/
theorem aK6p_inert_pow_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    aK (K6P p) (q ^ k) = if Even k then 1 else 0 := by
  classical
  by_cases hE : Even k
  · have hif : (if Even k then 1 else 0) = 1 := by simp [hE]
    rw [hif]
    rcases hE with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    exact aK6p_inert_of_no_root (p := p) (q := q) hp3' hnroot j
  · have hif : (if Even k then 1 else 0) = 0 := by simp [hE]
    rw [hif]
    rcases Nat.even_or_odd k with h | h
    · exact absurd h hE
    · rcases h with ⟨j, hj⟩
      have hk : k = 2 * j + 1 := by omega
      rw [hk]
      exact aK6p_inert_odd_of_no_root (p := p) (q := q) hp3' hnroot j

/-- ζ-ФОРМА инерции для K6p: zetaCoeff (q^k) = (1+(−1)^k)/2 (P = PinertKD). -/
theorem zetaCoeff6p_inert_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    zetaCoeff (K6P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K6P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K6pKD.PinertKD (p := p) (q := q) hnroot : K6pKD.OverQ p q) :
      Ideal (𝓞 (K6P p))))
    (K6pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K6pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

-- =====================================================================
-- §4. ЛОКАЛЬНЫЕ χ_{−24p}-ФОРМУЛЫ: χ_{−24p} = χ₄·χ₈·(·/3)·(·/p) = `chi6p`
-- =====================================================================

/-- G4-КИРПИЧ k6p_identity (локальные формулы простых степеней): для любого
простого q и k:
  zetaCoeff (K6P p) (q^k) = Σ_{i=0}^{k} χ_{−24p}(q)^i,  χ_{−24p}(q) = chi6p p q.
Разбор: q = 2/3/p — разветвление (χ = 0, aK = 1); корень f6 mod q есть —
расщепление (χ = +1 по `root_iff_chi6p`, aK = k+1); корней нет — инерция
(χ = −1 по `no_root_iff_chi6p_neg`, aK = (1+(−1)^k)/2). ЗАКРЫТ ниже (при p ≠ 3:
инстанциации §3 опираются на экспоненциальный слой k6p_kd). -/
def local_power_goal_K6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ q : ℕ, q.Prime → ∀ k : ℕ,
    zetaCoeff (K6P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi6p p (q : ℤ) : ℂ) ^ i

/-- ГЛАВНАЯ ТЕОРЕМА §4: локальные χ_{−24p}-формулы ДОКАЗАНЫ для K6p (КИРПИЧ
`local_power_goal_K6p` закрыт при p ≠ 3) — инстанцирование KD-классификации
k6p_kd и QR-мостов k6p_qr, без свободных гипотез кроме p ≠ 3 (исключение
конвейера: 6·3 = 18 не бесквадратно, ℤ[√−18] ≠ 𝓞(ℚ(√−2))). -/
theorem local_power_goal_K6p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) : local_power_goal_K6p p := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  intro q hq k
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq2 : q = 2
  · -- q = 2: разветвление «слой двойки», χ = 0, aK (2^k) = 1
    rw [hq2]
    have hchiC : (chi6p p (((2 : ℕ)) : ℤ) : ℂ) = 0 := by
      rw [show (((2 : ℕ)) : ℤ) = (2 : ℤ) by norm_num, K6pQR.chi6p_two (p := p)]
      norm_num
    unfold zetaCoeff
    rw [aK6p_two_pow (p := p) hp3' k, hchiC, sum_zero_pow_range k]
    norm_num
  · by_cases hq3 : q = 3
    · -- q = 3: разветвление «слой тройки» (НОВОЕ vs k2p), χ = 0, aK (3^k) = 1
      rw [hq3]
      have hchiC : (chi6p p (((3 : ℕ)) : ℤ) : ℂ) = 0 := by
        rw [show (((3 : ℕ)) : ℤ) = (3 : ℤ) by norm_num, K6pQR.chi6p_three (p := p)]
        norm_num
      unfold zetaCoeff
      rw [aK6p_three_pow (p := p) hp3' k, hchiC, sum_zero_pow_range k]
      norm_num
    · by_cases hpq : q = p
      · -- q = p: разветвление, χ = 0, aK (p^k) = 1
        rw [hpq]
        have hchiC : (chi6p p (((p : ℕ)) : ℤ) : ℂ) = 0 := by
          rw [K6pQR.chi6p_self (p := p)]
          norm_num
        unfold zetaCoeff
        rw [aK6p_p_pow (p := p) hp3' k, hchiC, sum_zero_pow_range k]
        norm_num
      · by_cases hroot : ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0
        · -- расщепление: χ = +1 (root_iff_chi6p), aK (q^k) = k+1
          rcases hroot with ⟨x, hx⟩
          have hchi : chi6p p (q : ℤ) = 1 :=
            (K6pKD.root_iff_chi6p (p := p) (q := q) hq2 hq3 hpq).mp ⟨x, hx⟩
          have hchiC : (chi6p p (q : ℤ) : ℂ) = 1 := by
            rw [hchi]
            norm_num
          unfold zetaCoeff
          rw [aK6p_split_of_root (p := p) (q := q) hp3' hq2 hq3 hpq hx k, hchiC,
            sum_one_pow_range k]
          push_cast
          ring
        · -- инерция: χ = −1 (no_root_iff_chi6p_neg), aK = (1+(−1)^k)/2
          have hchi : chi6p p (q : ℤ) = -1 :=
            (K6pKD.no_root_iff_chi6p_neg (p := p) (q := q) hq2 hq3 hpq).mpr hroot
          have hchiC : (chi6p p (q : ℤ) : ℂ) = -1 := by
            rw [hchi]
            norm_num
          rw [zetaCoeff6p_inert_of_no_root (p := p) (q := q) hp3' hroot k, hchiC]
          exact (sum_negOne_pow_range k).symm

/-- Развёрнутая форма кирпича G4 (для k6p_identity): локальная χ_{−24p}-формула
простых степеней при любом простом q (p ≠ 3). -/
theorem zetaCoeff6p_local (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K6P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi6p p (q : ℤ) : ℂ) ^ i :=
  local_power_goal_K6p_proved (p := p) hp3' q hq k

-- =====================================================================
-- §5. ЦЕЛИ k6p_identity: мультипликативность и коэффициентное тождество
-- =====================================================================

/-- КИРПИЧ k6p_identity: мультипликативность aK6p по взаимно простым m, n
(безусловная форма, как `ParamIdentity.aK_mul_goal`; случаи m = 0 / n = 0
закрыты aK(0) = aK(1) = 1). ЗАКРЫТ ниже. -/
def aK_mul_goal_K6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ m n : ℕ, Nat.Coprime m n →
    aK (K6P p) (m * n) = aK (K6P p) m * aK (K6P p) n

/-- КИРПИЧ `aK_mul_goal_K6p` ДОКАЗАН: мультипликативность aK6p по взаимно
простым (включая вырожденные m = 0: Coprime 0 n ⟹ n = 1, и симметрично). -/
theorem aK_mul_goal_K6p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    aK_mul_goal_K6p p := by
  intro m n hcop
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn1
    simp [aK6p_zero (p := p), aK6p_one (p := p)]
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      simp [aK6p_zero (p := p), aK6p_one (p := p)]
    · exact ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K6P p)
        (ne_of_gt hmpos) (ne_of_gt hnpos) hcop

/-- ИТОГОВАЯ def-ЦЕЛЬ k6p_identity (G5, форма K6p): ∀ n ≠ 0:
  a_n(K6p) = Σ_{d | n} χ_{−24p}(d),  χ_{−24p}(d) = χ₄(d)χ₈(d)(d/3)(d/p).
ОСТАТОК для k6p_identity: сборка сильной индукцией из кирпичей
`local_power_goal_K6p` (ЗАКРЫТ в §4 при p ≠ 3) и `aK_mul_goal_K6p` (ЗАКРЫТ
выше безусловно) — дословный перенос §1–3 `param_identity.lean`
(chiNat ↦ chi6p, KP p ↦ K6P p): полная мультипликативность chi6p (4 множителя:
χ₄, χ₈, (·/3), (·/p) — `ZMod.χ₄_mul`/`ZMod.χ₈_mul` + `legendreSym.mul`),
`divisorSumChi6p_mul`, `Nat.sum_divisors_prime_pow`, индукция n = q^e·m.
См. `coeff_identity_reduction_goal_K6p` и сводку в конце файла. -/
def coeff_identity_goal_K6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    zetaCoeff (K6P p) n = ∑ d ∈ n.divisors, (chi6p p (d : ℤ) : ℂ)

/-- ОСТАТОЧНАЯ ЦЕЛЬ k6p_identity: из двух кирпичей (локальные χ-формулы и
мультипликативность aK) вывести коэффициентное тождество — форма
`ParamIdentity.coeff_identity_param` для K6p. Оба кирпича в этом файле УЖЕ
ДОКАЗАНЫ (`local_power_goal_K6p_proved` при p ≠ 3, `aK_mul_goal_K6p_proved`),
поэтому замыкание сводится к переносу индукционной сборки §1–3 param_identity
с χ_p ↦ χ_{−24p} (учёт: chi6p — характер СОСТАВНОГО модуля 24p = 8·3·p, но
мультипликативность по простым сомножителям даёт `legendreSym.mul` отдельно
для mod 3 и mod p плюс мультипликативность χ₄/χ₈; аддитивных знаний о χ₄ не
требуется). -/
def coeff_identity_reduction_goal_K6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    Prop :=
  local_power_goal_K6p p → aK_mul_goal_K6p p → coeff_identity_goal_K6p p

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 23; сверка с формулами §3–§4)
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина определения: aK6p 7 0 = 1 (нулевой идеал) и aK6p 7 1 = 1. -/
example : aK6p 7 0 = 1 := aK6p_zero (p := 7)
example : aK6p 7 1 = 1 := aK6p_one (p := 7)

/-- Витрина p = 7, χ_{−168}(2) = χ₄(2)·… = 0 — разветвление 2. -/
example : chi6p 7 (2 : ℤ) = 0 := K6pQR.chi6p_two (p := 7)

/-- Витрина p = 7, χ_{−168}(3) = …·(3/3)·… = 0 — разветвление 3 («слой тройки»). -/
example : chi6p 7 (3 : ℤ) = 0 := K6pQR.chi6p_three (p := 7)

/-- Витрина p = 7, χ_{−168}(7) = …·(7/7) = 0 — разветвление p. -/
example : chi6p 7 (7 : ℤ) = 0 := K6pQR.chi6p_self (p := 7)

/-- Витрина p = 7, χ_{−168}(5) = (+1)(−1)(−1)(−1) = −1 — инерция. -/
example : chi6p 7 (5 : ℤ) = -1 := by norm_num [chi6p]

/-- Витрина p = 7, χ_{−168}(13) = (+1)(−1)(+1)(−1) = 1 — расщепление. -/
example : chi6p 7 (13 : ℤ) = 1 := by norm_num [chi6p]

/-- aK(2) = 1: 2 разветвлено (𝔭₂ = PramTwoKD, N = 2). -/
example : aK (K6P 7) 2 = 1 := by
  have h := aK6p_two_pow (p := 7) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(4) = 1: 2² (единственный идеал 𝔭₂²). -/
example : aK (K6P 7) 4 = 1 := by
  have h := aK6p_two_pow (p := 7) (by norm_num) 2
  norm_num at h
  exact h

/-- aK(3) = 1: 3 разветвлено (𝔭₃ = PramThreeKD, N = 3; «слой тройки»). -/
example : aK (K6P 7) 3 = 1 := by
  have h := aK6p_three_pow (p := 7) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(5) = 0: 5 инертно (корней X²+42 ≡ X²+2 mod 5 нет), нечётная степень. -/
example : aK (K6P 7) 5 = 0 := by
  have hnroot : ¬ ∃ x : ZMod 5, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK6p_inert_odd_of_no_root (p := 7) (q := 5) (by norm_num) hnroot 0
  norm_num at h
  exact h

/-- aK(25) = 1: 5² (единственный идеал P инертного простого, N(P) = 25). -/
example : aK (K6P 7) 25 = 1 := by
  have hnroot : ¬ ∃ x : ZMod 5, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK6p_inert_of_no_root (p := 7) (q := 5) (by norm_num) hnroot 1
  norm_num at h
  exact h

/-- aK(7) = 1: p = 7 разветвлено (𝔭₇ = PramPKD, N = 7). -/
example : aK (K6P 7) 7 = 1 := by
  have h := aK6p_p_pow (p := 7) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(13) = 2: 13 расщепляется (x = 6 — корень X²+42 ≡ X²+3 mod 13: 6² = 36 ≡ 10 ≡ −3). -/
example : aK (K6P 7) 13 = 2 := by
  have hx : (6 : ZMod 13) ^ 2 + (((6 * 7 : ℕ)) : ZMod 13) = 0 := by decide
  have h := aK6p_split_of_root (p := 7) (q := 13) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- Сверка локальной χ-формулы с таблицей: zetaCoeff(13) = 1 + χ(13) = 2. -/
example : zetaCoeff (K6P 7) 13 = 2 := by
  have h := zetaCoeff6p_local (p := 7) (by norm_num) 13 (by norm_num) 1
  norm_num [chi6p] at h
  simpa using h

/-- Сверка локальной χ-формулы «слой тройки»: zetaCoeff(3) = 1 (χ(3) = 0, aK = 1). -/
example : zetaCoeff (K6P 7) 3 = 1 := by
  have h := zetaCoeff6p_local (p := 7) (by norm_num) 3 (by norm_num) 1
  norm_num [chi6p] at h
  simpa using h

/-- Сверка цели мультипликативности на конкретных числах: aK(26) = aK(2)·aK(13) = 2. -/
example : aK (K6P 7) 26 = 2 := by
  have hmul := aK_mul_goal_K6p_proved (p := 7) 2 13 (by norm_num)
  have h2 : aK (K6P 7) 2 = 1 := by
    have h := aK6p_two_pow (p := 7) (by norm_num) 1
    norm_num at h
    exact h
  have h13 : aK (K6P 7) 13 = 2 := by
    have hx : (6 : ZMod 13) ^ 2 + (((6 * 7 : ℕ)) : ZMod 13) = 0 := by decide
    have h := aK6p_split_of_root (p := 7) (q := 13) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx 1
    norm_num at h
    exact h
  rw [show (26 : ℕ) = 2 * 13 by norm_num, hmul, h2, h13]

/-- Витрина закрытой цели §4: local_power_goal_K6p 7 (p = 7 ≠ 3). -/
example : local_power_goal_K6p 7 := local_power_goal_K6p_proved (p := 7) (by norm_num)

/-- Витрина закрытого кирпича §5: aK_mul_goal_K6p 7. -/
example : aK_mul_goal_K6p 7 := aK_mul_goal_K6p_proved (p := 7)

/-- Витрина p = 11, χ_{−264}(5) = (+1)(−1)(−1)(+1) = 1 — расщепление. -/
example : chi6p 11 (5 : ℤ) = 1 := by norm_num [chi6p]

/-- aK(3) = 1 при p = 11: 3 разветвлено. -/
example : aK (K6P 11) 3 = 1 := by
  have h := aK6p_three_pow (p := 11) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(5) = 2 при p = 11: 5 расщепляется (x = 2 — корень X²+66 ≡ X²+1 mod 5). -/
example : aK (K6P 11) 5 = 2 := by
  have hx : (2 : ZMod 5) ^ 2 + (((6 * 11 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK6p_split_of_root (p := 11) (q := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- Витрина p = 23, χ_{−552}(5) = (+1)(−1)(−1)(−1) = −1 — инерция. -/
example : chi6p 23 (5 : ℤ) = -1 := by norm_num [chi6p]

/-- aK(5) = 0 при p = 23: 5 инертно. -/
example : aK (K6P 23) 5 = 0 := by
  have hnroot : ¬ ∃ x : ZMod 5, x ^ 2 + (((6 * 23 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK6p_inert_odd_of_no_root (p := 23) (q := 5) (by norm_num) hnroot 0
  norm_num at h
  exact h

/-- Коллизия-контроль: 6p ≡ 0 (mod 2), (mod 3) и (mod p) — вход всех трёх
разветвлённых ветвей §3 (f6mod q = X², двойной корень x = 0). -/
example : ((6 * 7 : ℕ)) % 2 = 0 := by norm_num
example : ((6 * 7 : ℕ)) % 3 = 0 := by norm_num
example : ((6 * 7 : ℕ)) % 7 = 0 := by norm_num

end Showcases

-- =====================================================================
-- СВОДКА ОСТАТКА ДЛЯ k6p_identity (следующий файл конвейера)
-- ---------------------------------------------------------------------
-- В ЭТОМ файле закрыто:
--   * aK-механика K6p (§1–2): aK6p, aK6p_zero/one, все *_pow-формулы,
--     aK6p_mul_of_coprime;
--   * полные KD-инстанциации (§3, при p ≠ 3): aK6p_two_pow (норма 2),
--     aK6p_three_pow (норма 3 — «слой тройки»), aK6p_p_pow (норма p),
--     aK6p_split_of_root (нормы q), aK6p_inert[_odd]_of_no_root (нормы q²);
--   * КИРПИЧ G4 (§4): local_power_goal_K6p ЗАКРЫТ при p ≠ 3 — для каждого
--     простого q: zetaCoeff (K6P p) (q^k) = Σ χ_{−24p}(q)^i, χ_{−24p}(q) = chi6p p q;
--     развёрнутая форма — `zetaCoeff6p_local`;
--   * КИРПИЧ hmul (§5): aK_mul_goal_K6p ЗАКРЫТ безусловно.
--
-- ОСТАЁТСЯ k6p_identity (⇒ `coeff_identity_goal_K6p` = coefficient identity
-- ζ_{K6p} = ζ·L(χ_{−24p}) на уровне коэффициентов) — при p ≠ 3:
--   1. chi6p МУЛЬТИПЛИКАТИВНОСТЬ: chi6p p (a·b) = chi6p p a · chi6p p b (a, b : ℤ)
--      — четыре множителя: ZMod.χ₄_mul, ZMod.χ₈_mul, `legendreSym.mul`
--      отдельно для mod 3 и mod p (нули автоматичны);
--   2. ℂ-версия для ℕ-делителей: chi6pC d := (chi6p p (d : ℤ) : ℂ) —
--      полная мультипликативность (перенос `ParamIdentity.chiNat_mul_param`
--      с chiNat p ↦ chi6pC);
--   3. `divisorSumChi6p_mul` для chi6pC (копия `divisorSumChi_mul_param`:
--      `Nat.Coprime.divisors_mul` + `Finset.sum_product`);
--   4. `Nat.sum_divisors_prime_pow` + `chi6pC_pow`-аналог;
--   5. сильная индукция по n (дословно §3 `param_identity.lean`:
--      n = q^e·m, e = n.factorization q; hmul + hpow + IH) — даёт
--      `coeff_identity_goal_K6p` (см. `coeff_identity_reduction_goal_K6p`);
--   6. замыкание заготовок `k6p_basis_close` (identity_chi_mul_goal,
--      identity_chi_period_goal) и (аналитика, вне k6p_identity) ζ_{K6p} =
--      ζ·L(s, χ_{−24p}) при составном модуле 24p = 8·3·p — «слой тройки»
--      (τ(χ₃) = i√3, τ(χ_{−8}) = i√8, двойной CRT; k3p6_recon.md §2.4–2.5).
--
-- Итог: математического остатка в UFD-части НЕТ; k6p_identity нужны только
-- п.1–5 (перенос сборки param_identity) и аналитический слой п.6.
-- =====================================================================

end K6pPower
