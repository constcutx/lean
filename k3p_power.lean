import k3p_basis_close
import param_power

/-!
# k3p_power.lean — UFD-МЕХАНИКА PowerCoeff И ЛОКАЛЬНЫЕ χ_{−12p}-ФОРМУЛЫ для K3p = ℚ(√−3p)
(namespace `K3pPower`; пятый файл K3p-конвейера; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

ПОРТ `k6p_power.lean`/`k5p_power.lean` на T2-шаблон K3p = ℚ(√−3p) (ω² = −3p,
f3 = X² + 3p, 𝓞 = ℤ[ω], tr ω = 0): счёт идеалов aK(K3p, n) = #{I : absNorm I = n}
и локальные χ_{−12p}-формулы для ζ_{K3p}(s) = ζ(s)·L(s, χ_{−12p}),
χ_{−12p}(a) = χ₄(a)·(a/3)·(a/p) = `K3pGround.chi3p p a`.

МЕХАНИЗМ (важно): общий UFD-слой (`ParamPower.PowerCoeff`: aK_inert_pow_general,
aK_inert_pow_odd_general, aK_split_pow_general, aK_ramified_pow_general,
zetaCoeff_inert_pow_general, aK_mul_of_coprime_general) уже ПАРАМЕТРИЧЕСКИЙ по
произвольному `[Field K] [NumberField K]`; поэтому порт на K3p = ИНСТАНЦИРОВАНИЕ
при K := K3P p (0 новой математики); файл даёт K3p-имена/типы (aK3p, *_pow-формулы)
и ДОКАЗЫВАЕТ локальные χ-формулы, инстанцируя готовые KD-данные k3p_kd.

ОСОБЫЕ СЛУЧАИ 2 И 3 (СВЕРКА С KD, `k3p_kd` §2–§3b — все три ветви разветвления
2/3/p уже классифицированы там):
  * q = 2 — РАЗВЕТВЛЁН, двойной корень x = 1 (f3 ≡ X² + 1 ≡ (X−1)² mod 2, т.к.
    3p ≡ 1 (mod 2) при p ≡ 3 (mod 4)): 𝔭₂ = `PramTwoKD` = (2, ω−1), N = 2,
    единственность — `primesOver_two_eq` (НОВАЯ ветвь vs k6p, где корень был 0);
  * q = 3 — РАЗВЕТВЛЁН, двойной корень x = 0 (f3 ≡ X² mod 3, «слой тройки»):
    𝔭₃ = `PramThreeKD` = (3, ω), N = 3, единственность — `primesOver_three_eq`;
  * q = p — РАЗВЕТВЛЁН, двойной корень x = 0: 𝔭_p = `PramPKD` = (p, ω), N = p,
    единственность — `primesOver_p_eq`.
  Во всех трёх случаях χ_{−12p}(q) = 0 (`K3pQR.chi3p_two/three/self`), aK(q^k) = 1.

ОТЛИЧИЕ K3p (vs k5p/k2p/k6p): ТРИ разветвлённых простых — 2, 3 и p (в k5p/k2p —
два), причём ветвь 2 НЕСЁТ корень 1 (уникально для конвейера: в k6p/k2p корень 0);
p = 3 исключён конвейером (3·3 = 9 не бесквадратно, ℤ[√−27] ≠ 𝓞(ℚ(√−3))):
KD-слой k3p_kd (экспонента exponent(ω) = 1) применим только при p ≠ 3, поэтому
все инстанциации §3 и главная теорема §4 несут `hp3' : p ≠ 3` (как k3p_kd/
k3p_basis_close: публичные обёртки принимают hp3' явным аргументом).

  §1 `aK3p`            : счёт идеалов нормы n для K3p (= aK (K3P p));
      `aK3p_zero/one`  : aK(0) = aK(1) = 1 (нужны для мультипликативности без
                         гипотез о ненулевых сомножителях);
  §2 общие формулы     : aK3p_inert_pow (инертное q, N(P) = q², чётные степени),
      aK3p_inert_pow_odd, aK3p_split_pow (N(A) = N(B) = q), aK3p_ramified_pow
      (единственный P, N(P) = q), zetaCoeff3p_inert_pow, aK3p_mul_of_coprime;
  §3 ПОЛНЫЕ инстанциации по KD-классификации k3p_kd (без свободных данных):
      aK3p_two_pow   : aK (2^k) = 1  (𝔭₂ = PramTwoKD, N = 2, КОРЕНЬ 1!, primesOver_two_eq);
      aK3p_three_pow : aK (3^k) = 1  (𝔭₃ = PramThreeKD, N = 3, «слой тройки»);
      aK3p_p_pow     : aK (p^k) = 1  (𝔭_p = PramPKD, N = p, primesOver_p_eq);
      aK3p_split_of_root    (корень f3 mod q, q ∉ {2,3,p}): aK (q^k) = k+1;
      aK3p_inert[_odd]_of_no_root (корней нет): aK (q^{2j}) = 1, aK (q^{2j+1}) = 0;
  §4 ЛОКАЛЬНЫЕ χ-формулы: `local_power_goal_K3p_proved`:
        ∀ q простое, k: zetaCoeff (K3P p) (q^k) = Σ_{i=0}^{k} χ_{−12p}(q)^i,
      где локальные значения дают МОСТЫ k3p_qr/k3p_kd:
        q = 2      : χ = 0 (chi3p_two),   aK = 1   (разветвление, корень 1 — НОВОЕ);
        q = 3      : χ = 0 (chi3p_three), aK = 1   (разветвление, «слой тройки»);
        q = p      : χ = 0 (chi3p_self),  aK = 1   (разветвление, §3);
        корень есть: χ = +1 (root_iff_chi3p), aK = k+1     (расщепление);
        корней нет : χ = −1 (no_root_iff_chi3p_neg), aK = (1+(−1)^k)/2 (инерция);
  §5 ЦЕЛИ k3p_identity (`local_power_goal_K3p` ЗАКРЫТА):
      `aK_mul_goal_K3p` def + `aK_mul_goal_K3p_proved` (безусловная форма:
      ∀ m n, Coprime m n ⟹ ...; случаи нулей — через aK(0) = aK(1) = 1);
      `coeff_identity_goal_K3p` def: ∀ n ≠ 0: zetaCoeff (K3P p) n =
      Σ_{d|n} χ_{−12p}(d) — ОСТАТОК для k3p_identity, см.
      `coeff_identity_reduction_goal_K3p` и сводку в конце файла.
  §6 ВИТРИНЫ p = 7, 11, 19: три разветвления (2 — корень 1, 3, 7), aK(2) = aK(4) = 1,
      aK(3) = 1, aK(7) = 1, aK(5) = 2 (расщепление), aK(13) = 0, aK(169) = 1 (инерция),
      aK(10) = 2 (мультипликативность 2·5); p = 11: aK(3) = 1, aK(7) = 2;
      p = 19: aK(11) = 2.

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k3p_power --olean
-/

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticFactor
open K3pGround

namespace K3pPower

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
-- §1. aK ДЛЯ K3p: ОПРЕДЕЛЕНИЕ (СЧЁТ ИДЕАЛОВ НОРМЫ n) И БАЗА
-- =====================================================================

/-- aK3p p n = число целых идеалов 𝓞(K3p) нормы n (K3p = ℚ(√−3p)):
инстанцирование общего `AnalyticFactor.aK` при K := K3P p — аналог `aK K7`/
`aK K11` конвейеров, но поле параметрическое. -/
abbrev aK3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (n : ℕ) : ℕ :=
  aK (K3P p) n

/-- aK3p 0 = 1: единственный идеал нормы 0 — нулевой (⊥). -/
lemma aK3p_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    aK (K3P p) 0 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊥, Ideal.absNorm_bot⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hI)

/-- aK3p 1 = 1: единственный идеал нормы 1 — единичный (⊤). -/
lemma aK3p_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    aK (K3P p) 1 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊤, Ideal.absNorm_top⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI)

-- =====================================================================
-- §2. ОБЩИЕ ФОРМУЛЫ ПРОСТЫХ СТЕПЕНЕЙ (инстанцирование ParamPower.PowerCoeff
--     при K := K3P p; данные о q передаются гипотезами, как в param_power)
-- =====================================================================

/-- порт `PowerCoeff.aK_inert_pow_general`: инертное q (единственный простой P
над (q), N(P) = q²) ⟹ aK3p (q^{2j}) = 1 (единственный идеал P^j). -/
theorem aK3p_inert_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K3P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K3P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K3P p) (q ^ (2 * j)) = 1 :=
  ParamPower.PowerCoeff.aK_inert_pow_general (K := K3P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_inert_pow_odd_general`: при инертном q идеалов нормы
q^{2j+1} нет. -/
theorem aK3p_inert_pow_odd (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K3P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K3P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K3P p) (q ^ (2 * j + 1)) = 0 :=
  ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K3P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_split_pow_general`: расщеплённое q (A ≠ B простые над
(q), N(A) = N(B) = q) ⟹ aK3p (q^k) = k+1 (идеалы A^i·B^{k−i}). -/
theorem aK3p_split_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (A B : Ideal (𝓞 (K3P p)))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 (K3P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) (k : ℕ) :
    aK (K3P p) (q ^ k) = k + 1 :=
  ParamPower.PowerCoeff.aK_split_pow_general (K := K3P p) hq A B hAnorm hBnorm
    hAB hApr hBpr hcover k

/-- порт `PowerCoeff.aK_ramified_pow_general`: разветвлённое q (единственный
простой P над (q), N(P) = q) ⟹ aK3p (q^k) = 1 (единственный идеал P^k). -/
theorem aK3p_ramified_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K3P p)))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 (K3P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK (K3P p) (q ^ k) = 1 :=
  ParamPower.PowerCoeff.aK_ramified_pow_general (K := K3P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.zetaCoeff_inert_pow_general`: ζ-форма инерции
zetaCoeff (K3P p) (q^k) = (1+(−1)^k)/2. -/
theorem zetaCoeff3p_inert_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (K3P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K3P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff (K3P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K3P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.aK_mul_of_coprime_general`: мультипликативность aK3p по
взаимно простым сомножителям (m, n ≠ 0). -/
theorem aK3p_mul_of_coprime (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    aK (K3P p) (m * n) = aK (K3P p) m * aK (K3P p) n :=
  ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K3P p) hm hn hcop

-- =====================================================================
-- §3. ПОЛНЫЕ ИНСТАНЦИАЦИИ ПО KD-КЛАССИФИКАЦИИ k3p_kd
--     (нормы q/q²/2/3/p; данные о q берутся из PsplitA/B, PinertKD,
--      PramTwoKD, PramThreeKD, PramPKD — свободных гипотез не остаётся;
--      всё при p ≠ 3: экспоненциальный слой k3p_kd требует 𝓞 = ℤ[ω];
--      ветвь 2 — двойной корень 1, ветви 3 и p — корень 0, см. шапку)
-- =====================================================================

/-- РАЗВЕТВЛЕНИЕ 2 (НОВАЯ ветвь: двойной корень x = 1, 𝔭₂ = (2, ω−1)):
aK (2^k) = 1 (𝔭₂ = PramTwoKD, N(𝔭₂) = 2, единственность — `primesOver_two_eq`). -/
theorem aK3p_two_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (k : ℕ) :
    aK (K3P p) (2 ^ k) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K3P p) (q := 2)
    (by norm_num : Nat.Prime 2)
    (P := ((K3pKD.PramTwoKD (p := p) : K3pKD.OverQ p 2) : Ideal (𝓞 (K3P p))))
    (K3pKD.PramTwoKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K3pKD.primesOver_two_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАЗВЕТВЛЕНИЕ 3 («слой тройки», как в k6p: двойной корень x = 0,
𝔭₃ = (3, ω)): aK (3^k) = 1 (𝔭₃ = PramThreeKD, N(𝔭₃) = 3,
единственность — `primesOver_three_eq`). -/
theorem aK3p_three_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (k : ℕ) :
    aK (K3P p) (3 ^ k) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K3P p) (q := 3)
    (by norm_num : Nat.Prime 3)
    (P := ((K3pKD.PramThreeKD (p := p) : K3pKD.OverQ p 3) : Ideal (𝓞 (K3P p))))
    (K3pKD.PramThreeKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K3pKD.primesOver_three_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАЗВЕТВЛЕНИЕ p (двойной корень x = 0, 𝔭_p = (p, ω)): aK (p^k) = 1
(𝔭_p = PramPKD, N(𝔭_p) = p, единственность — `primesOver_p_eq`). -/
theorem aK3p_p_pow (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (k : ℕ) :
    aK (K3P p) (p ^ k) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K3P p) (q := p)
    (Fact.out : p.Prime)
    (P := ((K3pKD.PramPKD (p := p) : K3pKD.OverQ p p) : Ideal (𝓞 (K3P p))))
    (K3pKD.PramPKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K3pKD.primesOver_p_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАСЩЕПЛЕНИЕ q ∉ {2,3,p} (корень f3 mod q есть): aK (q^k) = k+1
(A = PsplitA, B = PsplitB — нормы q, A ≠ B; покрытие — `primesOver_split_eq`). -/
theorem aK3p_split_of_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p)
    {x : ZMod q} (hx : x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    aK (K3P p) (q ^ k) = k + 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  let A : Ideal (𝓞 (K3P p)) :=
    ((K3pKD.PsplitA (p := p) (q := q) hx : K3pKD.OverQ p q) : Ideal (𝓞 (K3P p)))
  let B : Ideal (𝓞 (K3P p)) :=
    ((K3pKD.PsplitB (p := p) (q := q) hx : K3pKD.OverQ p q) : Ideal (𝓞 (K3P p)))
  have hAnorm : Ideal.absNorm A = q := K3pKD.PsplitA_norm (p := p) (q := q) hx
  have hBnorm : Ideal.absNorm B = q := K3pKD.PsplitB_norm (p := p) (q := q) hx
  have hAB : A ≠ B := K3pKD.PsplitA_ne_PsplitB (p := p) (q := q) hq2 hq3 hpq hx
  have hApr : A.IsPrime := (K3pKD.PsplitA (p := p) (q := q) hx : K3pKD.OverQ p q).2.1
  have hBpr : B.IsPrime := (K3pKD.PsplitB (p := p) (q := q) hx : K3pKD.OverQ p q).2.1
  have hcover : ∀ (Q : Ideal (𝓞 (K3P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B := by
    intro Q hQpr hQlies
    rcases K3pKD.primesOver_split_eq (p := p) (q := q) hx ⟨Q, hQpr, hQlies⟩ with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  exact ParamPower.PowerCoeff.aK_split_pow_general (K := K3P p) (q := q)
    (Fact.out : q.Prime) A B hAnorm hBnorm hAB hApr hBpr hcover k

/-- ИНЕРЦИЯ q ∉ {2,3,p} (корней f3 mod q нет), чётная степень: aK (q^{2j}) = 1
(P = PinertKD, N(P) = q², единственность — `primesOver_inert_eq`). -/
theorem aK3p_inert_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) (j : ℕ) :
    aK (K3P p) (q ^ (2 * j)) = 1 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_inert_pow_general (K := K3P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K3pKD.PinertKD (p := p) (q := q) hnroot : K3pKD.OverQ p q) :
      Ideal (𝓞 (K3P p))))
    (K3pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K3pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ q ∉ {2,3,p} (корней нет), нечётная степень: идеалов нормы q^{2j+1} нет. -/
theorem aK3p_inert_odd_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) (j : ℕ) :
    aK (K3P p) (q ^ (2 * j + 1)) = 0 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K3P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K3pKD.PinertKD (p := p) (q := q) hnroot : K3pKD.OverQ p q) :
      Ideal (𝓞 (K3P p))))
    (K3pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K3pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ в форме `if Even k then 1 else 0` (порт `ParamPower.aK_pow_inert`). -/
theorem aK3p_inert_pow_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    aK (K3P p) (q ^ k) = if Even k then 1 else 0 := by
  classical
  by_cases hE : Even k
  · have hif : (if Even k then 1 else 0) = 1 := by simp [hE]
    rw [hif]
    rcases hE with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    exact aK3p_inert_of_no_root (p := p) (q := q) hp3' hnroot j
  · have hif : (if Even k then 1 else 0) = 0 := by simp [hE]
    rw [hif]
    rcases Nat.even_or_odd k with h | h
    · exact absurd h hE
    · rcases h with ⟨j, hj⟩
      have hk : k = 2 * j + 1 := by omega
      rw [hk]
      exact aK3p_inert_odd_of_no_root (p := p) (q := q) hp3' hnroot j

/-- ζ-ФОРМА инерции для K3p: zetaCoeff (q^k) = (1+(−1)^k)/2 (P = PinertKD). -/
theorem zetaCoeff3p_inert_of_no_root (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    zetaCoeff (K3P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  refine ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K3P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K3pKD.PinertKD (p := p) (q := q) hnroot : K3pKD.OverQ p q) :
      Ideal (𝓞 (K3P p))))
    (K3pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K3pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

-- =====================================================================
-- §4. ЛОКАЛЬНЫЕ χ_{−12p}-ФОРМУЛЫ: χ_{−12p} = χ₄·(·/3)·(·/p) = `chi3p`
-- =====================================================================

/-- G4-КИРПИЧ k3p_identity (локальные формулы простых степеней): для любого
простого q и k:
  zetaCoeff (K3P p) (q^k) = Σ_{i=0}^{k} χ_{−12p}(q)^i,  χ_{−12p}(q) = chi3p p q.
Разбор (СВЕРКА С KD k3p_kd §2–§3b):
  q = 2 — разветвление, χ = 0 (chi3p_two), aK = 1 (aK3p_two_pow);
          ОСОБО: двойной корень x = 1, 𝔭₂ = (2, ω−1) — НОВОЕ vs k6p;
  q = 3 — разветвление, χ = 0 (chi3p_three), aK = 1 (aK3p_three_pow);
  q = p — разветвление, χ = 0 (chi3p_self), aK = 1 (aK3p_p_pow);
  корень f3 mod q есть — расщепление (χ = +1 по `root_iff_chi3p`, aK = k+1);
  корней нет — инерция (χ = −1 по `no_root_iff_chi3p_neg`, aK = (1+(−1)^k)/2).
ЗАКРЫТ ниже (при p ≠ 3: инстанциации §3 опираются на экспоненциальный слой k3p_kd). -/
def local_power_goal_K3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ q : ℕ, q.Prime → ∀ k : ℕ,
    zetaCoeff (K3P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi3p p (q : ℤ) : ℂ) ^ i

/-- ГЛАВНАЯ ТЕОРЕМА §4: локальные χ_{−12p}-формулы ДОКАЗАНЫ для K3p (КИРПИЧ
`local_power_goal_K3p` закрыт при p ≠ 3) — инстанцирование KD-классификации
k3p_kd и QR-мостов k3p_qr, без свободных гипотез кроме p ≠ 3 (исключение
конвейера: 3·3 = 9 не бесквадратно, ℤ[√−27] ≠ 𝓞(ℚ(√−3))). -/
theorem local_power_goal_K3p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) : local_power_goal_K3p p := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  intro q hq k
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq2 : q = 2
  · -- q = 2: разветвление «ветвь 2 с корнем 1» (НОВОЕ vs k6p), χ = 0, aK (2^k) = 1
    rw [hq2]
    have hchiC : (chi3p p (((2 : ℕ)) : ℤ) : ℂ) = 0 := by
      rw [show (((2 : ℕ)) : ℤ) = (2 : ℤ) by norm_num, K3pQR.chi3p_two (p := p)]
      norm_num
    unfold zetaCoeff
    rw [aK3p_two_pow (p := p) hp3' k, hchiC, sum_zero_pow_range k]
    norm_num
  · by_cases hq3 : q = 3
    · -- q = 3: разветвление «слой тройки» (двойной корень 0), χ = 0, aK (3^k) = 1
      rw [hq3]
      have hchiC : (chi3p p (((3 : ℕ)) : ℤ) : ℂ) = 0 := by
        rw [show (((3 : ℕ)) : ℤ) = (3 : ℤ) by norm_num, K3pQR.chi3p_three (p := p)]
        norm_num
      unfold zetaCoeff
      rw [aK3p_three_pow (p := p) hp3' k, hchiC, sum_zero_pow_range k]
      norm_num
    · by_cases hpq : q = p
      · -- q = p: разветвление, χ = 0, aK (p^k) = 1
        rw [hpq]
        have hchiC : (chi3p p (((p : ℕ)) : ℤ) : ℂ) = 0 := by
          rw [K3pQR.chi3p_self (p := p)]
          norm_num
        unfold zetaCoeff
        rw [aK3p_p_pow (p := p) hp3' k, hchiC, sum_zero_pow_range k]
        norm_num
      · by_cases hroot : ∃ x : ZMod q, x ^ 2 + (((3 * p : ℕ)) : ZMod q) = 0
        · -- расщепление: χ = +1 (root_iff_chi3p), aK (q^k) = k+1
          rcases hroot with ⟨x, hx⟩
          have hchi : chi3p p (q : ℤ) = 1 :=
            (K3pKD.root_iff_chi3p (p := p) (q := q) hq2 hq3 hpq).mp ⟨x, hx⟩
          have hchiC : (chi3p p (q : ℤ) : ℂ) = 1 := by
            rw [hchi]
            norm_num
          unfold zetaCoeff
          rw [aK3p_split_of_root (p := p) (q := q) hp3' hq2 hq3 hpq hx k, hchiC,
            sum_one_pow_range k]
          push_cast
          ring
        · -- инерция: χ = −1 (no_root_iff_chi3p_neg), aK = (1+(−1)^k)/2
          have hchi : chi3p p (q : ℤ) = -1 :=
            (K3pKD.no_root_iff_chi3p_neg (p := p) (q := q) hq2 hq3 hpq).mpr hroot
          have hchiC : (chi3p p (q : ℤ) : ℂ) = -1 := by
            rw [hchi]
            norm_num
          rw [zetaCoeff3p_inert_of_no_root (p := p) (q := q) hp3' hroot k, hchiC]
          exact (sum_negOne_pow_range k).symm

/-- Развёрнутая форма кирпича G4 (для k3p_identity): локальная χ_{−12p}-формула
простых степеней при любом простом q (p ≠ 3). -/
theorem zetaCoeff3p_local (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K3P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi3p p (q : ℤ) : ℂ) ^ i :=
  local_power_goal_K3p_proved (p := p) hp3' q hq k

-- =====================================================================
-- §5. ЦЕЛИ k3p_identity: мультипликативность и коэффициентное тождество
-- =====================================================================

/-- КИРПИЧ k3p_identity: мультипликативность aK3p по взаимно простым m, n
(безусловная форма, как `ParamIdentity.aK_mul_goal`; случаи m = 0 / n = 0
закрыты aK(0) = aK(1) = 1). ЗАКРЫТ ниже. -/
def aK_mul_goal_K3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ m n : ℕ, Nat.Coprime m n →
    aK (K3P p) (m * n) = aK (K3P p) m * aK (K3P p) n

/-- КИРПИЧ `aK_mul_goal_K3p` ДОКАЗАН: мультипликативность aK3p по взаимно
простым (включая вырожденные m = 0: Coprime 0 n ⟹ n = 1, и симметрично). -/
theorem aK_mul_goal_K3p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    aK_mul_goal_K3p p := by
  intro m n hcop
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn1
    simp [aK3p_zero (p := p), aK3p_one (p := p)]
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      simp [aK3p_zero (p := p), aK3p_one (p := p)]
    · exact ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K3P p)
        (ne_of_gt hmpos) (ne_of_gt hnpos) hcop

/-- ИТОГОВАЯ def-ЦЕЛЬ k3p_identity (G5, форма K3p): ∀ n ≠ 0:
  a_n(K3p) = Σ_{d | n} χ_{−12p}(d),  χ_{−12p}(d) = χ₄(d)·(d/3)·(d/p).
ОСТАТОК для k3p_identity: сборка сильной индукцией из кирпичей
`local_power_goal_K3p` (ЗАКРЫТ в §4 при p ≠ 3) и `aK_mul_goal_K3p` (ЗАКРЫТ
выше безусловно) — дословный перенос §1–3 `param_identity.lean`
(chiNat ↦ chi3p, KP p ↦ K3P p): полная мультипликативность chi3p (три множителя:
χ₄, (·/3), (·/p) — `ZMod.χ₄_mul` + `legendreSym.mul`), `divisorSumChi3p_mul`,
`Nat.sum_divisors_prime_pow`, индукция n = q^e·m. См.
`coeff_identity_reduction_goal_K3p` и сводку в конце файла. -/
def coeff_identity_goal_K3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    zetaCoeff (K3P p) n = ∑ d ∈ n.divisors, (chi3p p (d : ℤ) : ℂ)

/-- ОСТАТОЧНАЯ ЦЕЛЬ k3p_identity: из двух кирпичей (локальные χ-формулы и
мультипликативность aK) вывести коэффициентное тождество — форма
`ParamIdentity.coeff_identity_param` для K3p. Оба кирпича в этом файле УЖЕ
ДОКАЗАНЫ (`local_power_goal_K3p_proved` при p ≠ 3, `aK_mul_goal_K3p_proved`
безусловно), поэтому замыкание сводится к переносу индукционной сборки §1–3
param_identity с χ_p ↦ χ_{−12p} (учёт: chi3p — характер СОСТАВНОГО модуля
12p = 4·3·p, но мультипликативность по простым сомножителям даёт `legendreSym.mul`
отдельно для mod 3 и mod p плюс мультипликативность χ₄; аддитивных знаний
о χ₄ не требуется). -/
def coeff_identity_reduction_goal_K3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    Prop :=
  local_power_goal_K3p p → aK_mul_goal_K3p p → coeff_identity_goal_K3p p

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 19; сверка с формулами §3–§4)
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина определения: aK3p 7 0 = 1 (нулевой идеал) и aK3p 7 1 = 1. -/
example : aK3p 7 0 = 1 := aK3p_zero (p := 7)
example : aK3p 7 1 = 1 := aK3p_one (p := 7)

/-- Витрина p = 7, χ_{−84}(2) = χ₄(2)·… = 0 — разветвление 2 (НОВАЯ ветвь,
двойной корень 1; в k6p χ(2) тоже 0, но корень 0). -/
example : chi3p 7 (2 : ℤ) = 0 := K3pQR.chi3p_two (p := 7)

/-- Витрина особого случая 2: f3 ≡ X² + 1 ≡ (X−1)² (mod 2), единственный
(двойной) корень x = 1 при p = 7 (3p = 21 ≡ 1 mod 2). -/
example : ∀ x : ZMod 2, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 2) = 0 ↔ x = 1 :=
  K3pQR.f3_root_mod_two (p := 7)

/-- Витрина p = 7, χ_{−84}(3) = …·(3/3)·… = 0 — разветвление 3 («слой тройки»). -/
example : chi3p 7 (3 : ℤ) = 0 := K3pQR.chi3p_three (p := 7)

/-- Витрина p = 7, χ_{−84}(7) = …·(7/7) = 0 — разветвление p. -/
example : chi3p 7 (7 : ℤ) = 0 := K3pQR.chi3p_self (p := 7)

/-- Витрина p = 7, χ_{−84}(5) = (+1)(−1)(−1) = 1 — расщепление. -/
example : chi3p 7 (5 : ℤ) = 1 := by norm_num [chi3p]

/-- Витрина p = 7, χ_{−84}(13) = (+1)(+1)(−1) = −1 — инерция. -/
example : chi3p 7 (13 : ℤ) = -1 := by norm_num [chi3p]

/-- aK(2) = 1: 2 разветвлено (𝔭₂ = PramTwoKD = (2, ω−1), N = 2; корень 1!). -/
example : aK (K3P 7) 2 = 1 := by
  have h := aK3p_two_pow (p := 7) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(4) = 1: 2² (единственный идеал 𝔭₂²). -/
example : aK (K3P 7) 4 = 1 := by
  have h := aK3p_two_pow (p := 7) (by norm_num) 2
  norm_num at h
  exact h

/-- aK(3) = 1: 3 разветвлено (𝔭₃ = PramThreeKD = (3, ω), N = 3; «слой тройки»). -/
example : aK (K3P 7) 3 = 1 := by
  have h := aK3p_three_pow (p := 7) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(7) = 1: p = 7 разветвлено (𝔭₇ = PramPKD = (7, ω), N = 7). -/
example : aK (K3P 7) 7 = 1 := by
  have h := aK3p_p_pow (p := 7) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(5) = 2: 5 расщепляется (x = 2 — корень X²+21 ≡ X²+1 mod 5: 4+21 = 25). -/
example : aK (K3P 7) 5 = 2 := by
  have hx : (2 : ZMod 5) ^ 2 + (((3 * 7 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK3p_split_of_root (p := 7) (q := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- aK(13) = 0: 13 инертно (корней X²+21 ≡ X²+8 mod 13 нет), нечётная степень. -/
example : aK (K3P 7) 13 = 0 := by
  have hnroot : ¬ ∃ x : ZMod 13, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 13) = 0 := by decide
  have h := aK3p_inert_odd_of_no_root (p := 7) (q := 13) (by norm_num) hnroot 0
  norm_num at h
  exact h

/-- aK(169) = 1: 13² (единственный идеал инертного простого, N(P) = 169). -/
example : aK (K3P 7) 169 = 1 := by
  have hnroot : ¬ ∃ x : ZMod 13, x ^ 2 + (((3 * 7 : ℕ)) : ZMod 13) = 0 := by decide
  have h := aK3p_inert_of_no_root (p := 7) (q := 13) (by norm_num) hnroot 1
  norm_num at h
  exact h

/-- Сверка локальной χ-формулы: zetaCoeff(5) = 1 + χ(5) = 2. -/
example : zetaCoeff (K3P 7) 5 = 2 := by
  have h := zetaCoeff3p_local (p := 7) (by norm_num) 5 (by norm_num) 1
  norm_num [chi3p] at h
  simpa using h

/-- Сверка локальной χ-формулы: zetaCoeff(13) = 1 + χ(13) = 0. -/
example : zetaCoeff (K3P 7) 13 = 0 := by
  have h := zetaCoeff3p_local (p := 7) (by norm_num) 13 (by norm_num) 1
  norm_num [chi3p] at h
  simpa using h

/-- Сверка особого случая 2: zetaCoeff(2) = 1 (χ(2) = 0, aK = 1). -/
example : zetaCoeff (K3P 7) 2 = 1 := by
  have h := zetaCoeff3p_local (p := 7) (by norm_num) 2 (by norm_num) 1
  norm_num [chi3p] at h
  simpa using h

/-- Сверка цели мультипликативности на конкретных числах: aK(10) = aK(2)·aK(5) = 2. -/
example : aK (K3P 7) 10 = 2 := by
  have hmul := aK_mul_goal_K3p_proved (p := 7) 2 5 (by norm_num)
  have h2 : aK (K3P 7) 2 = 1 := by
    have h := aK3p_two_pow (p := 7) (by norm_num) 1
    norm_num at h
    exact h
  have h5 : aK (K3P 7) 5 = 2 := by
    have hx : (2 : ZMod 5) ^ 2 + (((3 * 7 : ℕ)) : ZMod 5) = 0 := by decide
    have h := aK3p_split_of_root (p := 7) (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx 1
    norm_num at h
    exact h
  rw [show (10 : ℕ) = 2 * 5 by norm_num, hmul, h2, h5]

/-- Витрина закрытой цели §4: local_power_goal_K3p 7 (p = 7 ≠ 3). -/
example : local_power_goal_K3p 7 := local_power_goal_K3p_proved (p := 7) (by norm_num)

/-- Витрина p = 11: local_power_goal_K3p 11 тоже закрыта. -/
example : local_power_goal_K3p 11 := local_power_goal_K3p_proved (p := 11) (by norm_num)

/-- Витрина закрытого кирпича §5: aK_mul_goal_K3p 7. -/
example : aK_mul_goal_K3p 7 := aK_mul_goal_K3p_proved (p := 7)

/-- Витрина p = 11, χ_{−132}(5) = (+1)(−1)(+1) = −1 — инерция. -/
example : chi3p 11 (5 : ℤ) = -1 := by norm_num [chi3p]

/-- aK(3) = 1 при p = 11: 3 разветвлено. -/
example : aK (K3P 11) 3 = 1 := by
  have h := aK3p_three_pow (p := 11) (by norm_num) 1
  norm_num at h
  exact h

/-- aK(5) = 0 при p = 11: 5 инертно (X²+33 ≡ X²+3 mod 5 — 2 не квадрат mod 5). -/
example : aK (K3P 11) 5 = 0 := by
  have hnroot : ¬ ∃ x : ZMod 5, x ^ 2 + (((3 * 11 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK3p_inert_odd_of_no_root (p := 11) (q := 5) (by norm_num) hnroot 0
  norm_num at h
  exact h

/-- aK(7) = 2 при p = 11: 7 расщепляется (x = 3 — корень X²+33 ≡ X²+5 mod 7:
9+33 = 42 = 6·7). -/
example : aK (K3P 11) 7 = 2 := by
  have hx : (3 : ZMod 7) ^ 2 + (((3 * 11 : ℕ)) : ZMod 7) = 0 := by decide
  have h := aK3p_split_of_root (p := 11) (q := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- Витрина p = 19, χ_{−228}(11) = (−1)(−1)(+1) = 1 — расщепление. -/
example : chi3p 19 (11 : ℤ) = 1 := by norm_num [chi3p]

/-- aK(11) = 2 при p = 19: 11 расщепляется (x = 3 — корень X²+57 ≡ X²+2 mod 11:
9+57 = 66 = 6·11). -/
example : aK (K3P 19) 11 = 2 := by
  have hx : (3 : ZMod 11) ^ 2 + (((3 * 19 : ℕ)) : ZMod 11) = 0 := by decide
  have h := aK3p_split_of_root (p := 19) (q := 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- Коллизия-контроль (ТРИ разветвлённые ветви): 3p ≡ 1 (mod 2) — двойной корень
x = 1 (НОВОЕ), 3p ≡ 0 (mod 3) и (mod p) — двойной корень x = 0. -/
example : ((3 * 7 : ℕ)) % 2 = 1 := by norm_num
example : ((3 * 7 : ℕ)) % 3 = 0 := by norm_num
example : ((3 * 7 : ℕ)) % 7 = 0 := by norm_num

end Showcases

-- =====================================================================
-- СВОДКА ОСТАТКА ДЛЯ k3p_identity (следующий файл конвейера)
-- ---------------------------------------------------------------------
-- В ЭТОМ файле закрыто:
--   * aK-механика K3p (§1–2): aK3p, aK3p_zero/one, все *_pow-формулы,
--     aK3p_mul_of_coprime;
--   * полные KD-инстанциации (§3, при p ≠ 3): aK3p_two_pow (норма 2 —
--     ОСОБАЯ ветвь с двойным корнем 1!), aK3p_three_pow (норма 3, «слой
--     тройки»), aK3p_p_pow (норма p), aK3p_split_of_root (нормы q),
--     aK3p_inert[_odd]_of_no_root (нормы q²);
--   * КИРПИЧ G4 (§4): local_power_goal_K3p ЗАКРЫТ при p ≠ 3 — для каждого
--     простого q: zetaCoeff (K3P p) (q^k) = Σ χ_{−12p}(q)^i, χ_{−12p}(q) = chi3p p q;
--     развёрнутая форма — `zetaCoeff3p_local`;
--   * КИРПИЧ hmul (§5): aK_mul_goal_K3p ЗАКРЫТ безусловно.
--
-- ОСТАЁТСЯ k3p_identity (⇒ `coeff_identity_goal_K3p` = coefficient identity
-- ζ_{K3p} = ζ·L(χ_{−12p}) на уровне коэффициентов) — при p ≠ 3:
--   1. chi3p МУЛЬТИПЛИКАТИВНОСТЬ: chi3p p (a·b) = chi3p p a · chi3p p b (a, b : ℤ)
--      — три множителя: ZMod.χ₄_mul, `legendreSym.mul` отдельно для mod 3 и mod p
--      (нули автоматичны);
--   2. ℂ-версия для ℕ-делителей: chi3pC d := (chi3p p (d : ℤ) : ℂ) —
--      полная мультипликативность (перенос `ParamIdentity.chiNat_mul_param`);
--   3. `divisorSumChi3p_mul` для chi3pC (копия `divisorSumChi_mul_param`:
--      `Nat.Coprime.divisors_mul` + `Finset.sum_product`);
--   4. `Nat.sum_divisors_prime_pow` + chi3pC_pow-аналог; G4-форма
--      primePow-identity через ЗАКРЫТЫЙ здесь `zetaCoeff3p_local`;
--   5. сильная индукция по n (дословно §3 `param_identity.lean`:
--      n = q^e·m, e = n.factorization q; hmul + hpow + IH) — даёт
--      `coeff_identity_goal_K3p` (см. `coeff_identity_reduction_goal_K3p`);
--   6. заготовки `k3p_basis_close` §5 (identity_chi_mul_goal,
--      identity_chi_period_goal; период mod 12p) и (аналитика, вне k3p_identity)
--      ζ_{K3p} = ζ·L(s, χ_{−12p}) при составном модуле 12p = 4·3·p
--      (τ(χ₄) = 2i, τ(χ₃) = i√3, CRT 4×3×p — k3p6_recon.md §2.4–2.5).
--
-- Итог: математического остатка в UFD-части НЕТ; k3p_identity нужны только
-- п.1–5 (перенос сборки param_identity) и аналитический слой п.6.
-- =====================================================================

end K3pPower
