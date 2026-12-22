import k5p_kd
import param_power

/-!
# k5p_power.lean — UFD-МЕХАНИКА PowerCoeff и ЛОКАЛЬНЫЕ χ-ФОРМУЛЫ для K5p = ℚ(√−5p)
(namespace `K5pPower`; шестой файл K5p-конвейера; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

ПОРТ `param_power.lean` на составной дискриминант −5p (бесквадратный композит
5·p, p ≡ 3 (mod 4)): счёт идеалов aK(K5p, n) = #{I : absNorm I = n} и локальные
χ_{−5p}-формулы для ζ_{K5p}(s) = ζ(s)·L(s, χ_{−5p}), χ_{−5p} = χ₅·χ_p
(значения: `chi5p p (q : ℤ) = (q/5)·(q/p)`).

МЕХАНИЗМ (важно): общий UFD-слой (`ParamPower.PowerCoeff`: aK_inert_pow_general,
aK_inert_pow_odd_general, aK_split_pow_general, aK_ramified_pow_general,
zetaCoeff_inert_pow_general, aK_mul_of_coprime_general) уже ПАРАМЕТРИЧЕСКИЙ по
произвольному `[Field K] [NumberField K]` (param_audit: свойства конкретного
поля не использовались; локальные K-биндеры переименованы в Kp). Поэтому
порт на K5p = ИНСТАНЦИРОВАНИЕ при K := K5P p (0 новой математики); файл даёт
K5p-имена/типы (aK5p, *_pow-формулы, нормы q/q²/5/p) и ДОКАЗЫВАЕТ локальные
χ-формулы, инстанцируя KD-данные k5p_kd:

  §1 `aK5p`            : счёт идеалов нормы n для K5p (= aK (K5P p));
      `aK5p_zero/one`  : aK(0) = aK(1) = 1 (нужны для мультипликативности без
                         гипотез о ненулевых сомножителях);
  §2 общие формулы     : aK5p_inert_pow(inert, N(P)=q², чётные), aK5p_inert_pow_odd,
      aK5p_split_pow (split, N(A)=N(B)=q), aK5p_ramified_pow (ramified, N(P)=q),
      zetaCoeff5p_inert_pow, aK5p_mul_of_coprime;
  §3 ПОЛНЫЕ инстанциации по KD-классификации k5p_kd (без свободных данных):
      aK5p_five_pow   : aK (5^k) = 1  (𝔭₅ = PramFiveKD, N = 5, primesOver_five_eq);
      aK5p_p_pow      : aK (p^k) = 1  (𝔭_p = PramPKD,    N = p, primesOver_p_eq);
      aK5p_split_of_root    (корень f5 mod q, q ∉ {5,p}): aK (q^k) = k+1;
      aK5p_inert[_odd]_of_no_root (корней нет): aK (q^{2j}) = 1, aK (q^{2j+1}) = 0;
  §4 ЛОКАЛЬНЫЕ χ-формулы: `chi5p_five`/`chi5p_p` (χ(5) = χ(p) = 0) и
      `local_power_goal_K5p_proved`:
        ∀ q простое, k: zetaCoeff (K5P p) (q^k) = Σ_{i=0}^{k} χ_{−5p}(q)^i,
      где локальные значения дают МОСТЫ k5p_qr/k5p_kd:
        q = 5      : χ = 0, aK = 1   (разветвление, §3);
        q = p      : χ = 0, aK = 1   (разветвление, §3);
        корень есть: χ = +1 (root_iff_chi5p), aK = k+1     (расщепление);
        корней нет : χ = −1 (no_root_iff_chi5p_neg), aK = (1+(−1)^k)/2 (инерция);
      (χ-дихотомия ±1 — `K5pQR.inert_iff_qr`; связь χ_{−5p} = (−5p/q) —
      `K5pQR.neg_5p_eq_chi5p`.)
  §5 ЦЕЛИ k5p_identity (`local_power_goal_K5p` ЗАКРЫТА):
      `aK_mul_goal_K5p` def + `aK_mul_goal_K5p_proved` (безусловная форма:
      ∀ m n, Coprime m n ⟹ ...; случаи нулей — через aK(0) = aK(1) = 1);
      `coeff_identity_goal_K5p` def: ∀ n ≠ 0: zetaCoeff (K5P p) n =
      Σ_{d|n} χ_{−5p}(d) — ОСТАТОК для k5p_identity, см. `coeff_identity_reduction_goal_K5p`
      и сводку в конце файла (мультипликативность chi5p + сборка §1–3 param_identity).
  §6 ВИТРИНЫ p = 7: aK(0) = 1, aK(1) = 1, aK(2) = 0, aK(3) = 2, aK(5) = 1,
      aK(7) = 1 (сверено с независимым перебором идеалов в HNF-базисе
      𝓞 = ℤ[ω]: aK(1..8) = 1, 0, 2, 1, 1, 0, 1, 0).

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . k5p_power.lean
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
open K5pGround

namespace K5pPower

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
-- §1. aK ДЛЯ K5p: ОПРЕДЕЛЕНИЕ (СЧЁТ ИДЕАЛОВ НОРМЫ n) И БАЗА
-- =====================================================================

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- aK5p p n = число целых идеалов 𝓞(K5p) нормы n (K5p = ℚ(√−5p)):
инстанцирование общего `AnalyticFactor.aK` при K := K5P p — аналог `aK K7`/
`aK K11` конвейеров, но поле параметрическое. -/
abbrev aK5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (n : ℕ) : ℕ :=
  aK (K5P p) n

/-- aK5p 0 = 1: единственный идеал нормы 0 — нулевой (⊥). -/
lemma aK5p_zero : aK (K5P p) 0 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊥, Ideal.absNorm_bot⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hI)

/-- aK5p 1 = 1: единственный идеал нормы 1 — единичный (⊤). -/
lemma aK5p_one : aK (K5P p) 1 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊤, Ideal.absNorm_top⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI)

-- =====================================================================
-- §2. ОБЩИЕ ФОРМУЛЫ ПРОСТЫХ СТЕПЕНЕЙ (инстанцирование ParamPower.PowerCoeff
--     при K := K5P p; данные о q передаются гипотезами, как в param_power)
-- =====================================================================

/-- порт `PowerCoeff.aK_inert_pow_general`: инертное q (единственный простой P
над (q), N(P) = q²) ⟹ aK5p (q^{2j}) = 1 (единственный идеал P^j). -/
theorem aK5p_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K5P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K5P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K5P p) (q ^ (2 * j)) = 1 :=
  ParamPower.PowerCoeff.aK_inert_pow_general (K := K5P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_inert_pow_odd_general`: при инертном q идеалов нормы
q^{2j+1} нет. -/
theorem aK5p_inert_pow_odd {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K5P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K5P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K5P p) (q ^ (2 * j + 1)) = 0 :=
  ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K5P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_split_pow_general`: расщеплённое q (A ≠ B простые над
(q), N(A) = N(B) = q) ⟹ aK5p (q^k) = k+1 (идеалы A^i·B^{k−i}). -/
theorem aK5p_split_pow {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 (K5P p)))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 (K5P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) (k : ℕ) :
    aK (K5P p) (q ^ k) = k + 1 :=
  ParamPower.PowerCoeff.aK_split_pow_general (K := K5P p) hq A B hAnorm hBnorm
    hAB hApr hBpr hcover k

/-- порт `PowerCoeff.aK_ramified_pow_general`: разветвлённое q (единственный
простой P над (q), N(P) = q) ⟹ aK5p (q^k) = 1 (единственный идеал P^k). -/
theorem aK5p_ramified_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K5P p)))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 (K5P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK (K5P p) (q ^ k) = 1 :=
  ParamPower.PowerCoeff.aK_ramified_pow_general (K := K5P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.zetaCoeff_inert_pow_general`: ζ-форма инерции
zetaCoeff (K5P p) (q^k) = (1+(−1)^k)/2. -/
theorem zetaCoeff5p_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K5P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K5P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff (K5P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K5P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.aK_mul_of_coprime_general`: мультипликативность aK5p по
взаимно простым сомножителям (m, n ≠ 0). -/
theorem aK5p_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    aK (K5P p) (m * n) = aK (K5P p) m * aK (K5P p) n :=
  ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K5P p) hm hn hcop

-- =====================================================================
-- §3. ПОЛНЫЕ ИНСТАНЦИАЦИИ ПО KD-КЛАССИФИКАЦИИ k5p_kd
--     (нормы q/q²/5/p; данные о q берутся из PsplitA/B, PinertKD,
--      PramFiveKD, PramPKD — свободных гипотез не остаётся)
-- =====================================================================

/-- РАЗВЕТВЛЕНИЕ 5: aK (5^k) = 1 (𝔭₅ = PramFiveKD, N(𝔭₅) = 5,
единственность — `primesOver_five_eq`). -/
theorem aK5p_five_pow (k : ℕ) : aK (K5P p) (5 ^ k) = 1 := by
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K5P p) (q := 5)
    (by norm_num : Nat.Prime 5)
    (P := ((K5pKD.PramFiveKD (p := p) : K5pKD.OverQ p 5) : Ideal (𝓞 (K5P p))))
    (K5pKD.PramFiveKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K5pKD.primesOver_five_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАЗВЕТВЛЕНИЕ p: aK (p^k) = 1 (𝔭_p = PramPKD, N(𝔭_p) = p,
единственность — `primesOver_p_eq`). -/
theorem aK5p_p_pow (k : ℕ) : aK (K5P p) (p ^ k) = 1 := by
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K5P p) (q := p)
    (Fact.out : p.Prime)
    (P := ((K5pKD.PramPKD (p := p) : K5pKD.OverQ p p) : Ideal (𝓞 (K5P p))))
    (K5pKD.PramPKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (K5pKD.primesOver_p_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАСЩЕПЛЕНИЕ q ∉ {5,p} (корень f5 mod q есть): aK (q^k) = k+1
(A = PsplitA, B = PsplitB — нормы q, A ≠ B; покрытие — `primesOver_split_eq`). -/
theorem aK5p_split_of_root {q : ℕ} [Fact q.Prime] (hq5 : q ≠ 5) (hpq : q ≠ p)
    {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) (k : ℕ) :
    aK (K5P p) (q ^ k) = k + 1 := by
  let A : Ideal (𝓞 (K5P p)) :=
    ((K5pKD.PsplitA (p := p) (q := q) hx : K5pKD.OverQ p q) : Ideal (𝓞 (K5P p)))
  let B : Ideal (𝓞 (K5P p)) :=
    ((K5pKD.PsplitB (p := p) (q := q) hx : K5pKD.OverQ p q) : Ideal (𝓞 (K5P p)))
  have hAnorm : Ideal.absNorm A = q := K5pKD.PsplitA_norm (p := p) (q := q) hx
  have hBnorm : Ideal.absNorm B = q := K5pKD.PsplitB_norm (p := p) (q := q) hx
  have hAB : A ≠ B := K5pKD.PsplitA_ne_PsplitB (p := p) (q := q) hq5 hpq hx
  have hApr : A.IsPrime := (K5pKD.PsplitA (p := p) (q := q) hx : K5pKD.OverQ p q).2.1
  have hBpr : B.IsPrime := (K5pKD.PsplitB (p := p) (q := q) hx : K5pKD.OverQ p q).2.1
  have hcover : ∀ (Q : Ideal (𝓞 (K5P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B := by
    intro Q hQpr hQlies
    rcases K5pKD.primesOver_split_eq (p := p) (q := q) hx ⟨Q, hQpr, hQlies⟩ with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  exact ParamPower.PowerCoeff.aK_split_pow_general (K := K5P p) (q := q) (Fact.out : q.Prime)
    A B hAnorm hBnorm hAB hApr hBpr hcover k

/-- ИНЕРЦИЯ q ∉ {5,p} (корней f5 mod q нет), чётная степень: aK (q^{2j}) = 1
(P = PinertKD, N(P) = q², единственность — `primesOver_inert_eq`). -/
theorem aK5p_inert_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) (j : ℕ) :
    aK (K5P p) (q ^ (2 * j)) = 1 := by
  refine ParamPower.PowerCoeff.aK_inert_pow_general (K := K5P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K5pKD.PinertKD (p := p) (q := q) hnroot : K5pKD.OverQ p q) : Ideal (𝓞 (K5P p))))
    (K5pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K5pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ q ∉ {5,p} (корней нет), нечётная степень: идеалов нормы q^{2j+1} нет. -/
theorem aK5p_inert_odd_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) (j : ℕ) :
    aK (K5P p) (q ^ (2 * j + 1)) = 0 := by
  refine ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K5P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K5pKD.PinertKD (p := p) (q := q) hnroot : K5pKD.OverQ p q) : Ideal (𝓞 (K5P p))))
    (K5pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K5pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ в форме `if Even k then 1 else 0` (порт `ParamPower.aK_pow_inert`). -/
theorem aK5p_inert_pow_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) (k : ℕ) :
    aK (K5P p) (q ^ k) = if Even k then 1 else 0 := by
  classical
  by_cases hE : Even k
  · have hif : (if Even k then 1 else 0) = 1 := by simp [hE]
    rw [hif]
    rcases hE with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    exact aK5p_inert_of_no_root hnroot j
  · have hif : (if Even k then 1 else 0) = 0 := by simp [hE]
    rw [hif]
    rcases Nat.even_or_odd k with h | h
    · exact absurd h hE
    · rcases h with ⟨j, hj⟩
      have hk : k = 2 * j + 1 := by omega
      rw [hk]
      exact aK5p_inert_odd_of_no_root hnroot j

/-- ζ-ФОРМА инерции для K5p: zetaCoeff (q^k) = (1+(−1)^k)/2 (P = PinertKD). -/
theorem zetaCoeff5p_inert_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) (k : ℕ) :
    zetaCoeff (K5P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  refine ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K5P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((K5pKD.PinertKD (p := p) (q := q) hnroot : K5pKD.OverQ p q) : Ideal (𝓞 (K5P p))))
    (K5pKD.PinertKD_norm (p := p) (q := q) hnroot) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (K5pKD.primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

-- =====================================================================
-- §4. ЛОКАЛЬНЫЕ χ_{−5p}-ФОРМУЛЫ: χ_{−5p} = χ₅·χ_p (`chi5p`)
-- =====================================================================

/-- χ_{−5p}(5) = (5/5)·(5/p) = 0 (разветвление 5). -/
lemma chi5p_five : chi5p p (5 : ℤ) = 0 := by
  have h : legendreSym 5 (5 : ℤ) = 0 := (legendreSym.eq_zero_iff 5 (5 : ℤ)).mpr (by decide)
  rw [chi5p, h, zero_mul]

/-- χ_{−5p}(p) = (p/5)·(p/p) = 0 (разветвление p). -/
lemma chi5p_p : chi5p p (p : ℤ) = 0 := by
  have h0 : ((p : ℤ) : ZMod p) = 0 := by
    push_cast
    exact ZMod.natCast_self p
  have h : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr h0
  rw [chi5p, h, mul_zero]

/-- G4-КИРПИЧ k5p_identity (локальные формулы простых степеней): для любого
простого q и k:
  zetaCoeff (K5P p) (q^k) = Σ_{i=0}^{k} χ_{−5p}(q)^i,  χ_{−5p}(q) = chi5p p q.
Разбор: q = 5/p — разветвление (χ = 0, aK = 1); корень f5 mod q есть —
расщепление (χ = +1 по `root_iff_chi5p`, aK = k+1); корней нет — инерция
(χ = −1 по `no_root_iff_chi5p_neg`, aK = (1+(−1)^k)/2). ЗАКРЫТО ниже. -/
def local_power_goal_K5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ q : ℕ, q.Prime → ∀ k : ℕ,
    zetaCoeff (K5P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi5p p (q : ℤ) : ℂ) ^ i

/-- ГЛАВНАЯ ТЕОРЕМА §4: локальные χ_{−5p}-формулы ДОКАЗАНЫ для K5p (КИРПИЧ
`local_power_goal_K5p` закрыт) — инстанцирование KD-классификации k5p_kd
и QR-мостов k5p_qr, без свободных гипотез. -/
theorem local_power_goal_K5p_proved : local_power_goal_K5p p := by
  intro q hq k
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq5 : q = 5
  · -- q = 5: разветвление, χ = 0, aK (5^k) = 1
    rw [hq5]
    rw [show ((5 : ℕ) : ℤ) = (5 : ℤ) by norm_num]
    have hchiC : (chi5p p (5 : ℤ) : ℂ) = 0 := by
      rw [chi5p_five]
      norm_num
    unfold zetaCoeff
    rw [aK5p_five_pow (p := p) k, hchiC, sum_zero_pow_range k]
    norm_num
  · by_cases hpq : q = p
    · -- q = p: разветвление, χ = 0, aK (p^k) = 1
      rw [hpq]
      have hchiC : (chi5p p (p : ℤ) : ℂ) = 0 := by
        rw [chi5p_p]
        norm_num
      unfold zetaCoeff
      rw [aK5p_p_pow (p := p) k, hchiC, sum_zero_pow_range k]
      norm_num
    · by_cases hroot : ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0
      · -- расщепление: χ = +1 (root_iff_chi5p), aK (q^k) = k+1
        rcases hroot with ⟨x, hx⟩
        have hchi : chi5p p (q : ℤ) = 1 :=
          (K5pKD.root_iff_chi5p (p := p) hq5 hpq).mp ⟨x, hx⟩
        have hchiC : (chi5p p (q : ℤ) : ℂ) = 1 := by
          rw [hchi]
          norm_num
        unfold zetaCoeff
        rw [aK5p_split_of_root (p := p) (q := q) hq5 hpq hx k, hchiC,
          sum_one_pow_range k]
        push_cast
        ring
      · -- инерция: χ = −1 (no_root_iff_chi5p_neg), aK = (1+(−1)^k)/2
        have hchi : chi5p p (q : ℤ) = -1 :=
          (K5pKD.no_root_iff_chi5p_neg (p := p) hq5 hpq).mpr hroot
        have hchiC : (chi5p p (q : ℤ) : ℂ) = -1 := by
          rw [hchi]
          norm_num
        rw [zetaCoeff5p_inert_of_no_root (p := p) (q := q) hroot k, hchiC]
        exact (sum_negOne_pow_range k).symm

/-- Развёрнутая форма кирпича G4 (для k5p_identity): локальная χ-формула
простых степеней при любом простом q. -/
theorem zetaCoeff5p_local (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K5P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi5p p (q : ℤ) : ℂ) ^ i :=
  local_power_goal_K5p_proved q hq k

-- =====================================================================
-- §5. ЦЕЛИ k5p_identity: мультипликативность и коэффициентное тождество
-- =====================================================================

/-- КИРПИЧ k5p_identity: мультипликативность aK5p по взаимно простым m, n
(безусловная форма, как `ParamIdentity.aK_mul_goal`; случаи m = 0 / n = 0
закрыты aK(0) = aK(1) = 1). ЗАКРЫТ ниже. -/
def aK_mul_goal_K5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ m n : ℕ, Nat.Coprime m n →
    aK (K5P p) (m * n) = aK (K5P p) m * aK (K5P p) n

/-- КИРПИЧ `aK_mul_goal_K5p` ДОКАЗАН: мультипликативность aK5p по взаимно
простым (включая вырожденные m = 0: Coprime 0 n ⟹ n = 1, и симметрично). -/
theorem aK_mul_goal_K5p_proved : aK_mul_goal_K5p p := by
  intro m n hcop
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn1
    simp [aK5p_zero (p := p), aK5p_one (p := p)]
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      simp [aK5p_zero (p := p), aK5p_one (p := p)]
    · exact ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K5P p)
        (ne_of_gt hmpos) (ne_of_gt hnpos) hcop

/-- ИТОГОВАЯ def-ЦЕЛЬ k5p_identity (G5, форма K5p): ∀ n ≠ 0:
  a_n(K5p) = Σ_{d | n} χ_{−5p}(d),  χ_{−5p}(d) = (d/5)·(d/p).
ОСТАТОК для k5p_identity: сборка сильной индукцией из кирпичей
`local_power_goal_K5p` (ЗАКРЫТ в §4) и `aK_mul_goal_K5p` (ЗАКРЫТ выше) —
дословный перенос §1–3 `param_identity.lean` (χ_p ↦ chi5p, KP p ↦ K5P p):
полная мультипликативность chi5p (`legendreSym.mul`), `divisorSumChi_mul`,
`Nat.sum_divisors_prime_pow`, индукция n = q^e·m. См. `coeff_identity_reduction_goal_K5p`
и сводку в конце файла. -/
def coeff_identity_goal_K5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    zetaCoeff (K5P p) n = ∑ d ∈ n.divisors, (chi5p p (d : ℤ) : ℂ)

/-- ОСТАТОЧНАЯ ЦЕЛЬ k5p_identity: из двух кирпичей (локальные χ-формулы и
мультипликативность aK) вывести коэффициентное тождество — форма
`ParamIdentity.coeff_identity_param` для K5p. Оба кирпича в этом файле УЖЕ
ДОКАЗАНЫ (`local_power_goal_K5p_proved`, `aK_mul_goal_K5p_proved`), поэтому
замыкание сводится к переносу индукционной сборки §1–3 param_identity
с χ_p ↦ χ_{−5p} (учёт: chi5p — характер СОСТАВНОГО модуля 5p, но
мультипликативность по простым сомножителям даёт `legendreSym.mul` отдельно
для mod 5 и mod p; аддитивных знаний о χ₄ не требуется). -/
def coeff_identity_reduction_goal_K5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  local_power_goal_K5p p → aK_mul_goal_K5p p → coeff_identity_goal_K5p p

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7; сверка с перебором идеалов в HNF-базисе)
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина определения: aK5p 7 1 = 1 (нулевой/единичный идеалы). -/
example : aK5p 7 0 = 1 := aK5p_zero (p := 7)
example : aK5p 7 1 = 1 := aK5p_one (p := 7)

/-- Витрина p = 7, χ_{−35}(2) = (2/5)(2/7) = (−1)(1) = −1 — инерция. -/
example : chi5p 7 (2 : ℤ) = -1 := by norm_num [chi5p]

/-- aK(2) = 0: q = 2 инертно (корней X²+X+1 mod 2 нет), нечётная степень. -/
example : aK (K5P 7) 2 = 0 := by
  have hnroot : ¬ ∃ x : ZMod 2, x ^ 2 - x + (c5 7 : ZMod 2) = 0 := by decide
  have h := aK5p_inert_odd_of_no_root (p := 7) (q := 2) hnroot 0
  simpa using h

/-- Витрина p = 7, χ_{−35}(3) = (3/5)(3/7) = (−1)(−1) = 1 — расщепление. -/
example : chi5p 7 (3 : ℤ) = 1 := by norm_num [chi5p]

/-- aK(3) = 2: q = 3 расщепляется (x = 0 — корень X²−X+9 ≡ X²−X mod 3). -/
example : aK (K5P 7) 3 = 2 := by
  have hx : (0 : ZMod 3) ^ 2 - 0 + (c5 7 : ZMod 3) = 0 := by decide
  have h := aK5p_split_of_root (p := 7) (q := 3) (by norm_num) (by norm_num) hx 1
  simpa using h

/-- Витрина разветвления: χ(5) = χ(7) = 0. -/
example : chi5p 7 (5 : ℤ) = 0 := chi5p_five (p := 7)
example : chi5p 7 (7 : ℤ) = 0 := chi5p_p (p := 7)

/-- aK(5) = 1: 5 разветвлено (𝔭₅ = (5, ω−3), 5·𝓞 = 𝔭₅²). -/
example : aK (K5P 7) 5 = 1 := by
  have h := aK5p_five_pow (p := 7) 1
  simpa using h

/-- aK(7) = 1: p = 7 разветвлено (𝔭₇ = (7, ω−4), 7·𝓞 = 𝔭₇²). -/
example : aK (K5P 7) 7 = 1 := by
  have h := aK5p_p_pow (p := 7) 1
  simpa using h

/-- Сверка локальной χ-формулы с таблицей: zetaCoeff(2) = 1 + χ(2) = 0. -/
example : zetaCoeff (K5P 7) 2 = 0 := by
  have h := zetaCoeff5p_local (p := 7) (q := 2) (by norm_num) 1
  norm_num [chi5p] at h
  simpa using h

/-- Сверка локальной χ-формулы: zetaCoeff(3) = 1 + χ(3) = 2. -/
example : zetaCoeff (K5P 7) 3 = 2 := by
  have h := zetaCoeff5p_local (p := 7) (q := 3) (by norm_num) 1
  norm_num [chi5p] at h
  simpa using h

/-- Сверка цели мультипликативности на конкретных числах: aK(6) = aK(2)·aK(3) = 0. -/
example : aK (K5P 7) 6 = 0 := by
  have h := aK_mul_goal_K5p_proved (p := 7) 2 3 (by norm_num)
  have h2 : aK (K5P 7) 2 = 0 := by
    have hnroot : ¬ ∃ x : ZMod 2, x ^ 2 - x + (c5 7 : ZMod 2) = 0 := by decide
    have h' := aK5p_inert_odd_of_no_root (p := 7) (q := 2) hnroot 0
    simpa using h'
  have h3 : aK (K5P 7) 3 = 2 := by
    have hx : (0 : ZMod 3) ^ 2 - 0 + (c5 7 : ZMod 3) = 0 := by decide
    have h' := aK5p_split_of_root (p := 7) (q := 3) (by norm_num) (by norm_num) hx 1
    simpa using h'
  rw [h, h2, h3]

end Showcases

-- =====================================================================
-- СВОДКА ОСТАТКА ДЛЯ k5p_identity (следующий файл конвейера)
-- ---------------------------------------------------------------------
-- В ЭТОМ файле закрыто:
--   * aK-механика K5p (§1–2): aK5p, aK5p_zero/one, все *_pow-формулы,
--     aK5p_mul_of_coprime;
--   * полные KD-инстанциации (§3): aK5p_five_pow (норма 5), aK5p_p_pow
--     (норма p), aK5p_split_of_root (нормы q), aK5p_inert[_odd]_of_no_root
--     (нормы q²);
--   * КИРПИЧ G4 (§4): local_power_goal_K5p ЗАКРЫТ — для каждого простого q
--     zetaCoeff (K5P p) (q^k) = Σ χ_{−5p}(q)^i, χ_{−5p}(q) = chi5p p q;
--   * КИРПИЧ hmul (§5): aK_mul_goal_K5p ЗАКРЫТ безусловно.
--
-- ОСТАЁТСЯ k5p_identity (⇒ `coeff_identity_goal_K5p` = coefficient identity
-- ζ_{K5p} = ζ·L(χ_{−5p}) на уровне коэффициентов):
--   1. chi5p МУЛЬТИПЛИКАТИВНОСТЬ: chi5p p (a·b) = chi5p p a · chi5p p b
--      (a, b : ℤ) — через `legendreSym.mul` для mod 5 и mod p (обе части
--      раскладываются, произведение переставляется: ring);
--   2. ℂ-версия для ℕ-делителей: chi5pC d := (chi5p p (d : ℤ) : ℂ) —
--      полная мультипликативность (перенос `ParamIdentity.chiNat_mul_param`
--      с chiNat p ↦ chi5pC);
--   3. `divisorSumChi_mul` для chi5pC (копия `divisorSumChi_mul_param`:
--      `Nat.Coprime.divisors_mul` + `Finset.sum_product`);
--   4. `Nat.sum_divisors_prime_pow` + `chiNat_pow`-аналог для chi5pC;
--   5. сильная индукция по n (дословно §3 `param_identity.lean`:
--      n = q^e·m, e = n.factorization q; hmul + hpow + IH) — даёт
--      `coeff_identity_goal_K5p` (см. `coeff_identity_reduction_goal_K5p`);
--   6. (аналитика, вне этого файла) ζ_{K5p} = ζ·L(s, χ_{−5p}) при составном
--      модуле 5p — glueM/psiCRTGen (риск №2 плана OCTAL_CONDUIT_PLAN §2.3).
--
-- Итог: математического остатка в UFD-части НЕТ; k5p_identity нужны только
-- п.1–5 (перенос сборки param_identity) и аналитический слой п.6.
-- =====================================================================

end K5pPower
