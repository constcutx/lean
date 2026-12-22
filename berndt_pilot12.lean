import berndt_pilot11
import eb8_crt

/-!
# berndt_pilot12.lean — BERNDT-LEAN-12: кирпич №12 — «(8,1) ЗАКРЫТО»: обе ветви b = 8
# безусловны (H8-ветвь через обобщённую CRT-лемму)

Двенадцатый Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304) и серии SUZ'95 (Szmidt–Urbanowicz–Zagier, Acta Arith. **71** (1995),
Eq. (6)). Продолжение `berndt_pilot11.lean`; использует `eb8_crt.lean` (закрытие ветви
`p ≡ 7 (mod 8)` точки `EB8 1` элементарным CRT-выводом).

## Что делает кирпич 12

Кирпич 11 («СПАЙК-8») свёл точку `EB8 1` к единому скаляру
`γ_{8,1} = ((5 − χ_p(8))h₁ − h₂)/4` и доказал эквивалентность обеих ветвей mod 8.
`eb8_crt` закрыл ветвь `p ≡ 7 (mod 8)`. Здесь закрывается **вторая ветвь — H8
(`p ≡ 3 (mod 8)`)** — и обе ветви склеиваются в безусловную линию:

1. **§1 — ОБОБЩЁННАЯ KEY-ЛЕММА** `key_gen`: при `8m = a + c·p` (любое `c`, не только
   `c = a`, как в `eb8_crt.key`)

       Σ_{t<p} χ(8t+a)·(8t+a) = 8·χ(8)·(BchiSum + p·Γ(m)).

   В `eb8_crt` было `8m = a(p+1)` (ветвь 7 mod 8); ветвь 3 mod 8 требует старших `c`
   (5, 7, 1, 3), и лемма обобщается дословно.
2. **§2 — ВЕТВЬ 3 mod 8**: при `p ≡ 3 (mod 8)` наименьшие решения сравнения `8m ≡ a (mod p)`
   равны `m₁ = ⌊5p/8⌋+1`, `m₃ = ⌊7p/8⌋+1`, `m₅ = ⌊p/8⌋+1`, `m₇ = ⌊3p/8⌋+1`; отражения
   `gamma_compl_eq` дают `Γ(m₁) = γ₃`, `Γ(m₃) = γ₁`, `Γ(m₅) = γ₁`, `Γ(m₇) = γ₃`, поэтому
   `S2int = 8p·χ_p(8)·(Γ(m₁)−Γ(m₃)−Γ(m₅)+Γ(m₇)) = 16p·(γ₁ − γ₃)` — **та же формула,
   что и в ветви 7 mod 8** (`eb8_crt.S2int_eq_gamma`).
3. **§3 — ЕДИНАЯ B-СВЯЗЬ**: `B_{χψ₈} = 2(γ_{8,1} − γ_{8,3})` для всех `p ≡ 3 (mod 4)`,
   `p ≥ 7` (обе ветви), откуда мост `B_{χψ₈} = −h₂` даёт
   `γ₃ − γ₁ = h₂/2` — **обе ветви**.
4. **§4 — ЗАМЫКАНИЕ**: в ветви 3 mod 8 решётка `γ₁+γ₃ = γ₂+γ₄` и P1/P2 (`γ₂ = 0`,
   `γ₄ = 3h₁`) дают `γ₁ + γ₃ = 3h₁`; вместе с `γ₃ − γ₁ = h₂/2` —
   `γ₁ = (6h₁ − h₂)/4` (H8-спайк). Спайк **безусловен в ОБЕИХ ветвях**
   (`spike_unconditional`), а с ним и все интерфейсы:
   `EB8 1` (обе ветви!), `EB8 3`, `EblockB1_b8`, `BerndtTh71_b8`, `Th3Remainder` (№52,
   7 mod 8), H8-профиль (3 mod 8), `EBlockB8K1` (7 mod 8).
5. **§5 — ВИТРИНЫ**: новые простые p = 83 (3 mod 8 — первая H8-витрина безусловного
   закрытия) и p = 151 (7 mod 8) — от сумм из ядра (`decide`) до полных профилей.

**Итог для EB-линии.** Точка `EB8 1` (= №52) закрыта **полностью и безусловно**
для всех простых `p ≡ 3 (mod 4)`, `p ≥ 7` (обе ветви mod 8). Остаются точки
`EB10 1` (ветвь 7 mod 8), `EB10 3`, `EB5 1`, `EB5 2` — №90/91 (см. отчёт).

0 sorry / 0 axiom / 0 admit / 0 native_decide / 0 unsafe.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 60000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

noncomputable section

open scoped BigOperators

namespace BerndtPilot12

open GiriFreq

-- ============================================================
-- §0. СЛУЖЕБНОЕ: Γ ↔ γ (префиксная сумма = интервальная сумма)
-- ============================================================

/-- `Γ(kp/b + 1) = γ_{b,k}`: `range (m+1) = insert 0 (Icc 1 m)`, а `χ(0) = 0`. -/
lemma Gamma_eq_gamma_div (p b k : ℕ) [Fact p.Prime] :
    Eb8Crt.Gamma p (k * p / b + 1) = GiriFreq.gamma p b k := by
  unfold Eb8Crt.Gamma GiriFreq.gamma
  rw [Eb8Crt.range_eq_insert_Icc (k * p / b + 1)
    (Nat.succ_le_succ (Nat.zero_le (k * p / b)))]
  rw [Finset.sum_insert (by simp), Eb8Crt.chi_zero p, zero_add]
  rw [Nat.add_sub_cancel]

-- ============================================================
-- §1. ОБОБЩЁННАЯ KEY-ЛЕММА (любое c в 8m = a + c·p, обе ветви)
-- ============================================================

/-- **KEY-GEN:** при `8m = a + c·p`

    `Σ_{t<p} χ(8t+a)·(8t+a) = 8·χ(8)·(BchiSum p + p·Γ(m))`.

Вывод тот же, что в `eb8_crt.key` (`8t+a = 8(t+m) − c·p`, периодичность χ mod p,
SHIFT-W/SHIFT-C), но коррекция `c·p` произвольная — это и обслуживает ветвь
`p ≡ 3 (mod 8)`, где решения `8m ≡ a` имеют вид `8m = a + c·p` с `c = 5, 7, 1, 3`. -/
lemma key_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a m c : ℕ) (hm : 8 * m = a + c * p) :
    (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m) := by
  have hlin : ∀ t, 8 * (t + m) = c * p + (8 * t + a) := by
    intro t
    have h1 : 8 * (t + m) = 8 * t + 8 * m := by ring
    rw [h1, hm]
    ring
  have hmod : ∀ t, GiriFreq.chi p (8 * t + a) = GiriFreq.chi p (8 * (t + m)) := by
    intro t
    unfold GiriFreq.chi
    rw [legendreSym.mod p ((8 * t + a : ℕ) : ℤ),
      legendreSym.mod p ((8 * (t + m) : ℕ) : ℤ)]
    congr 1
    rw [← Int.natCast_emod (8 * t + a) p, ← Int.natCast_emod (8 * (t + m)) p]
    congr 1
    rw [hlin t, Nat.add_comm (c * p) (8 * t + a)]
    exact (Nat.add_mul_mod_self_right (8 * t + a) c p).symm
  have hweight : ∀ t, ((8 * t + a : ℕ) : ℤ) = ((8 * (t + m) : ℕ) : ℤ) - ((c * p : ℕ) : ℤ) := by
    intro t
    have hZ : ((8 * (t + m) : ℕ) : ℤ) = ((c * p : ℕ) : ℤ) + ((8 * t + a : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← hlin t]
    linarith
  have hmul8 : ∀ s : ℕ, GiriFreq.chi p (8 * s) = GiriFreq.chi p 8 * GiriFreq.chi p s := by
    intro s
    unfold GiriFreq.chi
    push_cast
    rw [legendreSym.mul]
  have hterm : ∀ t, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ)
      = 8 * GiriFreq.chi p 8 * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ) * GiriFreq.chi p (t + m) := by
    intro t
    rw [hmod t, hweight t, hmul8 (t + m)]
    push_cast
    ring
  calc (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ))
      = ∑ t ∈ Finset.range p,
          (8 * GiriFreq.chi p 8 * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
            - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ) * GiriFreq.chi p (t + m)) :=
        Finset.sum_congr rfl (fun t _ => hterm t)
    _ = 8 * GiriFreq.chi p 8
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ)
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m)
        - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ) * 0 := by
        rw [Eb8Crt.chi_shift_mul p hp2 m, Eb8Crt.chi_shift_zero p hp2 m]
    _ = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m) := by
        ring

-- ============================================================
-- §2. ВЕТВЬ 3 mod 8: ЯВНЫЕ m_a И S2int = 16p(γ₁ − γ₃)
-- ============================================================

/-- `8·(⌊5p/8⌋+1) = 1 + 5p` при `p ≡ 3 (mod 8)` (m₁). -/
lemma m_one_eq (p : ℕ) (hp8 : p % 8 = 3) : 8 * (5 * p / 8 + 1) = 1 + 5 * p := by
  omega

/-- `8·(⌊7p/8⌋+1) = 3 + 7p` при `p ≡ 3 (mod 8)` (m₃). -/
lemma m_three_eq (p : ℕ) (hp8 : p % 8 = 3) : 8 * (7 * p / 8 + 1) = 3 + 7 * p := by
  omega

/-- `8·(⌊p/8⌋+1) = 5 + p` при `p ≡ 3 (mod 8)` (m₅). -/
lemma m_five_eq (p : ℕ) (hp8 : p % 8 = 3) : 8 * (p / 8 + 1) = 5 + 1 * p := by
  omega

/-- `8·(⌊3p/8⌋+1) = 7 + 3p` при `p ≡ 3 (mod 8)` (m₇). -/
lemma m_seven_eq (p : ℕ) (hp8 : p % 8 = 3) : 8 * (3 * p / 8 + 1) = 7 + 3 * p := by
  omega

/-- **H8-ИДЕНТИЧНОСТЬ: `S2int p = 16p·(γ_{8,1} − γ_{8,3})` при `p ≡ 3 (mod 8)`.**
Наименьшие решения `8m ≡ a (mod p)` — это `m₁ = ⌊5p/8⌋+1`, `m₃ = ⌊7p/8⌋+1`,
`m₅ = ⌊p/8⌋+1`, `m₇ = ⌊3p/8⌋+1`; `Gamma_eq_gamma_div` + отражения `gamma_compl_eq`
дают `Γ(m₁) = γ₅ = γ₃`, `Γ(m₃) = γ₇ = γ₁`, `Γ(m₅) = γ₁`, `Γ(m₇) = γ₃`, и BchiSum
гасится (`1 − 1 − 1 + 1 = 0`). Та же формула, что в ветви 7 mod 8
(`eb8_crt.S2int_eq_gamma`) — теперь обе ветви обслуживаются одним тождеством. -/
theorem S2int_eq_gamma_three (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    Eb8Attack.S2int p = 16 * (p : ℤ) * (GiriFreq.gamma p 8 1 - GiriFreq.gamma p 8 3) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  haveI : Fact (p % 4 = 3) := ⟨by omega⟩
  have hchi : GiriFreq.chi p 8 = -1 := by
    rw [BerndtPilot7.chi_eight_eq_chi_two p hp2,
      OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
  have hrefl53 : GiriFreq.gamma p 8 5 = GiriFreq.gamma p 8 3 :=
    BerndtPilot.gamma_compl_eq p 8 3 hp2 (by norm_num) (GiriOctal.prime_not_dvd_eight p hp2)
      (Fact.out : p % 4 = 3) (by norm_num)
  have hrefl71 : GiriFreq.gamma p 8 7 = GiriFreq.gamma p 8 1 :=
    BerndtPilot.gamma_compl_eq p 8 1 hp2 (by norm_num) (GiriOctal.prime_not_dvd_eight p hp2)
      (Fact.out : p % 4 = 3) (by norm_num)
  have hsplit : Eb8Attack.S2int p
      = ∑ t ∈ Finset.range p, ∑ a ∈ Finset.range 8,
          K2pGround.chi2p p ((8 * t + a : ℕ) : ℤ) * ((8 * t + a : ℕ) : ℤ) := by
    unfold Eb8Attack.S2int
    rw [Nat.mul_comm 8 p,
      Eb8Crt.sum_range_mul_nat (fun i => K2pGround.chi2p p ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ)) p 8]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro a _
    rw [Nat.mul_comm t 8]
  have hI1 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 1) * ((8 * t + 1 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8
          * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p (5 * p / 8 + 1)) :=
    key_gen p hp2 1 (5 * p / 8 + 1) 5 (m_one_eq p hp8)
  have hI3 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 3) * ((8 * t + 3 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8
          * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p (7 * p / 8 + 1)) :=
    key_gen p hp2 3 (7 * p / 8 + 1) 7 (m_three_eq p hp8)
  have hI5 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 5) * ((8 * t + 5 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8
          * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p (p / 8 + 1)) :=
    key_gen p hp2 5 (p / 8 + 1) 1 (m_five_eq p hp8)
  have hI7 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 7) * ((8 * t + 7 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8
          * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p (3 * p / 8 + 1)) :=
    key_gen p hp2 7 (3 * p / 8 + 1) 3 (m_seven_eq p hp8)
  have hG1 : Eb8Crt.Gamma p (5 * p / 8 + 1) = GiriFreq.gamma p 8 3 := by
    rw [Gamma_eq_gamma_div p 8 5, hrefl53]
  have hG3 : Eb8Crt.Gamma p (7 * p / 8 + 1) = GiriFreq.gamma p 8 1 := by
    rw [Gamma_eq_gamma_div p 8 7, hrefl71]
  have hG5 : Eb8Crt.Gamma p (p / 8 + 1) = GiriFreq.gamma p 8 1 := by
    simpa using Gamma_eq_gamma_div p 8 1
  have hG7 : Eb8Crt.Gamma p (3 * p / 8 + 1) = GiriFreq.gamma p 8 3 :=
    Gamma_eq_gamma_div p 8 3
  calc Eb8Attack.S2int p
      = ∑ t ∈ Finset.range p, ∑ a ∈ Finset.range 8,
          K2pGround.chi2p p ((8 * t + a : ℕ) : ℤ) * ((8 * t + a : ℕ) : ℤ) := hsplit
    _ = ∑ t ∈ Finset.range p,
          (GiriFreq.chi p (8 * t + 1) * ((8 * t + 1 : ℕ) : ℤ)
            - GiriFreq.chi p (8 * t + 3) * ((8 * t + 3 : ℕ) : ℤ)
            - GiriFreq.chi p (8 * t + 5) * ((8 * t + 5 : ℕ) : ℤ)
            + GiriFreq.chi p (8 * t + 7) * ((8 * t + 7 : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro t _
        exact Eb8Crt.inner_sum p t
    _ = (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 1) * ((8 * t + 1 : ℕ) : ℤ))
        - (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 3) * ((8 * t + 3 : ℕ) : ℤ))
        - (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 5) * ((8 * t + 5 : ℕ) : ℤ))
        + (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 7) * ((8 * t + 7 : ℕ) : ℤ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = 16 * (p : ℤ) * (GiriFreq.gamma p 8 1 - GiriFreq.gamma p 8 3) := by
        rw [hI1, hI3, hI5, hI7, hG1, hG3, hG5, hG7, hchi]
        ring

/-- **ЕДИНОЕ ТОЖДЕСТВО ОБЕИХ ВЕТВЕЙ**: `S2int p = 16p·(γ_{8,1} − γ_{8,3})`
для всех `p ≡ 3 (mod 4)`, `p ≥ 7` (ветви mod 8 — `eb8_crt.S2int_eq_gamma`
и `S2int_eq_gamma_three`). -/
theorem S2int_eq_gamma_all (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    Eb8Attack.S2int p = 16 * (p : ℤ) * (GiriFreq.gamma p 8 1 - GiriFreq.gamma p 8 3) := by
  by_cases h3 : p % 8 = 3
  · exact S2int_eq_gamma_three p h3 hp7
  · exact Eb8Crt.S2int_eq_gamma p
      (OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3) hp7

-- ============================================================
-- §3. ЕДИНАЯ B-СВЯЗЬ И h₂-СООТНОШЕНИЕ (обе ветви)
-- ============================================================

/-- ⭐ **ЕДИНАЯ B-СВЯЗЬ**: `B_{χψ₈} = 2(γ_{8,1} − γ_{8,3})` для всех
`p ≡ 3 (mod 4)`, `p ≥ 7` — одна и та же формула в ОБЕИХ ветвях mod 8
(7 mod 8 — `eb8_crt`; 3 mod 8 — новая). -/
theorem BchiPsi8_relation_all (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    BerndtPilot4.BchiPsi8 p
      = ((2 * ((GiriFreq.gamma p 8 1 : ℚ) - (GiriFreq.gamma p 8 3 : ℚ)) : ℚ) : ℂ) := by
  by_cases h3 : p % 8 = 3
  · have hS := S2int_eq_gamma_three p h3 hp7
    rw [Eb8Attack.BchiPsi8_eq_S2int p, hS]
    push_cast
    have hp0 : (p : ℂ) ≠ 0 := by
      exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
    field_simp
    ring
  · exact Eb8Crt.BchiPsi8_relation p
      (OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3) hp7

/-- ⭐ **h₂-СООТНОШЕНИЕ (обе ветви)**: `2(γ_{8,1} − γ_{8,3}) = −h₂`, т.е.
`γ_{8,3} − γ_{8,1} = h₂/2` — из B-связи и безусловного моста `B_{χψ₈} = −h₂`. -/
theorem h2rel_all (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    2 * ((GiriFreq.gamma p 8 1 : ℚ) - (GiriFreq.gamma p 8 3 : ℚ)) = -(K2pTh3.h2 p) :=
  Eb8Attack.h2rel_of_B8rel p (BchiPsi8_relation_all p hp7)

/-- γ-следствие: `γ_{8,3} − γ_{8,1} = h₂/2`. -/
theorem gamma_diff_all (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 8 3 : ℚ) - (GiriFreq.gamma p 8 1 : ℚ) = K2pTh3.h2 p / 2 := by
  have h := h2rel_all p hp7
  linarith

-- ============================================================
-- §4. ЗАМЫКАНИЕ: СПАЙК И ВСЕ ИНТЕРФЕЙСЫ — БЕЗУСЛОВНО
-- ============================================================

/-- **H8-спайк из h₂-соотношения** (ветвь 3 mod 8): решётка `γ₁+γ₃ = γ₂+γ₄`
(`OctalAdv2`) + P1/P2 (`γ₂ = 0`, `γ₄ = 3h₁`) дают `γ₁ + γ₃ = 3h₁`;
вместе с `γ₁ − γ₃ = −h₂/2` — форма H8 `γ₁ = (6h₁ − h₂)/4`. -/
theorem spike_three_of_h2rel (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hrel : 2 * ((GiriFreq.gamma p 8 1 : ℚ) - (GiriFreq.gamma p 8 3 : ℚ))
      = -(K2pTh3.h2 p)) :
    BerndtPilot11.EBlockB8Spike p := by
  have hγ2 : (GiriFreq.gamma p 8 2 : ℚ) = 0 := by
    rw [OctalAdv2.gamma8_two_eq_zero p hp8]
    norm_num
  have hγ4 : (GiriFreq.gamma p 8 4 : ℚ) = 3 * K2pTh3.h1 p :=
    OctalQuarter.gamma_eight_four_3mod8 p hp8 hp7
  have hlat : (GiriFreq.gamma p 8 1 : ℚ) + (GiriFreq.gamma p 8 3 : ℚ)
      = (GiriFreq.gamma p 8 2 : ℚ) + (GiriFreq.gamma p 8 4 : ℚ) := by
    exact_mod_cast (OctalAdv2.gamma8_one_add_three_eq_two_add_four p)
  have hsum : (GiriFreq.gamma p 8 1 : ℚ) + (GiriFreq.gamma p 8 3 : ℚ)
      = 3 * K2pTh3.h1 p := by
    rw [hlat, hγ2, hγ4]
    ring
  have hdiff : (GiriFreq.gamma p 8 1 : ℚ) - (GiriFreq.gamma p 8 3 : ℚ)
      = -(K2pTh3.h2 p) / 2 := by
    linarith
  have hγ1 : (GiriFreq.gamma p 8 1 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 := by
    linarith
  unfold BerndtPilot11.EBlockB8Spike
  have h8 : (GiriFreq.chi p 8 : ℚ) = -1 := BerndtPilot11.chi_eight_three p hp8
  rw [h8]
  have h5 : (5 : ℚ) - (-1) = 6 := by norm_num
  rw [h5]
  exact hγ1

/-- ⭐⭐ **СПАЙК-8 — БЕЗУСЛОВНО, ОБЕ ВЕТВИ**: `BerndtPilot11.EBlockB8Spike p` для всех
простых `p ≡ 3 (mod 4)`, `p ≥ 7`. Ветвь 7 mod 8 — `eb8_crt` (EB8 1 через
`spike_of_eb8one`), ветвь 3 mod 8 — `spike_three_of_h2rel` + `h2rel_all`. -/
theorem spike_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    BerndtPilot11.EBlockB8Spike p := by
  by_cases h3 : p % 8 = 3
  · exact spike_three_of_h2rel p hp7 h3 (h2rel_all p hp7)
  · have h7 : p % 8 = 7 :=
      OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3
    exact BerndtPilot11.spike_of_eb8one p hp7 (Eb8Crt.eb8_one_general p h7 hp7)

/-- **ТОЧКА `EB8 1` — БЕЗУСЛОВНО (обе ветви)**: эквивалентность кирпича 11
`spike_iff_eb8one` + безусловный спайк. -/
theorem eb8one_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    BerndtPilot6.EB8 1 p :=
  (BerndtPilot11.spike_iff_eb8one p hp7).mp (spike_unconditional p hp7)

/-- **Точка `EB8 3` — безусловно** (второй конъюнкт блока b = 8; `eb8three_of_eb8one`). -/
theorem eb8three_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    BerndtPilot6.EB8 3 p :=
  BerndtPilot11.eb8three_of_eb8one p hp7 (eb8one_unconditional p hp7)

/-- **Полный b = 8-блок `EblockB1_b8` — безусловно** (оба k). -/
theorem eblockB1_b8_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot7.EblockB1_b8 p :=
  (BerndtPilot11.eblockB1_b8_iff_spike p hp7).mpr (spike_unconditional p hp7)

/-- **Полный вход Берндта Th 7.1 `BerndtTh71_b8` — безусловно** (обе ветви). -/
theorem BerndtTh71_b8_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot2.BerndtTh71_b8 p :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock p hp7 (eblockB1_b8_unconditional p hp7)

/-- **№52 (`Th3Remainder`) — безусловно** (ветвь 7 mod 8; эквивалентная упаковка
`eb8_crt.th3_remainder_general`, здесь — через `EB8 1`). -/
theorem th3_remainder_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) : K2pTh3.Th3Remainder p :=
  K2pTh3Close2.th3_remainder_of_EB8one p hp8 (eb8one_unconditional p hp7)

/-- **Скаляр `EBlockB8K1` — безусловно** (ветвь 7 mod 8). -/
theorem eblockB8K1_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) : K2pTh3Close.EBlockB8K1 p :=
  (K2pTh3Close2.eblockB8K1_iff_EB8one p hp8).mpr (eb8one_unconditional p hp7)

/-- **H8-профиль (3 mod 8) — безусловно**: весь δ-набор
`((6h₁−h₂)/4, −(6h₁−h₂)/4, (6h₁+h₂)/4, (6h₁−h₂)/4)` — из одного безусловного спайка. -/
theorem h8_profile_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    (GiriFreq.delta p 8 0 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 ∧
      (GiriFreq.delta p 8 1 : ℚ) = -(6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 ∧
      (GiriFreq.delta p 8 2 : ℚ) = (6 * K2pTh3.h1 p + K2pTh3.h2 p) / 4 ∧
      (GiriFreq.delta p 8 3 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 :=
  BerndtPilot11.h8_profile_of_spike p hp7 hp8 (spike_unconditional p hp7)

/-- **Полный δ-профиль Th.3 (7 mod 8) — безусловно**:
`δ₀ = h₁ − h₂/4`, `δ₁ = δ₂ = h₂/4`, `δ₃ = −h₂/4`. -/
theorem th3_profile_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) :
    K2pTh3.δ0 p = K2pTh3.h1 p - K2pTh3.h2 p / 4 ∧ K2pTh3.δ1 p = K2pTh3.h2 p / 4
      ∧ K2pTh3.δ2 p = K2pTh3.h2 p / 4 ∧ K2pTh3.δ3 p = -(K2pTh3.h2 p / 4) :=
  K2pTh3Close.th3_profile_of_EBlock p hp8 (eblockB8K1_unconditional p hp7 hp8)

/-- ⭐ **СВОДКА (7 mod 8)**: весь пакет b = 8 — из одного безусловного закрытия:
спайк, `EB8 1`, `EB8 3`, `EblockB1_b8`, `EBlockB8K1`, №52, Th 7.1. -/
theorem b8_all_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 7) :
    BerndtPilot11.EBlockB8Spike p ∧ BerndtPilot6.EB8 1 p ∧ BerndtPilot6.EB8 3 p
      ∧ BerndtPilot7.EblockB1_b8 p ∧ K2pTh3Close.EBlockB8K1 p
      ∧ K2pTh3.Th3Remainder p ∧ BerndtPilot2.BerndtTh71_b8 p :=
  ⟨spike_unconditional p hp7, eb8one_unconditional p hp7, eb8three_unconditional p hp7,
    eblockB1_b8_unconditional p hp7, eblockB8K1_unconditional p hp7 hp8,
    th3_remainder_unconditional p hp7 hp8, BerndtTh71_b8_unconditional p hp7⟩

/-- ⭐ **СВОДКА (3 mod 8)**: весь пакет H8 — из одного безусловного закрытия:
спайк, `EB8 1`, `EB8 3`, `EblockB1_b8`, Th 7.1, H8-профиль. -/
theorem b8_all_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 3) :
    BerndtPilot11.EBlockB8Spike p ∧ BerndtPilot6.EB8 1 p ∧ BerndtPilot6.EB8 3 p
      ∧ BerndtPilot7.EblockB1_b8 p ∧ BerndtPilot2.BerndtTh71_b8 p
      ∧ (GiriFreq.delta p 8 0 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4
      ∧ (GiriFreq.delta p 8 1 : ℚ) = -(6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4
      ∧ (GiriFreq.delta p 8 2 : ℚ) = (6 * K2pTh3.h1 p + K2pTh3.h2 p) / 4
      ∧ (GiriFreq.delta p 8 3 : ℚ) = (6 * K2pTh3.h1 p - K2pTh3.h2 p) / 4 :=
  ⟨spike_unconditional p hp7, eb8one_unconditional p hp7, eb8three_unconditional p hp7,
    eblockB1_b8_unconditional p hp7, BerndtTh71_b8_unconditional p hp7,
    (h8_profile_unconditional p hp7 hp8).1, (h8_profile_unconditional p hp7 hp8).2.1,
    (h8_profile_unconditional p hp7 hp8).2.2.1, (h8_profile_unconditional p hp7 hp8).2.2.2⟩

-- ============================================================
-- §5. ВИТРИНЫ: p = 83 (3 mod 8) И p = 151 (7 mod 8)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 83) := ⟨by norm_num⟩
local instance : Fact (83 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 151) := ⟨by norm_num⟩
local instance : Fact (151 % 4 = 3) := ⟨by norm_num⟩

-- ------ p = 83 (3 mod 8): первая H8-витрина безусловного закрытия -------------

/-- S1(83) = Σ_{a<83} a·χ_{−83}(a) = −249 (ядро Lean). -/
theorem ssum_dirichlet_eightythree : XAltHminus.dirichletSum 83 = -249 := by decide

set_option maxRecDepth 120000 in
/-- S2(83) = Σ_{a<664} χ₈(a)·χ_{83}(a)·a = −6640 (ядро Lean). -/
theorem ssum_chi2p_eightythree :
    (∑ i ∈ Finset.range (8 * 83), K2pGround.chi2p 83 (i : ℤ) * (i : ℤ)) = -6640 := by
  decide

/-- h₁(83) = h(−83) = 3 (форма Дирихле `−S1/83`). -/
theorem h1_eightythree_cl : OctalClose.h1 83 = 3 := by
  rw [OctalClose.h1_eq_dirichlet 83 (by norm_num)]
  unfold OctalClose.h1Dirichlet
  rw [ssum_dirichlet_eightythree]
  norm_num

/-- h(−8·83) = h(−664) = −S2/664 = 10 (форма Дирихле). -/
theorem hMinus2P_eightythree_gen (h : (83 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 83 h = 10 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 83 h, ssum_chi2p_eightythree]
  norm_num

/-- h₂(83) = h(−8·83) = 10 = classNumber ℚ(√−166) (🏆 `main_theorem_K2p`). -/
theorem h2_eightythree : BerndtPilot2.h2 83 = 10 := by
  show ((NumberField.classNumber (K2pGround.K2P 83) : ℕ) : ℚ) = 10
  have hC : (NumberField.classNumber (K2pGround.K2P 83) : ℂ) = 10 := by
    rw [K2pFinal.main_theorem_K2p (p := 83)]
    have hbridge : K2pFinal.hMinus2P 83
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 83 % 4 = 3)) =
        K2pFinal.hMinus2P 83 (by norm_num) :=
      congrArg (fun (hp2 : (83 : ℕ) ≠ 2) => K2pFinal.hMinus2P 83 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_eightythree_gen (by norm_num : (83 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- **СПАЙК p = 83** (H8): γ_{8,1} = 2 = (6·3 − 10)/4 — явным числом (ядро Lean). -/
theorem spike_eightythree : BerndtPilot11.EBlockB8Spike 83 := by
  unfold BerndtPilot11.EBlockB8Spike
  have hg : (GiriFreq.gamma 83 8 1 : ℚ) = 2 := by
    exact_mod_cast (show GiriFreq.gamma 83 8 1 = (2 : ℤ) by decide)
  rw [hg]
  have h8 : (GiriFreq.chi 83 8 : ℚ) = -1 := by
    rw [show GiriFreq.chi 83 8 = -1 by decide]
    norm_num
  rw [h8]
  simp only [h1_eightythree_cl, h2_eightythree]
  norm_num

/-- ВИТРИНА p = 83: точка `EB8 1` — БЕЗУСЛОВНО (обе ветви, общее закрытие). -/
theorem EB8one_eightythree : BerndtPilot6.EB8 1 83 :=
  eb8one_unconditional 83 (by norm_num)

/-- ВИТРИНА p = 83: точка `EB8 3` — безусловно. -/
theorem EB8three_eightythree : BerndtPilot6.EB8 3 83 :=
  eb8three_unconditional 83 (by norm_num)

/-- ВИТРИНА p = 83: полный b = 8-блок. -/
theorem EblockB1_b8_eightythree : BerndtPilot7.EblockB1_b8 83 :=
  eblockB1_b8_unconditional 83 (by norm_num)

/-- ВИТРИНА p = 83: полный вход Берндта Th 7.1. -/
theorem BerndtTh71_b8_eightythree : BerndtPilot2.BerndtTh71_b8 83 :=
  BerndtTh71_b8_unconditional 83 (by norm_num)

/-- ВИТРИНА p = 83: H8-профиль (2, −2, 7, 2). -/
theorem h8_profile_eightythree :
    (delta 83 8 0 : ℚ) = 2 ∧ (delta 83 8 1 : ℚ) = -2 ∧
      (delta 83 8 2 : ℚ) = 7 ∧ (delta 83 8 3 : ℚ) = 2 := by
  obtain ⟨q0, q1, q2, q3⟩ := h8_profile_unconditional 83 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0]; simp only [h1_eightythree_cl, h2_eightythree]; norm_num
  · rw [q1]; simp only [h1_eightythree_cl, h2_eightythree]; norm_num
  · rw [q2]; simp only [h1_eightythree_cl, h2_eightythree]; norm_num
  · rw [q3]; simp only [h1_eightythree_cl, h2_eightythree]; norm_num

-- ------ p = 151 (7 mod 8): витрина безусловного закрытия ----------------------

/-- S1(151) = Σ_{a<151} a·χ_{−151}(a) = −1057 (ядро Lean). -/
theorem ssum_dirichlet_hundredfiftyone : XAltHminus.dirichletSum 151 = -1057 := by
  decide

set_option maxRecDepth 120000 in
/-- S2(151) = Σ_{a<1208} χ₈(a)·χ_{151}(a)·a = −14496 (ядро Lean). -/
theorem ssum_chi2p_hundredfiftyone :
    (∑ i ∈ Finset.range (8 * 151), K2pGround.chi2p 151 (i : ℤ) * (i : ℤ)) = -14496 := by
  decide

/-- h₁(151) = h(−151) = 7 (форма Дирихле `−S1/151`). -/
theorem h1_hundredfiftyone_cl : OctalClose.h1 151 = 7 := by
  rw [OctalClose.h1_eq_dirichlet 151 (by norm_num)]
  unfold OctalClose.h1Dirichlet
  rw [ssum_dirichlet_hundredfiftyone]
  norm_num

/-- h(−8·151) = h(−1208) = −S2/1208 = 12 (форма Дирихле). -/
theorem hMinus2P_hundredfiftyone_gen (h : (151 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 151 h = 12 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 151 h, ssum_chi2p_hundredfiftyone]
  norm_num

/-- h₂(151) = h(−8·151) = 12 = classNumber ℚ(√−302) (🏆 `main_theorem_K2p`). -/
theorem h2_hundredfiftyone : BerndtPilot2.h2 151 = 12 := by
  show ((NumberField.classNumber (K2pGround.K2P 151) : ℕ) : ℚ) = 12
  have hC : (NumberField.classNumber (K2pGround.K2P 151) : ℂ) = 12 := by
    rw [K2pFinal.main_theorem_K2p (p := 151)]
    have hbridge : K2pFinal.hMinus2P 151
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 151 % 4 = 3)) =
        K2pFinal.hMinus2P 151 (by norm_num) :=
      congrArg (fun (hp2 : (151 : ℕ) ≠ 2) => K2pFinal.hMinus2P 151 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_hundredfiftyone_gen (by norm_num : (151 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- **СПАЙК p = 151** (7 mod 8): γ_{8,1} = 4 = 7 − 12/4 — явным числом (ядро Lean). -/
theorem spike_hundredfiftyone : BerndtPilot11.EBlockB8Spike 151 := by
  unfold BerndtPilot11.EBlockB8Spike
  have hg : (GiriFreq.gamma 151 8 1 : ℚ) = 4 := by
    exact_mod_cast (show GiriFreq.gamma 151 8 1 = (4 : ℤ) by decide)
  rw [hg]
  have h8 : (GiriFreq.chi 151 8 : ℚ) = 1 := by
    rw [show GiriFreq.chi 151 8 = 1 by decide]
    norm_num
  rw [h8]
  simp only [h1_hundredfiftyone_cl, h2_hundredfiftyone]
  norm_num

/-- ВИТРИНА p = 151: точка `EB8 1` — БЕЗУСЛОВНО. -/
theorem EB8one_hundredfiftyone : BerndtPilot6.EB8 1 151 :=
  eb8one_unconditional 151 (by norm_num)

/-- ВИТРИНА p = 151: №52 (`Th3Remainder`) — безусловно. -/
theorem remainder_hundredfiftyone : K2pTh3.Th3Remainder 151 :=
  th3_remainder_unconditional 151 (by norm_num) (by norm_num)

/-- ВИТРИНА p = 151: полный b = 8-блок. -/
theorem EblockB1_b8_hundredfiftyone : BerndtPilot7.EblockB1_b8 151 :=
  eblockB1_b8_unconditional 151 (by norm_num)

/-- ВИТРИНА p = 151: полный вход Берндта Th 7.1. -/
theorem BerndtTh71_b8_hundredfiftyone : BerndtPilot2.BerndtTh71_b8 151 :=
  BerndtTh71_b8_unconditional 151 (by norm_num)

/-- ВИТРИНА p = 151: δ-профиль Th.3 (4, 3, 3, −3). -/
theorem th3_profile_hundredfiftyone :
    K2pTh3.δ0 151 = 4 ∧ K2pTh3.δ1 151 = 3 ∧ K2pTh3.δ2 151 = 3 ∧ K2pTh3.δ3 151 = -3 := by
  obtain ⟨q0, q1, q2, q3⟩ := th3_profile_unconditional 151 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0]; simp only [h1_hundredfiftyone_cl, h2_hundredfiftyone]; norm_num
  · rw [q1]; simp only [h2_hundredfiftyone]; norm_num
  · rw [q2]; simp only [h2_hundredfiftyone]; norm_num
  · rw [q3]; simp only [h2_hundredfiftyone]; norm_num

-- ------ сводка двух новых витрин ---------------------------------------------

/-- **ДВЕ НОВЫЕ БЕЗУСЛОВНЫЕ ВИТРИНЫ**: p = 83 (3 mod 8) и p = 151 (7 mod 8)
(обе — равные явные спайки, см. выше). -/
theorem spike_two_new_instances : BerndtPilot11.EBlockB8Spike 83 ∧ BerndtPilot11.EBlockB8Spike 151 :=
  ⟨spike_eightythree, spike_hundredfiftyone⟩

end Showcases

-- ============================================================
-- §6. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms BerndtPilot12.Gamma_eq_gamma_div
#print axioms BerndtPilot12.key_gen
#print axioms BerndtPilot12.S2int_eq_gamma_three
#print axioms BerndtPilot12.S2int_eq_gamma_all
#print axioms BerndtPilot12.BchiPsi8_relation_all
#print axioms BerndtPilot12.h2rel_all
#print axioms BerndtPilot12.spike_three_of_h2rel
#print axioms BerndtPilot12.spike_unconditional
#print axioms BerndtPilot12.eb8one_unconditional
#print axioms BerndtPilot12.eb8three_unconditional
#print axioms BerndtPilot12.eblockB1_b8_unconditional
#print axioms BerndtPilot12.BerndtTh71_b8_unconditional
#print axioms BerndtPilot12.th3_remainder_unconditional
#print axioms BerndtPilot12.h8_profile_unconditional
#print axioms BerndtPilot12.b8_all_seven
#print axioms BerndtPilot12.b8_all_three
#print axioms BerndtPilot12.spike_eightythree
#print axioms BerndtPilot12.EB8one_eightythree
#print axioms BerndtPilot12.h8_profile_eightythree
#print axioms BerndtPilot12.spike_hundredfiftyone
#print axioms BerndtPilot12.EB8one_hundredfiftyone
#print axioms BerndtPilot12.th3_profile_hundredfiftyone
#print axioms BerndtPilot12.spike_two_new_instances

end BerndtPilot12
