/-
# giri_linked.lean — GIRI-LINKED: замыкание разрыва `giri_mean` ↔ `classNumber`
(namespace `GiriLinked`; импорты: giri_mean + param_full_close; mathlib @5aedf732;
0 sorry/axiom/admit/unsafe)

## Что и зачем связывается

`giri_mean.lean` оставлял «глубокий вход» mean-value-формулы Girstmair
(arXiv:2606.29930, Th.1) ОТКРЫТЫМ: в `giri_half_q2_of_hminus` поправка
`E = [B_χ]_0 = B_χ = −h₋(p)` входила гипотезой, а `giri_Bchi p` был лишь
переопределением `−WitnessHminus.wh_hminus p` (арифметическая сумма Дирихле).

`param_full_close.lean` закрывает БЕЗУСЛОВНО (для всех простых `p ≡ 3 (mod 4)`,
`p ≥ 7`) `classNumber K_p = h₋(p)` через `ParamFullClose.main_theorem`
(факторизация ζ_K, единицы = ±1, регулятор = 1, r₂ = 1, discr = −p, identity).

Этот файл сшивает оба результата:

* **МОСТ (2а)** `giri_Bchi_eq_classNumber`:
    `giri_Bchi p = −(classNumber (KP p) : ℤ)`  (p ≡ 3 mod 4, p ≥ 7) — БЕЗУСЛОВНО.
  Цепочка: `giri_Bchi = −wh_hminus` (def) → `wh_hminus = hMinus` (def-равенство,
  rfl) → `hMinus = −dirichletSum/p` → `ParamFullClose.main_theorem` даёт
  `classNumber = hMinus` (развёртка `ParamFinal.hminus_goal`).
* **(2б)** `giri_mean_q2_unconditional` — mean value q = 2 в форме
    `2S = (b−1)(l − classNumber K_p)`
  при `ord_p(b) = l` и тождестве остатков `2R = p(l − classNumber K_p)`.
  Класс-числовая часть здесь БЕЗУСЛОВНА; единственная оставшаяся гипотеза —
  конечное (вычислимое для конкретной b) тождество остатков подгруппы ⟨b⟩,
  которое и есть «глубокий» вход Th.1 в конечной форме.
* **Витрины** p = 7 (b = 2), p = 11 (b = 3), p = 31 (b = 10): тождество остатков
  замкнуто `decide`/`norm_num` ⟹ формулы и численные значения ПОЛНОСТЬЮ
  безусловны (никаких гипотез, кроме простоты p).
* `giri_Bchi31_eq_dirichletSum_div` — реализация связи `B_χ = dirichletSum/p`
  на p = 31 (S(31) = −93, −93/31 = −3).

## Сводка: что теперь БЕЗУСЛОВНО

1. `B_χ = −h₋ = −classNumber` — безусловно (через `main_theorem`), p ≡ 3 mod 4, p ≥ 7;
2. mean value q = 2: класс-числовая поправка безусловна; формула
   `S = (b−1)(l − classNumber)/2` держится на конечном тождестве остатков
   (для конкретных b — вычислимо; в витринах закрыто);
3. mean value q = 1 (полный период): `S = (b−1)(p−1)/2` — безусловно
   (было уже в `giri_mean.giri_full_period`, мост не нужен);
4. численные следствия: S(7, b=2) = 1 = (2−1)(3−1)/2 с classNumber K_7 = 1;
   S(11, b=3) = 4 = (3−1)(5−1)/2 с classNumber K_11 = 1;
   S(31, b=10) = 54 = (10−1)(15−3)/2 с classNumber K_31 = 3.

Компиляция (cwd = ath/lean; olean-цепочка: giri_mean, param_full_close):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . giri_linked.lean
-/

import giri_mean
import param_full_close

set_option maxHeartbeats 2000000

noncomputable section

open scoped BigOperators

open GiriMean

namespace GiriLinked

-- =====================================================================
-- §1. МОСТЫ: giri_Bchi ↔ wh_hminus ↔ hMinus ↔ classNumber
-- =====================================================================

/-- def-равенство (rfl): арифметическая сумма Дирихле `wh_hminus` и
«финальная» `ParamFinal.hMinus` — одно и то же выражение `−S(p)/p`
(обе — копии `∑_{a<p} (a/p)·a`). -/
theorem wh_hminus_eq_hMinus (p : ℕ) [Fact p.Prime] :
    WitnessHminus.wh_hminus p = ParamFinal.hMinus p := rfl

/-- `giri_Bchi p = −hMinus p` (def-равенство: `giri_Bchi = −wh_hminus`). -/
theorem giri_Bchi_eq_neg_hMinus (p : ℕ) [Fact p.Prime] :
    giri_Bchi p = -(ParamFinal.hMinus p) := rfl

/-- 🎯 **МОСТ (2а)**: обобщённое число Бернулли `B_χ` (в q = 2 — это `giri_Bchi`)
равно `−classNumber K_p` для всех простых `p ≡ 3 (mod 4)`, `p ≥ 7` — БЕЗУСЛОВНО.
Использует `ParamFullClose.main_theorem`: `classNumber (KP p) = hMinus p`, и
def-равенства `giri_Bchi = −wh_hminus = −hMinus`. Тем самым «единственный разрыв»
`giri_mean` (B_χ = −h₋) закрыт: `h₋(p) = classNumber K_p` доказано без гипотез. -/
theorem giri_Bchi_eq_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    giri_Bchi p = -(NumberField.classNumber (ParamGround.KP p) : ℤ) := by
  have hgoal : (NumberField.classNumber (ParamGround.KP p) : ℤ) = ParamFinal.hMinus p :=
    ParamFullClose.main_theorem p hp7
  unfold giri_Bchi
  rw [show WitnessHminus.wh_hminus p = ParamFinal.hMinus p from rfl, hgoal]

/-- Следствие моста в форме `h₋`: `h₋(p) = classNumber K_p` безусловно
(`h₋` записана как `wh_hminus`; ср. `WitnessHminus.wh_hminus`). -/
theorem wh_hminus_eq_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    WitnessHminus.wh_hminus p = (NumberField.classNumber (ParamGround.KP p) : ℤ) := by
  have h' : -WitnessHminus.wh_hminus p =
      -(NumberField.classNumber (ParamGround.KP p) : ℤ) :=
    giri_Bchi_eq_classNumber p hp7
  linarith

-- =====================================================================
-- §2. MEAN VALUE q = 2: безусловная класс-числовая форма
-- =====================================================================

/-- Mean value q = 2 в форме `B_χ`: если сумма остатков подгруппы ⟨b⟩ даёт
`2R = p(l + B_χ)`, то `2S = (b−1)(l + B_χ)` (инстанцирование
`giri_mean_of_correction` при `E := giri_Bchi p`). -/
theorem giri_mean_q2_Bchi (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l)
    (hcorr : 2 * giri_R p b l = (p : ℤ) * ((l : ℤ) + giri_Bchi p)) :
    2 * giri_S p b l = ((b : ℤ) - 1) * ((l : ℤ) + giri_Bchi p) :=
  giri_mean_of_correction p b l hord (giri_Bchi p) hcorr

/-- То же с делением на 2: `S = (b−1)(l + B_χ)/2`. -/
theorem giri_mean_q2_Bchi_div (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l)
    (hcorr : 2 * giri_R p b l = (p : ℤ) * ((l : ℤ) + giri_Bchi p)) :
    giri_S p b l = ((b : ℤ) - 1) * ((l : ℤ) + giri_Bchi p) / 2 :=
  giri_mean_div (b : ℤ) (l : ℤ) (giri_S p b l) (giri_Bchi p)
    (giri_mean_q2_Bchi p b l hord hcorr)

/-- 🎯 **(2б) MEAN VALUE q = 2 — безусловная класс-числовая форма.** Для простого
`p ≡ 3 (mod 4)`, `p ≥ 7`, базы `b` с `ord_p(b) = l` и тождеством остатков
`2R = p(l − classNumber K_p)`, сумма цифр периода удовлетворяет
    `2S = (b−1)(l − classNumber K_p)`.
Класс-числовая часть (`h₋ = classNumber`) безусловна (`main_theorem`); остаётся
только конечное тождество остатков для конкретной базы `b` (в витринах §3–§5
оно замкнуто `decide` ⟹ полная безусловность). -/
theorem giri_mean_q2_unconditional (p b l : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hord : orderOf (b : ZMod p) = l)
    (hcorr : 2 * giri_R p b l =
      (p : ℤ) * ((l : ℤ) - (NumberField.classNumber (ParamGround.KP p) : ℤ))) :
    2 * giri_S p b l =
      ((b : ℤ) - 1) * ((l : ℤ) - (NumberField.classNumber (ParamGround.KP p) : ℤ)) := by
  have hwh : WitnessHminus.wh_hminus p =
      (NumberField.classNumber (ParamGround.KP p) : ℤ) :=
    wh_hminus_eq_classNumber p hp7
  have hcorr' : 2 * giri_R p b l =
      (p : ℤ) * ((l : ℤ) - WitnessHminus.wh_hminus p) := by
    rw [hwh]
    exact hcorr
  have h := giri_half_q2_of_hminus p b l hord hcorr'
  rw [hwh] at h
  exact h

/-- Форма с делением на 2: `S = (b−1)(l − classNumber)/2`. -/
theorem giri_mean_q2_unconditional_div (p b l : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hord : orderOf (b : ZMod p) = l)
    (hcorr : 2 * giri_R p b l =
      (p : ℤ) * ((l : ℤ) - (NumberField.classNumber (ParamGround.KP p) : ℤ))) :
    giri_S p b l =
      ((b : ℤ) - 1) * ((l : ℤ) - (NumberField.classNumber (ParamGround.KP p) : ℤ)) / 2 := by
  have h := giri_mean_q2_unconditional p b l hp7 hord hcorr
  have h' : 2 * giri_S p b l =
      ((b : ℤ) - 1) * ((l : ℤ) + -(NumberField.classNumber (ParamGround.KP p) : ℤ)) := by
    rw [← sub_eq_add_neg]
    exact h
  have hdiv := giri_mean_div (b : ℤ) (l : ℤ) (giri_S p b l)
    (-(NumberField.classNumber (ParamGround.KP p) : ℤ)) h'
  simpa only [sub_eq_add_neg] using hdiv

/-- Случай half-reptend `q = 2`: `l = (p−1)/2` (прямое инстанцирование по
`l := (p−1)/2`). -/
theorem giri_mean_q2_half_reptend (p b : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (hcorr : 2 * giri_R p b ((p - 1) / 2) =
      (p : ℤ) * ((((p - 1) / 2 : ℕ) : ℤ) - (NumberField.classNumber (ParamGround.KP p) : ℤ))) :
    2 * giri_S p b ((p - 1) / 2) =
      ((b : ℤ) - 1) * ((((p - 1) / 2 : ℕ) : ℤ) -
        (NumberField.classNumber (ParamGround.KP p) : ℤ)) :=
  giri_mean_q2_unconditional p b ((p - 1) / 2) hp7 hord hcorr

-- =====================================================================
-- §3. ВИТРИНА p = 7 (b = 2, l = 3, classNumber K_7 = 1)
-- =====================================================================

/-- `giri_Bchi 7 = −classNumber K_7` (безусловно, hp7 = 7 ≤ 7). -/
theorem giri_p7_Bchi_classNumber :
    giri_Bchi 7 = -(NumberField.classNumber (ParamGround.KP 7) : ℤ) :=
  giri_Bchi_eq_classNumber 7 (by norm_num)

/-- Тождество остатков при classNumber-форме: `2R = 7·(3 − classNumber K_7)`
(`2R = 7·(3 + B_χ) = 7·2`, т.к. `B_χ = −1`; затем `classNumber K_7 = 1`). -/
theorem giri_p7_b2_rest_classNumber :
    2 * giri_R 7 2 3 =
      (7 : ℤ) * ((3 : ℤ) - (NumberField.classNumber (ParamGround.KP 7) : ℤ)) := by
  rw [ParamFullClose.p7_classNumber_eq_one]
  have h := giri_p7_b2_rest
  rw [giri_Bchi7] at h
  linarith

/-- Витрина p = 7, b = 2: `2S = (2−1)(3 − classNumber K_7)` — БЕЗУСЛОВНО
(класс-числовая часть из main_theorem, тождество остатков — decide). -/
theorem giri_p7_b2_classNumber :
    2 * giri_S 7 2 3 =
      ((2 : ℤ) - 1) * ((3 : ℤ) - (NumberField.classNumber (ParamGround.KP 7) : ℤ)) :=
  giri_mean_q2_unconditional 7 2 3 (by norm_num) giri_orderOf_2_7
    giri_p7_b2_rest_classNumber

/-- Численная сверка p = 7: `S = 1 = (2−1)(3−1)/2` (classNumber K_7 = 1). -/
theorem giri_p7_b2_numcheck :
    giri_S 7 2 3 =
      ((2 : ℤ) - 1) * ((3 : ℤ) - (NumberField.classNumber (ParamGround.KP 7) : ℤ)) / 2 := by
  rw [giri_p7_b2_value, ParamFullClose.p7_classNumber_eq_one]
  norm_num

-- =====================================================================
-- §4. ВИТРИНА p = 11 (b = 3, l = 5, classNumber K_11 = 1)
-- =====================================================================

/-- `B_χ(11) = −h₋(11) = −1`: `S(11) = −11`, `−(−11)/11 = 1` (norm_num по
Лежандру; ср. `DirichletVis11.dirichletSum_11`, `WitnessMore.wm_hminus11`). -/
theorem giri_Bchi11 : giri_Bchi 11 = -1 := by
  unfold giri_Bchi WitnessHminus.wh_hminus WitnessHminus.wh_dirichletSum
  norm_num [Finset.sum_range_succ]

/-- `ord_11(3) = 5 = (11−1)/2` (3 — порождающий половины: 3^5 ≡ 1, 3^1..3^4 ≠ 1). -/
theorem giri_orderOf_3_11 : orderOf (3 : ZMod 11) = 5 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  constructor
  · decide
  · intro m hm5 hm0
    interval_cases m <;> decide

/-- Тождество остатков p = 11, b = 3: `2R = 11·(5 + B_χ) = 11·4 = 44`
(остатки ⟨3⟩: 1, 3, 9, 5, 4; R = 22) — decide. -/
theorem giri_p11_b3_rest :
    2 * giri_R 11 3 5 = (11 : ℤ) * ((5 : ℤ) + giri_Bchi 11) := by
  rw [giri_Bchi11]
  unfold giri_R ConvS3Real.r3_r
  decide

/-- `hMinus 11 = −S(11)/11 = 1` (S(11) = −11). -/
theorem p11_hMinus_value : ParamFinal.hMinus 11 = 1 := by
  unfold ParamFinal.hMinus XAltHminus.dirichletSum
  norm_num [Finset.sum_range_succ]

/-- `classNumber K_11 = 1` (безусловно: `main_theorem` + S(11) = −11). -/
theorem p11_classNumber_eq_one :
    (NumberField.classNumber (ParamGround.KP 11) : ℤ) = 1 := by
  have h : (NumberField.classNumber (ParamGround.KP 11) : ℤ) = ParamFinal.hMinus 11 :=
    ParamFullClose.p11_hminus
  rw [h, p11_hMinus_value]

/-- `giri_Bchi 11 = −classNumber K_11` (мост §1 в точке витрины). -/
theorem giri_p11_Bchi_classNumber :
    giri_Bchi 11 = -(NumberField.classNumber (ParamGround.KP 11) : ℤ) :=
  giri_Bchi_eq_classNumber 11 (by norm_num)

/-- Тождество остатков в classNumber-форме: `2R = 11·(5 − classNumber K_11)`. -/
theorem giri_p11_b3_rest_classNumber :
    2 * giri_R 11 3 5 =
      (11 : ℤ) * ((5 : ℤ) - (NumberField.classNumber (ParamGround.KP 11) : ℤ)) := by
  rw [p11_classNumber_eq_one]
  have h := giri_p11_b3_rest
  rw [giri_Bchi11] at h
  linarith

/-- Витрина p = 11, b = 3: `2S = (3−1)(5 − classNumber K_11)` — БЕЗУСЛОВНО. -/
theorem giri_p11_b3_classNumber :
    2 * giri_S 11 3 5 =
      ((3 : ℤ) - 1) * ((5 : ℤ) - (NumberField.classNumber (ParamGround.KP 11) : ℤ)) :=
  giri_mean_q2_unconditional 11 3 5 (by norm_num) giri_orderOf_3_11
    giri_p11_b3_rest_classNumber

/-- Цифры периода 1/11 в базе 3: `1/11 = 0.(00211)_3`, `S = 0+0+2+1+1 = 4`. -/
theorem giri_p11_b3_value : giri_S 11 3 5 = 4 := by
  unfold giri_S ConvS3Real.r3_d ConvS3Real.r3_r
  decide

/-- Численная сверка p = 11: `S = 4 = (3−1)(5−1)/2` (classNumber K_11 = 1). -/
theorem giri_p11_b3_numcheck :
    giri_S 11 3 5 =
      ((3 : ℤ) - 1) * ((5 : ℤ) - (NumberField.classNumber (ParamGround.KP 11) : ℤ)) / 2 := by
  rw [giri_p11_b3_value, p11_classNumber_eq_one]
  norm_num

-- =====================================================================
-- §5. ВИТРИНА p = 31 (b = 10, l = 15, classNumber K_31 = 3):
--     заодно связь B_χ = dirichletSum/p (S(31) = −93, −93/31 = −3)
-- =====================================================================

instance p31_mod4 : Fact (31 % 4 = 3) := ⟨by norm_num⟩

/-- Реализация связи `B_χ = dirichletSum/p` на p = 31: `B_χ(31) = S(31)/31`
(S(31) = −93 ⟹ −93/31 = −3 = −h₋(31)). -/
theorem giri_Bchi31_eq_dirichletSum_div :
    giri_Bchi 31 = WitnessHminus.wh_dirichletSum 31 / (31 : ℤ) := by
  apply giri_Bchi_eq_dirichlet
  rw [WitnessSumHalf.wsh_dirichletSum31]
  norm_num

/-- `ord_31(10) = 15 = (31−1)/2` — вспомогательный численный свидетель. -/
theorem giri_orderOf_10_31 : orderOf (10 : ZMod 31) = 15 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 15)]
  constructor
  · decide
  · intro m hm15 hm0
    interval_cases m <;> decide

/-- `hMinus 31 = −S(31)/31 = 3` (S(31) = −93). -/
theorem p31_hMinus_value : ParamFinal.hMinus 31 = 3 := by
  unfold ParamFinal.hMinus XAltHminus.dirichletSum
  norm_num [Finset.sum_range_succ]

/-- `classNumber K_31 = 3` (безусловно: `main_theorem` + S(31) = −93). -/
theorem p31_classNumber_eq_three :
    (NumberField.classNumber (ParamGround.KP 31) : ℤ) = 3 := by
  have h : (NumberField.classNumber (ParamGround.KP 31) : ℤ) = ParamFinal.hMinus 31 :=
    ParamFullClose.main_theorem 31 (by norm_num)
  rw [h, p31_hMinus_value]

/-- Тождество остатков p = 31, b = 10 в classNumber-форме:
`2R = 31·(15 − 3) = 372` (ср. `giri_p31_b10_rest`: R = 186). -/
theorem giri_p31_b10_rest_classNumber :
    2 * giri_R 31 10 15 =
      (31 : ℤ) * ((15 : ℤ) - (NumberField.classNumber (ParamGround.KP 31) : ℤ)) := by
  rw [p31_classNumber_eq_three]
  have h := giri_p31_b10_rest
  rw [giri_Bchi31] at h
  linarith

/-- Витрина p = 31, b = 10: `2S = (10−1)(15 − classNumber K_31)` — БЕЗУСЛОВНО. -/
theorem giri_p31_b10_classNumber :
    2 * giri_S 31 10 15 =
      ((10 : ℤ) - 1) * ((15 : ℤ) - (NumberField.classNumber (ParamGround.KP 31) : ℤ)) :=
  giri_mean_q2_unconditional 31 10 15 (by norm_num) giri_orderOf_10_31
    giri_p31_b10_rest_classNumber

/-- Цифры периода 1/31 в базе 10 — `S = 54` (ср. `giri_mean` §8). -/
theorem giri_p31_b10_value : giri_S 31 10 15 = 54 := by
  unfold giri_S ConvS3Real.r3_d ConvS3Real.r3_r
  decide

/-- Численная сверка p = 31: `S = 54 = (10−1)(15−3)/2` (classNumber K_31 = 3). -/
theorem giri_p31_b10_numcheck :
    giri_S 31 10 15 =
      ((10 : ℤ) - 1) * ((15 : ℤ) - (NumberField.classNumber (ParamGround.KP 31) : ℤ)) / 2 := by
  rw [giri_p31_b10_value, p31_classNumber_eq_three]
  norm_num

end GiriLinked
