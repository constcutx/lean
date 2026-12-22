import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.NumberTheory.LSeries.RiemannZeta

-- ===== АНАЛИТИЧЕСКАЯ ЧАСТЬ: проверка наличия =====
-- 1) число классов и класс-группа
#check NumberField.classNumber
#check NumberField.classNumber_pos
#check NumberField.classNumber_eq_one_iff
#check RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
#check RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
-- 2) формула классов Дирихле (residue дзеты Дедекинда)
#check NumberField.dedekindZeta
#check NumberField.dedekindZeta_residue
#check NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT
#check NumberField.dedekindZeta_residue_def
-- 3) L-функции Дирихле (аналитическое продолжение, функц. уравнение)
#check DirichletCharacter.LFunction
#check DirichletCharacter.LFunction_eq_LSeries
#check DirichletCharacter.IsPrimitive.completedLFunction_one_sub
-- 4) характер Дирихле: суммы Гаусса, ортогональность
#check gaussSum
#check (fun (p : ℕ) [Fact p.Prime] (a : ℤ) => legendreSym p a)
#check quadraticChar
-- #check DirichletCharacter.GaussSum (модуль, не константа)
