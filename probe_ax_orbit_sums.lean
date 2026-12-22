import orbit_sums

/-!
# probe_ax_orbit_sums.lean — ядровый сертификат orbit_sums.lean (§33–34)

Печатает аксиомы, от которых зависят ключевые теоремы орбитальных сумм и
9-замкнутости. Ожидаемый стандарт проекта: только
`[propext, Classical.choice, Quot.sound]` (без sorry/axiom/native_decide).
-/

#print axioms OrbitSums.coset_sum_total
#print axioms OrbitSums.orb_sum_total
#print axioms OrbitSums.orb_digit_sum_mul
#print axioms OrbitSums.orb_digit_sum_ten_div
#print axioms OrbitSums.orbit_digit_total
#print axioms OrbitSums.digits_map_compl_self
#print axioms OrbitSums.orbDigits_nine_closed
#print axioms OrbitSums.orbDigits_compl
#print axioms OrbitSums.compl_unit_mem_coset_odd
#print axioms OrbitSums.OrbitSumsWitness.w13_orb_closed_dec
#print axioms OrbitSums.OrbitSumsWitness.w53_orb_compl_dec
