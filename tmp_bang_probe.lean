import zsigmondy_bang_pilot

-- Kernel axiom audit for the pilot (only propext / Classical.choice / Quot.sound expected)
#print axioms ZsigmondyBang.isPrimitiveDivisor_iff_orderOf
#print axioms ZsigmondyBang.isPrimitivePrimeDivisor_iff
#print axioms ZsigmondyBang.dvd_sub_one_of_isPrimitivePrimeDivisor
#print axioms ZsigmondyBang.exists_primitivePrimeDivisor_two_iff
#print axioms ZsigmondyBang.exists_primitivePrimeDivisor_three
#print axioms ZsigmondyBang.exists_primitivePrimeDivisor_four
#print axioms ZsigmondyBang.no_primitive_two_six
#print axioms ZsigmondyBang.witness_two_eleven
#print axioms ZsigmondyBang.bang_two
#print axioms ZsigmondyBang.bang_three
#print axioms ZsigmondyBang.bang_four

-- Statement sanity checks
#check @ZsigmondyBang.BangStatement
#check @ZsigmondyBang.exists_primitivePrimeDivisor_three
#check @ZsigmondyBang.isPrimitiveDivisor_iff_orderOf
#check @ZsigmondyBang.orderOf_two_zmod_23
