import VortexM2.Stage101
import VortexM2.PetalModels

namespace VortexM2

theorem strict_all_of_petal
    (hr : Petal.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Petal.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_bud (Petal.two hr) hb (Petal.three ht) hz m hm

#check strict_ge_four
#check Petal.residual
#check Petal.complete
#check Petal.slot_test
#check Petal.poles
#check Petal.remote2
#check Petal.remote3
#check Petal.two
#check Petal.three
#check strict_all_of_petal
#print axioms strict_ge_four
#print axioms Petal.residual
#print axioms Petal.complete
#print axioms Petal.slot_test
#print axioms Petal.poles
#print axioms Petal.remote2
#print axioms Petal.remote3
#print axioms Petal.two
#print axioms Petal.three
#print axioms strict_all_of_petal

end VortexM2
