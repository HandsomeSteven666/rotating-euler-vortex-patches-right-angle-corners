import VortexM2.Stage102
import VortexM2.PollenModels

namespace VortexM2

theorem strict_all_of_pollen
    (hr : Pollen.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Pollen.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_petal (Pollen.two hr) hb (Pollen.three ht) hz m hm

#check strict_ge_four
#check Pollen.profile2
#check Pollen.profile3
#check Pollen.moving
#check Pollen.collected_real
#check Pollen.vector_size
#check Pollen.sum_change
#check Pollen.total_error
#check Pollen.Fit.transfer
#check Pollen.two
#check Pollen.three
#check strict_all_of_pollen
#print axioms strict_ge_four
#print axioms Pollen.profile2
#print axioms Pollen.profile3
#print axioms Pollen.moving
#print axioms Pollen.collected_real
#print axioms Pollen.vector_size
#print axioms Pollen.sum_change
#print axioms Pollen.total_error
#print axioms Pollen.Fit.transfer
#print axioms Pollen.two
#print axioms Pollen.three
#print axioms strict_all_of_pollen

end VortexM2
