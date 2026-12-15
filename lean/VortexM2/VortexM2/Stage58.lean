import VortexM2.Stage57
import VortexM2.StraightRemainder

namespace VortexM2

theorem strict_all_of_straight
    (hr : Polar.Rest2)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Straight.Rest3)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_polar hr hb (Straight.rest3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_straight
#check Straight.kernel_eq
#check Straight.sound
#check Straight.doneR3N16
#check Straight.row16
#print Polar.Rest2
#print Straight.Rest3
#print axioms Straight.sound
#print axioms Polar.row61
#print axioms Straight.row16
#print axioms strict_ge_four
#print axioms strict_all_of_straight

end VortexM2
