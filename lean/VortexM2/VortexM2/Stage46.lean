import VortexM2.Stage45
import VortexM2.DensityModel

namespace VortexM2

theorem strict_all_of_density
    (hr : Density.Trace 2 Bridge.P2 initialNewtonProfile Density.h2 residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Density.Trace 3 Bridge.P3 Solo.F Density.h3 (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_windows (Density.trace Bridge.frame2 Density.two le_rfl hr) hb
    (Density.trace Bridge.frame3 Density.three (by norm_num [residualCap]) ht) hz m hm

#check strict_ge_four
#check strict_all_of_density
#check Density.pack_error
#check Density.error_cost
#check Density.extract_ok
#check Density.sound
#check Density.estimate
#check Density.two
#check Density.three
#check Density.interval
#check Density.budget
#check Density.trace
#print Density.test
#print Density.Certified
#print Density.code
#print Density.model
#print Density.Check
#print Density.Trace
#print axioms Density.test2
#print axioms Density.test3
#print axioms Density.two
#print axioms Density.three
#print axioms Density.budget
#print axioms strict_ge_four
#print axioms strict_all_of_density

end VortexM2
