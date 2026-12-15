import VortexM2.Stage56
import VortexM2.PolarRemainder
import VortexM2.PolarTrial
import VortexM2.PolarWindow

namespace VortexM2

theorem strict_all_of_polar
    (hr : Polar.Rest2)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Polar.Trace 3 Solo.F Density.h3 (24/100000000000)
      PlaneFit.a3 PlaneFit.b3 FastQ.c3 FastQ.edges3 (10^11))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_fastQ (Polar.trace2 (Polar.rest2 hr)) hb (Polar.trace3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_polar
#check Polar.atan_error
#check Polar.log_error
#check Polar.kernel_error
#check Polar.result_error
#check Polar.doneR2N61
#check Polar.row61
#print Polar.Check
#print Polar.Rest2
#print Polar.Trace
#print axioms Polar.kernel_error
#print axioms Polar.doneR2N61
#print axioms Polar.row61
#print axioms strict_ge_four
#print axioms strict_all_of_polar

end VortexM2
