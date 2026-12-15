import VortexM2.Stage39
import VortexM2.LimitRows

namespace VortexM2

theorem strict_all_of_ranges (hr : Limit.Trace 54 2 initialNewtonProfile residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Limit.Trace 44 3 Solo.F (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_span_tests (Limit.trace2.mp hr)
    (Pivot.two ((Limit.tests_iff _ _ _ _).mp hb)) (Limit.trace3.mp ht)
    (Pivot.three ((Limit.tests_iff _ _ _ _).mp hz)) m hm

#check strict_ge_four
#check strict_all_of_ranges
#check Limit.square_step
#check Limit.near_cost
#check Limit.budget_int
#check Limit.endpoint
#check Limit.normalized
#check Limit.small2
#check Limit.small3
#check Limit.trace2
#check Limit.trace3
#check Limit.tests_iff
#print Limit.Trace
#print Limit.Tests
#print axioms Limit.endpoint
#print axioms Limit.small2
#print axioms Limit.small3
#print axioms strict_ge_four
#print axioms strict_all_of_ranges

end VortexM2
