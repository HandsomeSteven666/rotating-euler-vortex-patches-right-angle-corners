import VortexM2.Stage54
import VortexM2.PlaneFitTrace

namespace VortexM2

open PlaneFit (Trace a2 b2 a3 b3)

theorem strict_all_of_plane
    (hr : Trace 2 Bridge.P2 initialNewtonProfile Density.h2 residualCap a2 b2)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Trace 3 Bridge.P3 Solo.F Density.h3 (24/100000000000) a3 b3)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_moments (PlaneFit.trace2 hr) hb (PlaneFit.trace3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_plane
#check PlaneFit.plane_close
#check PlaneFit.term_error
#check PlaneFit.assembled_error
#check PlaneFit.correction_error
#check PlaneFit.evaluate_error
#check PlaneFit.to_nodes
#print PlaneFit.Accurate
#print PlaneFit.evaluate
#print PlaneFit.Trace
#print PlaneFit.Fixed
#print PlaneFit.Values
#print axioms PlaneFit.evaluate_error
#print axioms PlaneFit.to_nodes
#print axioms strict_ge_four
#print axioms strict_all_of_plane

end VortexM2
