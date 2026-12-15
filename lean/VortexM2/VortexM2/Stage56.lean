import VortexM2.Stage55
import VortexM2.FastQTrace

namespace VortexM2

theorem strict_all_of_fastQ
    (hr : FastQ.Trace 2 initialNewtonProfile Density.h2 residualCap
      PlaneFit.a2 PlaneFit.b2 FastQ.c2 FastQ.edges2)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : FastQ.Trace 3 Solo.F Density.h3 (24/100000000000)
      PlaneFit.a3 PlaneFit.b3 FastQ.c3 FastQ.edges3)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_moments (FastQ.trace2 hr) hb (FastQ.trace3 ht) hz m hm

#check strict_ge_four
#check strict_all_of_fastQ
#check FastQ.ratio
#check FastQ.two
#check FastQ.three
#check FastQ.rows2
#check FastQ.rows3
#check FastQ.edge_error
#check FastQ.result_error
#print FastQ.piece
#print FastQ.result
#print FastQ.Values
#print FastQ.Trace
#print axioms FastQ.two
#print axioms FastQ.three
#print axioms FastQ.trace2
#print axioms FastQ.trace3
#print axioms strict_ge_four
#print axioms strict_all_of_fastQ

end VortexM2
