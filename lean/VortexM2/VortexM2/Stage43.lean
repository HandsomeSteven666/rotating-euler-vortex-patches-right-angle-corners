import VortexM2.Stage42
import VortexM2.FlatTrace

namespace VortexM2
namespace Flat

theorem trace2 (h : Trace 2 Bridge.P2 initialNewtonProfile residualCap) : Dozen.Trace :=
  Pivot.trace2.mp (trace Bridge.frame2 lip2 (Or.inl rfl) le_rfl h)

theorem trace3 (h : Trace 3 Bridge.P3 Solo.F (24/100000000000)) : Ridge.Trace3 :=
  Pivot.trace3.mp (trace Bridge.frame3 lip3 (Or.inr rfl) (by norm_num [residualCap]) h)

end Flat

theorem strict_all_of_flat (hr : Flat.Trace 2 Bridge.P2 initialNewtonProfile residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Flat.Trace 3 Bridge.P3 Solo.F (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_ranges (Limit.trace2.mpr (Flat.trace2 hr)) hb
    (Limit.trace3.mpr (Flat.trace3 ht)) hz m hm

#check strict_ge_four
#check strict_all_of_flat
#check Flat.log_error
#check Flat.replace_window
#check Flat.model_error
#check Flat.total_error
#check Flat.scaled_bound
#check Flat.by_uniform
#check Flat.trace2
#check Flat.trace3
#print Flat.chart
#print Flat.model
#print Flat.special
#print Flat.localModel
#print Flat.Check
#print Flat.Trace
#print axioms Flat.cap3
#print axioms Flat.total_error
#print axioms Flat.trace2
#print axioms Flat.trace3
#print axioms strict_ge_four
#print axioms strict_all_of_flat

end VortexM2
