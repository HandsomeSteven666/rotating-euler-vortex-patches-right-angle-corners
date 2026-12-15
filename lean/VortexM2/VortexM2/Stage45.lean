import VortexM2.Stage44
import VortexM2.WindowTrace

namespace VortexM2

theorem strict_all_of_windows (hr : Window.Trace 2 Bridge.P2 initialNewtonProfile residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Window.Trace 3 Bridge.P3 Solo.F (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_primitives (Window.trace Bridge.frame2 le_rfl hr) hb
    (Window.trace Bridge.frame3 (by norm_num [residualCap]) ht) hz m hm

#check strict_ge_four
#check strict_all_of_windows
#check Window.plane_le
#check Window.integrable
#check Window.gap_error
#check Window.sum_rule
#check Window.assembled
#check Window.samples_int
#check Window.budget
#check Window.check
#print Window.gap
#print Window.folded
#print Window.model
#print Window.Check
#print Window.Trace
#print axioms Window.gap_error
#print axioms Window.assembled
#print axioms Window.check
#print axioms strict_ge_four
#print axioms strict_all_of_windows

end VortexM2
