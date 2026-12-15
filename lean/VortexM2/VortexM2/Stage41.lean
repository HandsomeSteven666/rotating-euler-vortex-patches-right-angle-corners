import VortexM2.Stage40
import VortexM2.TailFixed

namespace VortexM2
namespace Tail

theorem trace2 (h : Trace 2 initialNewtonProfile residualCap (10^16)) : Dozen.Trace := by
  have g : GoodPhaseProfile initialNewtonProfile (5*Real.pi) :=
    newCenter_goodProfile 0 (by simp [radius])
  have hc : Sector.Cap initialNewtonProfile (5*Real.pi) 5 :=
    fun s hs => ⟨g.nonneg s hs,g.cap s hs,g.cone s hs⟩
  exact trace (Or.inl rfl) g.continuous.measurable hc h (fun _ => Limit.small2)

theorem trace3 (h : Trace 3 Solo.F (24/100000000000) (10^13)) : Ridge.Trace3 :=
  trace (Or.inr rfl) Ridge.data3.meas Solo.cap_F h (fun _ => Limit.small3)

end Tail

theorem strict_all_of_tail (hr : Tail.Trace 2 initialNewtonProfile residualCap (10^16))
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Tail.Trace 3 Solo.F (24/100000000000) (10^13))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_ranges (Limit.trace2.mpr (Tail.trace2 hr)) hb
    (Limit.trace3.mpr (Tail.trace3 ht)) hz m hm

#check strict_ge_four
#check strict_all_of_tail
#check Tail.pole_sq
#check Tail.column_error
#check Tail.compression
#check Tail.main_error
#check Tail.fixed
#check Tail.trace2
#check Tail.trace3
#print Tail.cut
#print Tail.error
#print Tail.near
#print Tail.momentA
#print Tail.momentB
#print Tail.mainPart
#print Tail.Trace
#print axioms Tail.compression
#print axioms Tail.main_error
#print axioms Tail.fixed
#print axioms Tail.trace2
#print axioms Tail.trace3
#print axioms strict_ge_four
#print axioms strict_all_of_tail

end VortexM2
