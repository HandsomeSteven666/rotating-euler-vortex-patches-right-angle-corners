import VortexM2.Stage95
import VortexM2.GroveModels

namespace VortexM2

theorem strict_all_of_grove
    (hr : Grove.Models 2 initialNewtonProfile Boxes.u2 (5/10^13))
    (hb : Offset.Rows2)
    (ht : Grove.Models 3 Solo.F Boxes.u3 (2/10^9))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two (Grove.two Boxes.close2N66 hr) Boxes.close2N66
  have h3 := Exchange.trace_three (Grove.three Boxes.close3N66 ht) Boxes.close3N66
  exact strict_all_of_span h2 (Offset.finish_two hb) h3 (Offset.finish_three h3 hz) m hm

#check strict_ge_four
#check Grove.omit_high
#check Grove.long_error
#check Grove.sampled
#check Grove.close
#check Grove.bands
#check Grove.scaled_eq
#check Grove.far_eq
#check Grove.count
#check Grove.Fit.direct
#check Grove.two
#check Grove.three
#check strict_all_of_grove
#print axioms strict_ge_four
#print axioms Grove.omit_high
#print axioms Grove.long_error
#print axioms Grove.sampled
#print axioms Grove.close
#print axioms Grove.bands
#print axioms Grove.scaled_eq
#print axioms Grove.far_eq
#print axioms Grove.count
#print axioms Grove.Fit.direct
#print axioms Grove.two
#print axioms Grove.three
#print axioms strict_all_of_grove

end VortexM2
