import VortexM2.Stage105
import VortexM2.CloverBands

namespace VortexM2

theorem strict_all_of_close
    (hr : Grove.Close 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Grove.Close 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two (Clover.two Boxes.close2N66 hr) Boxes.close2N66
  have h3 := Exchange.trace_three (Clover.three Boxes.close3N66 ht) Boxes.close3N66
  exact strict_all_of_span h2 (Offset.finish_two hb) h3 (Offset.finish_three h3 hz) m hm

theorem strict_all_of_clover
    (hr : Clover.Direct 2 initialNewtonProfile)
    (hb : Offset.Rows2)
    (ht : Clover.Direct 3 Solo.F)
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_close (Clover.close2 hr) hb (Clover.close3 ht) hz m hm

#check strict_ge_four
#check Clover.normalized
#check Clover.strip_error
#check Clover.square_derivative
#check Clover.derivative
#check Clover.admissible
#check Clover.certify
#check Clover.Track.sound
#check Clover.direct
#check strict_all_of_close
#check strict_all_of_clover
#print axioms strict_ge_four
#print axioms Clover.normalized
#print axioms Clover.strip_error
#print axioms Clover.square_derivative
#print axioms Clover.derivative
#print axioms Clover.admissible
#print axioms Clover.certify
#print axioms Clover.Track.sound
#print axioms Clover.direct
#print axioms strict_all_of_close
#print axioms strict_all_of_clover

end VortexM2
