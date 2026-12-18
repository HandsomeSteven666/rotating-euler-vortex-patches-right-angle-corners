import VortexM2.Stage93
import VortexM2.SapFixed

namespace VortexM2

theorem strict_all_of_sap
    (hr : Sap.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : Sap.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two (Lens.models_two Boxes.close2N66 (Sap.two hr)) Boxes.close2N66
  have h3 := Exchange.trace_three (Lens.models_three Boxes.close3N66 (Sap.three ht)) Boxes.close3N66
  exact strict_all_of_span h2 (Offset.finish_two hb) h3 (Offset.finish_three h3 hz) m hm

theorem strict_all_of_sap_fixed
    (hr : Sap.Fixed 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : Sap.Fixed 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_sap (Sap.use_fixed hr) hb (Sap.use_fixed ht) hz m hm

#check strict_ge_four
#check Sap.moment_zero
#check Sap.local_error
#check Sap.Chain.approx
#check Sap.modes_bound
#check Sap.high
#check Sap.Bounds.change
#check Sap.long_error
#check Sap.checked2
#check Sap.checked3
#check Sap.bank_time
#check Sap.Test.checked
#check Sap.use_fixed
#check Sap.budget
#check strict_all_of_sap
#check strict_all_of_sap_fixed
#print axioms strict_ge_four
#print axioms Sap.moment_zero
#print axioms Sap.local_error
#print axioms Sap.Chain.approx
#print axioms Sap.modes_bound
#print axioms Sap.high
#print axioms Sap.Bounds.change
#print axioms Sap.long_error
#print axioms Sap.checked2
#print axioms Sap.checked3
#print axioms Sap.bank_time
#print axioms Sap.Test.checked
#print axioms Sap.use_fixed
#print axioms Sap.budget
#print axioms strict_all_of_sap
#print axioms strict_all_of_sap_fixed

end VortexM2
