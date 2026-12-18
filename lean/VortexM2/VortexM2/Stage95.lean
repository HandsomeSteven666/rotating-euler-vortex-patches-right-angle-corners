import VortexM2.Stage94
import VortexM2.TwigModels

namespace VortexM2

theorem strict_all_of_twig
    (hr : Twig.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : Twig.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two (Lens.models_two Boxes.close2N66 (Twig.two hr)) Boxes.close2N66
  have h3 := Exchange.trace_three (Lens.models_three Boxes.close3N66 (Twig.three ht)) Boxes.close3N66
  exact strict_all_of_span h2 (Offset.finish_two hb) h3 (Offset.finish_three h3 hz) m hm

#check strict_ge_four
#check Twig.bound
#check Twig.remove
#check Twig.omit_high
#check Twig.small
#check Twig.coefficient
#check Twig.long_error
#check Twig.Test.tested
#check Twig.size
#check Twig.two
#check Twig.three
#check strict_all_of_twig
#print axioms strict_ge_four
#print axioms Twig.bound
#print axioms Twig.remove
#print axioms Twig.omit_high
#print axioms Twig.small
#print axioms Twig.coefficient
#print axioms Twig.long_error
#print axioms Twig.Test.tested
#print axioms Twig.size
#print axioms Twig.two
#print axioms Twig.three
#print axioms strict_all_of_twig

end VortexM2
