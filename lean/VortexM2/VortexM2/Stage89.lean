import VortexM2.Stage88
import VortexM2.ShortFitModels

namespace VortexM2

theorem strict_all_of_shortfit
    (hr : ShortFit.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : ShortFit.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (ShortFit.models_two Boxes.close2N66 hr) hb
    (ShortFit.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check ShortFit.node_error
#check ShortFit.guard2
#check ShortFit.guard3
#check ShortFit.fit2
#check ShortFit.fit3
#check ShortFit.certificate
#check ShortFit.short_error
#check ShortFit.output_error
#check ShortFit.models_two
#check ShortFit.models_three
#check strict_all_of_shortfit
#print axioms strict_ge_four
#print axioms ShortFit.node_error
#print axioms ShortFit.guard2
#print axioms ShortFit.guard3
#print axioms ShortFit.fit2
#print axioms ShortFit.fit3
#print axioms ShortFit.certificate
#print axioms ShortFit.short_error
#print axioms ShortFit.output_error
#print axioms ShortFit.models_two
#print axioms ShortFit.models_three
#print axioms strict_all_of_shortfit

end VortexM2
