import VortexM2.Stage80
import VortexM2.PrismOperators

namespace VortexM2

theorem strict_all_of_prism_bands
    (hr : Primitive.Bands 2 initialNewtonProfile residualCap) (hb : Prism.Rows2)
    (ht : Primitive.Bands 3 Solo.F (24/100000000000)) (hz : Prism.Rows3)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two hr Boxes.close2N66
  have h3 := Exchange.trace_three ht Boxes.close3N66
  exact strict_all_of_span h2 (Prism.finish_two hb) h3 (Prism.finish_three h3 hz) m hm

theorem strict_all_of_prism
    (hr : PanelTrace.Adaptive 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hb : Prism.Rows2)
    (ht : PanelTrace.Adaptive 3 Solo.F Boxes.u3 (238/10^12))
    (hz : Prism.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_prism_bands (PanelTrace.adaptive_two Boxes.close2N66 hr) hb
    (PanelTrace.adaptive_three Boxes.close3N66 ht) hz m hm

theorem strict_all_of_prism_models
    (hr : PanelTrace.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Prism.Rows2)
    (ht : PanelTrace.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Prism.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_prism_bands (PanelTrace.models_two Boxes.close2N66 hr) hb
    (PanelTrace.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Prism.log_error
#check Prism.bank2
#check Prism.bank3
#check Prism.Order.square
#check Prism.Order.tables
#check Prism.absolute_two
#check Prism.absolute_three
#check Prism.tip_two
#check Prism.tip_three
#check Prism.mixed_tip
#check Prism.solo_tip
#check Prism.Price.full
#check Prism.finish_two
#check Prism.finish_three
#check strict_all_of_prism_bands
#check strict_all_of_prism
#check strict_all_of_prism_models
#print axioms strict_ge_four
#print axioms Prism.log_error
#print axioms Prism.bank2
#print axioms Prism.bank3
#print axioms Prism.Order.square
#print axioms Prism.Order.tables
#print axioms Prism.absolute_two
#print axioms Prism.absolute_three
#print axioms Prism.tip_two
#print axioms Prism.tip_three
#print axioms Prism.mixed_tip
#print axioms Prism.solo_tip
#print axioms Prism.Price.full
#print axioms Prism.finish_two
#print axioms Prism.finish_three
#print axioms strict_all_of_prism_bands
#print axioms strict_all_of_prism
#print axioms strict_all_of_prism_models

end VortexM2
