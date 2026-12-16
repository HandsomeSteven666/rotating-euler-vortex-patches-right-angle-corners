import VortexM2.Stage81
import VortexM2.ShelfOperators

namespace VortexM2

theorem strict_all_of_shelf_bands
    (hr : Primitive.Bands 2 initialNewtonProfile residualCap) (hb : Shelf.Rows2)
    (ht : Primitive.Bands 3 Solo.F (24/100000000000)) (hz : Shelf.Rows3)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two hr Boxes.close2N66
  have h3 := Exchange.trace_three ht Boxes.close3N66
  exact strict_all_of_span h2 (Shelf.finish_two hb) h3 (Shelf.finish_three h3 hz) m hm

theorem strict_all_of_shelf
    (hr : PanelTrace.Adaptive 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hb : Shelf.Rows2)
    (ht : PanelTrace.Adaptive 3 Solo.F Boxes.u3 (238/10^12))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (PanelTrace.adaptive_two Boxes.close2N66 hr) hb
    (PanelTrace.adaptive_three Boxes.close3N66 ht) hz m hm

theorem strict_all_of_shelf_models
    (hr : PanelTrace.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Shelf.Rows2)
    (ht : PanelTrace.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Shelf.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_shelf_bands (PanelTrace.models_two Boxes.close2N66 hr) hb
    (PanelTrace.models_three Boxes.close3N66 ht) hz m hm

#check strict_ge_four
#check Shelf.pass2
#check Shelf.pass3
#check Shelf.fee
#check Shelf.target2
#check Shelf.target3
#check Shelf.principal2
#check Shelf.principal3
#check Shelf.first_int
#check Shelf.solo_int
#check Shelf.blend
#check Shelf.single
#check Shelf.small2
#check Shelf.small3
#check Shelf.finish_two
#check Shelf.finish_three
#check strict_all_of_shelf_bands
#check strict_all_of_shelf
#check strict_all_of_shelf_models
#print axioms strict_ge_four
#print axioms Shelf.pass2
#print axioms Shelf.pass3
#print axioms Shelf.fee
#print axioms Shelf.target2
#print axioms Shelf.target3
#print axioms Shelf.principal2
#print axioms Shelf.principal3
#print axioms Shelf.first_int
#print axioms Shelf.solo_int
#print axioms Shelf.blend
#print axioms Shelf.single
#print axioms Shelf.small2
#print axioms Shelf.small3
#print axioms Shelf.finish_two
#print axioms Shelf.finish_three
#print axioms strict_all_of_shelf_bands
#print axioms strict_all_of_shelf
#print axioms strict_all_of_shelf_models

end VortexM2
