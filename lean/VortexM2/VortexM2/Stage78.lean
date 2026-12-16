import VortexM2.Stage77
import VortexM2.PanelTraceModels
import VortexM2.BatchUpTo176
import VortexM2.BoxesTo52

namespace VortexM2

theorem strict_all_of_bands_and_boxes
    (hr : Primitive.Bands 2 initialNewtonProfile residualCap)
    (hc : Boxes.Second)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Primitive.Bands 3 Solo.F (24/100000000000))
    (hd : Boxes.Third)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    ⟨hr,ScaleExp.fixed_two (Boxes.test2 hc),fun j hj _ => Batch.second176 j hj⟩ hb
    ⟨ht,ScaleExp.fixed_three (Boxes.test3 hd),fun j hj _ => Batch.third176 j hj⟩ hz m hm


theorem strict_all_of_adaptive
    (hr : PanelTrace.Adaptive 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hc : Boxes.Rest2N52)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : PanelTrace.Adaptive 3 Solo.F Boxes.u3 (238/10^12))
    (hd : Boxes.Rest3N52)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_bands_and_boxes
    (PanelTrace.adaptive_two (Boxes.close2N52 hc) hr) (Boxes.close2N52 hc) hb
    (PanelTrace.adaptive_three (Boxes.close3N52 hd) ht) (Boxes.close3N52 hd) hz m hm


theorem strict_all_of_layout
    (hr : PanelTrace.LayoutTest 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hc : Boxes.Rest2N52)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : PanelTrace.LayoutTest 3 Solo.F Boxes.u3 (238/10^12))
    (hd : Boxes.Rest3N52)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_adaptive (PanelTrace.of_layout hr) hc hb (PanelTrace.of_layout ht) hd hz m hm


theorem strict_all_of_models
    (hr : PanelTrace.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hc : Boxes.Rest2N52)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : PanelTrace.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hd : Boxes.Rest3N52)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_bands_and_boxes
    (PanelTrace.models_two (Boxes.close2N52 hc) hr) (Boxes.close2N52 hc) hb
    (PanelTrace.models_three (Boxes.close3N52 hd) ht) (Boxes.close3N52 hd) hz m hm

#check strict_ge_four
#check PanelTrace.bends_two
#check PanelTrace.bends_three
#check PanelTrace.q_variation
#check PanelTrace.full_velocity
#check PanelTrace.Arc.wide_away
#check PanelTrace.wide_ellipse
#check PanelTrace.layout_feasible
#check PanelTrace.layout_count
#check PanelTrace.models_two
#check PanelTrace.models_three
#check Batch.second176
#check Batch.third176
#check Boxes.head2N52
#check Boxes.head3N52
#check strict_all_of_bands_and_boxes
#check strict_all_of_adaptive
#check strict_all_of_layout
#check strict_all_of_models
#print axioms strict_ge_four
#print axioms PanelTrace.bends_two
#print axioms PanelTrace.bends_three
#print axioms PanelTrace.q_variation
#print axioms PanelTrace.full_velocity
#print axioms PanelTrace.Arc.wide_away
#print axioms PanelTrace.wide_ellipse
#print axioms PanelTrace.layout_feasible
#print axioms PanelTrace.layout_count
#print axioms PanelTrace.models_two
#print axioms PanelTrace.models_three
#print axioms Batch.second176
#print axioms Batch.third176
#print axioms Boxes.head2N52
#print axioms Boxes.head3N52
#print axioms strict_all_of_bands_and_boxes
#print axioms strict_all_of_adaptive
#print axioms strict_all_of_layout
#print axioms strict_all_of_models

end VortexM2
