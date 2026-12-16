import VortexM2.Stage75
import VortexM2.PanelTraceChecks
import VortexM2.BatchUpTo140
import VortexM2.BoxesTo29

namespace VortexM2

theorem strict_all_of_panel_traces
    (hr : PanelTrace.Checks 2 initialNewtonProfile Boxes.u2 (213/10^15))
    (hc : Boxes.Rest2N29)
    (hs : ∀ j, 140 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : PanelTrace.Checks 3 Solo.F Boxes.u3 (239/10^12))
    (hd : Boxes.Rest3N29)
    (hu : ∀ j, 140 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second140
      ⟨PanelTrace.checks_two (Boxes.close2N29 hc) hr,
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N29 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third140
      ⟨PanelTrace.checks_three (Boxes.close3N29 hd) ht,
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N29 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check PanelTrace.orbit_mirror
#check PanelTrace.fixed_eq
#check PanelTrace.integral8
#check PanelTrace.correct_error
#check PanelTrace.probe_error
#check PanelTrace.perturbed
#check PanelTrace.certify
#check PanelTrace.checks_two
#check PanelTrace.checks_three
#check Batch.second140
#check Batch.third140
#check Boxes.head2N29
#check Boxes.head3N29
#check strict_all_of_panel_traces
#print axioms strict_ge_four
#print axioms PanelTrace.orbit_mirror
#print axioms PanelTrace.fixed_eq
#print axioms PanelTrace.integral8
#print axioms PanelTrace.correct_error
#print axioms PanelTrace.probe_error
#print axioms PanelTrace.perturbed
#print axioms PanelTrace.certify
#print axioms PanelTrace.checks_two
#print axioms PanelTrace.checks_three
#print axioms Batch.second140
#print axioms Batch.third140
#print axioms Boxes.head2N29
#print axioms Boxes.head3N29
#print axioms strict_all_of_panel_traces

end VortexM2
