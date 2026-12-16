import VortexM2.Stage72
import VortexM2.BoundaryLogWidthBands
import VortexM2.BatchUpTo111
import VortexM2.BoxesTo18

namespace VortexM2

theorem strict_all_of_widths
    (hr : BoundaryLog.WidthBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000))
    (hc : Boxes.Rest2N18)
    (hs : ∀ j, 111 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.WidthBands 3 24 Solo.F Boxes.u3 (239/1000000000000))
    (hd : Boxes.Rest3N18)
    (hu : ∀ j, 111 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second111
      ⟨BoundaryLog.compact_two (Boxes.close2N18 hc) (BoundaryLog.of_grid ⟨le_rfl,by decide⟩ Bridge.frame2 (BoundaryLog.width_two hr)),
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N18 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third111
      ⟨BoundaryLog.compact_three (Boxes.close3N18 hd) (BoundaryLog.of_grid ⟨by decide,le_rfl⟩ Bridge.frame3 (BoundaryLog.width_three ht)),
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N18 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.annular_gauss
#check BoundaryLog.Disc.cost
#check BoundaryLog.graph_lip
#check BoundaryLog.turn_safe
#check BoundaryLog.analyticDensity_bound
#check BoundaryLog.analyticDensity_real
#check BoundaryLog.density_disc
#check BoundaryLog.width32
#check BoundaryLog.Grids.accuracy
#check BoundaryLog.of_width
#check BoundaryLog.width_two
#check BoundaryLog.width_three
#check Batch.second111
#check Batch.third111
#check Boxes.head2N18
#check Boxes.head3N18
#check strict_all_of_widths
#print axioms strict_ge_four
#print axioms BoundaryLog.annular_gauss
#print axioms BoundaryLog.Disc.cost
#print axioms BoundaryLog.graph_lip
#print axioms BoundaryLog.turn_safe
#print axioms BoundaryLog.analyticDensity_bound
#print axioms BoundaryLog.analyticDensity_real
#print axioms BoundaryLog.density_disc
#print axioms BoundaryLog.width32
#print axioms BoundaryLog.Grids.accuracy
#print axioms BoundaryLog.of_width
#print axioms BoundaryLog.width_two
#print axioms BoundaryLog.width_three
#print axioms Batch.second111
#print axioms Batch.third111
#print axioms Boxes.head2N18
#print axioms Boxes.head3N18
#print axioms strict_all_of_widths

end VortexM2
