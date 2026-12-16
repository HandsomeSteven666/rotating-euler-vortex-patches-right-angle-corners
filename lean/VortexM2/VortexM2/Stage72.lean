import VortexM2.Stage71
import VortexM2.BoundaryLogGridSum
import VortexM2.BatchUpTo99
import VortexM2.BoxesTo13

namespace VortexM2

theorem strict_all_of_log_grids
    (hr : BoundaryLog.GridBands 2 29 initialNewtonProfile Boxes.u2 (239/1000000000000000))
    (hc : Boxes.Rest2N13)
    (hs : ∀ j, 99 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : BoundaryLog.GridBands 3 24 Solo.F Boxes.u3 (239/1000000000000))
    (hd : Boxes.Rest3N13)
    (hu : ∀ j, 99 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second99
      ⟨BoundaryLog.compact_two (Boxes.close2N13 hc) (BoundaryLog.of_grid ⟨le_rfl,by decide⟩ Bridge.frame2 hr),
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N13 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third99
      ⟨BoundaryLog.compact_three (Boxes.close3N13 hd) (BoundaryLog.of_grid ⟨by decide,le_rfl⟩ Bridge.frame3 ht),
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N13 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm

#check strict_ge_four
#check BoundaryLog.Clear.weighted
#check BoundaryLog.snapped_ok
#check BoundaryLog.evalDensity_error
#check BoundaryLog.Grids.rounding
#check BoundaryLog.Grids.integrate
#check BoundaryLog.grid_error
#check BoundaryLog.of_grid
#check Batch.second99
#check Batch.third99
#check Boxes.head2N13
#check Boxes.head3N13
#check strict_all_of_log_grids
#print axioms strict_ge_four
#print axioms BoundaryLog.Clear.weighted
#print axioms BoundaryLog.snapped_ok
#print axioms BoundaryLog.evalDensity_error
#print axioms BoundaryLog.Grids.rounding
#print axioms BoundaryLog.Grids.integrate
#print axioms BoundaryLog.grid_error
#print axioms BoundaryLog.of_grid
#print axioms Batch.second99
#print axioms Batch.third99
#print axioms Boxes.head2N13
#print axioms Boxes.head3N13
#print axioms strict_all_of_log_grids

end VortexM2
