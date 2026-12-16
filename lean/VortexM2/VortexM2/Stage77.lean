import VortexM2.Stage76
import VortexM2.PanelTraceBaseline
import VortexM2.BatchUpTo156
import VortexM2.BoxesTo40

namespace VortexM2

theorem strict_all_of_spectra
    (hr : PanelTrace.Numbers 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hc : Boxes.Rest2N40)
    (hs : ∀ j, 156 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : PanelTrace.Numbers 3 Solo.F Boxes.u3 (238/10^12))
    (hd : Boxes.Rest3N40)
    (hu : ∀ j, 156 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_straight
    (Batch.rest2 Batch.second156
      ⟨PanelTrace.numbers_two (Boxes.close2N40 hc) hr,
       ScaleExp.fixed_two (Boxes.test2 (Boxes.close2N40 hc)), fun j hj hl _ => hs j hj hl⟩) hb
    (Batch.rest3 Batch.third156
      ⟨PanelTrace.numbers_three (Boxes.close3N40 hd) ht,
       ScaleExp.fixed_three (Boxes.test3 (Boxes.close3N40 hd)), fun j hj hl _ => hu j hj hl⟩) hz m hm


def PanelTrace.FixedSpectrum (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε : ℝ) : Prop :=
  ∀ i < PanelTrace.baseline.count,
    PanelTrace.spectrum 512 (PanelTrace.probe m F α ∘
      PanelTrace.locate (PanelTrace.baseline.edge i) (PanelTrace.baseline.width i)) ≤ ε


theorem strict_all_of_fixed_spectra
    (hr : PanelTrace.FixedSpectrum 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hc : Boxes.Rest2N40)
    (hs : ∀ j, 156 ≤ j → j < 176 → Batch.Second j)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : PanelTrace.FixedSpectrum 3 Solo.F Boxes.u3 (238/10^12))
    (hd : Boxes.Rest3N40)
    (hu : ∀ j, 156 ≤ j → j < 176 → Batch.Third j)
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_spectra ⟨PanelTrace.baseline,PanelTrace.baseline_narrow,hr⟩ hc hs hb
    ⟨PanelTrace.baseline,PanelTrace.baseline_narrow,ht⟩ hd hu hz m hm

#check strict_ge_four
#check PanelTrace.Arc.small_im
#check PanelTrace.Arc.away
#check PanelTrace.field_bound
#check PanelTrace.cArm_holo
#check PanelTrace.cArm_real
#check PanelTrace.lift_real
#check PanelTrace.majorant
#check PanelTrace.ellipse
#check PanelTrace.numbers_two
#check PanelTrace.numbers_three
#check PanelTrace.baseline_narrow
#check Batch.second156
#check Batch.third156
#check Boxes.head2N40
#check Boxes.head3N40
#check strict_all_of_spectra
#check strict_all_of_fixed_spectra
#print axioms strict_ge_four
#print axioms PanelTrace.Arc.small_im
#print axioms PanelTrace.Arc.away
#print axioms PanelTrace.field_bound
#print axioms PanelTrace.cArm_holo
#print axioms PanelTrace.cArm_real
#print axioms PanelTrace.lift_real
#print axioms PanelTrace.majorant
#print axioms PanelTrace.ellipse
#print axioms PanelTrace.numbers_two
#print axioms PanelTrace.numbers_three
#print axioms PanelTrace.baseline_narrow
#print axioms Batch.second156
#print axioms Batch.third156
#print axioms Boxes.head2N40
#print axioms Boxes.head3N40
#print axioms strict_all_of_spectra
#print axioms strict_all_of_fixed_spectra

end VortexM2
