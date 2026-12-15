import VortexM2.Stage34
import VortexM2.ClipApply

open Set
namespace VortexM2

theorem strict_all_of_clipped_rows (hr : Dozen.Trace) (hb : Clip.Two)
    (ht : Ridge.Trace3) (hz : Clip.Three) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have hh : Margin.Center := ⟨fun d hd => (Crest.lower3 d hd).trans (le_abs_self _),ht⟩
  exact strict_all_of_four_bounds hr (Clip.bound2 Ridge.data2 Crest.lower2 hb)
    ht (Clip.bound3 Ridge.data3 (Margin.estimates hh) hz) m hm

#check strict_ge_four
#check strict_all_of_four_bounds
#check strict_all_of_clipped_rows
#check Clip.fee_mass
#check Clip.cost_bounds
#check Clip.fee0_bounds
#check Clip.segment
#check Clip.transfer
#check Clip.check
#check Clip.endpoints
#check Clip.bound2
#check Clip.bound3
#print Clip.Two
#print Clip.Three
#print Clip.Rows
#print Clip.Bounds
#print Clip.room
#print Clip.kernel
#print Clip.reduced
#print Dozen.Trace
#print Ridge.Trace3
#print axioms Clip.bound2
#print axioms Clip.bound3
#print axioms strict_ge_four
#print axioms strict_all_of_clipped_rows

end VortexM2
