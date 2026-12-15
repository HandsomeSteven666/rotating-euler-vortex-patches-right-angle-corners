import VortexM2.Stage31
import VortexM2.MarginTwo
import VortexM2.MarginThree

namespace VortexM2

theorem strict_all_of_margins (h : Margin.Floor2) (hr : Dozen.Trace)
    (hb : Dozen.Bound) (ht : Margin.Center) (hz : Solo.Bound)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  rcases hm.eq_or_lt with rfl|h3
  · obtain ⟨G,Ω,hp⟩ := Margin.two h hr hb
    exact ⟨G,Ω,hp,by omega⟩
  rcases Nat.eq_or_lt_of_le (show 3 ≤ m from h3) with rfl|h4
  · obtain ⟨G,Ω,hp⟩ := Margin.three ht hz
    exact ⟨G,Ω,hp,by omega⟩
  obtain ⟨G,Ω,hp,hs⟩ := strict_ge_four m h4
  exact ⟨G,Ω,hp,fun _ => hs⟩

#check strict_ge_four
#check strict_all_of_margins
#check Margin.two
#check Margin.three
#check Margin.checked
#check Margin.reduced_two
#check Margin.grid_le
#check Margin.reduced_three
#check Margin.defect
#check Margin.lower2
#check Margin.estimates
#check Margin.three_loss
#print Margin.Floor2
#print Dozen.Trace
#print Dozen.Bound
#print Margin.Center
#print LongArc.Exterior
#print Solo.Bound
#print axioms Margin.two
#print axioms Margin.three
#print axioms strict_ge_four
#print axioms strict_all_of_margins

end VortexM2
