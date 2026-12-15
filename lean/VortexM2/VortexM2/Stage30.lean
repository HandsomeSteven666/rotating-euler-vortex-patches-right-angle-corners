import VortexM2.Stage29
import VortexM2.GramTwo
import VortexM2.GramThree

namespace VortexM2

theorem strict_all_of_weighted (h : Ceiling.Exterior) (hr : Dozen.Trace)
    (hc : Dozen.Cost) (hb : Dozen.Bound) (ht : Solo.Center) (hz : Solo.Bound)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  rcases hm.eq_or_lt with rfl|h3
  · obtain ⟨G,Ω,hp⟩ := Gram.two h hr hc hb
    exact ⟨G,Ω,hp,by omega⟩
  rcases Nat.eq_or_lt_of_le (show 3 ≤ m from h3) with rfl|h4
  · obtain ⟨G,Ω,hp⟩ := Gram.three ht hz
    exact ⟨G,Ω,hp,by omega⟩
  obtain ⟨G,Ω,hp,hs⟩ := strict_ge_four m h4
  exact ⟨G,Ω,hp,fun _ => hs⟩

#check strict_ge_four
#check strict_all_of_weighted
#check Gram.two
#check Gram.three
#check Gram.checked
#check Gram.square
#check Gram.abs_f
#check Gram.toll_two
#check Gram.sum_le
#check Gram.toll_three
#check Gram.cap_two
#check Gram.cap_three
#check Gram.root
#print Ceiling.Exterior
#print Dozen.Trace
#print Dozen.Cost
#print Dozen.Bound
#print Solo.Center
#print LongArc.Exterior
#print Solo.Bound
#print axioms Gram.checked
#print axioms Gram.sum_le
#print axioms Gram.cap_two
#print axioms Gram.cap_three
#print axioms strict_ge_four
#print axioms strict_all_of_weighted

end VortexM2
