import VortexM2.Stage23
import VortexM2.FourthStrips

namespace VortexM2

theorem strict_ge_four_of_strips (hc : Fourth.Strips) (m : ℕ) (hm : 4 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact Fourth.four_of_strips hc
  exact strict_ge_five m h

/-- The fourth-order condition mentions only elementary angular sections
    and their Fourier series, independent of approximate inverse data. -/
theorem strict_all_of_strips (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (hc : Fourth.Strips) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 4 m with h|h
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_four_of_strips hc m h
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have hl : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    rcases (by omega : m = 2 ∨ m = 3) with rfl|rfl
    · exact Scalar.two e2.full.full nodes
    obtain ⟨x,hx,_⟩ := Low.three e3.full.full.full.full.full
    exact ⟨_,_,hx.2.2⟩
  obtain ⟨G,Ω,hg⟩ := hl
  exact ⟨G,Ω,hg,fun hge => by omega⟩

#check strict_ge_five
#check strict_ge_four_of_strips
#check strict_all_of_strips
#check Lift.exists_raised
#check Lift.recover
#check Lift.reduce
#check Fourth.potential_lt
#check Fourth.fast
#check Fourth.candidate
#check Fourth.hit
#check Fourth.gap
#check Fourth.two_tests
#check Fourth.exact_layer
#check Fourth.four_of_strips
#print Fourth.Strips
#print Fourth.rangeAt
#print Fourth.balance
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Angle.Trace
#print Scalar.Checks
#print axioms strict_ge_five
#print axioms Fourth.fast
#print axioms Fourth.candidate
#print axioms Fourth.four_of_strips
#print axioms strict_all_of_strips

end VortexM2
