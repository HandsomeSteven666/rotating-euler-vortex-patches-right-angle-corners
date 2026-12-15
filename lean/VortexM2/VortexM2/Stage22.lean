import VortexM2.Stage21
import VortexM2.FiveRectangle

namespace VortexM2

theorem strict_ge_five_of_rectangles (h5 : Five.Rectangles) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact Five.five_of_rectangles h5
  exact Six.strict_ge_six m h

theorem strict_all_of_rectangles (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Pole.Four) (h5 : Five.Rectangles) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_rectangles h5 m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full.full nodes
    have a4 : Angle.Four := e4.full
    exact Low.strict34 e3.full.full.full.full.full a4.full.full.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun hge => (hi.not_le hge).elim⟩

#check Six.strict_ge_six
#check Five.candidate
#check Five.fast
#check Five.hit
#check Five.chord
#check Five.mixing
#check Five.split_of_angular
#check Five.split_iff
#check Five.five_of_rectangles
#check strict_all_of_rectangles
#check strict_all_of_angular
#check strict_all_of_six
#print Five.Rectangles
#print Five.box
#print Five.row
#print Five.diff
#print Five.raw
#print Five.level
#print Five.roof
#print Five.SplitAt
#print Five.Angular
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Pole.Four
#print Angle.Trace
#print Sharp.Pending
#print axioms Six.strict_ge_six
#print axioms Five.chord
#print axioms Five.select_tail
#print axioms Five.mixing
#print axioms Five.split_of_angular
#print axioms Five.secant_int
#print axioms Five.comparison_of_split
#print axioms Five.five_of_split
#print axioms Five.rect_int
#print axioms Five.row_int
#print axioms Five.box_sum
#print axioms Five.split_iff
#print axioms Five.five_of_rectangles
#print axioms strict_ge_five_of_rectangles
#print axioms strict_all_of_rectangles

end VortexM2
