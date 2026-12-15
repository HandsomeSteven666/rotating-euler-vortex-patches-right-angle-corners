import VortexM2.Stage20
import VortexM2.FiveAngular

namespace VortexM2

theorem strict_ge_five_of_angular (h5 : Five.Angular) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact Five.five_of_angular h5
  exact Six.strict_ge_six m h

theorem strict_all_of_angular (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Pole.Four) (h5 : Five.Angular) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_angular h5 m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full.full nodes
    have a4 : Angle.Four := e4.full
    exact Low.strict34 e3.full.full.full.full.full a4.full.full.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check Six.strict_ge_six
#check Five.candidate
#check Five.hit
#check Five.fast
#check Five.pre_col
#check Five.post_col
#check Five.five_of_angular
#check strict_all_of_angular
#check strict_all_of_six
#print Five.Angular
#print Five.limit
#print Five.vertical
#print Five.diff
#print Five.raw
#print Five.level
#print Five.roof
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Pole.Four
#print Angle.Trace
#print Sharp.Pending
#print axioms Six.strict_ge_six
#print axioms Five.fast
#print axioms Five.top_potential
#print axioms Five.fee_int
#print axioms Five.partial_tax
#print axioms Five.candidate
#print axioms Five.hit
#print axioms Five.five_of_top
#print axioms Five.front
#print axioms Five.raw_increasing
#print axioms Five.pre_col
#print axioms Five.post_col
#print axioms Five.max_int
#print axioms Five.comparison
#print axioms Five.five_of_angular
#print axioms strict_ge_five_of_angular
#print axioms strict_all_of_angular

end VortexM2
