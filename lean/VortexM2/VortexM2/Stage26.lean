import VortexM2.Stage25
import VortexM2.SlateComplete

namespace VortexM2

/-- The grid, analytic estimates and speed bound for order four are all discharged. -/
theorem strict_ge_four (m : ℕ) (hm : 4 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  strict_ge_four_of_grid Slate.grid m hm

theorem strict_all_of_two_three (e2 : Ceiling.Two) (nodes : Nodes.Inputs) (e3 : Angle.Three) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_grid e2 nodes e3 Slate.grid

#check strict_ge_four
#check strict_all_of_two_three
#check Slate.result
#check Slate.grid
#check Slate.verified
#check Slate.sound
#check Slate.estimate_error
#check Slate.vmax_rep
#check Slate.decode
#print Slate.Block
#print Slate.goodPair
#print Slate.packedTotal
#print Slate.Pass
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Angle.Trace
#print Scalar.Checks
#print axioms strict_ge_four
#print axioms strict_all_of_two_three
#print axioms Slate.result
#print axioms Slate.verified
#print axioms Slate.sound

end VortexM2
