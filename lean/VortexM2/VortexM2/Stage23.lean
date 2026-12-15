import VortexM2.Stage22
import VortexM2.FiveComplete

namespace VortexM2

/-- Every symmetry order from five onwards, without numerical or analytic inputs. -/
theorem strict_ge_five (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact Five.five
  exact Six.strict_ge_six m h

theorem strict_all_of_low (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Pole.Four) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_rectangles e2 nodes e3 e4 Five.rectangles

#check strict_ge_five
#check strict_all_of_low
#check Five.five
#check Five.rectangles
#check Five.checked
#check Five.grid
#check Five.first_cell
#check Five.low_inputs
#check Five.high_inputs
#check Five.coefficients
#check Five.cut_error
#check Five.log_integral
#check Five.correction_sum
#check Sharp.rows5
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Pole.Four
#print Angle.Trace
#print Scalar.Checks
#print axioms strict_ge_five
#print axioms Five.five
#print axioms Five.checked
#print axioms Five.tally_all
#print axioms strict_all_of_low

end VortexM2
