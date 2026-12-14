import VortexM2.EdgeComplete

/-! The endpoint in the contact band and the entire large-order branch
are proved in this dependency graph. Only the finite contact mesh and
the physical estimates at orders two, three and four remain inputs. -/
namespace VortexM2

def MiddleCells : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 8 → Edge.Pending m

theorem high_of_cells (cells : MiddleCells) : HighInputs := by
  intro m hm
  rcases le_or_gt m 8 with h|h
  · exact ⟨_,_,_,(Edge.closed hm h (cells m hm h)).inputs (by omega)⟩
  exact ⟨_,_,_,(Barrier.closed h (Wedge.slopes h)).inputs (by omega)⟩

theorem strict_ge_five_of_cells (cells : MiddleCells) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases le_or_gt m 8 with h|h
  · exact Edge.existence hm h (cells m hm h)
  exact Wedge.strict_ge_nine m h

theorem strict_all_of_cells (r : Prefix.Rows) (nodes : Nodes.Inputs)
    (e3 : Low.Inputs3) (e4 : Low.Inputs4) (cells : MiddleCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_estimates r nodes e3 e4 (high_of_cells cells)

#check Wedge.strict_ge_nine
#check Flow.upper_wall
#check Flow.all_profiles
#check Flow.speed_bound
#check Tip.boundary_bound
#check Edge.signs
#check Edge.existence
#check strict_ge_five_of_cells
#check strict_all_of_cells
#print Prefix.Rows
#print Nodes.Inputs
#print Low.Inputs3
#print Low.Inputs4
#print Low.Estimates
#print FiniteCert.Quadrature
#print MiddleCells
#print Edge.Zone
#print Edge.Pending
#print Edge.outstanding
#print Cell.Cells
#print Cell.Row
#print Cell.Evidence
#print Cell.Mixed
#print Cell.Window
#print axioms Wedge.all_slopes
#print axioms Wedge.strict_ge_nine
#print axioms Flow.proof5
#print axioms Flow.proof6
#print axioms Flow.proof7
#print axioms Flow.proof8
#print axioms Flow.upper_wall
#print axioms Flow.all_profiles
#print axioms Flow.speed_bound
#print axioms Tip.slope
#print axioms Tip.boundary_bound
#print axioms Edge.below
#print axioms Edge.above
#print axioms Edge.signs
#print axioms Edge.outstanding
#print axioms Edge.existence
#print axioms high_of_cells
#print axioms strict_ge_five_of_cells
#print axioms strict_all_of_cells
#print axioms Nodes.regular_ok
#print axioms Nodes.endpoint_ok
#print axioms Sector.strict

end VortexM2
