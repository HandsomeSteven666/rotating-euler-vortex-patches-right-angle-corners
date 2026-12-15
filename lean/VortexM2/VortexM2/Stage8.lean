import VortexM2.Stage7
import VortexM2.ScalarTwo
import VortexM2.ScalarCenters
import VortexM2.ScalarSparse

/-! In this sufficient set of hypotheses, all low-order quadrature tests
concern explicit scalar densities. The finite matrices and error tolerances
are unchanged. The older slice-based route remains available in Stage7. -/
namespace VortexM2

namespace Scalar

structure Two : Prop where
  multiplier : oldMultiplierAbs
  tests : Checks FiniteCert.M2.mesh_ok 2 old

theorem Two.full (h : Two) (n : Nodes.Inputs) : M2AnalyticInputs :=
  ⟨h.multiplier,rows_two h.tests.full h.multiplier,n.regular_trace,n.endpoint⟩

theorem two (h : Two) (n : Nodes.Inputs) : ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω := by
  obtain ⟨c⟩ := m2_continuum_of_inputs (h.full n)
  exact m2_strict_original_problem c

end Scalar

theorem strict_all_of_scalar (e2 : Scalar.Two) (nodes : Nodes.Inputs)
    (e3 : Scalar.Three) (e4 : Scalar.Four) (cells : MiddleCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_cells cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2 nodes
    exact Low.strict34 e3.full.full.full e4.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check strict_all_of_scalar
#check Wedge.strict_ge_nine
#check Arc.lower
#check Scalar.sparse
#check Scalar.exact_knot
#check Scalar.Tests.rows
#print Scalar.physical
#print Scalar.total
#print Scalar.Two
#print oldMultiplierAbs
#print Nodes.Inputs
#print Scalar.Three
#print Scalar.Four
#print Arc.Exterior
#print Scalar.Checks
#print Scalar.NodeTests
#print Scalar.entry
#print Scalar.proxy
#print Scalar.localProxy
#print Scalar.chord
#print MiddleCells
#print Edge.Pending
#print axioms Scalar.monotone
#print axioms Scalar.wing_pair
#print axioms Scalar.hats_eq
#print axioms Scalar.sparse
#print axioms Scalar.basis_on_cell
#print axioms Scalar.Tests.rows
#print axioms Scalar.physical_row
#print axioms Scalar.exact_knot
#print axioms Scalar.two
#print axioms Scalar.Three.full
#print axioms Scalar.Four.full
#print axioms Wedge.strict_ge_nine
#print axioms strict_all_of_scalar
end VortexM2
