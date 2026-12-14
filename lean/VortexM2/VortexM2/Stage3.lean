import VortexM2.Active
import VortexM2.SliceReduced
import VortexM2.NodeClosure
import VortexM2.Center34Closure
import VortexM2.TopSpeed

/-! Common conditional entry. The remaining inputs concern integrals,
analytic continuations, and inequalities on explicit or bounded profiles.
There is no supplied patch, fixed point or candidate angular velocity. -/
namespace VortexM2

def HighInputs : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∃ L U κ, Band.Inputs m L U (Band.capFor m) κ

theorem strict_all_of_estimates (r : Prefix.Rows) (nodes : Nodes.Inputs)
    (e3 : Low.Inputs3) (e4 : Low.Inputs4) (bands : HighInputs) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  by_cases hi : 5 ≤ m
  · obtain ⟨_,_,_,e⟩ := bands m hi
    obtain ⟨G,hg,hs⟩ := Band.strong hi e
    exact ⟨G,_,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Slice.m2_strict_of_local_estimates r.full nodes.regular_trace nodes.endpoint
    exact Low.strict34 e3 e4 m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi h5).elim⟩

#check strict_all_of_estimates
#print Prefix.Rows
#print Prefix.ReducedLocal
#print Nodes.Inputs
#print Nodes.Physical
#print Low.Inputs3
#print Low.Inputs4
#print Low.Estimates
#print FiniteCert.Quadrature
#print HighInputs
#print Band.Inputs
#print Band.Cone
#print Band.Contact
#print Band.Cut
#print Band.Trans
#print Band.CornerSigns
#print axioms strict_all_of_estimates
#print axioms Prefix.all_nodes
#print axioms Prefix.Rows.full
#print axioms Nodes.regular_ok
#print axioms Nodes.endpoint_ok
#print axioms Nodes.targets
#print axioms Nodes.residual
#print axioms Sector.reduction
#print axioms Sector.strict
#print axioms Sector.height_deriv
#print axioms Sector.H_endpoint
#print axioms Low.transversal
#print axioms Low.three
#print axioms Low.four
#print axioms GridProof.brouwer
#print axioms Band.fixed
#print axioms Band.solve
#print axioms Band.strict_solution
#print axioms Band.continuous_solution
#print axioms Corner.signs
#print axioms Band.before_regularity
#print axioms Band.top_bound
#print axioms Band.top_speed
#print axioms Band.strong

end VortexM2
