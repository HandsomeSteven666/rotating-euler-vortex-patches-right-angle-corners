import VortexM2.Residual
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology
namespace VortexM2
noncomputable section

def weightedSubspace : Submodule ℝ C(PhaseInterval, ℝ) :=
  LinearMap.ker ((ContinuousMap.evalCLM ℝ zeroPhase).toLinearMap : C(PhaseInterval, ℝ) →ₗ[ℝ] ℝ)

abbrev WeightedBanach := ↥weightedSubspace

theorem weightedSubspace_carrier : (weightedSubspace : Set C(PhaseInterval, ℝ)) = weightedGraphSet := rfl

instance : CompleteSpace WeightedBanach := by
  have hc : IsClosed (weightedSubspace : Set C(PhaseInterval, ℝ)) := by
    rw [weightedSubspace_carrier]
    exact weightedGraph_closed
  exact hc.isComplete.completeSpace_coe

def weightedBanachEquiv : WeightedBanach ≃ WeightedGraph where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weightedBanach_isometry : Isometry weightedBanachEquiv :=
  Isometry.of_dist_eq (fun _ _ => rfl)

/-- Frechet derivative bounds on the actual weighted graph space suffice for
Newton's Lipschitz premise. Proving the operator's bounds remains separate. -/
theorem closedBall_lipschitz_of_graph_derivative
    (N : WeightedBanach → WeightedBanach) (c : WeightedBanach) (r q : ℝ)
    (D : WeightedBanach → WeightedBanach →L[ℝ] WeightedBanach)
    (hD : ∀ x ∈ Metric.closedBall c r,
      HasFDerivWithinAt N (D x) (Metric.closedBall c r) x)
    (hn : ∀ x ∈ Metric.closedBall c r, ‖D x‖ ≤ q) :
    ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      dist (N x) (N y) ≤ q * dist x y := by
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le hD hn hy hx

theorem m2_exists_fixedPoint_of_graph_derivative
    (N : WeightedBanach → WeightedBanach) (c : WeightedBanach)
    (D : WeightedBanach → WeightedBanach →L[ℝ] WeightedBanach)
    (hδ : dist (N c) c ≤ preconditionerCap * residualCap)
    (hD : ∀ x ∈ Metric.closedBall c radius,
      HasFDerivWithinAt N (D x) (Metric.closedBall c radius) x)
    (hn : ∀ x ∈ Metric.closedBall c radius, ‖D x‖ ≤ contractionCap) :
    ∃! x, x ∈ Metric.closedBall c radius ∧ N x = x :=
  m2_caps_imply_closedBall_fixedPoint N c hδ
    (closedBall_lipschitz_of_graph_derivative N c radius contractionCap D hD hn)

end
end VortexM2
#print axioms VortexM2.weightedBanach_isometry
#print axioms VortexM2.m2_exists_fixedPoint_of_graph_derivative
