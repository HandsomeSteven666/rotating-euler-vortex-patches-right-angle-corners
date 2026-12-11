import VortexM2.WeightedBanach
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace VortexM2
noncomputable section
local notation "E" => WeightedBanach

def preconditionedNewton (F : E → E) (A : E →L[ℝ] E) (x : E) : E := x-A (F x)

def newtonDerivative (A D : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - A.comp D

theorem preconditionedNewton_deriv {F : E → E} {s : Set E} {x : E}
    (A D : E →L[ℝ] E) (hF : HasFDerivWithinAt F D s x) :
    HasFDerivWithinAt (preconditionedNewton F A) (newtonDerivative A D) s x := by
  have hA0 : HasFDerivAt (fun y : E => A y) A (F x) := A.hasFDerivAt
  have hA : HasFDerivWithinAt (fun y : E => A (F y)) (A.comp D) s x := HasFDerivAt.comp_hasFDerivWithinAt x hA0 hF
  exact (hasFDerivAt_id x).hasFDerivWithinAt.sub hA

theorem newtonDerivative_norm_le (A D₀ D : E →L[ℝ] E) :
    ‖newtonDerivative A D‖ ≤ ‖newtonDerivative A D₀‖ + ‖A‖*‖D-D₀‖ := by
  have h : newtonDerivative A D = newtonDerivative A D₀ - A.comp (D-D₀) := by
    ext x
    simp [newtonDerivative]
  rw [h]
  exact (norm_sub_le _ _).trans
    (add_le_add_left (A.opNorm_comp_le (D-D₀)) _)

theorem preconditioned_root_from_derivative
    (F : E → E) (A D₀ : E →L[ℝ] E)
    (c : E) (D : E → E →L[ℝ] E)
    (hA : Function.Injective A)
    (hδ : ‖A (F c)‖ ≤ preconditionerCap * residualCap)
    (hD : ∀ x ∈ Metric.closedBall c radius,
      HasFDerivWithinAt F (D x) (Metric.closedBall c radius) x)
    (hn : ∀ x ∈ Metric.closedBall c radius,
      ‖newtonDerivative A D₀‖ + ‖A‖*‖D x-D₀‖ ≤ contractionCap) :
    ∃ x ∈ Metric.closedBall c radius, F x = 0 := by
  have hδ' : dist (preconditionedNewton F A c) c ≤ preconditionerCap * residualCap := by
    rw [dist_eq_norm, preconditionedNewton]
    simpa only [sub_sub_cancel_left, norm_neg] using hδ
  obtain ⟨x, ⟨hx, hfix⟩, _⟩ :=
    m2_exists_fixedPoint_of_graph_derivative (preconditionedNewton F A) c
      (fun z => newtonDerivative A (D z)) hδ'
      (fun z hz => preconditionedNewton_deriv A (D z) (hD z hz))
      (fun z hz => (newtonDerivative_norm_le A D₀ (D z)).trans (hn z hz))
  refine ⟨x, hx, hA ?_⟩
  have zero : A (F x) = 0 := (sub_eq_self.mp hfix)
  rw [zero, map_zero]

end
end VortexM2
#print axioms VortexM2.preconditionedNewton_deriv
#print axioms VortexM2.preconditioned_root_from_derivative
