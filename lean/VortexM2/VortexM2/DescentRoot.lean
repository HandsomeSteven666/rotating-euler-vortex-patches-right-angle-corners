import VortexM2.DescentStep
import VortexM2.DerivativeProfileContinuity

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}
open FiniteCert
local notation "E" => WeightedBanach
variable {A D : Op} {F : E → E} {w v : E}

/-- Defect control is needed only on the initial sublevel set of the residual norm. -/
theorem root (hin : Function.Injective A) (hA : ‖A‖ ≤ preconditionerCap)
    (hr : ‖newCenter_residualExtension 0‖ ≤ residualCap)
    (hd : ∀ x ∈ newCenter_domain, ‖newCenter_residualExtension x‖ ≤ residualCap →
      ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap) :
    ∃ x ∈ newCenter_domain, newCenter_residualExtension x = 0 := by
  let F := newCenter_residualExtension
  have hcl : IsClosed newCenter_domain := isClosed_le continuous_norm continuous_const
  letI : CompleteSpace (↥newCenter_domain) := hcl.isComplete.completeSpace_coe
  let a : (↥newCenter_domain) → ℝ := fun x => energy F x.val
  have hf : ContinuousOn F newCenter_domain :=
    fun x hx => (newCenter_frechet_derivative x hx).continuousWithinAt
  have hc : Continuous a := continuous_const.mul hf.restrict.norm
  have ha (x : ↥newCenter_domain) : 0 ≤ a x := mul_nonneg (by norm_num) (norm_nonneg _)
  let o : ↥newCenter_domain := ⟨0,show ‖(0:E)‖ ≤ radius by norm_num [radius]⟩
  obtain ⟨x,hx,hmin⟩ := minimum hc ha o
  have he : ‖F x‖ ≤ residualCap := by
    have h : 20000 * ‖F x‖ ≤ 20000 * ‖newCenter_residualExtension 0‖ := hx.value
    linarith only [h,hr]
  have hpos : ‖x.val‖ < radius := by
    have h : dist (0:E) x.val + a x ≤ 20000 * ‖newCenter_residualExtension 0‖ := hx
    rw [dist_zero_left] at h
    have hh : 20000 * residualCap < radius := by norm_num [residualCap,radius]
    linarith only [h,hr,hh,ha x]
  have hk : newCenter_domain ∈ 𝓝 x.val :=
    (continuous_norm.tendsto x.val) (Iic_mem_nhds hpos)
  refine ⟨x.val,x.property,?_⟩
  by_contra hp
  obtain ⟨v,hv,hv'⟩ := direction hin hA (hd _ x.property he) (F x)
  have hder : HasFDerivAt F (newCenter_derivativeExtension x) x.val :=
    (newCenter_frechet_derivative x x.property).hasFDerivAt hk
  obtain ⟨y,hy,hlt⟩ := step hk hder hp hv hv'
  let z : ↥newCenter_domain := ⟨y,hy⟩
  have hl : dist x z + a z < a x := hlt
  exact hl.not_le ((hmin z hl.le).trans (le_add_of_nonneg_left dist_nonneg))

#print axioms root

end
end VortexM2.Descent
