import VortexM2.DescentPrincipal

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}
open FiniteCert
local notation "E" => WeightedBanach
variable {A D : Op} {F : E → E} {w v : E}

theorem variation (x : E) (hx : x ∈ newCenter_domain)
    (hr : ‖newCenter_residualExtension x‖ ≤ residualCap) :
    ‖newCenter_derivativeExtension x - oldCenter_principalDerivative‖ ≤
      750 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) := by
  have hs := m2_total_radius_in_modulus_range.1
  have h1 := m2_total_radius_in_modulus_range.2
  have hm : 1 ≤ 1 - Real.log oldCenterTotalRadius :=
    (le_sub_self_iff 1).mpr (Real.log_nonpos hs.le (by linarith))
  have hh : Real.pi * residualCap ≤
      100 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 100 * oldCenterTotalRadius by positivity))
    norm_num [residualCap,oldCenterTotalRadius]
    linarith only [Real.pi_lt_d2]
  have hx' : ‖x‖ ≤ radius := hx
  rw [newCenter_derivativeExtension,dif_pos hx',newCenter_derivativeCandidate]
  have he : newCenter_principalDerivative x hx' - weightedMultiply (residualCorrectionMap x hx') -
      oldCenter_principalDerivative = (newCenter_principalDerivative x hx' - oldCenter_principalDerivative) -
      weightedMultiply (residualCorrectionMap x hx') := by abel
  rw [he]
  refine (norm_sub_le (newCenter_principalDerivative x hx' - oldCenter_principalDerivative)
    (weightedMultiply (residualCorrectionMap x hx'))).trans ?_
  exact (add_le_add (principal x hx') ((correction x hx' hr).trans hh)).trans_eq (by ring)

theorem local_cap (hA : ‖A‖ ≤ preconditionerCap)
    (hd : ‖newtonDerivative A oldCenter_principalDerivative‖ ≤ 107/125)
    (x : E) (hx : x ∈ newCenter_domain)
    (hr : ‖newCenter_residualExtension x‖ ≤ residualCap) :
    ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap := by
  have h := newtonDerivative_norm_le A oldCenter_principalDerivative (newCenter_derivativeExtension x)
  have hd' := hd.trans (by norm_num : (107:ℝ)/125 ≤ 85601/100000)
  have hu := top_scalar_contraction_bound (norm_nonneg A) hA hd'
  have hv := mul_le_mul_of_nonneg_left (variation x hx hr) (norm_nonneg A)
  exact (h.trans ((add_le_add le_rfl hv).trans_eq (by ring))).trans hu.le

#print axioms local_cap

end
end VortexM2.Descent
