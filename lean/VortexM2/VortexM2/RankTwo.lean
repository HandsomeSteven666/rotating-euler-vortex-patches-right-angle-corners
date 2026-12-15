import VortexM2.RankCorrection
import VortexM2.Stage13

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}

theorem solve_two (h : oldMultiplierAbs) (ht : ‖m2T h‖ ≤ 3)
    (ha : Approx (m2T h) (43/2) (107/125))
    (hr : ‖newCenter_residualExtension 0‖ ≤ residualCap) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω := by
  obtain ⟨V,hv,hs,hz⟩ := ha.direct (by norm_num)
  let a : ℝ := 57/2500
  have hpos : 0 < a := by norm_num [a]
  have hlo := fun d => (m2_multiplier_interval h d).1
  let E := oldCenter_diagInv hpos hlo
  let A := V.comp E
  obtain ⟨hD,hE,he,h0⟩ := oldCenter_diag_factorization hpos hlo
  have hinj : Function.Injective A := by
    intro x y hxy
    have hx : E x = E y := hv hxy
    exact (DFunLike.congr_fun hE x).symm.trans
      ((congrArg oldCenter_diagOp hx).trans (DFunLike.congr_fun hE y))
  have hcap : ‖A‖ ≤ preconditionerCap :=
    (ContinuousLinearMap.opNorm_comp_le V E).trans
      ((mul_le_mul hs he (norm_nonneg E) (by norm_num)).trans (by norm_num [preconditionerCap,a]))
  obtain ⟨_,hm,hd⟩ := m2_backward_residual_recovery (principal_cap h ht) hr
  have hh : ‖newtonDerivative A oldCenter_derivative‖ ≤ 85601/100000 := by
    rw [h0]
    exact corrected hD hz hcap hm
  obtain ⟨x,_,hx⟩ := actualClosure_of_baseline_operator_caps A oldCenter_derivative hinj
    hcap hh hr (m2_oldCenter_derivative_modulus hd)
  exact ⟨_,_,m2_geometry_aligned_to_mfold hx⟩

theorem multiplier (h : Ceiling.Exterior) : oldMultiplierAbs :=
  Corner.multiplier (Ceiling.close_two h)

structure Two : Prop where
  lower : Ceiling.Exterior
  mass : ‖m2T (multiplier lower)‖ ≤ 3
  bound : Approx (m2T (multiplier lower)) (43/2) (107/125)

theorem two (e : Two) (nodes : Nodes.Inputs) : ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω :=
  solve_two (multiplier e.lower) e.mass e.bound
    (m2_residual_norm nodes.regular_trace nodes.endpoint)

#print axioms two

end
end VortexM2.Rank
