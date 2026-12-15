import VortexM2.DescentRoot
import VortexM2.DescentLocal
import VortexM2.RootRadialNonzero
import VortexM2.MfoldScalar
import VortexM2.ScalarTwo

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}
open FiniteCert
local notation "E" => WeightedBanach
variable {A D : Op} {F : E → E} {w v : E}

open Sector

theorem patch (hin : Function.Injective A) (hA : ‖A‖ ≤ preconditionerCap)
    (hr : ‖newCenter_residualExtension 0‖ ≤ residualCap)
    (hd : ‖newtonDerivative A oldCenter_principalDerivative‖ ≤ 107/125) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω := by
  obtain ⟨x,hx,hz⟩ := root hin hA hr (local_cap hA hd)
  have hdx := local_cap hA hd x hx (by rw [hz,norm_zero]; norm_num [residualCap])
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have g := newCenter_goodProfile x hx
  have hc : Sector.Cap G (5*Real.pi) 5 := fun s hs => ⟨g.nonneg s hs,g.cap s hs,g.cone s hs⟩
  obtain ⟨h0,h1,hp⟩ := clamped_new_center_margin (weightedBanachEquiv x) hx
  have hg : Sector.Profile G := ⟨g.continuous,h0,hp,h1⟩
  have he (d : ℝ) (h : d ∈ Ioc 0 Real.pi) : H 2 G d (G d) = 0 := by
    have hu : unnormalizedResidual G d (G d) = 0 :=
      newCenter_residualExtension_zero_unnormalized x hx hz ⟨d,h.1.le,h.2⟩ h.1
    rw [Sector.H_eq (by decide) ⟨h.1.le,h.2⟩ (g.nonneg d h) hg.cont.measurable hc]
    rw [unnormalizedResidual,intervalIntegral.integral_of_le Real.pi_pos.le] at hu
    simpa only [Sector.inner,Scalar.weight_two,Scalar.kernel_two,Sector.μ] using hu
  refine ⟨_,_,Sector.strict (by decide : 2 ≤ 2) hg he ?_⟩
  intro d h
  have hj := Sector.height_deriv (by decide : 1 ≤ 2) ⟨h.1.le,h.2⟩
    (hg.pos d h.1 h.2) hg.cont.measurable hc
  rw [hj.deriv,he d h,mul_zero,sub_zero,neg_ne_zero,← Scalar.boundary_two]
  exact rootBoundaryMultiplier_nonzero x hx hz A hdx ⟨d,h.1.le,h.2⟩ h.1

#print axioms patch

end
end VortexM2.Descent
