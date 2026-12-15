import VortexM2.FullDerivativeModulus
import VortexM2.RankLeft

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}
open FiniteCert
local notation "E" => WeightedBanach
variable {A D : Op} {F : E → E} {w v : E}

theorem principal (x : E) (hx' : ‖x‖ ≤ radius) :
    ‖newCenter_principalDerivative x hx' - oldCenter_principalDerivative‖ ≤
      650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) := by
  have hSig0 := m2_total_radius_in_modulus_range.1
  have hSig1 := m2_total_radius_in_modulus_range.2
  have hlog_ge1 : 1 ≤ 1 - Real.log oldCenterTotalRadius := by
    have h := Real.log_nonpos hSig0.le (by linarith)
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖((newCenter_principalDerivative x hx' - oldCenter_principalDerivative) h).1‖ ≤ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro d
  rw [Real.norm_eq_abs]
  change |(newCenter_principalDerivative x hx' h).1 d - (oldCenter_principalDerivative h).1 d| ≤ _
  rw [newCenter_principalDerivative_apply, oldCenter_principalDerivative_apply]
  let G₀ := clampedCandidate oldCoefficients
  let G₁ := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have hG₀ : Measurable G₀ := (clampedCandidate_continuous oldCoefficients).measurable
  have hG₁ : Measurable G₁ :=
    ((clampedCandidate_continuous newCoefficients).add
      (extendedPerturbation_continuous (weightedBanachEquiv x))).measurable
  have hdiff : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |G₁ s - G₀ s| ≤ oldCenterTotalRadius * s := by
    intro s hs
    have heq : G₁ s = trialProfile G₀ (weightedBanachEquiv (oldCenter_shift + x)) s :=
      newCenter_trialProfile_eq_oldCenter_shift x ⟨hs.1.le, hs.2⟩
    rw [heq]
    have hsub : trialProfile G₀ (weightedBanachEquiv (oldCenter_shift + x)) s - G₀ s =
        extendedPerturbation (weightedBanachEquiv (oldCenter_shift + x)) s := by
      dsimp only [trialProfile]; ring
    rw [hsub]
    have hv : ‖oldCenter_shift + x‖ ≤ oldCenterTotalRadius := by
      have h1 := norm_add_le oldCenter_shift x
      have h2 := oldCenter_shift_norm_le
      linarith [m2_recenter_total_radius_eq]
    exact (extendedPerturbation_abs_le _ hs.1.le).trans
      (mul_le_mul_of_nonneg_right hv hs.1.le)
  have h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₁ s :=
    fun s hs => ((clamped_new_center_margin (weightedBanachEquiv x) hx').2.2 s hs.1 hs.2).le
  exact wide_cone_principal_pointwise_le hG₀ hG₁ hSig0 hSig1
    (fun s hs => (oldCenter_wide_cone hs).1)
    (fun s hs => (oldCenter_wide_cone hs).2.1)
    (fun s hs => (oldCenter_wide_cone hs).2.2)
    h1_nn hdiff h d

theorem correction (x : E) (hx : ‖x‖ ≤ radius)
    (hr : ‖newCenter_residualExtension x‖ ≤ residualCap) :
    ‖weightedMultiply (residualCorrectionMap x hx)‖ ≤ Real.pi * residualCap := by
  rw [newCenter_residualExtension,dif_pos hx] at hr
  refine (weightedMultiply_norm _).trans ?_
  apply (ContinuousMap.norm_le _ (by unfold residualCap; positivity)).mpr
  intro d
  change ‖(d:ℝ) * (newCenter_residualGraph x hx).1 d‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg d.2.1]
  exact mul_le_mul d.2.2 ((ContinuousMap.norm_coe_le_norm
    (newCenter_residualGraph x hx).1 d).trans hr) (norm_nonneg _) Real.pi_pos.le

end
end VortexM2.Descent
