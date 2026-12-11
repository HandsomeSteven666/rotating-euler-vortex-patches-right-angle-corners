import VortexM2.FarModulusBounds
import VortexM2.OffSolutionModulus
import VortexM2.WoodburyOperator
import VortexM2.ShortCertificate
import VortexM2.CertifiedNumericInterface

open Set MeasureTheory
namespace VortexM2

/-- Exact recentering total radius identity for `m = 2`:
`recenterShiftCap (1 / 625000000) + radius (1 / 200000000) = oldCenterTotalRadius (66 / 10000000000)`. -/
theorem m2_recenter_total_radius_eq :
    (1 / 625000000 : ℝ) + radius = oldCenterTotalRadius := by
  norm_num [radius, oldCenterTotalRadius]

/-- Exact total displacement from the old center to any point `x ∈ newCenter_domain`:
`‖recenteringGraph.1‖ + ‖x‖ ≤ oldCenterTotalRadius`. -/
theorem m2_total_displacement_le {x : WeightedBanach} (hx : x ∈ newCenter_domain) :
    ‖recenteringGraph.1‖ + ‖x‖ ≤ oldCenterTotalRadius := by
  have h1 : ‖recenteringGraph.1‖ ≤ 1 / 625000000 := recenter_shift_norm_bound_short
  have h2 : ‖x‖ ≤ radius := hx
  linarith [m2_recenter_total_radius_eq]

/-- `oldCenterTotalRadius` lies in `(0, 1/100]`, so all wide-cone `thm:moduli` hypotheses apply. -/
theorem m2_total_radius_in_modulus_range :
    0 < oldCenterTotalRadius ∧ oldCenterTotalRadius ≤ 1 / 100 := by
  constructor <;> norm_num [oldCenterTotalRadius]

/-- Transversality margin for `m = 2` at `oldCenterTotalRadius`:
`110 * Σ * (1 - log Σ) < a_* = 22806685388786718 / 1000000000000000000`
(so strict transversality `B_{G_*}(d) > 0` holds uniformly on the entire recentered ball). -/
theorem m2_transversality_loss_lt_aStar :
    110 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) <
      (22806685388786718 : ℝ) / 1000000000000000000 := by
  have hlog := oldCenterTotalRadius_log_upper
  have hpos : (0 : ℝ) < 110 * oldCenterTotalRadius := by
    unfold oldCenterTotalRadius; positivity
  have h1 := mul_lt_mul_of_pos_left hlog hpos
  have h2 : 110 * oldCenterTotalRadius * ((1983619618792 : ℝ) / 100000000000) <
      (22806685388786718 : ℝ) / 1000000000000000000 := by
    norm_num [oldCenterTotalRadius]
  exact h1.trans h2

/-- Step 5 operator-level reduction for `hMod` (`thm:moduli`(ii) wide-cone version, `m = 2`):
if on `newCenter_domain`, the boundary operator difference `D̄_x - D̄_0` is bounded by `650 * Σ * (1 - log Σ)`,
the off-solution residual difference `‖F(x) - F(0)‖` satisfies the ODE bound
`exp(π Σ) * Σ * (N₀ + 650 * Σ * (1 - log Σ))` with `0 ≤ N₀ ≤ 20`,
and `‖(DF(x) - DF(0)) - (D̄_x - D̄_0)‖ ≤ π * ‖F(x) - F(0)‖`,
then `‖DF(x) - DF(0)‖ ≤ 750 * Σ * (1 - log Σ)`. -/
theorem m2_derivative_modulus_of_boundary_and_ode
    {D_x D_0 B_x B_0 : WeightedBanach →L[ℝ] WeightedBanach}
    {N0 resDiff : ℝ}
    (hN0_nn : 0 ≤ N0) (hN0_cap : N0 ≤ 20)
    (hB : ‖B_x - B_0‖ ≤ 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius))
    (hR : resDiff ≤ Real.exp (Real.pi * oldCenterTotalRadius) * oldCenterTotalRadius *
      (N0 + 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius)))
    (hSplit : ‖(D_x - D_0) - (B_x - B_0)‖ ≤ Real.pi * resDiff) :
    ‖D_x - D_0‖ ≤ 750 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) := by
  have htri : ‖D_x - D_0‖ ≤ ‖B_x - B_0‖ + ‖(D_x - D_0) - (B_x - B_0)‖ := by
    have heq : D_x - D_0 = (B_x - B_0) + ((D_x - D_0) - (B_x - B_0)) := by abel
    conv_lhs => rw [heq]
    exact norm_add_le (B_x - B_0) ((D_x - D_0) - (B_x - B_0))
  have hpiR : Real.pi * resDiff ≤
      Real.pi * (Real.exp (Real.pi * oldCenterTotalRadius) * oldCenterTotalRadius *
        (N0 + 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius))) :=
    mul_le_mul_of_nonneg_left hR Real.pi_pos.le
  have hscal := off_solution_scalar_cap_wide (b := 1) (r := oldCenterTotalRadius)
    (Cb := 650) (N0 := N0)
    zero_le_one le_rfl m2_total_radius_in_modulus_range.1 m2_total_radius_in_modulus_range.2
    (by norm_num) le_rfl hN0_nn hN0_cap
  simp only [one_mul] at hscal
  have hcomb : 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) +
      Real.pi * (Real.exp (Real.pi * oldCenterTotalRadius) * oldCenterTotalRadius *
        (N0 + 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius))) =
      (1 + Real.pi * oldCenterTotalRadius * Real.exp (Real.pi * oldCenterTotalRadius)) *
        (650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius)) +
      Real.pi * Real.exp (Real.pi * oldCenterTotalRadius) * N0 * oldCenterTotalRadius := by
    ring
  linarith

/-- End-to-end `m = 2` existence theorem reduced cleanly to the Woodbury preconditioner factorization,
the certified scalar caps (`a_*`, `S`, `Z_T`, `Y_0`, `Y_1`), and the boundary-operator modulus. -/
theorem m2_existence_of_woodbury_and_residual_certificates
    (D_op D_inv S_op S_inv P_N T M_res : WeightedBanach →L[ℝ] WeightedBanach)
    (hD_left : D_inv.comp D_op = ContinuousLinearMap.id ℝ WeightedBanach)
    (hD_right : D_op.comp D_inv = ContinuousLinearMap.id ℝ WeightedBanach)
    (hS_left : S_inv.comp S_op = ContinuousLinearMap.id ℝ WeightedBanach)
    (hS_right : S_op.comp S_inv = ContinuousLinearMap.id ℝ WeightedBanach)
    (hS_def : S_op = ContinuousLinearMap.id ℝ WeightedBanach + P_N.comp T)
    {aS S_norm ZT Y0 : ℝ}
    (haS : 22806685388786718 / 1000000000000000000 ≤ aS)
    (hDinv : ‖D_inv‖ ≤ 1 / aS)
    (hSinv : ‖S_inv‖ ≤ S_norm)
    (hS_cap : S_norm ≤ 21602158450682189 / 1000000000000000)
    (hZT : ‖S_inv.comp ((ContinuousLinearMap.id ℝ WeightedBanach - P_N).comp T)‖ ≤ ZT)
    (hZT_cap : ZT ≤ 854852419499551741 / 1000000000000000000)
    (hY0_nn : 0 ≤ Y0)
    (hY0_cap : Y0 ≤ 2455243848902596 / 1000000000000000000000000)
    (hMres : ‖M_res‖ ≤ Real.pi * Y0)
    (hRes : ‖newCenter_residualExtension 0‖ ≤ residualCap)
    (hMod : ∀ x ∈ newCenter_domain,
      ‖newCenter_derivativeExtension x - (D_op.comp (ContinuousLinearMap.id ℝ WeightedBanach + T) - M_res)‖ ≤
        750 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius)) :
    ∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) := by
  let A := S_inv.comp D_inv
  let D0 := D_op.comp (ContinuousLinearMap.id ℝ WeightedBanach + T) - M_res
  have hA_inj : Function.Injective A :=
    woodbury_preconditioner_injective D_op D_inv S_op S_inv hD_right hS_right
  have haS_pos : 0 < aS := lt_of_lt_of_le (by norm_num) haS
  have hGamma : ‖A‖ ≤ preconditionerCap := by
    have h1 : ‖A‖ ≤ ‖S_inv‖ * ‖D_inv‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have h2 : ‖S_inv‖ * ‖D_inv‖ ≤ S_norm * (1 / aS) :=
      mul_le_mul hSinv hDinv (norm_nonneg D_inv) (le_trans (norm_nonneg S_inv) hSinv)
    have h3 : S_norm * (1 / aS) = S_norm / aS := by ring
    have h4 : S_norm / aS < preconditionerCap := m2_preconditioner_quotient_cap hS_cap haS
    linarith
  have hS_left' : S_inv.comp (ContinuousLinearMap.id ℝ WeightedBanach + P_N.comp T) =
      ContinuousLinearMap.id ℝ WeightedBanach := by
    rwa [← hS_def]
  have hOld : ‖newtonDerivative A D0‖ ≤ 8548597254964 / 10000000000000 := by
    have hdef : ‖newtonDerivative A D0‖ ≤
        ‖S_inv.comp ((ContinuousLinearMap.id ℝ WeightedBanach - P_N).comp T)‖ + ‖A‖ * ‖M_res‖ :=
      woodbury_defect_norm_le D_op D_inv S_inv P_N T M_res hD_left hS_left'
    have hAM : ‖A‖ * ‖M_res‖ ≤ ‖A‖ * (Real.pi * Y0) :=
      mul_le_mul_of_nonneg_left hMres (norm_nonneg A)
    have hpi_cap : Real.pi ≤ 3141592653589793239 / 1000000000000000000 := by
      linarith [Real.pi_lt_d20]
    have hsc := m2_corrected_baseline_scalar hZT_cap hGamma Real.pi_pos.le hpi_cap hY0_nn hY0_cap
    have hassoc : ‖A‖ * (Real.pi * Y0) = ‖A‖ * Real.pi * Y0 := (mul_assoc ‖A‖ Real.pi Y0).symm
    linarith
  exact actualClosure_of_baseline_operator_caps A D0 hA_inj hGamma hOld hRes hMod

#print axioms m2_recenter_total_radius_eq
#print axioms m2_total_displacement_le
#print axioms m2_transversality_loss_lt_aStar
#print axioms m2_derivative_modulus_of_boundary_and_ode
#print axioms m2_existence_of_woodbury_and_residual_certificates
end VortexM2
