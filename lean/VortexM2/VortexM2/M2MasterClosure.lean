import VortexM2.BackwardResidualRecovery
import VortexM2.FiniteInverseNeumann
import VortexM2.SignedDensityPureCert
import VortexM2.MellinAlgebra
import VortexM2.ScalarBarriersM9To11

open Set MeasureTheory Filter
namespace VortexM2

/-!
# Conditional two-fold existence with rounded budgets

The finite integer checks do not assert continuous quadrature bounds.
Use the prefix-32 envelope from newton_tail/m2_prefix32_selected_certificate.json.
The remaining hypotheses are precisely the fields of the structure below.
-/

/-- Neumann majorant for the norm of the signed combination of rows,
using the same row defect bound as for the localized moments. -/
theorem m2_signed_density_S_inv_scalar_cap :
    (1 : ℝ) + (204 / 10) / (1 - 4 / 1000) ≤ 43 / 2 := by
  norm_num

/-- Continuous bounds for the old operator center and the new residual center. -/
structure M2ContinuumQuadratureCertificate where
  /-- Strict transversality lower bound `a_* ≤ B_{G₀}(d) / (d L(d))` on `[0, π]`. -/
  hMult_lo : ∀ d : PhaseInterval, 57 / 2500 ≤ oldCenter_multiplierMap d
  /-- Principal boundary-operator norm cap `‖B_{G₀}‖ ≤ 1.6`. -/
  hB0 : ‖oldCenter_principalDerivative‖ ≤ 8 / 5
  /-- Recentered weighted residual cap `‖F(G₁)‖ ≤ 2.4 × 10⁻¹³`. -/
  hRes_tight : ‖newCenter_residualExtension 0‖ ≤ residualCap
  /-- Continuous 128-node hat interpolation projection `P_N` and Woodbury inverse `S_inv`. -/
  P_N : WeightedBanach →L[ℝ] WeightedBanach
  S_inv : WeightedBanach →L[ℝ] WeightedBanach
  hS_left : S_inv.comp (ContinuousLinearMap.id ℝ WeightedBanach +
    P_N.comp ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator)) =
    ContinuousLinearMap.id ℝ WeightedBanach
  hS_right : (ContinuousLinearMap.id ℝ WeightedBanach +
    P_N.comp ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator)).comp S_inv =
    ContinuousLinearMap.id ℝ WeightedBanach
  hSinv : ‖S_inv‖ ≤ 43 / 2
  hZT : ‖S_inv.comp ((ContinuousLinearMap.id ℝ WeightedBanach - P_N).comp
    ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator))‖ ≤
    107 / 125

/-- Master `m = 2` existence theorem: existence of a simply connected, 2-fold symmetric,
uniformly rotating Euler vortex patch with exactly two 90° corners and C¹ frontier off the
corners, proved in pure 3-axiom Lean given `M2ContinuumQuadratureCertificate`. -/
theorem m2_right_angle_vortex_patch_exists (cert : M2ContinuumQuadratureCertificate) :
    ∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) :=
  m2_existence_of_minimal_continuum_caps
    cert.hMult_lo cert.hB0 cert.hRes_tight
    cert.P_N cert.S_inv cert.hS_left cert.hS_right cert.hSinv cert.hZT

/-- Combined machine-verified certificate bundle for `m = 2` (128×128 Woodbury inverse +
128-row signed density & localized defect + master existence theorem) and `m = 9, 10, 11`
(unconditional scalar + rectangle compensation barriers). -/
theorem m2_and_m9_to_11_certified_package (cert : M2ContinuumQuadratureCertificate) :
    (∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x))) ∧
    (∀ i : Fin 128, ((fastRowDefect i.1 : ℤ) : ℝ) / (10 : ℝ) ^ 24 < m2FiniteDefectCap ∧
      ((fastRowNorm i.1 : ℤ) : ℝ) / (10 : ℝ) ^ 12 ≤ m2FiniteRNormCap) ∧
    (checkAll128SignedDensityS = true ∧ checkAll128SignedDensityZT = true) ∧
    ((zeta0 (2 / 9) (51 / 10) < 0 ∧ I_series_val (2 / 9) (51 / 10) < 0 ∧
        (2 / 9 : ℝ) * (51 / 10) < 3 / 2 ∧ rectDeficit (rectH0 (2 / 9)) + 1 / 20 < rectJb (2 / 9) (51 / 10)) ∧
      (zeta0 (2 / 10) (9 / 2) < 0 ∧ I_series_val (2 / 10) (9 / 2) < 0 ∧
        (2 / 10 : ℝ) * (9 / 2) < 3 / 2 ∧ rectDeficit (rectH0 (2 / 10)) + 1 / 20 < rectJb (2 / 10) (9 / 2)) ∧
      (zeta0 (2 / 11) (21 / 5) < 0 ∧ I_series_val (2 / 11) (21 / 5) < 0 ∧
        (2 / 11 : ℝ) * (21 / 5) < 3 / 2 ∧ rectDeficit (rectH0 (2 / 11)) + 1 / 20 < rectJb (2 / 11) (21 / 5))) := by
  refine ⟨m2_right_angle_vortex_patch_exists cert,
    fun i => ⟨m2_all128_rowDefects_real i, m2_all128_rowNorms_real i⟩,
    ⟨m2_all128_signedDensityS_cert, m2_all128_signedDensityZT_cert⟩,
    m9_m10_m11_all_barriers_certified⟩

#print axioms m2_signed_density_S_inv_scalar_cap
#print axioms m2_right_angle_vortex_patch_exists
#print axioms m2_and_m9_to_11_certified_package
end VortexM2
