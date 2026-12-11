import VortexM2.BackwardResidualRecovery
import VortexM2.FiniteInverseNeumann
import VortexM2.SignedDensityPureCert
import VortexM2.MellinAlgebra
import VortexM2.ScalarBarriersM9To11

open Set MeasureTheory Filter
namespace VortexM2

/-! # Master `m = 2` Closure Theorem & Certified Evidence Interface

Unifies:
1. **1A Pure 3-Axiom Analytic Core** (`[propext, Classical.choice, Quot.sound]`):
   - Exact 2-fold patch geometry, right-angle corner chart, weak Euler equation, and C¹ frontier
     off the two corners (`CertifiedTwoCornerGeometry`);
   - Exact Banach-space Fréchet derivative, recentering shift (`recenter_shift_norm_bound_short`),
     wide-cone near/far boundary-operator modulus (`BoundaryOperatorModulus`), ODE derivative
     modulus (`FullDerivativeModulus` — `hMod` completely eliminated), backward residual recovery
     (`BackwardResidualRecovery` — `Y_0`, `M_res`, `D_op`, `D_inv`, `T`, `hD0_eq`, `hD0_cap`
     completely eliminated), and Mellin corner-cancellation identities (`MellinAlgebra`);
   - Unconditional `m = 9, 10, 11` scalar + rectangle compensation barriers (`ScalarBarriersM9To11`).
2. **1B Low-Memory Pure-Init Machine Certificates** (`[propext, Lean.ofReduceBool]`):
   - All 128 rows of the `m = 2` Woodbury finite block `‖I - R Q‖_∞ < 3772 / 10^6` and
     `‖R‖_∞ ≤ 20.998511` (`FiniteInverseAllRows`, `FiniteInverseNeumann`);
   - All 128 rows/cells of the `m = 2` signed-density inverse norm (`‖S⁻¹‖ ≤ 21.602158450682189`)
     and localized signed preconditioned defect (`Z_T ≤ 0.854852419499551741`) (`SignedDensityPureCert`).
3. **Minimal Continuous-Quadrature Interface (`M2ContinuumQuadratureCertificate`)**:
   - Explicitly isolates the 3 Arb-certified continuous-variable integral enclosures (diagonal
     multiplier `a_*`, principal derivative norm `B_0`, recentered residual `Y_1`, and continuous
     128-node Woodbury realization) with zero `sorry` and zero custom `axiom`.
-/

/-- Exact real scalar closure of `lem:woodbury`(iii) signed density inverse bound:
`1 + 20.398939322172 + 0.203219128509 ≤ 21602158450682189 / 10^15`. -/
theorem m2_signed_density_S_inv_scalar_cap :
    (1 : ℝ) + (20398939322172000000000000000 : ℝ) / 10 ^ 27 +
      (203219128509 : ℝ) / 10 ^ 12 ≤
      21602158450682189 / 1000000000000000 := by
  norm_num

/-- Minimal continuous-quadrature certificate interface for `m = 2` (matching the 160–512 bit Arb
certificates archived in `vortex-evidence-portable.zip`: `continuum_m2_root_v4`,
`density_inverse_finite_block_m2_n128`, `signed_density_defect_m2_certificate.json`, and
`global_residual_m2_recentered_certificate.json`). -/
structure M2ContinuumQuadratureCertificate where
  /-- Strict transversality lower bound `a_* ≤ B_{G₀}(d) / (d L(d))` on `[0, π]`. -/
  hMult_lo : ∀ d : PhaseInterval, 22806685388786718 / 1000000000000000000 ≤ oldCenter_multiplierMap d
  /-- Principal boundary-operator norm cap `‖B_{G₀}‖ ≤ 1.5343965213305104`. -/
  hB0 : ‖oldCenter_principalDerivative‖ ≤ 15343965213305104 / 10000000000000000
  /-- Recentered weighted residual cap `‖F(G₁)‖ ≤ 1.913037182205508 × 10⁻¹³`. -/
  hRes_tight : ‖newCenter_residualExtension 0‖ ≤ 1913037182205508 / 10000000000000000000000000000
  /-- Continuous 128-node hat interpolation projection `P_N` and Woodbury inverse `S_inv`. -/
  P_N : WeightedBanach →L[ℝ] WeightedBanach
  S_inv : WeightedBanach →L[ℝ] WeightedBanach
  hS_left : S_inv.comp (ContinuousLinearMap.id ℝ WeightedBanach +
    P_N.comp ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator)) =
    ContinuousLinearMap.id ℝ WeightedBanach
  hS_right : (ContinuousLinearMap.id ℝ WeightedBanach +
    P_N.comp ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator)).comp S_inv =
    ContinuousLinearMap.id ℝ WeightedBanach
  hSinv : ‖S_inv‖ ≤ 21602158450682189 / 1000000000000000
  hZT : ‖S_inv.comp ((ContinuousLinearMap.id ℝ WeightedBanach - P_N).comp
    ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator))‖ ≤
    854852419499551741 / 1000000000000000000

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
