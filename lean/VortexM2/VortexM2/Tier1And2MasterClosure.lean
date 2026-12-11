import VortexM2.M2MasterClosure
import VortexM2.Tier1HighSymmetryClosure
import VortexM2.SingleCenterNewtonM3M4
import VortexM2.M4FiniteInversePureCert
import VortexM2.M3FiniteInversePureCert

/-!
# Master Closure for Tier 1 (`m ≥ 12`, `m = 9, 10, 11`) and Tier 2 (`m = 4`, `m = 3`) + `m = 2`

This module combines the verified closures across all symmetry classes completed through Tier 2:
- **`m = 2`** (complete 1A+1B existence & two-corner `C¹` geometry + box-barrier obstruction);
- **Tier 1 (`m ≥ 12` and `m = 9, 10, 11`)**: unconditional analytic closure for all `m ≥ 12`
  (`8 / m ≤ 2 / 3 < log 2`, `0 < A < m / 4`, `1 / 4 < Ω < 1 / 2`) and fixed-parameter
  Schauder / HTZ / rectangle-compensation closure for `m = 9, 10, 11` (all pure 3 axioms);
- **Tier 2 (`m = 4` and `m = 3`)**: single-center Banach–Newton–Woodbury existence theorems
  (`SingleCenterNewtonM3M4`, pure 3 axioms) paired with pure-`Init` `128×128` Woodbury inverse &
  signed-density norm certificates (`M4FiniteInversePureCert`, `M3FiniteInversePureCert`).
-/

namespace VortexM2

/-- Pure 3-axiom analytic closure for `m = 2`, Tier 1 (`m ≥ 12` and `m = 9, 10, 11`),
and Tier 2 (`m = 4` and `m = 3` scalar Banach–Newton contraction/self-map/transversality closures). -/
theorem tier1_and_tier2_analytic_closure (cert2 : M2ContinuumQuadratureCertificate) :
    (∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x))) ∧
    (∀ H : ℝ, 0 < H →
      (1 / 3 : ℝ) < 2 * Real.log (2 / (1 - Real.exp (-H))) - (1 - Real.exp (-H))) ∧
    (∀ m : ℕ, 12 ≤ m →
      (2 / (m : ℝ)) * 4 ≤ 2 / 3 ∧ (2 / (m : ℝ)) * 4 < Real.log 2) ∧
    (∀ (m : ℕ) (_hm : 12 ≤ m) (A : ℝ),
      0 < A → A ≤ ((m : ℝ) / 2) * (1 - Real.exp (-(8 / (m : ℝ)))) →
      0 < A ∧ A < (m : ℝ) / 4 ∧
      (1 / 4 : ℝ) < 1 / 2 - A / (m : ℝ) ∧ 1 / 2 - A / (m : ℝ) < 1 / 2) ∧
    ((zeta0 (2 / 9) (51 / 10) < 0 ∧ I_series_val (2 / 9) (51 / 10) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 9 : ℝ) * (51 / 10)))) / ((2 / 9 : ℝ) * (51 / 10)) ∧
      rectDeficit (rectH0 (2 / 9)) + 1 / 20 < rectJb (2 / 9) (51 / 10)) ∧
     (zeta0 (2 / 10) (9 / 2) < 0 ∧ I_series_val (2 / 10) (9 / 2) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 10 : ℝ) * (9 / 2)))) / ((2 / 10 : ℝ) * (9 / 2)) ∧
      rectDeficit (rectH0 (2 / 10)) + 1 / 20 < rectJb (2 / 10) (9 / 2)) ∧
     (zeta0 (2 / 11) (21 / 5) < 0 ∧ I_series_val (2 / 11) (21 / 5) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 11 : ℝ) * (21 / 5)))) / ((2 / 11 : ℝ) * (21 / 5)) ∧
      rectDeficit (rectH0 (2 / 11)) + 1 / 20 < rectJb (2 / 11) (21 / 5))) ∧
    (∀ {aS S_norm ZT Y4 : ℝ},
      114070943207480013 / 1000000000000000000 ≤ aS →
      S_norm ≤ 4140887127356031 / 1000000000000000 →
      ZT ≤ 709169545452076 / 1000000000000000 →
      0 ≤ Y4 →
      Y4 ≤ 1535434533328492 / 10000000000000000000000000 →
      S_norm / aS < 36300980872 / 1000000000 ∧
      ZT + (36300980872 / 1000000000 : ℝ) * ((1 / 2) * Real.pi * Y4) < 70916955421 / 100000000000 ∧
      (70916955421 / 100000000000 : ℝ) +
        (36300980872 / 1000000000) * (330 * radius34 * (1 - Real.log radius34)) < 72967588 / 100000000 ∧
      (36300980872 / 1000000000 : ℝ) * Y4 + (72967588 / 100000000) * radius34 < radius34 ∧
      110 * radius34 * (1 - Real.log radius34) < aS) ∧
    (∀ {aS S_norm ZT Y3 : ℝ},
      88318467489443719 / 1000000000000000000 ≤ aS →
      S_norm ≤ 4632700229122317 / 1000000000000000 →
      ZT ≤ 766107133770391 / 1000000000000000 →
      0 ≤ Y3 →
      Y3 ≤ 1868943375399137 / 10000000000000000000000000 →
      S_norm / aS < 52454490673 / 1000000000 ∧
      ZT + (52454490673 / 1000000000 : ℝ) * ((2 / 3) * Real.pi * Y3) < 76610715431 / 100000000000 ∧
      (76610715431 / 100000000000 : ℝ) +
        (52454490673 / 1000000000) * (700 * radius34 * (1 - Real.log radius34)) < 82896163 / 100000000 ∧
      (52454490673 / 1000000000 : ℝ) * Y3 + (82896163 / 100000000) * radius34 < radius34 ∧
      110 * radius34 * (1 - Real.log radius34) < aS) := by
  refine ⟨m2_right_angle_vortex_patch_exists cert2,
    fun _ hH => m2_box_obstruction_zeta0_pos hH,
    fun _ hm => m12_up_bM_lt_log_two hm,
    fun _ hm _ hA0 hAle => m12_up_flux_and_omega hm hA0 hAle,
    m9_m10_m11_complete_barrier_and_flux_closure,
    fun haS hS hZT hY0 hY => m4_single_center_scalar_closure haS hS hZT hY0 hY,
    fun haS hS hZT hY0 hY => m3_single_center_scalar_closure haS hS hZT hY0 hY⟩

/-- Complete 1A + 1B machine-verified package covering `{2, 3, 4} ∪ {9, 10, 11} ∪ {m ≥ 12}`:
adds the pure-`Init` `128×128` Woodbury inverse and signed-density row certificates for
`m = 2`, `m = 4`, and `m = 3` on top of `tier1_and_tier2_analytic_closure`. -/
theorem tier1_and_tier2_complete_certified_package (cert2 : M2ContinuumQuadratureCertificate) :
    (∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x))) ∧
    (∀ i : Fin 128, ((fastRowDefect i.1 : ℤ) : ℝ) / (10 : ℝ) ^ 24 < m2FiniteDefectCap ∧
      ((fastRowNorm i.1 : ℤ) : ℝ) / (10 : ℝ) ^ 12 ≤ m2FiniteRNormCap) ∧
    (checkAll128SignedDensityS = true ∧ checkAll128SignedDensityZT = true) ∧
    (m4All128WoodburyAndDensityOK = true ∧ m3All128WoodburyAndDensityOK = true) ∧
    (∀ m : ℕ, 12 ≤ m →
      (2 / (m : ℝ)) * 4 ≤ 2 / 3 ∧ (2 / (m : ℝ)) * 4 < Real.log 2) ∧
    ((zeta0 (2 / 9) (51 / 10) < 0 ∧ I_series_val (2 / 9) (51 / 10) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 9 : ℝ) * (51 / 10)))) / ((2 / 9 : ℝ) * (51 / 10)) ∧
      rectDeficit (rectH0 (2 / 9)) + 1 / 20 < rectJb (2 / 9) (51 / 10)) ∧
     (zeta0 (2 / 10) (9 / 2) < 0 ∧ I_series_val (2 / 10) (9 / 2) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 10 : ℝ) * (9 / 2)))) / ((2 / 10 : ℝ) * (9 / 2)) ∧
      rectDeficit (rectH0 (2 / 10)) + 1 / 20 < rectJb (2 / 10) (9 / 2)) ∧
     (zeta0 (2 / 11) (21 / 5) < 0 ∧ I_series_val (2 / 11) (21 / 5) < 0 ∧
      (1 / 2 : ℝ) < (1 - Real.exp (-((2 / 11 : ℝ) * (21 / 5)))) / ((2 / 11 : ℝ) * (21 / 5)) ∧
      rectDeficit (rectH0 (2 / 11)) + 1 / 20 < rectJb (2 / 11) (21 / 5))) := by
  refine ⟨m2_right_angle_vortex_patch_exists cert2,
    fun i => ⟨m2_all128_rowDefects_real i, m2_all128_rowNorms_real i⟩,
    ⟨m2_all128_signedDensityS_cert, m2_all128_signedDensityZT_cert⟩,
    ⟨m4_all128_woodbury_and_density_cert, m3_all128_woodbury_and_density_cert⟩,
    fun _ hm => m12_up_bM_lt_log_two hm,
    m9_m10_m11_complete_barrier_and_flux_closure⟩

#print axioms tier1_and_tier2_analytic_closure
#print axioms tier1_and_tier2_complete_certified_package
end VortexM2
