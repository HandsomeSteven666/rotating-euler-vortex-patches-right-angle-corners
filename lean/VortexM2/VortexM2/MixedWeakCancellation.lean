import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open MeasureTheory
open scoped NNReal
namespace VortexM2
set_option maxHeartbeats 750000

theorem twice_fderiv_eval_commutes {φ : ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (x a b : ℂ) :
    fderiv ℝ (fun w : ℂ => fderiv ℝ φ w a) x b =
      fderiv ℝ (fun w : ℂ => fderiv ℝ φ w b) x a := by
  have H (v w : ℂ) :
      fderiv ℝ (fun y : ℂ => fderiv ℝ φ y v) x w =
        (fderiv ℝ (fderiv ℝ φ) x w) v := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)).differentiableAt
    have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff.hasFDerivAt
    have H := DFunLike.congr_fun h.fderiv w
    exact H
  rw [H, H]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by exact le_top)) b a

theorem smoothDirectional_contDiff {φ : ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ) (v : ℂ) :
    ContDiff ℝ ⊤ (fun x : ℂ => fderiv ℝ φ x v) := by
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
    (hφ.fderiv_right (m := ⊤) (by simp))

theorem integral_two_mixed_weak_cancel {g φ : ℂ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hφ : ContDiff ℝ ⊤ φ) (hs : HasCompactSupport φ)
    (a b : ℂ) :
    (∫ x : ℂ, lineDeriv ℝ g x a * fderiv ℝ φ x b -
      lineDeriv ℝ g x b * fderiv ℝ φ x a) = 0 := by
  let A : ℂ → ℝ := fun x => fderiv ℝ φ x a
  let B : ℂ → ℝ := fun x => fderiv ℝ φ x b
  have hA : ContDiff ℝ ⊤ A := smoothDirectional_contDiff hφ a
  have hB : ContDiff ℝ ⊤ B := smoothDirectional_contDiff hφ b
  have hAs : HasCompactSupport A := hs.fderiv_apply ℝ a
  have hBs : HasCompactSupport B := hs.fderiv_apply ℝ b
  obtain ⟨Ka,hAl⟩ := hA.lipschitzWith_of_hasCompactSupport hAs (by simp)
  obtain ⟨Kb,hBl⟩ := hB.lipschitzWith_of_hasCompactSupport hBs (by simp)
  have hIB := hg.integral_lineDeriv_mul_eq (μ := (volume : Measure ℂ)) hBl hBs a
  have hIA := hg.integral_lineDeriv_mul_eq (μ := (volume : Measure ℂ)) hAl hAs b
  have hiB : Integrable (fun x : ℂ => lineDeriv ℝ g x a * B x) := by
    simpa only [smul_eq_mul] using
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (hg.locallyIntegrable_lineDeriv (μ := (volume : Measure ℂ)) a) hB.continuous hBs
  have hiA : Integrable (fun x : ℂ => lineDeriv ℝ g x b * A x) := by
    simpa only [smul_eq_mul] using
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (hg.locallyIntegrable_lineDeriv (μ := (volume : Measure ℂ)) b) hA.continuous hAs
  change (∫ x : ℂ, lineDeriv ℝ g x a * B x - lineDeriv ℝ g x b * A x) = _
  rw [integral_sub hiB hiA, hIB, hIA]
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change lineDeriv ℝ B x (-a) * g x = lineDeriv ℝ A x (-b) * g x
  rw [((hB.differentiable (by simp)) x).lineDeriv_eq_fderiv,
    ((hA.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg, map_neg]
  rw [twice_fderiv_eval_commutes hφ x b a]

#print axioms integral_two_mixed_weak_cancel
end VortexM2
