import VortexM2.SourceAngularTransfer

open MeasureTheory
namespace VortexM2

theorem missing_angular_smoothing_error {G : ℝ → ℝ} (hG : Continuous G)
    (hsub : patch G ⊆ Metric.ball (0:ℂ) 1) (d t : ℝ) (ht : 0 ≤ t)
    {ε : ℝ} (he : 0<ε) :
    let z := expPolar (t/2) (d/2)
    let v := (1/2:ℂ)*Complex.I*z
    |-(2/Real.pi)*((∫ w in missingDisk G, regularizedLogDerivative ε (z-w)) v) -
      fderiv ℝ (polarStreamResidual G) (d,t) (1,0)| ≤ Real.pi*ε := by
  intro z v
  rw [polarStreamResidual_angular_missing_volume hG hsub d t ht]
  let Lr : ℂ →L[ℝ] ℝ := ∫ w in missingDisk G, regularizedLogDerivative ε (z-w)
  let Ll : ℂ →L[ℝ] ℝ := ∫ w in missingDisk G, logDerivative (z-w)
  change |-(2/Real.pi)*Lr v - (-(2/Real.pi)*Ll v)| ≤ _
  rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2/Real.pi)]
  have hv : ‖v‖ ≤ 1/2 := by
    have hz : ‖z‖ ≤ 1 := by
      change ‖expPolar (t/2) (d/2)‖ ≤ 1
      rw [norm_expPolar,← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    simp only [v,norm_mul,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_I,mul_one]
    nlinarith [norm_nonneg z]
  have hgrad : ‖Lr-Ll‖ ≤ Real.pi^2*ε :=
    regularizedPatchGradient_error (missingDisk_measurable hG)
      (Metric.isBounded_ball.subset Set.diff_subset) he z
  have hEval : |Lr v-Ll v| ≤ (Real.pi^2*ε)*(1/2) := by
    change ‖(Lr-Ll) v‖ ≤ _
    exact ((Lr-Ll).le_opNorm v).trans
      (mul_le_mul hgrad hv (norm_nonneg v) (by positivity))
  calc
    _ ≤ (2/Real.pi)*((Real.pi^2*ε)*(1/2)) :=
      mul_le_mul_of_nonneg_left hEval (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

#print axioms missing_angular_smoothing_error
end VortexM2
