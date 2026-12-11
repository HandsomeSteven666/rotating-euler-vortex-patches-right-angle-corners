import VortexM2.TraceAngularGradient
import VortexM2.DiskPotential
import VortexM2.MissingPolarGeometry

open MeasureTheory
namespace VortexM2

theorem disk_angular_gradient_zero (d t : ℝ) (ht : 0 ≤ t) :
    let z := expPolar (t/2) (d/2)
    (∫ w in Metric.ball (0:ℂ) 1, logDerivative (z-w)) ((1/2:ℂ)*Complex.I*z) = 0 := by
  intro z
  let B := Metric.ball (0:ℂ) 1
  let v := ((1/2:ℂ)*Complex.I*z)
  have hpos : HasDerivAt (fun x : ℝ => expPolar (t/2) (x/2)) v d := by
    have h := ((polarUnit_hasDerivAt (d/2)).scomp d ((hasDerivAt_id d).div_const 2)).const_mul
      ((Real.exp (-(t/2)) : ℝ) : ℂ)
    convert h using 1
    simp only [v,z,expPolar,Complex.real_smul]
    push_cast
    ring
  have hl := (patchLog_hasFDerivAt (D:=B) measurableSet_ball Metric.isBounded_ball z).comp_hasDerivAt d hpos
  have hfun : (fun x : ℝ => ∫ w in B, Real.log ‖expPolar (t/2) (x/2)-w‖) =
      fun _ => (2*Real.pi)*((Real.exp (-(t/2))^2-1)/4) := by
    funext x
    have hz : expPolar (t/2) (x/2) ≠ 0 := by
      apply norm_pos_iff.mp
      exact (norm_expPolar _ _).symm ▸ Real.exp_pos _
    have hn : ‖expPolar (t/2) (x/2)‖ ≤ 1 := by
      rw [norm_expPolar,← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [disk_log_potential _ hz hn,norm_expPolar]
  have hL : HasDerivAt (fun x : ℝ => ∫ w in B, Real.log ‖expPolar (t/2) (x/2)-w‖)
      ((∫ w in B, logDerivative (z-w)) v) d := hl
  rw [hfun] at hL
  rw [← hL.deriv,deriv_const]


theorem polarStreamResidual_angular_missing_volume {G : ℝ → ℝ} (hG : Continuous G)
    (hsub : patch G ⊆ Metric.ball (0:ℂ) 1) (d t : ℝ) (ht : 0 ≤ t) :
    let z := expPolar (t/2) (d/2)
    fderiv ℝ (polarStreamResidual G) (d,t) (1,0) =
      -(2/Real.pi)*((∫ w in missingDisk G, logDerivative (z-w)) ((1/2:ℂ)*Complex.I*z)) := by
  intro z
  have hi := logDerivative_integrableOn_of_bounded
    (D := Metric.ball (0:ℂ) 1) measurableSet_ball Metric.isBounded_ball z
  have hd := integral_diff (f := fun w => logDerivative (z-w))
    (patch_isOpen hG).measurableSet hi hsub
  change (∫ w in missingDisk G, logDerivative (z-w)) =
    (∫ w in Metric.ball (0:ℂ) 1, logDerivative (z-w)) -
    (∫ w in patch G, logDerivative (z-w)) at hd
  rw [polarStreamResidual_angular_volume hG (Metric.isBounded_ball.subset hsub),hd,
    ContinuousLinearMap.sub_apply,disk_angular_gradient_zero d t ht,zero_sub]
  ring

#print axioms disk_angular_gradient_zero
#print axioms polarStreamResidual_angular_missing_volume
end VortexM2
