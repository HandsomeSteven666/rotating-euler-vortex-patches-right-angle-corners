import VortexM2.InitialTraceForcing
import VortexM2.RotatingTestChain

open MeasureTheory
namespace VortexM2

theorem polarStreamResidual_angular_gradient {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patch G)) (d t : ℝ) :
    fderiv ℝ (polarStreamResidual G) (d,t) (1,0) =
      4*correctedPatchDerivative G (expPolar (t/2) (d/2))
        ((1/2:ℂ)*Complex.I*expPolar (t/2) (d/2)) := by
  let z := expPolar (t/2) (d/2)
  have hpos : HasDerivAt (fun x : ℝ => expPolar (t/2) (x/2))
      ((1/2:ℂ)*Complex.I*z) d := by
    have h := ((polarUnit_hasDerivAt (d/2)).scomp d ((hasDerivAt_id d).div_const 2)).const_mul
      ((Real.exp (-(t/2)) : ℝ) : ℂ)
    convert h using 1
    simp only [z,expPolar,Complex.real_smul]
    push_cast
    ring
  have hS := (correctedPatchStream_hasFDerivAt hG hB z).comp_hasDerivAt d hpos
  have hS' := (hS.sub_const (correctedPatchStream G 1)).const_mul 4
  have hS'' : HasDerivAt (fun x : ℝ => polarStreamResidual G (x,t))
      (4*correctedPatchDerivative G z ((1/2:ℂ)*Complex.I*z)) d := by
    simpa only [polarStreamResidual, Function.comp_apply] using hS'
  have hF := ((polarStreamResidual_contDiff_one hG hB).differentiable (by norm_num) (d,t)).hasFDerivAt
  have hLine := (hasDerivAt_id d).prodMk (hasDerivAt_const (x:=d) t)
  have h := HasFDerivAt.comp_hasDerivAt d hF hLine
  rw [← hS''.deriv]
  exact h.deriv.symm


theorem polarStreamResidual_angular_volume {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patch G)) (d t : ℝ)
    :
    let z := expPolar (t/2) (d/2)

    fderiv ℝ (polarStreamResidual G) (d,t) (1,0) =
      (2/Real.pi)*((∫ w in patch G, logDerivative (z-w)) ((1/2:ℂ)*Complex.I*z)) := by
  intro z
  rw [polarStreamResidual_angular_gradient hG hB]
  change 4*correctedPatchDerivative G z ((1/2:ℂ)*Complex.I*z) = _
  have hskip : streamDotCLM z ((1/2:ℂ)*Complex.I*z) = 0 := by
    simp only [streamDotCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im]
    norm_num
    ring
  simp only [correctedPatchDerivative, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hskip, mul_zero, sub_zero]
  ring

#print axioms polarStreamResidual_angular_gradient
#print axioms polarStreamResidual_angular_volume
end VortexM2
