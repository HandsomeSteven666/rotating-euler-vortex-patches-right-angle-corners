import VortexM2.PatchLogDifferentiable
import VortexM2.PatchBoundaryStream
import VortexM2.PatchStreamGradientBiot

open Set MeasureTheory
namespace VortexM2

noncomputable def correctedPatchDerivative (G : ℝ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (1/(2*Real.pi)) • (∫ w in patch G, logDerivative (z-w)) -
    angularVelocity G • streamDotCLM z

theorem correctedPatchStream_hasFDerivAt {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patch G)) (z : ℂ) :
    HasFDerivAt (correctedPatchStream G) (correctedPatchDerivative G z) z := by
  have hp := (patchLog_hasFDerivAt (patch_isOpen hG).measurableSet hB z).const_mul
    (1/(2*Real.pi))
  have hk := (hasFDerivAt_complex_norm_sq z).const_mul (angularVelocity G/2)
  have H := hp.sub hk
  convert H using 1
  · funext w
    unfold correctedPatchStream patchStream
    ring
  · ext w
    simp only [correctedPatchDerivative, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, streamDotCLM_apply]
    ring

theorem correctedPatchDerivative_eval {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patch G)) (z h : ℂ) :
    correctedPatchDerivative G z h =
      perpPairCLM h (velocity (patch G) (angularVelocity G) 0 z -
        (angularVelocity G : ℂ)*Complex.I*z) := by
  unfold correctedPatchDerivative
  rw [ContinuousLinearMap.sub_apply,
    patchGradient_eval_biot (patch_isOpen hG).measurableSet hB (angularVelocity G)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, streamDotCLM_apply, map_sub,
    perpPairCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  ring

#print axioms correctedPatchStream_hasFDerivAt
#print axioms correctedPatchDerivative_eval
end VortexM2
