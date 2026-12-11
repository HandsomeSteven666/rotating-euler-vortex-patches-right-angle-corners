import VortexM2.StreamKernelGradientError
import VortexM2.WeakEulerMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory
namespace VortexM2

noncomputable def perpPairCLM (h : ℂ) : ℂ →L[ℝ] ℝ :=
  h.re • Complex.imCLM - h.im • Complex.reCLM

theorem perpPairCLM_apply (h v : ℂ) :
    perpPairCLM h v = v.im*h.re - v.re*h.im := by
  simp [perpPairCLM,mul_comm]

theorem logDerivative_eq_scaled_perp_biot (z h : ℂ) :
    logDerivative z h = (2*Real.pi)*perpPairCLM h (biotSavartKernel z) := by
  by_cases hz : ‖z‖=0
  · have hz0 : z=0 := norm_eq_zero.mp hz
    subst z
    simp [logDerivative,streamDotCLM,perpPairCLM,biotSavartKernel]
  have hpi : (2*Real.pi)≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  simp only [logDerivative, ContinuousLinearMap.smul_apply, smul_eq_mul, streamDotCLM_apply,
    perpPairCLM_apply, biotSavartKernel, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    zero_add]
  field_simp [hz,Real.pi_ne_zero]; ring

theorem patchGradient_eval_biot {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) (Ω : ℝ) (z h : ℂ) :
    ((1/(2*Real.pi)) • (∫ y in D, logDerivative (z-y))) h =
      perpPairCLM h (velocity D Ω 0 z) := by
  have hL := logDerivative_integrableOn_of_bounded hD hB z
  have hV := biotSavart_integrableOn_of_bounded hD hB z
  unfold velocity
  rw [rotatingSet_at_time_zero, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply hL, ← (perpPairCLM h).integral_comp_comm hV]
  simp_rw [logDerivative_eq_scaled_perp_biot]
  rw [integral_const_mul]
  field_simp [Real.pi_ne_zero]

#print axioms patchGradient_eval_biot
end VortexM2
