import VortexM2.StreamPotentialIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

open MeasureTheory
namespace VortexM2
set_option maxHeartbeats 750000

noncomputable def streamDotCLM (z : ℂ) : ℂ →L[ℝ] ℝ :=
  z.re • Complex.reCLM + z.im • Complex.imCLM

theorem streamDotCLM_apply (z w : ℂ) :
    streamDotCLM z w = z.re*w.re + z.im*w.im := rfl

theorem streamDotCLM_norm_le (z : ℂ) : ‖streamDotCLM z‖ ≤ ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  rw [streamDotCLM_apply, Real.norm_eq_abs,
    show z.re*w.re + z.im*w.im = ((starRingEnd ℂ) z * w).re by
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring]
  calc
    _ ≤ ‖(starRingEnd ℂ) z * w‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]

theorem hasFDerivAt_complex_norm_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ => ‖w‖^2) ((2 : ℝ) • streamDotCLM z) z := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have h := (hr.mul hr).add (hi.mul hi)
  convert h using 1
  · funext w
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  · ext w
    simp only [streamDotCLM_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

noncomputable def regularizedLog (ε : ℝ) (z : ℂ) : ℝ :=
  (1/2)*Real.log (‖z‖^2+ε^2)

noncomputable def regularizedLogDerivative (ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (‖z‖^2+ε^2)⁻¹ • streamDotCLM z

theorem regularizedLog_hasFDerivAt {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    HasFDerivAt (regularizedLog ε) (regularizedLogDerivative ε z) z := by
  have hpos : 0 < ‖z‖^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos he 2)
  have h := ((hasFDerivAt_complex_norm_sq z).add_const (ε^2)).log hpos.ne'
  have H := h.const_mul (1/2 : ℝ)
  convert H using 1
  ext w
  simp only [regularizedLogDerivative, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem regularizedLogDerivative_norm_le {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    ‖regularizedLogDerivative ε z‖ ≤ (2*ε)⁻¹ := by
  have hpos : 0 < ‖z‖^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos he 2)
  have hA : ‖regularizedLogDerivative ε z‖ ≤ (‖z‖^2+ε^2)⁻¹*‖streamDotCLM z‖ := by
    unfold regularizedLogDerivative
    refine (norm_smul_le ((‖z‖^2+ε^2)⁻¹) (streamDotCLM z)).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hpos.le)]
  refine hA.trans ((mul_le_mul_of_nonneg_left (streamDotCLM_norm_le z)
    (inv_nonneg.2 hpos.le)).trans ?_)
  have hq : ‖z‖*(2*ε) ≤ ‖z‖^2+ε^2 := by
    nlinarith [sq_nonneg (‖z‖-ε)]
  calc
    (‖z‖^2+ε^2)⁻¹ * ‖z‖ = ‖z‖/(‖z‖^2+ε^2) := by ring
    _ ≤ 1/(2*ε) := (div_le_div_iff₀ hpos (mul_pos (by norm_num : (0:ℝ)<2) he)).2 (by simpa using hq)
    _ = _ := one_div _

#print axioms regularizedLog_hasFDerivAt
#print axioms regularizedLogDerivative_norm_le
end VortexM2
