import VortexM2.ActualResidualTraceBridge
import VortexM2.ExactLeaves

namespace VortexM2
open Set Filter
open scoped Topology

theorem centerA_deriv (d : ℝ) : HasDerivAt centerA (1-d/Real.pi) d := by
  have h := (hasDerivAt_id d).mul ((hasDerivAt_const d (1:ℝ)).sub ((hasDerivAt_id d).div_const (2*Real.pi)))
  convert h using 1
  simp only [id,one_mul,zero_sub]
  field_simp [Real.pi_ne_zero]
  ring

theorem centerZ_deriv {d : ℝ} (hd : 0 < d) (hdπ : d ≤ Real.pi) :
    HasDerivAt centerZ ((1-d/Real.pi)/centerA d * centerZ d^2) d := by
  have hA := centerA_deriv d
  have hAp : 0 < centerA d := by
    unfold centerA
    have hp : 0 < 2*Real.pi := by positivity
    have h : d / (2*Real.pi) < 1 := (div_lt_iff₀ hp).2 (by linarith [Real.pi_pos])
    exact mul_pos hd (sub_pos.mpr h)
  have hArg : HasDerivAt centerArg (2*(1-d/Real.pi)/Real.pi) d :=
    (hA.const_mul 2).div_const _
  have hpositive : 0 < centerArg d := by unfold centerArg; positivity
  have hden : 0 < 1-Real.log (centerArg d) := by
    have h := centerZ_range hd hdπ
    have he : centerZ d = (1-Real.log (centerArg d))⁻¹ := by simp [centerZ,hd.ne']
    rw [he] at h
    exact inv_pos.mp h.1
  have hlog := hArg.log hpositive.ne'
  have hh := ((hasDerivAt_const d (1:ℝ)).sub hlog).inv hden.ne'
  have hEq : centerZ =ᶠ[𝓝 d] (fun s => (1-Real.log (centerArg s))⁻¹) := by
    filter_upwards [eventually_gt_nhds hd] with s hs
    simp [centerZ,hs.ne']
  have hZ := hh.congr_of_eventuallyEq hEq
  have hRatio : 2*(1-d/Real.pi)/Real.pi/centerArg d = (1-d/Real.pi)/centerA d := by
    unfold centerArg
    field_simp [hAp.ne',Real.pi_ne_zero]
    ring
  rw [hRatio] at hZ
  convert hZ using 1
  simp only [centerZ,hd.ne',if_false,zero_sub,neg_neg,div_eq_mul_inv,inv_pow]

theorem candidateProfile_deriv_of_polynomial
    {c : List ℚ} {d P' : ℝ} (hd : 0 < d) (hdπ : d ≤ Real.pi)
    (hP : HasDerivAt (centerPolynomial c) P' (centerZ d)) :
    HasDerivAt (candidateProfile c)
      ((1-d/Real.pi)*(1-centerZ d*centerPolynomial c (centerZ d)-
        centerZ d^2*(centerPolynomial c (centerZ d)+centerZ d*P'))) d := by
  have hZ := centerZ_deriv hd hdπ
  have hA := centerA_deriv d
  have hAp : 0 < centerA d := by
    unfold centerA
    have hp : 0 < 2*Real.pi := by positivity
    have h : d / (2*Real.pi) < 1 := (div_lt_iff₀ hp).2 (by linarith [Real.pi_pos])
    exact mul_pos hd (sub_pos.mpr h)
  have H := hA.mul ((hasDerivAt_const d (1:ℝ)).sub (hZ.mul (hP.comp d hZ)))
  convert H using 1
  simp only [Function.comp_apply,zero_sub]
  field_simp [hAp.ne']
  ring

#print axioms centerZ_deriv
#print axioms candidateProfile_deriv_of_polynomial
end VortexM2
