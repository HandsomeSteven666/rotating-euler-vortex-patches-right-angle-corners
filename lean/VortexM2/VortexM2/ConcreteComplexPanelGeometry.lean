import VortexM2.ActualComplexProfileBounds
import Mathlib.Analysis.Complex.Liouville

open Set MeasureTheory Metric
namespace VortexM2

theorem complexProfile_analytic_near_regular {x : ℝ} {z : ℂ}
    (hx : x∈Icc (1:ℝ) 2) (hz : ‖z-(x:ℂ)‖≤1/16) :
    AnalyticAt ℂ complexNewCenter z := by
  let U := complexCenterArg z
  let V := complexCenterArg (x:ℂ)
  have hV := centerArg_regular_bounds hx
  have hVe : V=(centerArg x:ℂ) := complexCenterArg_real x
  have hdiff : ‖U-V‖≤1/16 := (complexCenterArg_regular_close hx hz).trans hz
  have hUr : 0<U.re := by
    have h := Complex.abs_re_le_norm (U-V)
    rw [Complex.sub_re] at h
    have hv : (1/2:ℝ)≤V.re := by rw [hVe,Complex.ofReal_re]; exact hV.1
    linarith [h.trans hdiff,neg_abs_le (U.re-V.re),hv]
  have hUn : ‖U‖≤1 := by
    have hn := norm_add_le (U-V) V
    rw [sub_add_cancel] at hn
    have hvnorm : ‖V‖≤9/10 := by
      rw [hVe,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hV.1])]
      exact hV.2
    linarith [hdiff,hvnorm]
  have hlog := Real.log_nonpos (norm_nonneg U) hUn
  apply complexNewCenter_analyticAt_ofRegular (Complex.mem_slitPlane_iff.mpr (Or.inl hUr))
  intro he
  change (1:ℂ)-Complex.log U=0 at he
  have hre := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.one_re,Complex.zero_re,Complex.log_re] at hre
  linarith

theorem concretePanel_profile_deriv {z : ℂ} (hz : z∈closedBall (3/2:ℂ) (1/16384)) :
    ‖deriv complexNewCenter z‖≤400 := by
  let G := fun w => complexNewCenter w-complexNewCenter (3/2:ℂ)
  have hM : (3/2:ℝ)∈Icc (1:ℝ) 2 := by norm_num
  have hdist (w : ℂ) (hw : w∈closedBall z (1/16384)) : ‖w-(3/2:ℂ)‖≤1/8192 := by
    have h := dist_triangle w z (3/2:ℂ)
    rw [←dist_eq_norm]
    exact h.trans (by linarith [mem_closedBall.mp hw,mem_closedBall.mp hz])
  have ha (w : ℂ) (hw : w∈closedBall z (1/16384)) : AnalyticAt ℂ G w := by
    have hw' : ‖w-((3/2:ℝ):ℂ)‖≤1/16 := by
      push_cast
      exact (hdist w hw).trans (by norm_num)
    exact (complexProfile_analytic_near_regular hM hw').sub analyticAt_const
  have hdiff : DiffContOnCl ℂ G (ball z (1/16384)) := by
    apply DiffContOnCl.mk
    · intro w hw
      exact (ha w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
    · rw [closure_ball z (by norm_num : (1/16384:ℝ)≠0)]
      intro w hw
      exact (ha w hw).continuousAt.continuousWithinAt
  have hCircle (w : ℂ) (hw : w∈sphere z (1/16384)) : ‖G w‖≤200/8192 := by
    have hd := hdist w (sphere_subset_closedBall hw)
    have h := complexProfile_regular_close hM (by
      push_cast
      exact hd.trans (by norm_num : (1/8192:ℝ)≤1/5000))
    have ht : ‖G w‖≤200*‖w-(3/2:ℂ)‖ := by
      dsimp only [G]
      push_cast at h
      exact h
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/16384) hdiff hCircle
  have hd : deriv G z=deriv complexNewCenter z := by
    unfold G
    exact ((complexProfile_analytic_near_regular hM (by
      push_cast
      exact (hdist z (mem_closedBall_self (by norm_num))).trans (by norm_num : (1/8192:ℝ)≤1/16)
      )).differentiableAt.hasDerivAt.sub_const _).deriv
  norm_num at h
  simpa only [hd] using h

#print axioms concretePanel_profile_deriv
end VortexM2
