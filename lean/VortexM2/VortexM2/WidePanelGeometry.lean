import VortexM2.WideComplexProfile
import VortexM2.ConcreteComplexPanelGeometry

open Set MeasureTheory Metric
namespace VortexM2

theorem widePanel_profile_deriv {m : ℝ} (hM : m∈Icc (1:ℝ) 2) {z : ℂ}
    (hz : z∈closedBall (m:ℂ) (1/1536)) :
    ‖deriv complexNewCenter z‖≤520 := by
  let G := fun w => complexNewCenter w-complexNewCenter (m:ℂ)
  have hdist (w : ℂ) (hw : w∈closedBall z (1/1536)) : ‖w-(m:ℂ)‖≤1/768 := by
    have h := dist_triangle w z (m:ℂ)
    rw [←dist_eq_norm]
    exact h.trans (by linarith [mem_closedBall.mp hw,mem_closedBall.mp hz])
  have ha (w : ℂ) (hw : w∈closedBall z (1/1536)) : AnalyticAt ℂ G w := by
    have hw' : ‖w-(m:ℂ)‖≤1/16 := by
      exact (hdist w hw).trans (by norm_num)
    exact (complexProfile_analytic_near_regular hM hw').sub analyticAt_const
  have hdiff : DiffContOnCl ℂ G (ball z (1/1536)) := by
    apply DiffContOnCl.mk
    · intro w hw
      exact (ha w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
    · rw [closure_ball z (by norm_num : (1/1536:ℝ)≠0)]
      intro w hw
      exact (ha w hw).continuousAt.continuousWithinAt
  have hCircle (w : ℂ) (hw : w∈sphere z (1/1536)) : ‖G w‖≤260/768 := by
    have hd := hdist w (sphere_subset_closedBall hw)
    have h := complexProfile_wide_close hM (by
      exact hd.trans (by norm_num : (1/768:ℝ)≤1/512))
    have ht : ‖G w‖≤260*‖w-(m:ℂ)‖ := by
      dsimp only [G]
      exact h
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/1536) hdiff hCircle
  have hd : deriv G z=deriv complexNewCenter z := by
    unfold G
    exact ((complexProfile_analytic_near_regular hM (by
      exact (hdist z (mem_closedBall_self (by norm_num))).trans (by norm_num : (1/768:ℝ)≤1/16)
      )).differentiableAt.hasDerivAt.sub_const _).deriv
  norm_num at h
  simpa only [hd] using h


#print axioms widePanel_profile_deriv
end VortexM2
