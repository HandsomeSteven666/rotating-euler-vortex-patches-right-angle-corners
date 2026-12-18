import VortexM2.MaskAngle

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Metric BoundaryLog

theorem derivative {f : ℂ → ℂ} (hs : s ∈ Ioc 0 Real.pi)
    (hc : ∀ W, Atlas.Region s W → AnalyticAt ℂ f W ∧ ‖f W‖ ≤ 2^42)
    (hz : Z ∈ closedBall (s:ℂ) (s/256)) : ‖deriv f Z‖ ≤ 2^42/(s/256) := by
  have hp := hs.1
  have hv (W : ℂ) (hw : W ∈ closedBall Z (s/256)) : Atlas.Region s W := by
    have hb : ‖W-s‖ ≤ s/128 := by
      rw [← dist_eq_norm]
      exact (dist_triangle W Z (s:ℂ)).trans
        ((add_le_add (mem_closedBall.mp hw) (mem_closedBall.mp hz)).trans_eq (by ring))
    exact ⟨hs,hb.trans (by linarith only [hp]),Or.inr hb⟩
  have hd : DiffContOnCl ℂ f (ball Z (s/256)) := by
    apply DiffContOnCl.mk
    · intro w hw
      exact (hc w (hv _ (ball_subset_closedBall hw))).1.differentiableAt.differentiableWithinAt
    · rw [closure_ball Z (by positivity : s/256 ≠ 0)]
      intro w hw
      exact (hc w (hv _ hw)).1.continuousAt.continuousWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
    (fun w hw => (hc w (hv _ (sphere_subset_closedBall hw))).2)

theorem Near.variation (hh : Near s h) {f : ℂ → ℂ}
    (hc : ∀ W, Atlas.Region s W → AnalyticAt ℂ f W ∧ ‖f W‖ ≤ 2^42) :
    ‖f (s:ℂ)-f (h:ℂ)‖ ≤ 1/2^96 := by
  have hs := hh.domain.1
  let D := closedBall (s:ℂ) (s/256)
  have hd (W : ℂ) (hw : W ∈ D) : HasDerivWithinAt f (deriv f W) D W := by
    have hv : ‖W-s‖ ≤ s/256 := by rw [← dist_eq_norm];exact mem_closedBall.mp hw
    exact (hc W ⟨hh.domain,hv.trans (by linarith only [hs]),
      Or.inr (hv.trans (by linarith only [hs]))⟩).1.differentiableAt.hasDerivAt.hasDerivWithinAt
  have he : ‖(s:ℂ)-h‖ ≤ s/2^146 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh.le)]
    exact hh.gap
  have hm : (h:ℂ) ∈ D := by
    rw [show D = closedBall (s:ℂ) (s/256) from rfl,mem_closedBall,dist_comm,dist_eq_norm]
    linarith only [he,hs]
  have hl := (convex_closedBall (s:ℂ) (s/256)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ => derivative hh.domain hc) hm (mem_closedBall_self (by positivity))
  exact hl.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp;ring))

end
end VortexM2.Mask
