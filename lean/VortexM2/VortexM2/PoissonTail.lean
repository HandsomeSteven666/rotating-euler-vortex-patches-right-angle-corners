import VortexM2.ImageColumn
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-! Convexity of the angular tail of the logarithm. The Poisson masses
have equal totals and cross only once as the angle increases. -/
open Set MeasureTheory Filter
namespace VortexM2.Reflected
noncomputable section

def mass (v s : ℝ) := Real.sinh v / kernelN s v
def L (r v : ℝ) := ∫ s in r..Real.pi, Real.log (kernelN s v)
variable {r v u t y : ℝ}

theorem mass_cont (hv : 0 < v) : Continuous (mass v) :=
  continuous_const.div (continuous_const.sub Real.continuous_cos)
    (fun s => (kernelN_angle_pos hv.ne' s).ne')

theorem mass_cmp {x : ℝ} (ht : 0 < t) (hu : 0 < u) :
    mass t x ≤ mass u x ↔
    (Real.sinh u-Real.sinh t)*Real.cos x ≤ Real.sinh u*Real.cosh t-Real.sinh t*Real.cosh u := by
  rw [mass,mass,div_le_div_iff₀ (kernelN_angle_pos ht.ne' _) (kernelN_angle_pos hu.ne' _)]
  unfold kernelN
  constructor <;> intro h <;> linarith

theorem mass_mono (hr : r ∈ Icc 0 Real.pi) (ht : 0 < t) (htu : t ≤ u) :
    (∫ s in r..Real.pi, mass t s) ≤ ∫ s in r..Real.pi, mass u s := by
  have hu := ht.trans_le htu
  have hh := sub_nonneg.mpr (Real.sinh_le_sinh.mpr htu)
  have hf (z : ℝ) (hz : 0 < z) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((mass_cont hz).intervalIntegrable (μ := volume) 0 r)
      ((mass_cont hz).intervalIntegrable r Real.pi)
  have he (z : ℝ) (hz : 0 < z) : (∫ s in (0:ℝ)..Real.pi, mass z s) = Real.pi :=
    poisson_half_mean hz
  rcases le_total (mass t r) (mass u r) with h|h
  · apply intervalIntegral.integral_mono_on hr.2 ((mass_cont ht).intervalIntegrable _ _)
      ((mass_cont hu).intervalIntegrable _ _)
    intro s hs
    exact (mass_cmp ht hu).mpr ((mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi hr.1 hs.2 hs.1) hh).trans ((mass_cmp ht hu).mp h))
  have hp : (∫ s in (0:ℝ)..r, mass u s) ≤ ∫ s in (0:ℝ)..r, mass t s := by
    apply intervalIntegral.integral_mono_on hr.1 ((mass_cont hu).intervalIntegrable _ _)
      ((mass_cont ht).intervalIntegrable _ _)
    intro s hs
    apply (mass_cmp hu ht).mpr
    have hc := mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi hs.1 hr.2 hs.2) hh
    linarith only [hc,(mass_cmp hu ht).mp h]
  linarith only [hp,hf t ht,hf u hu,he t ht,he u hu]

theorem dL (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) :
    HasDerivAt (L r) (∫ s in r..Real.pi, mass v s) v := by
  let ν := (volume : Measure ℝ).restrict (Ioc r Real.pi)
  let F (z s : ℝ) := Real.log (kernelN s z)
  have hpos (z : ℝ) (hz : z ∈ Metric.ball v (v/2)) : 0 < z := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hz
    linarith [hz.1]
  have hcont : ContinuousOn (Function.uncurry mass)
      (Metric.closedBall v (v/2) ×ˢ Icc r Real.pi) := by
    apply (Real.continuous_sinh.comp continuous_fst).continuousOn.div
      ((Real.continuous_cosh.comp continuous_fst).sub (Real.continuous_cos.comp continuous_snd)).continuousOn
    intro p hp
    have hy := hp.1
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hy
    exact (kernelN_angle_pos (show p.1 ≠ 0 by linarith [hy.1]) p.2).ne'
  obtain ⟨C,hC⟩ := ((isCompact_closedBall v (v/2)).prod
    (isCompact_Icc (a := r) (b := Real.pi))).bddAbove_image hcont.norm
  have hb : ∀ᵐ s ∂ν, ∀ z ∈ Metric.ball v (v/2), ‖mass z s‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc r Real.pi) measurableSet_Ioc] with s hs
    exact fun z hz => hC ⟨(z,s),⟨Metric.ball_subset_closedBall hz,hs.1.le,hs.2⟩,rfl⟩
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := mass)
    (μ := ν) (x₀ := v) (bound := fun _ => C) (ε := v/2) (half_pos hv)
    (by filter_upwards [Metric.ball_mem_nhds v (half_pos hv)] with z hz
        exact (log_kernelN_continuous (hpos z hz).ne').aestronglyMeasurable)
    ((log_kernelN_continuous hv.ne').intervalIntegrable _ _).1 (mass_cont hv).aestronglyMeasurable hb
    (integrable_const C) (ae_of_all _ (fun s z hz =>
      ((Real.hasDerivAt_cosh z).sub_const (Real.cos s)).log (kernelN_angle_pos (hpos z hz).ne' s).ne'))).2
  unfold L
  simp only [intervalIntegral.integral_of_le hr.2]
  exact h

theorem secant (hr : r ∈ Icc 0 Real.pi) (hy : 0 < y) (ht : 0 < t) (htu : t ≤ u) :
    (L r (t+y)-L r y)/t ≤ (L r (u+y)-L r y)/u := by
  have hc : ConvexOn ℝ (Ioi 0) (L r) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
      (fun _ hx => (dL hr hx).continuousAt.continuousWithinAt)
      (fun _ hx => (dL hr (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro a ha b hb hab
    rw [(dL hr (interior_subset ha)).deriv,(dL hr (interior_subset hb)).deriv]
    exact mass_mono hr (interior_subset ha) hab
  have hh := hc.secant_mono (a := y) (x := t+y) (y := u+y) hy
    (show 0 < t+y by linarith) (show 0 < u+y by linarith)
    (by linarith) (by linarith) (by linarith)
  simpa only [add_sub_cancel_right] using hh

#print axioms secant
end
end VortexM2.Reflected
