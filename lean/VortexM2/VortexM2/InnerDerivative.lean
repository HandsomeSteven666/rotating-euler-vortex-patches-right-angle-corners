import VortexM2.KernelDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

noncomputable def innerResidual (d s b t : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..b, Real.exp (-y)*kernelCorrected d t s y

set_option maxHeartbeats 350000 in
theorem innerResidual_height_deriv (d s b t : ℝ) (hb : 0 ≤ b)
    (h0 : Real.cos s < 1) (hm : Real.cos (s-d) < 1) (hp : Real.cos (s+d) < 1) :
    HasDerivAt (innerResidual d s b)
      (kernelW d t s 0 - Real.exp (-b)*kernelW d t s b - innerResidual d s b t) t := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) b)
  let F (t y : ℝ) := Real.exp (-y)*kernelCorrected d t s y
  let F' (t y : ℝ) := Real.exp (-y)*
    (2-kernelPairSlope d t s y-2*Real.exp (-t)*kernelU s y)
  have hne (t y : ℝ) : kernelDminus d t s y ≠ 0 := kernelN_ne_of_cos_lt hm (t-y)
  have hpe (t y : ℝ) : kernelDplus d t s y ≠ 0 := kernelN_ne_of_cos_lt hp (t-y)
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt h0))
  have hF (t : ℝ) : Continuous (F t) := by
    have hW : Continuous (fun y => kernelW d t s y) := continuous_iff_continuousAt.mpr fun y =>
      (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt h0 y) (hne t y) (hpe t y)).continuousAt
    exact (Real.continuous_exp.comp continuous_neg).mul (hW.sub (continuous_const.mul hU))
  have hF' : Continuous (Function.uncurry F') := by
    have hdiff : Continuous (fun p : ℝ × ℝ => p.1-p.2) := continuous_fst.sub continuous_snd
    have hsin := Real.continuous_sinh.comp hdiff
    have hcos := Real.continuous_cosh.comp hdiff
    have hpairs : Continuous (fun p : ℝ × ℝ => kernelPairSlope d p.1 s p.2) :=
      (hsin.div (hcos.sub continuous_const) (fun p => hne p.1 p.2)).add
        (hsin.div (hcos.sub continuous_const) (fun p => hpe p.1 p.2))
    exact ((Real.continuous_exp.comp continuous_neg).comp continuous_snd).mul
      ((continuous_const.sub hpairs).sub ((continuous_const.mul
        ((Real.continuous_exp.comp continuous_neg).comp continuous_fst)).mul (hU.comp continuous_snd)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_Icc (a := (0:ℝ)) (b := b))).bddAbove_image
    hF'.norm.continuousOn
  have hbdd : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball t 1, ‖F' x y‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) b) measurableSet_Ioc] with y hy
    intro x hx
    exact hC ⟨(x,y), ⟨Metric.ball_subset_closedBall hx, hy.1.le, hy.2⟩, rfl⟩
  have hder : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball t 1, HasDerivAt (fun q => F q y) (F' x y) x := by
    exact ae_of_all _ (fun y x _ => (corrected_deriv_target d x s y (hne x y) (hpe x y)).const_mul _)
  have hpair : Continuous (fun y : ℝ => (t,y)) :=
    (continuous_const : Continuous (fun _ : ℝ => t)).prodMk continuous_id
  have hmeas : Continuous (F' t) := by
    change Continuous ((Function.uncurry F') ∘ (fun y : ℝ => (t,y)))
    exact hF'.comp hpair
  have hint : Integrable (F t) μ :=
    ((hF t).intervalIntegrable (μ := volume) (0:ℝ) b).1
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := μ) (x₀ := t) (bound := fun _ => C) (ε := (1:ℝ)) (by norm_num) (Eventually.of_forall (fun x => (hF x).aestronglyMeasurable))
    hint hmeas.aestronglyMeasurable hbdd (integrable_const C) hder).2
  have hBal := corrected_inner_derivative_balance d t s b h0 hm hp
  rw [intervalIntegral.integral_of_le hb] at hBal
  change (∫ y, F' t y ∂μ) = _ at hBal
  rw [hBal] at h
  have heq : innerResidual d s b = fun q => ∫ y, F q y ∂μ := by
    funext q
    rw [innerResidual, intervalIntegral.integral_of_le hb]
  rw [← heq] at h
  have htgt : (∫ y in (0:ℝ)..b, Real.exp (-y)*kernelCorrected d t s y) =
      innerResidual d s b t := rfl
  simpa only [htgt] using h

end VortexM2
#print axioms VortexM2.innerResidual_height_deriv
