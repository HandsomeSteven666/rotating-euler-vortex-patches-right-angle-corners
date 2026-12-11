import VortexM2.SourceDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

private theorem continuous_unit_integral {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ContinuousAt (fun q : ℝ => ∫ u in (0:ℝ)..1, F (q,u)) 0 := by
  have hκ : IsCompact (Metric.closedBall (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hκ.bddAbove_image hF.norm.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (bound := fun _ => C)
    (Eventually.of_forall (fun q => (hF.comp
      ((continuous_const : Continuous (fun _ : ℝ => q)).prodMk continuous_id)).aestronglyMeasurable))
    ?_ (continuous_const.intervalIntegrable _ _) ?_
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with q hq
    exact ae_of_all _ (fun u hu => hC ⟨(q,u),
      ⟨Metric.ball_subset_closedBall hq, by rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hu; exact ⟨hu.1.le,hu.2⟩⟩, rfl⟩)
  · exact ae_of_all _ (fun u _ => (hF.comp (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : ℝ => u)))).continuousAt)

private theorem hasDerivAt_linear_times_continuous {F : ℝ → ℝ} (hF : ContinuousAt F 0) (v : ℝ) :
    HasDerivAt (fun q => (q*v)*F q) (v*F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((tendsto_const_nhds.mul (hF.tendsto.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hne : q ≠ 0 := hq
  simp [hne, mul_assoc]

set_option maxHeartbeats 400000 in
theorem innerResidual_joint_directional (d s b t a v : ℝ) (hb : 0 ≤ b)
    (h0 : Real.cos s < 1) (hm : Real.cos (s-d) < 1) (hp : Real.cos (s+d) < 1) :
    HasDerivAt (fun q : ℝ => innerResidual d s (b+q*v) (t+q*a))
      ((kernelW d t s 0 - Real.exp (-b)*kernelW d t s b - innerResidual d s b t)*a +
        v*(Real.exp (-b)*kernelCorrected d t s b)) 0 := by
  let J (t y : ℝ) := Real.exp (-y)*kernelCorrected d t s y
  let K (q : ℝ) := ∫ u in (0:ℝ)..1, J (t+q*a) (b+q*v*u)
  have hJ : Continuous (Function.uncurry J) := by
    have hN : Continuous (fun p : ℝ × ℝ => kernelN s p.2) :=
      (Real.continuous_cosh.comp continuous_snd).sub continuous_const
    have hU : Continuous (fun p : ℝ × ℝ => kernelU s p.2) :=
      continuous_const.add ((Real.continuous_sinh.comp continuous_snd).div hN
        (fun p => kernelN_ne_of_cos_lt h0 p.2))
    have hc : Continuous (fun p : ℝ × ℝ => Real.cosh (p.1-p.2)) :=
      Real.continuous_cosh.comp (continuous_fst.sub continuous_snd)
    have hM : Continuous (fun p : ℝ × ℝ => kernelDminus d p.1 s p.2) := hc.sub continuous_const
    have hP : Continuous (fun p : ℝ × ℝ => kernelDplus d p.1 s p.2) := hc.sub continuous_const
    have hW : Continuous (fun p : ℝ × ℝ => kernelW d p.1 s p.2) :=
      (((continuous_const.mul continuous_fst).add (continuous_const.mul
        (hN.log (fun p => kernelN_ne_of_cos_lt h0 p.2)))).sub
        (hM.log (fun p => kernelN_ne_of_cos_lt hm (p.1-p.2)))).sub
        (hP.log (fun p => kernelN_ne_of_cos_lt hp (p.1-p.2)))
    have hC : Continuous correctionH := continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    exact ((Real.continuous_exp.comp continuous_neg).comp continuous_snd).mul
      (hW.sub ((continuous_const.mul (hC.comp continuous_fst)).mul hU))
  have hpath : Continuous (fun p : ℝ × ℝ => (t+p.1*a, b+p.1*v*p.2)) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).prodMk
      (continuous_const.add ((continuous_fst.mul continuous_const).mul continuous_snd))
  have hK : ContinuousAt K 0 := continuous_unit_integral (hJ.comp hpath)
  have hK0 : K 0 = J t b := by simp [K, intervalIntegral.integral_const]
  have h1base := innerResidual_height_deriv d s b t hb h0 hm hp
  have h1eq : t+(0:ℝ)*a=t := by ring
  have h1at : HasDerivAt (innerResidual d s b)
      (kernelW d t s 0 - Real.exp (-b)*kernelW d t s b - innerResidual d s b t) (t+0*a) := by
    simpa only [h1eq] using h1base
  have h1 := h1at.comp 0
    (show HasDerivAt (fun q : ℝ => t+q*a) a 0 from by
      simpa only [id, one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const a).const_add t))
  have h2 := hasDerivAt_linear_times_continuous hK v
  rw [hK0] at h2
  have he (q : ℝ) : innerResidual d s (b+q*v) (t+q*a) =
      innerResidual d s b (t+q*a)+(q*v)*K q := by
    have hpair : Continuous (fun x : ℝ => (t+q*a,x)) :=
      (continuous_const : Continuous (fun _ : ℝ => t+q*a)).prodMk continuous_id
    have hcont : Continuous (J (t+q*a)) := by
      change Continuous ((Function.uncurry J) ∘ (fun x : ℝ => (t+q*a,x)))
      exact hJ.comp hpair
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 b) (hcont.intervalIntegrable (μ := volume) b (b+q*v))
    have hk := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := (1:ℝ))
      (f := J (t+q*a)) (q*v) b
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hk
    change innerResidual d s (b+q*v) (t+q*a) =
      (∫ y in (0:ℝ)..b, J (t+q*a) y)+(q*v)*K q
    change (q*v)*K q = _ at hk
    rw [hk, hh]
    rfl
  rw [show (fun q : ℝ => innerResidual d s (b+q*v) (t+q*a)) =
      (fun q => innerResidual d s b (t+q*a)+(q*v)*K q) from funext he]
  exact h1.add h2

end VortexM2
#print axioms VortexM2.innerResidual_joint_directional
