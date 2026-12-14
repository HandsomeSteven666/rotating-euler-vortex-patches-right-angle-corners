import VortexM2.MfoldFlux
import VortexM2.JointDerivative
import VortexM2.BoundaryBalance
import VortexM2.PeriodicLogDecomp

/-! The exact vertical identity and moving upper limit on a regular source column.
This generalizes the unit-weight calculation of InnerDerivative and JointDerivative. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Sector
noncomputable section

def K (m : ℕ) (d t s y : ℝ) := kernelW d t s y - 2 * height m t * kernelU s y
def inner (m : ℕ) (d s b t : ℝ) :=
  ∫ y in (0:ℝ)..b, weight m y * K m d t s y

variable {m : ℕ}

theorem dh (hm : 1 ≤ m) (x : ℝ) : HasDerivAt (height m) (weight m x) x := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  convert (((hasDerivAt_id' x).const_mul (-(2/(m:ℝ)))).exp.const_sub (1:ℝ)).div_const (2/(m:ℝ)) using 1
  unfold weight
  field_simp

theorem dw (m : ℕ) (x : ℝ) : HasDerivAt (weight m) (-(2/(m:ℝ))*weight m x) x := by
  convert ((hasDerivAt_id' x).const_mul (-(2/(m:ℝ)))).exp using 1
  unfold weight
  ring

theorem dk (hm : 1 ≤ m) (d t s y : ℝ)
    (hn : kernelDminus d t s y ≠ 0) (hp : kernelDplus d t s y ≠ 0) :
    HasDerivAt (fun q => K m d q s y)
      (2-kernelPairSlope d t s y-2*weight m t*kernelU s y) t :=
  (kernelW_deriv_target d t s y hn hp).sub
    (((dh hm t).const_mul (2:ℝ)).mul_const (kernelU s y))

theorem balance (hm : 1 ≤ m) (d t s b : ℝ)
    (h0 : Real.cos s < 1) (hn : Real.cos (s-d) < 1) (hp : Real.cos (s+d) < 1) :
    (∫ y in (0:ℝ)..b, weight m y *
      (2-kernelPairSlope d t s y-2*weight m t*kernelU s y)) =
      kernelW d t s 0 - weight m b*kernelW d t s b -
      (2/(m:ℝ)) * inner m d s b t := by
  let A (y : ℝ) := 2-kernelPairSlope d t s y-2*weight m t*kernelU s y
  have hN (y : ℝ) : kernelN s y ≠ 0 := kernelN_ne_of_cos_lt h0 y
  have hM (y : ℝ) : kernelDminus d t s y ≠ 0 := kernelN_ne_of_cos_lt hn (t-y)
  have hP (y : ℝ) : kernelDplus d t s y ≠ 0 := kernelN_ne_of_cos_lt hp (t-y)
  have hU : Continuous (kernelU s) := continuous_const.add
    (Real.continuous_sinh.div (Real.continuous_cosh.sub continuous_const) hN)
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (hN y) (hM y) (hP y)).continuousAt
  have hK : Continuous (K m d t s) := hW.sub (continuous_const.mul hU)
  have hs : Continuous (fun y => kernelPairSlope d t s y) := by
    have hh : Continuous (fun y : ℝ => t-y) := continuous_const.sub continuous_id
    have hsi := Real.continuous_sinh.comp hh
    have hc := Real.continuous_cosh.comp hh
    exact (hsi.div (hc.sub continuous_const) hM).add (hsi.div (hc.sub continuous_const) hP)
  have hA : Continuous A := (continuous_const.sub hs).sub (continuous_const.mul hU)
  have hw := weight_cont m
  have ht : (2/(m:ℝ))*height m t = 1 - weight m t := by
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    exact mul_div_cancel₀ _ (by positivity)
  have hd (y : ℝ) : HasDerivAt (fun q => weight m q * kernelW d t s q)
      (-(weight m y*A y + (2/(m:ℝ))*(weight m y*K m d t s y))) y := by
    convert (dw m y).mul (kernelW_deriv_source d t s y (hN y) (hM y) (hP y)) using 1
    simp only [A,K,kernelU]
    linear_combination 2 * weight m y * (1 + Real.sinh y / kernelN s y) * ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (((hw.mul hA).add (continuous_const.mul (hw.mul hK))).neg.intervalIntegrable (μ := volume) 0 b)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add
    ((hw.mul hA).intervalIntegrable (μ := volume) 0 b)
    ((continuous_const.mul (hw.mul hK)).intervalIntegrable (μ := volume) 0 b),
    intervalIntegral.integral_const_mul,show weight m 0 = 1 by simp [weight],one_mul] at h
  unfold inner
  dsimp only [A] at h
  linarith

set_option maxHeartbeats 350000 in
theorem inner_height (hmul : 1 ≤ m) (d s b t : ℝ) (hb : 0 ≤ b)
    (h0 : Real.cos s < 1) (hm : Real.cos (s-d) < 1) (hp : Real.cos (s+d) < 1) :
    HasDerivAt (inner m d s b)
      (kernelW d t s 0 - weight m b*kernelW d t s b - (2/(m:ℝ)) * inner m d s b t) t := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) b)
  let F (t y : ℝ) := weight m y*K m d t s y
  let F' (t y : ℝ) := weight m y*
    (2-kernelPairSlope d t s y-2*weight m t*kernelU s y)
  have hne (t y : ℝ) : kernelDminus d t s y ≠ 0 := kernelN_ne_of_cos_lt hm (t-y)
  have hpe (t y : ℝ) : kernelDplus d t s y ≠ 0 := kernelN_ne_of_cos_lt hp (t-y)
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt h0))
  have hF (t : ℝ) : Continuous (F t) := by
    have hW : Continuous (fun y => kernelW d t s y) := continuous_iff_continuousAt.mpr fun y =>
      (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt h0 y) (hne t y) (hpe t y)).continuousAt
    exact (weight_cont m).mul (hW.sub (continuous_const.mul hU))
  have hF' : Continuous (Function.uncurry F') := by
    have hdiff : Continuous (fun p : ℝ × ℝ => p.1-p.2) := continuous_fst.sub continuous_snd
    have hsin := Real.continuous_sinh.comp hdiff
    have hcos := Real.continuous_cosh.comp hdiff
    have hpairs : Continuous (fun p : ℝ × ℝ => kernelPairSlope d p.1 s p.2) :=
      (hsin.div (hcos.sub continuous_const) (fun p => hne p.1 p.2)).add
        (hsin.div (hcos.sub continuous_const) (fun p => hpe p.1 p.2))
    exact ((weight_cont m).comp continuous_snd).mul
      ((continuous_const.sub hpairs).sub ((continuous_const.mul
        ((weight_cont m).comp continuous_fst)).mul (hU.comp continuous_snd)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_Icc (a := (0:ℝ)) (b := b))).bddAbove_image
    hF'.norm.continuousOn
  have hbdd : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball t 1, ‖F' x y‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) b) measurableSet_Ioc] with y hy
    intro x hx
    exact hC ⟨(x,y), ⟨Metric.ball_subset_closedBall hx, hy.1.le, hy.2⟩, rfl⟩
  have hder : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball t 1, HasDerivAt (fun q => F q y) (F' x y) x := by
    exact ae_of_all _ (fun y x _ => (dk hmul d x s y (hne x y) (hpe x y)).const_mul _)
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
  have hBal := balance hmul d t s b h0 hm hp
  rw [intervalIntegral.integral_of_le hb] at hBal
  change (∫ y, F' t y ∂μ) = _ at hBal
  rw [hBal] at h
  have heq : inner m d s b = fun q => ∫ y, F q y ∂μ := by
    funext q
    rw [inner, intervalIntegral.integral_of_le hb]
  rw [← heq] at h
  exact h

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
theorem inner_joint (hmul : 1 ≤ m) (d s b t a v : ℝ) (hb : 0 ≤ b)
    (h0 : Real.cos s < 1) (hm : Real.cos (s-d) < 1) (hp : Real.cos (s+d) < 1) :
    HasDerivAt (fun q : ℝ => inner m d s (b+q*v) (t+q*a))
      ((kernelW d t s 0 - weight m b*kernelW d t s b - (2/(m:ℝ)) * inner m d s b t)*a +
        v*(weight m b*K m d t s b)) 0 := by
  let J (t y : ℝ) := weight m y*K m d t s y
  let R (q : ℝ) := ∫ u in (0:ℝ)..1, J (t+q*a) (b+q*v*u)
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
    have hC : Continuous (height m) := by unfold height; exact (continuous_const.sub (weight_cont m)).div_const _
    exact ((weight_cont m).comp continuous_snd).mul
      (hW.sub ((continuous_const.mul (hC.comp continuous_fst)).mul hU))
  have hpath : Continuous (fun p : ℝ × ℝ => (t+p.1*a, b+p.1*v*p.2)) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).prodMk
      (continuous_const.add ((continuous_fst.mul continuous_const).mul continuous_snd))
  have hK : ContinuousAt R 0 := continuous_unit_integral (hJ.comp hpath)
  have hK0 : R 0 = J t b := by simp [R, intervalIntegral.integral_const]
  have h1base := inner_height hmul d s b t hb h0 hm hp
  have h1eq : t+(0:ℝ)*a=t := by ring
  have h1at : HasDerivAt (inner m d s b)
      (kernelW d t s 0 - weight m b*kernelW d t s b - (2/(m:ℝ)) * inner m d s b t) (t+0*a) := by
    simpa only [h1eq] using h1base
  have h1 := h1at.comp 0
    (show HasDerivAt (fun q : ℝ => t+q*a) a 0 from by
      simpa only [id, one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const a).const_add t))
  have h2 := hasDerivAt_linear_times_continuous hK v
  rw [hK0] at h2
  have he (q : ℝ) : inner m d s (b+q*v) (t+q*a) =
      inner m d s b (t+q*a)+(q*v)*R q := by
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
    change inner m d s (b+q*v) (t+q*a) =
      (∫ y in (0:ℝ)..b, J (t+q*a) y)+(q*v)*R q
    change (q*v)*R q = _ at hk
    rw [hk, hh]
    rfl
  rw [show (fun q : ℝ => inner m d s (b+q*v) (t+q*a)) =
      (fun q => inner m d s b (t+q*a)+(q*v)*R q) from funext he]
  exact h1.add h2

#print axioms inner_joint
end
end VortexM2.Sector
