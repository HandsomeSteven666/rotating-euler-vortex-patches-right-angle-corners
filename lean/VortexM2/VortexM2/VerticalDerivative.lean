import VortexM2.VerticalMass

open Set MeasureTheory Filter Topology
namespace VortexM2.Vertical
open Reflected
noncomputable section
variable {r d v : ℝ}

theorem under {f g : ℝ → ℝ → ℝ} (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v)
    (hf : ∀ x, 0 < x → Continuous (f x))
    (hg : ContinuousOn (Function.uncurry g) (Ioi (0:ℝ) ×ˢ univ))
    (hd : ∀ x, 0 < x → ∀ s, HasDerivAt (fun z => f z s) (g x s) x) :
    HasDerivAt (fun z => ∫ s in r..Real.pi, f z s) (∫ s in r..Real.pi, g v s) v := by
  let ν := (volume : Measure ℝ).restrict (Ioc r Real.pi)
  have hpos (z : ℝ) (hz : z ∈ Metric.closedBall v (v/2)) : 0 < z := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hz
    linarith [hz.1]
  have hcont : ContinuousOn (Function.uncurry g)
      (Metric.closedBall v (v/2) ×ˢ Icc r Real.pi) :=
    hg.mono fun p hp => ⟨hpos _ hp.1,mem_univ _⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall v (v/2)).prod
    (isCompact_Icc (a := r) (b := Real.pi))).bddAbove_image hcont.norm
  have hb : ∀ᵐ s ∂ν, ∀ z ∈ Metric.ball v (v/2), ‖g z s‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc r Real.pi) measurableSet_Ioc] with s hs
    exact fun z hz => hC ⟨(z,s),⟨Metric.ball_subset_closedBall hz,hs.1.le,hs.2⟩,rfl⟩
  have hc : Continuous (g v) := hg.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hv,mem_univ _⟩)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (μ := ν) (x₀ := v) (bound := fun _ => C) (ε := v/2) (half_pos hv)
    (by filter_upwards [Metric.ball_mem_nhds v (half_pos hv)] with z hz
        exact (hf z (hpos z (Metric.ball_subset_closedBall hz))).aestronglyMeasurable)
    ((hf v hv).intervalIntegrable _ _).1 hc.aestronglyMeasurable hb
    (integrable_const C) (ae_of_all _ (fun s z hz => hd z (hpos z (Metric.ball_subset_closedBall hz)) s))).2
  simpa only [intervalIntegral.integral_of_le hr.2] using h

theorem dF (d : ℝ) (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) :
    HasDerivAt (F r d) (J r d v) v := by
  apply under (f := logs d) (g := pair d) hr hv (fun _ h => lc d h.ne')
  · have h (p : ℝ × ℝ → ℝ) (hp : Continuous p) :
        ContinuousOn (fun x : ℝ × ℝ => mass x.1 (p x)) (Ioi (0:ℝ) ×ˢ univ) :=
      (Real.continuous_sinh.comp continuous_fst).continuousOn.div
        ((Real.continuous_cosh.comp continuous_fst).sub (Real.continuous_cos.comp hp)).continuousOn
        (fun x hx => (kernelN_angle_pos (show 0 < x.1 from hx.1).ne' _).ne')
    exact (h (fun x => x.2-d) (continuous_snd.sub continuous_const)).add
      (h (fun x => x.2+d) (continuous_snd.add continuous_const))
  intro x hx s
  have h (a : ℝ) := ((Real.hasDerivAt_cosh x).sub_const (Real.cos a)).log
    (kernelN_angle_pos hx.ne' a).ne'
  exact (h (s-d)).add (h (s+d))

def B (r v : ℝ) := Real.sin r / kernelN r v
def tilt (d v s : ℝ) := B (s-d) v + B (s+d) v
def second (d v s : ℝ) := kernelUy (s-d) v + kernelUy (s+d) v

theorem dB (s : ℝ) (hv : 0 < v) :
    HasDerivAt (fun u => B u v) (-kernelUy s v) s := by
  have hc := (Real.hasDerivAt_cos s).const_sub (Real.cosh v)
  convert (Real.hasDerivAt_sin s).div hc (kernelN_angle_pos hv.ne' s).ne' using 1
  unfold kernelUy kernelN
  rw [← neg_div]
  congr 1
  linear_combination Real.sin_sq_add_cos_sq s

theorem second_cont (d : ℝ) : ContinuousOn (Function.uncurry (second d)) (Ioi (0:ℝ) ×ˢ univ) := by
    have h (p : ℝ × ℝ → ℝ) (hp : Continuous p) :
        ContinuousOn (fun x : ℝ × ℝ => kernelUy (p x) x.1) (Ioi (0:ℝ) ×ˢ univ) := by
      have hC : Continuous (fun x : ℝ × ℝ => Real.cosh x.1) := Real.continuous_cosh.comp continuous_fst
      have hS := Real.continuous_cos.comp hp
      exact (continuous_const.sub (hC.mul hS)).continuousOn.div
        ((hC.sub hS).pow 2).continuousOn
        (fun x hx => pow_ne_zero _ (kernelN_angle_pos (show 0 < x.1 from hx.1).ne' (p x)).ne')
    exact (h (fun x => x.2-d) (continuous_snd.sub continuous_const)).add
      (h (fun x => x.2+d) (continuous_snd.add continuous_const))

theorem dPair (d x : ℝ) (hx : 0 < x) (s : ℝ) :
    HasDerivAt (fun z => pair d z s) (second d x s) x := by
    have hu (a : ℝ) : HasDerivAt (fun z => mass z a) (kernelUy a x) x := by
      have he : (fun z => mass z a) = fun z => kernelU a z - 1 := by
        funext z
        simp [kernelU,mass]
      rw [he]
      exact (kernelU_deriv_source a x (kernelN_angle_pos hx.ne' a).ne').sub_const 1
    exact (hu (s-d)).add (hu (s+d))

theorem second_int (d : ℝ) (hv : 0 < v) (r : ℝ) :
    (∫ s in r..Real.pi, second d v s) = tilt d v r := by
  have hz : Continuous (fun s : ℝ => (v,s)) := continuous_const.prodMk continuous_id
  have hi := (second_cont d).comp_continuous hz (fun s => ⟨hv,mem_univ _⟩)
  change Continuous (second d v) at hi
  have ht (s : ℝ) : HasDerivAt (fun z => -tilt d v z) (second d v s) s := by
    convert ((((dB (s-d) hv).comp s ((hasDerivAt_id' s).sub_const d)).add
      ((dB (s+d) hv).comp s ((hasDerivAt_id' s).add_const d)))).neg using 1
    unfold second
    ring
  have hp : tilt d v Real.pi = 0 := by
    rw [tilt,B,B,kernelN,kernelN,Real.sin_pi_sub,Real.cos_pi_sub,
      add_comm Real.pi d,Real.sin_add_pi,Real.cos_add_pi]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ht s)
    (hi.intervalIntegrable _ _),hp,neg_zero,zero_sub,neg_neg]

theorem dJ (d : ℝ) (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) :
    HasDerivAt (J r d) (tilt d v r) v := by
  rw [← second_int d hv]
  exact under (f := pair d) (g := second d) hr hv (fun _ h => pc d h.ne') (second_cont d) (dPair d)

theorem tilt_id (d r : ℝ) (hv : 0 < v) :
    tilt d v r = 2*Real.sin r*(Real.cos d*Real.cosh v-Real.cos r) /
      (kernelN (r-d) v * kernelN (r+d) v) := by
  have hn (a : ℝ) := (kernelN_angle_pos hv.ne' a).ne'
  unfold tilt B
  rw [div_add_div _ _ (hn _) (hn _)]
  congr 1
  simp only [kernelN,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub]
  linear_combination -(2*Real.sin r*Real.cos r) * Real.sin_sq_add_cos_sq d

#print axioms dJ
end
end VortexM2.Vertical
