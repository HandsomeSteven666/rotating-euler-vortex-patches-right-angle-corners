import VortexM2.NormalizedDirectional

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem log_kernelN_angle_continuous_at_zero :
    ContinuousAt (fun y : ℝ => ∫ s in (0:ℝ)..Real.pi, Real.log (kernelN s y)) 0 := by
  let C := Real.log (Real.cosh 1+1)+|Real.log (2/Real.pi^2)|
  let B (s : ℝ) := C+2*|Real.log s|
  have hI : IntervalIntegrable B volume 0 Real.pi := by
    have hlog : IntervalIntegrable Real.log volume 0 Real.pi := intervalIntegral.intervalIntegrable_log'
    exact (continuous_const.intervalIntegrable _ _).add (hlog.abs.const_mul 2)
  have hm (y : ℝ) : Measurable (fun s => Real.log (kernelN s y)) := Real.measurable_log.comp
    ((continuous_const.sub Real.continuous_cos).measurable)
  refine intervalIntegral.continuousAt_of_dominated_interval (F := fun y s => Real.log (kernelN s y))
    (μ := volume) (bound := B) (Eventually.of_forall fun y => (hm y).aestronglyMeasurable)
    ?_ hI ?_
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    exact ae_of_all _ (fun s hs => by
      rw [uIoc_of_le Real.pi_pos.le] at hs
      rw [Real.norm_eq_abs]
      exact log_kernelN_abs_bound hs.1.ne' (by simpa only [abs_of_pos hs.1] using hs.2)
        (by norm_num) hy.le)
  · exact ae_of_all _ (fun s hs => by
      rw [uIoc_of_le Real.pi_pos.le] at hs
      have hc : Real.cos s < 1 :=
        lt_of_le_of_ne (Real.cos_le_one s)
          (fun he => hs.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
            (by linarith [Real.pi_pos, hs.1]) (by linarith [Real.pi_pos, hs.2])).mp he))
      exact ((Real.continuous_cosh.sub continuous_const).log
        (kernelN_ne_of_cos_lt hc)).continuousAt)

theorem kernelN_log_half_mean_zero :
    (∫ s in (0:ℝ)..Real.pi, Real.log (kernelN s 0)) = -(Real.pi*Real.log 2) := by
  have hh := log_kernelN_angle_continuous_at_zero.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hc : Continuous (fun y : ℝ => Real.pi*(y-Real.log 2)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have ht := (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have he : (fun y : ℝ => Real.pi*(y-Real.log 2)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun y => ∫ s in (0:ℝ)..Real.pi, Real.log (kernelN s y)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (kernelN_log_half_mean hy).symm
  have h := tendsto_nhds_unique hh (ht.congr' he)
  simpa [mul_neg] using h

theorem kernelW_bottom_intervalIntegrable (d t : ℝ) (ht : 0 < t) :
    IntervalIntegrable (fun s => kernelW d t s 0) volume 0 Real.pi := by
  have hN : IntervalIntegrable (fun s => Real.log (kernelN s 0)) volume 0 Real.pi := by
    simpa only [sub_zero] using log_kernelN_shift_variable_integrable (g := fun _ => 0)
      (a := 0) (b := Real.pi) (M := 0) (d := 0) Real.pi_pos.le le_rfl measurable_const
      (fun s hs => by simpa only [sub_zero, abs_of_pos hs.1] using hs.2) (fun _ _ => by simp)
  have h := log_kernelN_continuous ht.ne'
  have hm : Continuous (fun s => Real.log (kernelDminus d t s 0)) := by
    simpa only [kernelDminus, kernelN, sub_zero, Function.comp_apply] using
      h.comp (continuous_id.sub continuous_const)
  have hp : Continuous (fun s => Real.log (kernelDplus d t s 0)) := by
    simpa only [kernelDplus, kernelN, sub_zero, Function.comp_apply] using
      h.comp (continuous_id.add continuous_const)
  exact (((continuous_const.intervalIntegrable _ _).add (hN.const_mul 2)).sub
    (hm.intervalIntegrable _ _)).sub (hp.intervalIntegrable _ _)

theorem kernelW_bottom_mean (d t : ℝ) (ht : 0 < t) :
    (∫ s in (0:ℝ)..Real.pi, kernelW d t s 0) = 0 := by
  have hN : IntervalIntegrable (fun s => Real.log (kernelN s 0)) volume 0 Real.pi := by
    simpa only [sub_zero] using log_kernelN_shift_variable_integrable (g := fun _ => 0)
      (a := 0) (b := Real.pi) (M := 0) (d := 0) Real.pi_pos.le le_rfl measurable_const
      (fun s hs => by simpa only [sub_zero, abs_of_pos hs.1] using hs.2) (fun _ _ => by simp)
  have hlog := log_kernelN_continuous ht.ne'
  have hP : Continuous (fun s => Real.log (kernelN (s-d) t)+Real.log (kernelN (s+d) t)) :=
    (hlog.comp (continuous_id.sub continuous_const)).add (hlog.comp (continuous_id.add continuous_const))
  have he (s : ℝ) : kernelW d t s 0 =
      (2*t+2*Real.log (kernelN s 0)) -
        (Real.log (kernelN (s-d) t)+Real.log (kernelN (s+d) t)) := by
    unfold kernelW kernelDminus kernelDplus kernelN
    simp only [sub_zero]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub
    ((continuous_const.intervalIntegrable _ _).add (hN.const_mul 2)) (hP.intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hN.const_mul 2)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [kernelN_log_half_mean_zero,
    kernelN_log_shifted_pair_mean ht.ne' d, intervalIntegral.integral_const]
  rw [abs_of_pos ht]
  simp
  ring

noncomputable def boundaryMultiplier (G : ℝ → ℝ) (d t : ℝ) : ℝ :=
  (1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, Real.exp (-(G s))*kernelW d t s (G s))

theorem weightedBoundary_intervalIntegrable {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd : d ∈ Icc (0:ℝ) Real.pi) (ht : 0 ≤ t)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y) :
    IntervalIntegrable (fun s => Real.exp (-(G s))*kernelW d t s (G s)) volume 0 Real.pi := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let B := kernelWEnvelope d t Y
  have hB : Integrable B μ := (kernelWEnvelope_intervalIntegrable d t Y).1
  have hm : Measurable (fun s => Real.exp (-(G s))*kernelW d t s (G s)) :=
    (Real.continuous_exp.measurable.comp hG.neg).mul (measurable_kernelW_phase d t hG)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  refine hB.mono' hm.aestronglyMeasurable ?_
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have hn (q : ℝ) : ∀ᵐ s ∂μ, s ≠ q := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton q)
  filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(G s)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [h0 s hs])
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
    (kernelW_abs_le_envelope hd hs hm hp ht (by rw [abs_of_nonneg ht]) (h0 s hs) (hcap s hs))

theorem heightDerivative_boundary_balance {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd : d ∈ Icc (0:ℝ) Real.pi) (ht : 0 < t) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y) :
    (1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, heightDerivativeNumerator d s (G s) t) =
       -boundaryMultiplier G d t-unnormalizedResidual G d t := by
  have hb := kernelW_bottom_intervalIntegrable d t ht
  have hu := weightedBoundary_intervalIntegrable hG hd ht.le h0 hcap
  have hi : IntervalIntegrable (fun s => innerResidual d s (G s) t) volume 0 Real.pi :=
    (corrected_subgraph_fubini hG hd.1 hd.2 ht.le hY h0 hcap).1
  unfold heightDerivativeNumerator boundaryMultiplier unnormalizedResidual
  rw [intervalIntegral.integral_sub (hb.sub hu) hi, intervalIntegral.integral_sub hb hu,
    kernelW_bottom_mean d t ht]
  unfold innerResidual
  ring

theorem unnormalizedResidual_height_deriv_balanced {G : ℝ → ℝ} {d t Y κ : ℝ}
    (hG : Measurable G) (hd : d ∈ Icc (0:ℝ) Real.pi) (ht : 0 < t)
    (hY : 0 ≤ Y) (hκ : 0 ≤ κ)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ κ*s) :
    HasDerivAt (unnormalizedResidual G d) (-boundaryMultiplier G d t-unnormalizedResidual G d t) t := by
  rw [← heightDerivative_boundary_balance hG hd ht hY h0 hcap]
  exact unnormalizedResidual_height_deriv hG hd ht hY hκ h0 hcap hcone

end VortexM2
#print axioms VortexM2.kernelW_bottom_mean

#print axioms VortexM2.unnormalizedResidual_height_deriv_balanced
