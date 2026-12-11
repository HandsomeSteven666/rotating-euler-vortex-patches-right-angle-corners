import VortexM2.InnerBounds

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem measurable_kernelW_phase (d t : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun s => kernelW d t s (g s)) := by
  have hn : Measurable (fun s => Real.log (kernelN s (g s))) :=
    Real.measurable_log.comp ((Real.continuous_cosh.measurable.comp hg).sub Real.continuous_cos.measurable)
  have hm : Measurable (fun s => Real.log (kernelDminus d t s (g s))) :=
    Real.measurable_log.comp ((Real.continuous_cosh.measurable.comp (measurable_const.sub hg)).sub
      (Real.continuous_cos.measurable.comp (measurable_id.sub measurable_const)))
  have hp : Measurable (fun s => Real.log (kernelDplus d t s (g s))) :=
    Real.measurable_log.comp ((Real.continuous_cosh.measurable.comp (measurable_const.sub hg)).sub
      (Real.continuous_cos.measurable.comp (measurable_id.add measurable_const)))
  exact ((measurable_const.add (measurable_const.mul hn)).sub hm).sub hp

set_option maxHeartbeats 400000 in
theorem unnormalizedResidual_height_deriv {G : ℝ → ℝ} {d t Y κ : ℝ}
    (hG : Measurable G) (hd : d ∈ Icc (0:ℝ) Real.pi) (ht : 0 < t)
    (hY : 0 ≤ Y) (hκ : 0 ≤ κ)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ κ*s) :
    HasDerivAt (unnormalizedResidual G d)
      ((1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi,
        kernelW d t s 0 - Real.exp (-(G s))*kernelW d t s (G s) - innerResidual d s (G s) t)) t := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let F (q s : ℝ) := innerResidual d s (G s) q
  let F' (q s : ℝ) := kernelW d q s 0 - Real.exp (-(G s))*kernelW d q s (G s) - F q s
  let T := t+(t/2)
  let B := kernelWEnvelope d T Y
  let U (s : ℝ) := ∫ y in (0:ℝ)..G s, Real.exp (-y)*kernelU s y
  let C := 2*(1+Real.exp T)
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hball {q : ℝ} (hq : q ∈ Metric.ball t (t/2)) : 0 ≤ q ∧ |q| ≤ T := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq
    have hq0 : 0 ≤ q := by linarith [hq.1]
    rw [abs_of_nonneg hq0]
    exact ⟨hq0, by dsimp [T]; linarith [hq.2]⟩
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have hn (q : ℝ) : ∀ᵐ s ∂μ, s ≠ q := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton q)
  have hF {q : ℝ} (hq : 0 ≤ q) : Integrable (F q) μ :=
    (corrected_subgraph_fubini hG hd.1 hd.2 hq hY h0 hcap).1.1
  have hh : ∀ᶠ q in 𝓝 t, AEStronglyMeasurable (F q) μ := by
    filter_upwards [Metric.ball_mem_nhds t (show 0 < t/2 by positivity)] with q hq
    exact (hF (hball hq).1).aestronglyMeasurable
  have hmF' : AEStronglyMeasurable (F' t) μ := by
    exact ((measurable_kernelW_phase d t (g := fun _ => 0) measurable_const).aestronglyMeasurable.sub
      ((Real.continuous_exp.measurable.comp hG.neg).mul
        (measurable_kernelW_phase d t hG)).aestronglyMeasurable).sub (hF ht.le).aestronglyMeasurable
  have hbound : Integrable (fun s => (2+Y)*B s+C*U s) μ :=
    (((kernelWEnvelope_intervalIntegrable d T Y).1).const_mul (2+Y)).add
      ((angular_outer_integrable hG hκ h0 hcone).1.const_mul C)
  have haeb : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball t (t/2), ‖F' q s‖ ≤ (2+Y)*B s+C*U s := by
    filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
    intro q hq
    have hW0 : |kernelW d q s 0| ≤ B s :=
      kernelW_abs_le_envelope hd hs hm hp hT (hball hq).2 le_rfl hY
    have hWb : |kernelW d q s (G s)| ≤ B s :=
      kernelW_abs_le_envelope hd hs hm hp hT (hball hq).2 (h0 s hs) (hcap s hs)
    have hE : Real.exp (-(G s)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [h0 s hs])
    have hWb' : |Real.exp (-(G s))*kernelW d q s (G s)| ≤ B s := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans hWb
    have hI := innerResidual_abs_envelope hd hs hm hp (h0 s hs) (hcap s hs) hT (hball hq).2
    have htriangle := (abs_sub (kernelW d q s 0-Real.exp (-(G s))*kernelW d q s (G s)) (F q s)).trans
      (add_le_add_right (abs_sub (kernelW d q s 0) (Real.exp (-(G s))*kernelW d q s (G s))) _)
    rw [Real.norm_eq_abs]
    dsimp only [F', F] at htriangle ⊢
    change |innerResidual d s (G s) q| ≤ Y*B s+C*U s at hI
    linarith only [htriangle,hW0,hWb',hI]
  have hdiff : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball t (t/2), HasDerivAt (fun x => F x s) (F' q s) q := by
    filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
    intro q _
    obtain ⟨ha,hb,hc⟩ := regular_cos_angles hd hs hm hp
    exact innerResidual_height_deriv d s (G s) q (h0 s hs) ha hb hc
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := μ) (x₀ := t) (ε := t/2) (bound := fun s => (2+Y)*B s+C*U s)
    (by positivity) hh (hF ht.le) hmF' haeb hbound hdiff).2.const_mul (1/(4*Real.pi))
  have he : unnormalizedResidual G d = fun q => (1/(4*Real.pi))*(∫ s, F q s ∂μ) := by
    funext q
    unfold unnormalizedResidual
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    rfl
  rw [he, intervalIntegral.integral_of_le Real.pi_pos.le]
  exact h

end VortexM2
#print axioms VortexM2.unnormalizedResidual_height_deriv
