import VortexM2.OuterDerivative

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

theorem innerResidual_source_deriv (d t s b : ℝ)
    (h0 : Real.cos s < 1) (hm : Real.cos (s-d) < 1) (hp : Real.cos (s+d) < 1) :
    HasDerivAt (fun z => innerResidual d s z t)
      (Real.exp (-b)*kernelCorrected d t s b) b := by
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt h0 y)
      (kernelN_ne_of_cos_lt hm (t-y)) (kernelN_ne_of_cos_lt hp (t-y))).continuousAt
  have hU : Continuous (kernelU s) := continuous_const.add
    (Real.continuous_sinh.div (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt h0))
  have hK : Continuous (kernelCorrected d t s) := hW.sub (continuous_const.mul hU)
  have hA : Continuous (fun y => Real.exp (-y)*kernelCorrected d t s y) :=
    (Real.continuous_exp.comp continuous_neg).mul hK
  exact intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable (μ := volume) 0 b)
    hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt

theorem measurable_corrected_phase (d t : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun s => kernelCorrected d t s (g s)) := by
  have hU : Measurable (fun s => kernelU s (g s)) :=
    measurable_const.add ((Real.continuous_sinh.measurable.comp hg).div
      ((Real.continuous_cosh.measurable.comp hg).sub Real.continuous_cos.measurable))
  exact (measurable_kernelW_phase d t hg).sub (measurable_const.mul hU)

theorem source_variation_kernel_bound_uniform {d t s y T Y κ L H : ℝ}
    (hd : d ∈ Icc (0:ℝ) Real.pi) (hs : s ∈ Ioc (0:ℝ) Real.pi) (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hm : s ≠ d) (hp : s ≠ 2*Real.pi-d) (hy : 0 ≤ y) (hY : y ≤ Y)
    (hcone : y ≤ κ*s) (hL : 0 ≤ L) (hH : |H| ≤ L*s) :
    |(Real.exp (-y)*kernelCorrected d t s y)*H| ≤
      (L*Real.pi)*kernelWEnvelope d T Y s +
      2*|correctionH t| * (L*Real.pi+L*(Real.pi^2*κ/2)) := by
  let B := kernelWEnvelope d T Y s
  have hWb : |kernelW d t s y| ≤ B :=
    kernelW_abs_le_envelope hd hs hm hp hT ht hy hY
  have hB : 0 ≤ B := kernelWEnvelope_nonneg d T Y s hT
  have he : Real.exp (-y) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have he0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have hU0 : 0 ≤ kernelU s y := by
    have hNp : 0 < kernelN s y :=
      sub_pos.mpr ((regular_cos_angles hd hs hm hp).1.trans_le (Real.one_le_cosh y))
    unfold kernelU
    exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy) hNp.le)
  have hUs := angular_integrand_conic_majorant hs.1 hs.2 hy hcone
  have hUbound : (Real.exp (-y)*kernelU s y)*|H| ≤ L*Real.pi+L*(Real.pi^2*κ/2) := by
    calc
      (Real.exp (-y)*kernelU s y)*|H| ≤ (Real.exp (-y)*kernelU s y)*(L*s) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg he0 hU0)
      _ ≤ (1+Real.pi^2*κ/(2*s))*(L*s) :=
        mul_le_mul_of_nonneg_right hUs (mul_nonneg hL hs.1.le)
      _ = L*s+L*(Real.pi^2*κ/2) := by field_simp [hs.1.ne']; ring
      _ ≤ L*Real.pi+L*(Real.pi^2*κ/2) := by gcongr; exact hs.2
  have hWbound : (Real.exp (-y)*|kernelW d t s y|)*|H| ≤ (L*Real.pi)*B := by
    have ha := (mul_le_of_le_one_left (abs_nonneg (kernelW d t s y)) he).trans hWb
    exact ((mul_le_mul_of_nonneg_right ha (abs_nonneg H)).trans (mul_le_mul_of_nonneg_left
      (hH.trans (mul_le_mul_of_nonneg_left hs.2 hL)) hB)).trans_eq (mul_comm _ _)
  have hK := abs_sub (kernelW d t s y) (2*correctionH t*kernelU s y)
  simp only [abs_mul, abs_of_nonneg he0, abs_of_nonneg hU0,
    abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hK ⊢
  unfold kernelCorrected
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK he0) (abs_nonneg H)).trans
  rw [mul_add, add_mul]
  rw [show (Real.exp (-y) * (2 * |correctionH t| * kernelU s y)) * |H| =
    (2*|correctionH t|)*((Real.exp (-y)*kernelU s y)*|H|) by ring]
  exact add_le_add hWbound (mul_le_mul_of_nonneg_left hUbound (by positivity))

theorem source_variation_kernel_bound {d t s y Y κ L H : ℝ}
    (hd : d ∈ Icc (0:ℝ) Real.pi) (hs : s ∈ Ioc (0:ℝ) Real.pi) (ht : 0 ≤ t)
    (hm : s ≠ d) (hp : s ≠ 2*Real.pi-d) (hy : 0 ≤ y) (hY : y ≤ Y)
    (hcone : y ≤ κ*s) (hL : 0 ≤ L) (hH : |H| ≤ L*s) :
    |(Real.exp (-y)*kernelCorrected d t s y)*H| ≤
      (L*Real.pi)*kernelWEnvelope d t Y s +
      2*|correctionH t| * (L*Real.pi+L*(Real.pi^2*κ/2)) :=
  source_variation_kernel_bound_uniform hd hs ht (by rw [abs_of_nonneg ht]) hm hp hy hY hcone hL hH

set_option maxHeartbeats 450000 in
theorem unnormalizedResidual_graph_directional {G H : ℝ → ℝ} {d t Y κ L ε : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d ∈ Icc (0:ℝ) Real.pi) (ht : 0 ≤ t)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hε : 0 < ε)
    (hbound : ∀ s ∈ Ioc (0:ℝ) Real.pi, |H s| ≤ L*s)
    (hprofile : ∀ q ∈ Metric.ball (0:ℝ) ε, ∀ s ∈ Ioc (0:ℝ) Real.pi,
      0 ≤ G s+q*H s ∧ G s+q*H s ≤ Y ∧ G s+q*H s ≤ κ*s) :
    HasDerivAt (fun q : ℝ => unnormalizedResidual (fun s => G s+q*H s) d t)
      ((1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, (Real.exp (-(G s))*kernelCorrected d t s (G s))*H s)) 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let P (q s : ℝ) := G s+q*H s
  let F (q s : ℝ) := innerResidual d s (P q s) t
  let F' (q s : ℝ) := (Real.exp (-(P q s))*kernelCorrected d t s (P q s))*H s
  let B := kernelWEnvelope d t Y
  let C := 2*|correctionH t| * (L*Real.pi+L*(Real.pi^2*κ/2))
  have hP (q : ℝ) : Measurable (P q) := hG.add (measurable_const.mul hH)
  have hF {q : ℝ} (hq : q ∈ Metric.ball (0:ℝ) ε) : Integrable (F q) μ :=
    (corrected_subgraph_fubini (hP q) hd.1 hd.2 ht hY
      (fun s hs => (hprofile q hq s hs).1) (fun s hs => (hprofile q hq s hs).2.1)).1.1
  have hmF : ∀ᶠ q in 𝓝 (0:ℝ), AEStronglyMeasurable (F q) μ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with q hq
    exact (hF hq).aestronglyMeasurable
  have hmF' : AEStronglyMeasurable (F' 0) μ :=
    (((Real.continuous_exp.measurable.comp (hP 0).neg).mul
      (measurable_corrected_phase d t (hP 0))).mul hH).aestronglyMeasurable
  have hb : Integrable (fun s => (L*Real.pi)*B s+C) μ :=
    (((kernelWEnvelope_intervalIntegrable d t Y).1).const_mul (L*Real.pi)).add (integrable_const C)
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have hn (q : ℝ) : ∀ᵐ s ∂μ, s ≠ q := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton q)
  have hb' : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball (0:ℝ) ε, ‖F' q s‖ ≤ (L*Real.pi)*B s+C := by
    filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
    intro q hq
    obtain ⟨ha,hb,hc⟩ := hprofile q hq s hs
    rw [Real.norm_eq_abs]
    exact source_variation_kernel_bound hd hs ht hm hp ha hb hc hL (hbound s hs)
  have hd' : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball (0:ℝ) ε, HasDerivAt (fun x => F x s) (F' q s) q := by
    filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
    intro q _
    obtain ⟨ha,hb,hc⟩ := regular_cos_angles hd hs hm hp
    have hlinear : HasDerivAt (fun q => P q s) (H s) q := by
      simpa only [P, id, one_mul] using (((hasDerivAt_id q).mul_const (H s)).const_add (G s))
    exact (innerResidual_source_deriv d t s (P q s) ha hb hc).comp q hlinear
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := μ) (x₀ := (0:ℝ)) (ε := ε) (bound := fun s => (L*Real.pi)*B s+C)
    hε hmF (hF (Metric.mem_ball_self hε)) hmF' hb' hb hd').2.const_mul (1/(4*Real.pi))
  have he : (fun q : ℝ => unnormalizedResidual (fun s => G s+q*H s) d t) =
      fun q => (1/(4*Real.pi))*(∫ s, F q s ∂μ) := by
    funext q
    unfold unnormalizedResidual
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    rfl
  rw [he, intervalIntegral.integral_of_le Real.pi_pos.le]
  simpa only [F', P, zero_mul, add_zero, μ] using h

end VortexM2
#print axioms VortexM2.innerResidual_source_deriv

#print axioms VortexM2.source_variation_kernel_bound

#print axioms VortexM2.unnormalizedResidual_graph_directional
