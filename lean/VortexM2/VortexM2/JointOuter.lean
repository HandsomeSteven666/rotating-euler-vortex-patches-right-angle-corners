import VortexM2.JointDerivative

open MeasureTheory Set Filter
open scoped Topology
namespace VortexM2

noncomputable def heightDerivativeNumerator (d s b t : ℝ) : ℝ :=
  kernelW d t s 0 - Real.exp (-b)*kernelW d t s b-innerResidual d s b t

theorem heightDerivativeNumerator_bound {d s b t T Y κ : ℝ}
    (hd : d ∈ Icc (0:ℝ) Real.pi) (hs : s ∈ Ioc (0:ℝ) Real.pi)
    (hm : s ≠ d) (hp : s ≠ 2*Real.pi-d) (hb : 0 ≤ b) (hbY : b ≤ Y)
    (hT : 0 ≤ T) (ht : |t| ≤ T) (hκ : 0 ≤ κ) (hcone : b ≤ κ*s) :
    |heightDerivativeNumerator d s b t| ≤
      (2+Y)*kernelWEnvelope d T Y s + 2*(1+Real.exp T)*(κ*Real.pi+Real.pi^2*κ^2/2) := by
  have hW0 := kernelW_abs_le_envelope hd hs hm hp hT ht (y := 0) le_rfl (hb.trans hbY)
  have hWb := kernelW_abs_le_envelope hd hs hm hp hT ht (y := b) hb hbY
  have hE : Real.exp (-b) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hWb' : |Real.exp (-b)*kernelW d t s b| ≤ kernelWEnvelope d T Y s := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans hWb
  have hI := innerResidual_abs_envelope hd hs hm hp hb hbY hT ht
  have hU := (angular_inner_bound hs.1 hs.2 hb hκ hcone).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hκ) _)
  have hI' := hI.trans (add_le_add_left (mul_le_mul_of_nonneg_left hU
    (show 0 ≤ 2*(1+Real.exp T) by positivity)) _)
  have habs := (abs_sub (kernelW d t s 0-Real.exp (-b)*kernelW d t s b)
    (innerResidual d s b t)).trans (add_le_add_right
      (abs_sub (kernelW d t s 0) (Real.exp (-b)*kernelW d t s b)) _)
  unfold heightDerivativeNumerator
  linarith only [habs,hW0,hWb',hI']

set_option maxHeartbeats 550000 in
theorem unnormalizedResidual_joint_directional {G H : ℝ → ℝ} {d t a T Y κ L ε : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d ∈ Icc (0:ℝ) Real.pi)
    (hT : 0 ≤ T) (hY : 0 ≤ Y) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hε : 0 < ε)
    (ht : ∀ q ∈ Metric.ball (0:ℝ) ε, 0 ≤ t+q*a ∧ |t+q*a| ≤ T)
    (hbound : ∀ s ∈ Ioc (0:ℝ) Real.pi, |H s| ≤ L*s)
    (hprofile : ∀ q ∈ Metric.ball (0:ℝ) ε, ∀ s ∈ Ioc (0:ℝ) Real.pi,
      0 ≤ G s+q*H s ∧ G s+q*H s ≤ Y ∧ G s+q*H s ≤ κ*s) :
    HasDerivAt (fun q : ℝ => unnormalizedResidual (fun s => G s+q*H s) d (t+q*a))
      ((1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, heightDerivativeNumerator d s (G s) t*a+
        H s*(Real.exp (-(G s))*kernelCorrected d t s (G s)))) 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let P (q s : ℝ) := G s+q*H s
  let Q (q : ℝ) := t+q*a
  let F (q s : ℝ) := innerResidual d s (P q s) (Q q)
  let F' (q s : ℝ) := heightDerivativeNumerator d s (P q s) (Q q)*a+
    H s*(Real.exp (-(P q s))*kernelCorrected d (Q q) s (P q s))
  let B := kernelWEnvelope d T Y
  let C := 2*(1+Real.exp T)
  let U := κ*Real.pi+Real.pi^2*κ^2/2
  let V := L*Real.pi+L*(Real.pi^2*κ/2)
  let Bd (s : ℝ) := ((2+Y)*B s+C*U)*|a| + ((L*Real.pi)*B s+C*V)
  have h0b := Metric.mem_ball_self (x := (0:ℝ)) hε
  have hP (q : ℝ) : Measurable (P q) := hG.add (measurable_const.mul hH)
  have hF {q : ℝ} (hq : q ∈ Metric.ball (0:ℝ) ε) : Integrable (F q) μ :=
    (corrected_subgraph_fubini (hP q) hd.1 hd.2 (ht q hq).1 hY
      (fun s hs => (hprofile q hq s hs).1) (fun s hs => (hprofile q hq s hs).2.1)).1.1
  have hmF : ∀ᶠ q in 𝓝 (0:ℝ), AEStronglyMeasurable (F q) μ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with q hq
    exact (hF hq).aestronglyMeasurable
  have hw0 : Measurable (fun s => kernelW d (Q 0) s 0) :=
    measurable_kernelW_phase d (Q 0) (g := fun _ => 0) measurable_const
  have hw : Measurable (fun s => Real.exp (-(P 0 s))*kernelW d (Q 0) s (P 0 s)) :=
    (Real.continuous_exp.measurable.comp (hP 0).neg).mul
      (measurable_kernelW_phase d (Q 0) (hP 0))
  have hkernel : Measurable (fun s => H s*(Real.exp (-(P 0 s))*kernelCorrected d (Q 0) s (P 0 s))) :=
    hH.mul ((Real.continuous_exp.measurable.comp (hP 0).neg).mul
      (measurable_corrected_phase d (Q 0) (hP 0)))
  have hmF' : AEStronglyMeasurable (F' 0) μ := by
    exact (((hw0.sub hw).aestronglyMeasurable.sub (hF h0b).aestronglyMeasurable).mul
      aestronglyMeasurable_const).add hkernel.aestronglyMeasurable
  have hB : Integrable B μ := (kernelWEnvelope_intervalIntegrable d T Y).1
  have hb : Integrable Bd μ := (((hB.const_mul (2+Y)).add (integrable_const (C*U))).mul_const |a|).add
    ((hB.const_mul (L*Real.pi)).add (integrable_const (C*V)))
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have hn (q : ℝ) : ∀ᵐ s ∂μ, s ≠ q := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton q)
  have hb' : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball (0:ℝ) ε, ‖F' q s‖ ≤ Bd s := by
    filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
    intro q hq
    obtain ⟨h1,h2,h3⟩ := hprofile q hq s hs
    have hheight := heightDerivativeNumerator_bound hd hs hm hp h1 h2 hT (ht q hq).2 hκ h3
    have hsource := source_variation_kernel_bound_uniform hd hs hT (ht q hq).2 hm hp h1 h2 h3 hL (hbound s hs)
    have hCb := mul_le_mul_of_nonneg_left (exp_neg_abs_le_cap (ht q hq).2) (show 0 ≤ (2:ℝ) by norm_num)
    have hV : 0 ≤ V := by dsimp [V]; positivity
    rw [Real.norm_eq_abs]
    change |heightDerivativeNumerator d s (P q s) (Q q)*a +
      H s*(Real.exp (-(P q s))*kernelCorrected d (Q q) s (P q s))| ≤ _
    apply (abs_add_le _ _).trans
    rw [show H s*(Real.exp (-(P q s))*kernelCorrected d (Q q) s (P q s)) =
      (Real.exp (-(P q s))*kernelCorrected d (Q q) s (P q s))*H s by ring]
    exact add_le_add
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hheight (abs_nonneg _))
      (hsource.trans (add_le_add_left (mul_le_mul_of_nonneg_right hCb hV) _))
  have hdiff : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball (0:ℝ) ε, HasDerivAt (fun x => F x s) (F' q s) q := by
    filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
    intro q hq
    obtain ⟨ha,hb,hc⟩ := regular_cos_angles hd hs hm hp
    have hbase := innerResidual_joint_directional d s (P q s) (Q q) a (H s)
      (hprofile q hq s hs).1 ha hb hc
    have hbase' : HasDerivAt (fun x : ℝ => innerResidual d s (P q s+x*H s) (Q q+x*a))
        (F' q s) ((fun x : ℝ => x-q) q) := by
      simpa only [sub_self, F', heightDerivativeNumerator] using hbase
    have hshift := hbase'.comp (h := fun x : ℝ => x-q) q (show HasDerivAt (fun x : ℝ => x-q) 1 q from
      (hasDerivAt_id q).sub_const q)
    have he : (fun x : ℝ => innerResidual d s (P q s+x*H s) (Q q+x*a)) ∘ (fun x : ℝ => x-q) =
        fun x => F x s := by
      funext x
      simp only [Function.comp_apply, F, P, Q]
      congr 1 <;> ring
    rw [he] at hshift
    simpa only [sub_self, mul_one, F', heightDerivativeNumerator] using hshift
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := μ) (x₀ := (0:ℝ)) (ε := ε) (bound := Bd)
    hε hmF (hF h0b) hmF' hb' hb hdiff).2.const_mul (1/(4*Real.pi))
  have he : (fun q : ℝ => unnormalizedResidual (fun s => G s+q*H s) d (t+q*a)) =
      fun q => (1/(4*Real.pi))*(∫ s, F q s ∂μ) := by
    funext q
    unfold unnormalizedResidual
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    rfl
  rw [he, intervalIntegral.integral_of_le Real.pi_pos.le]
  simpa only [F', P, Q, zero_mul, add_zero, μ] using h

end VortexM2
#print axioms VortexM2.unnormalizedResidual_joint_directional
