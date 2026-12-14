import VortexM2.MfoldEnvelope

/-! Differentiate the true strip residual along moving graphs. The horizontal
and vertical paths may move independently. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Sector
noncomputable section

def boundary (m : ℕ) (G : ℝ → ℝ) (d t : ℝ) :=
  1/(4*Real.pi) * ∫ s, weight m (G s) * kernelW d t s (G s) ∂μ

def source (m : ℕ) (G v : ℝ → ℝ) (d t : ℝ) :=
  1/(4*Real.pi) * ∫ s, v s * (weight m (G s) * K m d t s (G s)) ∂μ

def colD (m : ℕ) (d s b t : ℝ) :=
  kernelW d t s 0 - weight m b * kernelW d t s b - (2/(m:ℝ)) * inner m d s b t

variable {m : ℕ} {G v : ℝ → ℝ} {d t a T Y κ L ε : ℝ}

theorem source_le (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 ≤ t) (ht' : |t| ≤ T)
    (hL : 0 ≤ L) {s b u : ℝ} (hs : Regular d s)
    (hb : 0 ≤ b) (hY : b ≤ Y) (hu : |u| ≤ L*s) :
    ‖u * (weight m b * K m d t s b)‖ ≤ L * rowBound m d T Y s := by
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hk hm hd hs ht ht' hb hY) hL)

theorem source_int (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 ≤ t)
    (hG : Measurable G) (h : Cap G Y κ) (hv : Measurable v) (hL : 0 ≤ L)
    (hb : ∀ s ∈ Ioc 0 Real.pi, |v s| ≤ L*s) :
    Integrable (fun s => v s * (weight m (G s) * K m d t s (G s))) μ := by
  refine ((row_integrable m d |t| Y).const_mul L).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold K kernelW kernelDminus kernelDplus kernelU kernelN weight
    fun_prop
  filter_upwards [regular_ae d] with s hs
  exact source_le hm hd ht le_rfl hL hs (h s hs.1).1 (h s hs.1).2.1 (hb s hs.1)

theorem colD_le (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 ≤ t) (ht' : |t| ≤ T)
    {s b : ℝ} (hs : Regular d s) (hb : 0 ≤ b) (hY : b ≤ Y) (hc : b ≤ κ*s) :
    ‖colD m d s b t‖ ≤ 2*kernelWEnvelope d T Y s + (2/(m:ℝ))*(κ*rowBound m d T Y s) := by
  have h0 := kernelW_abs_le_envelope hd hs.1 hs.2.1 hs.2.2 ((abs_nonneg _).trans ht')
    ht' (y := 0) le_rfl (hb.trans hY)
  unfold colD
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h0 (hw hd hs ht' hb hY))
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2/(m:ℝ))]
  exact mul_le_mul_of_nonneg_left (inner_bound hm hd hs ht ht' hb hY hc) (by positivity)

theorem colD_integral (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 < t)
    (hG : Measurable G) (h : Cap G Y κ) :
    Integrable (fun s => colD m d s (G s) t) μ ∧
    1/(4*Real.pi) * (∫ s, colD m d s (G s) t ∂μ) =
      -boundary m G d t - (2/(m:ℝ))*H m G d t := by
  have hw0 : Integrable (fun s => kernelW d t s 0) μ := (kernelW_bottom_intervalIntegrable d t ht).1
  have hw1 : Integrable (fun s => weight m (G s) * kernelW d t s (G s)) μ := by
    refine (kernelWEnvelope_intervalIntegrable d |t| Y).1.mono'
      (((weight_cont m).measurable.comp hG).mul (measurable_kernelW_phase d t hG)).aestronglyMeasurable ?_
    filter_upwards [regular_ae d] with s hs
    exact hw hd hs le_rfl (h s hs.1).1 (h s hs.1).2.1
  have hi := (inner_int hm hd ht.le hG h).const_mul (2/(m:ℝ))
  refine ⟨(hw0.sub hw1).sub hi,?_⟩
  have hz := kernelW_bottom_mean d t ht
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at hz
  unfold colD boundary
  have h01 : Integrable (fun s => kernelW d t s 0 - weight m (G s)*kernelW d t s (G s)) μ :=
    hw0.sub hw1
  change (∫ s, kernelW d t s 0 ∂μ) = 0 at hz
  rw [integral_sub h01 hi,integral_sub hw0 hw1,hz,integral_const_mul,H_eq hm hd ht.le hG h]
  ring

set_option maxHeartbeats 650000 in
theorem directional (hm : 1 ≤ m) (hG : Measurable G) (hv : Measurable v)
    (hd : d ∈ Icc 0 Real.pi) (ht : 0 < t) (hL : 0 ≤ L) (hε : 0 < ε)
    (ht' : ∀ q ∈ Metric.ball (0:ℝ) ε, 0 ≤ t+q*a ∧ |t+q*a| ≤ T)
    (hb : ∀ s ∈ Ioc (0:ℝ) Real.pi, |v s| ≤ L*s)
    (hc : ∀ q ∈ Metric.ball (0:ℝ) ε, Cap (fun s => G s+q*v s) Y κ) :
    HasDerivAt (fun q : ℝ => H m (fun s => G s+q*v s) d (t+q*a))
      ((-boundary m G d t - (2/(m:ℝ))*H m G d t)*a + source m G v d t) 0 := by
  let P (q s : ℝ) := G s+q*v s
  let Q (q : ℝ) := t+q*a
  let F (q s : ℝ) := inner m d s (P q s) (Q q)
  let F' (q s : ℝ) := colD m d s (P q s) (Q q)*a +
    v s*(weight m (P q s)*K m d (Q q) s (P q s))
  let D (s : ℝ) := (2*kernelWEnvelope d T Y s +
    (2/(m:ℝ))*(κ*rowBound m d T Y s))*|a| + L*rowBound m d T Y s
  have hP (q : ℝ) : Measurable (P q) := hG.add (measurable_const.mul hv)
  have h0 := Metric.mem_ball_self (x := (0:ℝ)) hε
  have h : Cap G Y κ := by simpa only [zero_mul,add_zero] using hc 0 h0
  have hF {q : ℝ} (hq : q ∈ Metric.ball (0:ℝ) ε) : Integrable (F q) μ :=
    inner_int hm hd (ht' q hq).1 (hP q) (hc q hq)
  have hmF : ∀ᶠ q in 𝓝 (0:ℝ), AEStronglyMeasurable (F q) μ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with q hq
    exact (hF hq).aestronglyMeasurable
  obtain ⟨hcol,hci⟩ := colD_integral hm hd ht hG h
  have hsrc := source_int hm hd ht.le hG h hv hL hb
  have hmF' : AEStronglyMeasurable (F' 0) μ := by
    simp only [F',P,Q,zero_mul,add_zero]
    exact ((hcol.mul_const a).add hsrc).aestronglyMeasurable
  have hr := row_integrable m d T Y
  have hD : Integrable D μ :=
    ((((kernelWEnvelope_intervalIntegrable d T Y).1.const_mul 2).add
      ((hr.const_mul κ).const_mul (2/(m:ℝ)))).mul_const |a|).add (hr.const_mul L)
  have hdom : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball (0:ℝ) ε, ‖F' q s‖ ≤ D s := by
    filter_upwards [regular_ae d] with s hs
    intro q hq
    obtain ⟨ha,hy,hk⟩ := hc q hq s hs.1
    obtain ⟨h1,h2⟩ := ht' q hq
    refine (norm_add_le _ _).trans (add_le_add ?_
      (source_le hm hd h1 h2 hL hs ha hy (hb s hs.1)))
    rw [norm_mul,Real.norm_eq_abs a]
    exact mul_le_mul_of_nonneg_right (colD_le hm hd h1 h2 hs ha hy hk) (abs_nonneg _)
  have hdif : ∀ᵐ s ∂μ, ∀ q ∈ Metric.ball (0:ℝ) ε, HasDerivAt (fun x => F x s) (F' q s) q := by
    filter_upwards [regular_ae d] with s hs
    intro q hq
    obtain ⟨h1,h2,h3⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
    have hbase := inner_joint hm d s (P q s) (Q q) a (v s) (hc q hq s hs.1).1 h1 h2 h3
    have hbase' : HasDerivAt (fun x : ℝ => inner m d s (P q s+x*v s) (Q q+x*a))
        (F' q s) ((fun x : ℝ => x-q) q) := by
      simpa only [sub_self,F',colD] using hbase
    have hshift := hbase'.comp (h := fun x : ℝ => x-q) q
      (show HasDerivAt (fun x : ℝ => x-q) 1 q from (hasDerivAt_id q).sub_const q)
    have he : (fun x : ℝ => inner m d s (P q s+x*v s) (Q q+x*a)) ∘ (fun x : ℝ => x-q) =
        fun x => F x s := by
      funext x
      simp only [Function.comp_apply,F,P,Q]
      congr 1 <;> ring
    rw [he,mul_one] at hshift
    exact hshift
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := μ) (x₀ := (0:ℝ)) (ε := ε) (bound := D)
    hε hmF (hF h0) hmF' hdom hD hdif).2.const_mul (1/(4*Real.pi))
  have hd0 : 1/(4*Real.pi) * (∫ s, F' 0 s ∂μ) =
      (-boundary m G d t - (2/(m:ℝ))*H m G d t)*a + source m G v d t := by
    simp only [F',P,Q,zero_mul,add_zero]
    rw [integral_add (hcol.mul_const a) hsrc,integral_mul_const,← hci,source]
    ring
  rw [hd0] at hi
  apply hi.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with q hq
  exact H_eq hm hd (ht' q hq).1 (hP q) (hc q hq)

theorem height_deriv (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 < t)
    (hG : Measurable G) (h : Cap G Y κ) :
    HasDerivAt (H m G d) (-boundary m G d t - (2/(m:ℝ))*H m G d t) t := by
  have hq (q : ℝ) (hq : q ∈ Metric.ball (0:ℝ) t) : 0 ≤ t+q*1 ∧ |t+q*1| ≤ 2*t := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hq
    rw [mul_one,abs_le]
    exact ⟨by linarith,by linarith,by linarith⟩
  have hi := directional (v := fun _ => 0) hm hG measurable_const hd ht (le_refl 0) ht hq
    (fun _ _ => by simp) (Y := Y) (κ := κ) (fun _ _ => by simpa using h)
  simp only [zero_mul,mul_zero,add_zero,mul_one,source,integral_zero] at hi
  have hf : HasDerivAt (fun q => H m G d (t+q)) (-boundary m G d t - (2/(m:ℝ))*H m G d t)
      ((fun x => x-t) t) := by simpa only [sub_self] using hi
  have hx := hf.comp (h := fun x : ℝ => x-t) t ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,add_sub_cancel,mul_one,add_sub_cancel_left,
    show ∀ x : ℝ, t+(x-t)=x from fun _ => by ring] using hx

#print axioms directional
#print axioms height_deriv
end
end VortexM2.Sector
