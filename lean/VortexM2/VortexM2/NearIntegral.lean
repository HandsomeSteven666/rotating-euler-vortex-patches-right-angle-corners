import VortexM2.NearKernel

open MeasureTheory Set Filter
namespace VortexM2

theorem correctionH_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ correctionH t := by
  unfold correctionH
  rw [← Real.exp_zero]
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem correctionH_le_height (t : ℝ) : correctionH t ≤ t := by
  unfold correctionH
  linarith [Real.add_one_le_exp (-t)]

theorem bounded_W_inner_bound {d s b t B : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (h0 : Real.cos s < 1) (hm : Real.cos (s-d) < 1) (hp : Real.cos (s+d) < 1)
    (hWb : ∀ y ∈ Icc (0:ℝ) b, |kernelW d t s y| ≤ B) :
    |innerResidual d s b t| ≤ b*B +
      2*t*(∫ y in (0:ℝ)..b, Real.exp (-y)*kernelU s y) := by
  let w (y : ℝ) := Real.exp (-y)
  let K := kernelCorrected d t s
  let U := kernelU s
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt h0 y)
      (kernelN_ne_of_cos_lt hm (t-y)) (kernelN_ne_of_cos_lt hp (t-y))).continuousAt
  have hU : Continuous U := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt h0))
  have hw : Continuous w := Real.continuous_exp.comp continuous_neg
  have hK : Continuous K := hW.sub (continuous_const.mul hU)
  have hA : Continuous (fun y => (2*t)*(w y*U y)) := continuous_const.mul (hw.mul hU)
  have hBB : Continuous (fun y => B+(2*t)*(w y*U y)) := continuous_const.add hA
  have hh := intervalIntegral.integral_mono_on hb
    ((hw.mul hK).abs.intervalIntegrable (μ := volume) 0 b)
    (hBB.intervalIntegrable (μ := volume) 0 b) ?_
  · have hf := intervalIntegral.abs_integral_le_integral_abs (f := fun y => w y*K y) (μ := volume) hb
    rw [intervalIntegral.integral_add
      ((continuous_const : Continuous (fun _ : ℝ => B)).intervalIntegrable (μ := volume) 0 b)
      (hA.intervalIntegrable (μ := volume) 0 b), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul] at hh
    exact hf.trans (by simpa only [sub_zero, smul_eq_mul] using hh)
  · intro y hy
    have his : 0 ≤ U y := by
      unfold U kernelU
      exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy.1)
        (le_of_lt (sub_pos.mpr (h0.trans_le (Real.one_le_cosh y)))))
    have hw0 : 0 ≤ w y := (Real.exp_pos _).le
    have hw1 : w y ≤ 1 := by
      dsimp [w]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    have hcor0 := correctionH_nonneg_of_nonneg ht
    have hcor := correctionH_le_height t
    have hKb : |K y| ≤ |kernelW d t s y|+2*correctionH t*U y := by
      dsimp [K]
      unfold kernelCorrected
      apply (abs_sub _ _).trans
      simp only [abs_mul, abs_of_nonneg his, abs_of_nonneg hcor0,
        abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), U]
      exact le_rfl
    rw [abs_mul, abs_of_nonneg hw0]
    apply (mul_le_mul_of_nonneg_left hKb hw0).trans
    rw [mul_add, show w y*(2*correctionH t*U y) = 2*correctionH t*(w y*U y) by ring]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hWb y hy) hw0).trans
      (mul_le_of_le_one_left hB hw1))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcor (by norm_num)) (mul_nonneg hw0 his))

noncomputable def nearAngularCap : ℝ := 5*Real.pi+Real.pi^2*5^2/2

theorem near_inner_bound {d s b t : ℝ}
    (hd : 0 < d) (hdπ : 5*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hs : 0 < s) (hnear : s ≤ 4*d) (hmiss : s ≠ d) (hb : 0 ≤ b) (hb5 : b ≤ 5*s) :
    |innerResidual d s b t| ≤ 20*d*nearWEnvelope (s/d)+4*d*nearAngularCap := by
  have hsπ : s ≤ Real.pi := by linarith
  have hD : d ∈ Icc (0:ℝ) Real.pi := ⟨hd.le, by linarith⟩
  have hS : s ∈ Ioc (0:ℝ) Real.pi := ⟨hs,hsπ⟩
  have hn : s ≠ 2*Real.pi-d := by intro he; linarith [Real.pi_pos]
  obtain ⟨hc,hm,hp⟩ := regular_cos_angles hD hS hmiss hn
  have hB := bounded_W_inner_bound hb ht0 (nearWEnvelope_nonneg (s/d)) hc hm hp
    (fun y hy => near_kernelW_uniform hd hdπ ht0 ht hs hnear hmiss hy.1 (hy.2.trans hb5))
  have hU := (angular_inner_bound hs hsπ hb (by norm_num) hb5).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hsπ (by norm_num : (0:ℝ) ≤ 5)) _)
  have hC : 0 ≤ nearAngularCap := by unfold nearAngularCap; positivity
  exact hB.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith : b ≤ 20*d) (nearWEnvelope_nonneg (s/d)))
    ((mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ (2:ℝ)*t)).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2*t ≤ 4*d) hC)))

theorem nearWEnvelope_scale {d : ℝ} (hd : 0 < d) :
    (∫ s in (0:ℝ)..(4*d), nearWEnvelope (s/d)) = d*(∫ x in (0:ℝ)..4, nearWEnvelope x) := by
  rw [intervalIntegral.integral_comp_div nearWEnvelope hd.ne']
  simp only [smul_eq_mul, zero_div]
  rw [show (4:ℝ)*d/d=4 by exact mul_div_cancel_right₀ _ hd.ne']

theorem near_integral_from_envelope {J₀ : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hi' : IntervalIntegrable J₀ volume 0 (4*d))
    (hpt : ∀ s ∈ Ioc (0:ℝ) (4*d), s ≠ d →
      |J₀ s| ≤ 20*d*nearWEnvelope (s/d)+4*d*nearAngularCap) :
    |∫ s in (0:ℝ)..(4*d), J₀ s| ≤
      d^2*(20*(∫ x in (0:ℝ)..4, nearWEnvelope x)+16*nearAngularCap) := by
  have hd₀ : 0 ≤ 4*d := by positivity
  have hb : IntervalIntegrable (fun s => nearWEnvelope (s/d)) volume 0 (4*d) := by
    have h := nearWEnvelope_integrable.comp_mul_left d⁻¹
    simpa only [div_eq_mul_inv, inv_inv, zero_mul, mul_zero, mul_comm] using h
  have hE : IntervalIntegrable (fun s => (20*d)*nearWEnvelope (s/d)+4*d*nearAngularCap)
      volume 0 (4*d) := (hb.const_mul _).add (continuous_const.intervalIntegrable _ _)
  have h := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := J₀) hd₀
  have hm : (∫ s in (0:ℝ)..(4*d), |J₀ s|) ≤
      ∫ s in (0:ℝ)..(4*d), (20*d)*nearWEnvelope (s/d)+4*d*nearAngularCap := by
    simp_rw [intervalIntegral.integral_of_le hd₀]
    apply integral_mono_ae hi'.abs.1 hE.1
    let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (4*d))
    have hx := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) (4*d)) measurableSet_Ioc
    have hn : ∀ᵐ s ∂μ, s ≠ d := ae_restrict_of_ae (by
      rw [ae_iff]
      simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton d)
    filter_upwards [hx,hn] with s hs hsd
    exact hpt s hs hsd
  refine h.trans (hm.trans_eq ?_)
  rw [intervalIntegral.integral_add (hb.const_mul (20*d)) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, nearWEnvelope_scale hd, intervalIntegral.integral_const]
  simp
  ring

theorem near_integral_O_d_squared {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd : 0 < d) (hdπ : 5*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 5*s) :
    |∫ s in (0:ℝ)..(4*d), innerResidual d s (G s) t| ≤
      d^2*(20*(∫ x in (0:ℝ)..4, nearWEnvelope x)+16*nearAngularCap) := by
  have h4 : 4*d ≤ Real.pi := by linarith
  have hi : IntervalIntegrable (fun s => innerResidual d s (G s) t) volume 0 Real.pi :=
    (corrected_subgraph_fubini hG hd.le (by linarith) ht0 hY h0 hcap).1
  have hi' : IntervalIntegrable (fun s => innerResidual d s (G s) t) volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤4*d)]
    exact hi.1.mono_set (Ioc_subset_Ioc_right h4)
  exact near_integral_from_envelope hd hi' (fun s hs hsd => by
    have hs' : s ∈ Ioc (0:ℝ) Real.pi := ⟨hs.1,hs.2.trans h4⟩
    exact near_inner_bound hd hdπ ht0 ht hs.1 hs.2 hsd (h0 s hs') (hcone s hs'))


end VortexM2
#print axioms VortexM2.near_integral_O_d_squared
