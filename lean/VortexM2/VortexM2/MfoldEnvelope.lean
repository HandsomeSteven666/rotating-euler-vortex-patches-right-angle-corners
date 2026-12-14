import VortexM2.MfoldColumn

open Set MeasureTheory Filter Topology
namespace VortexM2.Sector
noncomputable section

abbrev μ := (volume : Measure ℝ).restrict (Ioc 0 Real.pi)
def Regular (d s : ℝ) := s ∈ Ioc 0 Real.pi ∧ s ≠ d ∧ s ≠ 2*Real.pi-d
def Cap (G : ℝ → ℝ) (Y κ : ℝ) :=
  ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s ∧ G s ≤ Y ∧ G s ≤ κ*s
def rowBound (m : ℕ) (d T Y s : ℝ) := Real.pi * kernelWEnvelope d T Y s + m*(3*Real.pi+2)

variable {m : ℕ} {G : ℝ → ℝ} {d s b t y T Y κ : ℝ}

theorem regular_ae (d : ℝ) : ∀ᵐ s ∂μ, Regular d s := by
  have hn (q : ℝ) : ∀ᵐ s ∂μ, s ≠ q := ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc,hn d,hn (2*Real.pi-d)] with s h a b
  exact ⟨h,a,b⟩

theorem weight_le (m : ℕ) (hy : 0 ≤ y) : weight m y ≤ 1 := by
  unfold weight
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) hy)

theorem hu (hs : s ∈ Ioc 0 Real.pi) (hy : 0 ≤ y) :
    s * |weight m y * kernelU s y| ≤ 3*Real.pi + 2 := by
  have hn : 0 ≤ kernelU s y := by
    rcases hy.eq_or_lt with h | h
    · simp [← h,kernelU]
    · exact kernelU_height_nonneg h
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ weight m y from (Real.exp_pos _).le) hn)]
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hn (weight_le m hy)).trans
    (kernelU_le_three_add_two_div hs.1 hs.2)) hs.1.le).trans ?_
  rw [mul_add,mul_div_cancel₀ _ hs.1.ne']
  linarith [hs.2]

theorem hw (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (ht : |t| ≤ T)
    (hy : 0 ≤ y) (hb : y ≤ Y) :
    |weight m y * kernelW d t s y| ≤ kernelWEnvelope d T Y s := by
  rw [abs_mul,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le m hy)).trans
    (kernelW_abs_le_envelope hd hs.1 hs.2.1 hs.2.2 ((abs_nonneg _).trans ht) ht hy hb)

theorem hk (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (ht : 0 ≤ t) (ht' : |t| ≤ T) (hy : 0 ≤ y) (hb : y ≤ Y) :
    s * |weight m y * K m d t s y| ≤ rowBound m d T Y s := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hh : |2*height m t| ≤ (m:ℝ) := by
    have hh0 : 0 ≤ height m t := div_nonneg (sub_nonneg.mpr (weight_le m ht)) (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*height m t),height,← mul_div_assoc,
      div_le_iff₀ (by positivity),show (m:ℝ)*(2/m)=2 by field_simp]
    linarith [show 0 < weight m t from Real.exp_pos _]
  rw [K,mul_sub, mul_left_comm (weight m y) (2*height m t)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.1.1.le).trans ?_
  rw [mul_add,abs_mul (2*height m t),mul_left_comm s |2*height m t|]
  exact add_le_add (mul_le_mul hs.1.2 (hw hd hs ht' hy hb) (abs_nonneg _) Real.pi_pos.le)
    (mul_le_mul hh (hu hs.1 hy) (mul_nonneg hs.1.1.le (abs_nonneg _)) hm0.le)

theorem integrated (hb : 0 ≤ b) (hc : b ≤ κ*s) (hs : 0 < s)
    (f : ℝ → ℝ) {A : ℝ} (ha : 0 ≤ A) (h : ∀ y ∈ Ioc (0:ℝ) b, s*|f y| ≤ A) :
    ‖∫ y in (0:ℝ)..b, f y‖ ≤ κ*A := by
  have he : ∀ y ∈ uIoc (0:ℝ) b, ‖f y‖ ≤ A/s := by
    rw [uIoc_of_le hb]
    intro y hy
    rw [Real.norm_eq_abs,le_div_iff₀ hs,mul_comm]
    exact h y hy
  refine (intervalIntegral.norm_integral_le_of_norm_le_const he).trans ?_
  rw [sub_zero,abs_of_nonneg hb]
  refine (mul_le_mul_of_nonneg_left hc (div_nonneg ha hs.le)).trans_eq ?_
  field_simp
  ring

theorem row_integrable (m : ℕ) (d T Y : ℝ) : Integrable (rowBound m d T Y) μ :=
  (((kernelWEnvelope_intervalIntegrable d T Y).1).const_mul Real.pi).add
    (integrable_const (m*(3*Real.pi+2)))

theorem inner_bound (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (ht : 0 ≤ t) (ht' : |t| ≤ T) (hb : 0 ≤ b) (hY : b ≤ Y) (hc : b ≤ κ*s) :
    ‖inner m d s b t‖ ≤ κ*rowBound m d T Y s :=
  integrated hb hc hs.1.1 _ ((mul_nonneg hs.1.1.le (abs_nonneg _)).trans
    (hk hm hd hs ht ht' hb hY)) (fun _ hy => hk hm hd hs ht ht' hy.1.le (hy.2.trans hY))

theorem meas_inner (hG : Measurable G) (h : Cap G Y κ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    AEStronglyMeasurable (fun s => ∫ y in (0:ℝ)..G s, f (s,y)) μ := by
  let A := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ G p.1}
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hG.comp measurable_fst))
  have hi : StronglyMeasurable (fun s : ℝ => ∫ y : ℝ, A.indicator f (s,y)) :=
    (hf.indicator ha).stronglyMeasurable.integral_prod_right'
  apply hi.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc] with s hs
  rw [intervalIntegral.integral_of_le (h s hs).1,← integral_indicator measurableSet_Ioc]
  rfl

theorem inner_int (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 ≤ t)
    (hG : Measurable G) (h : Cap G Y κ) :
    Integrable (fun s => inner m d s (G s) t) μ := by
  refine ((row_integrable m d |t| Y).const_mul κ).mono' (meas_inner hG h
    (fun p => weight m p.2 * K m d t p.1 p.2) ?_) ?_
  · unfold K kernelW kernelDminus kernelDplus kernelU kernelN weight
    fun_prop
  filter_upwards [regular_ae d] with s hs
  obtain ⟨ha,hb,hc⟩ := h s hs.1
  exact inner_bound hm hd hs ht le_rfl ha hb hc

theorem H_eq (hm : 1 ≤ m) (hd : d ∈ Icc 0 Real.pi) (ht : 0 ≤ t)
    (hG : Measurable G) (h : Cap G Y κ) :
    H m G d t = 1/(4*Real.pi) * ∫ s, inner m d s (G s) t ∂μ := by
  let J (s : ℝ) := ∫ y in (0:ℝ)..G s, weight m y * kernelU s y
  let W (s : ℝ) := ∫ y in (0:ℝ)..G s, weight m y * kernelW d t s y
  have hi : Integrable J μ := by
    refine (integrable_const (κ*(3*Real.pi+2))).mono' (meas_inner hG h
      (fun p => weight m p.2 * kernelU p.1 p.2) ?_) ?_
    · unfold kernelU kernelN weight; fun_prop
    filter_upwards [regular_ae d] with s hs
    obtain ⟨ha,_,hc⟩ := h s hs.1
    exact integrated ha hc hs.1.1 _ (by positivity) (fun _ hy => hu hs.1 hy.1.le)
  have he : W =ᵐ[μ] fun s => inner m d s (G s) t + (2*height m t) * J s := by
    filter_upwards [regular_ae d] with s hs
    obtain ⟨a,b,c⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
    have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
      (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt a y)
        (kernelN_ne_of_cos_lt b (t-y)) (kernelN_ne_of_cos_lt c (t-y))).continuousAt
    have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
      (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
    have hK : Continuous (K m d t s) := hW.sub (continuous_const.mul hU)
    dsimp only [W,inner,J]
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (((weight_cont m).mul hK).intervalIntegrable _ _)
      ((continuous_const.mul ((weight_cont m).mul hU)).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [K]
    ring
  unfold H potential flux
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le Real.pi_pos.le]
  change 1/(4*Real.pi) * (∫ s, W s ∂μ) - height m t * (1/(2*Real.pi)*(∫ s, J s ∂μ)) = _
  rw [integral_congr_ae he,integral_add (inner_int hm hd ht hG h)
    (hi.const_mul _),integral_const_mul]
  ring

#print axioms H_eq
end
end VortexM2.Sector
