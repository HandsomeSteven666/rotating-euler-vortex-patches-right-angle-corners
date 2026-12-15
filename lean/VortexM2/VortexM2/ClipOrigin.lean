import VortexM2.ClipTest

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

variable {p : ℝ}

theorem half_mass (hp : p ∈ Ioc 0 Real.pi) :
    ∫ s, toll 0 p s ∂phaseMeasure = 2*p := by
  have hc : IntervalIntegrable (fun _ => Real.log p) volume 0 p :=
    continuous_const.intervalIntegrable _ _
  have he : Ioc (0-p) (0+p) ∩ Ioc 0 Real.pi = Ioc 0 p := by
    rw [Ioc_inter_Ioc,zero_add,max_eq_right (by linarith [hp.1] : 0-p ≤ 0),min_eq_left hp.2]
  rw [toll,integral_indicator measurableSet_Ioc,phaseMeasure,
    Measure.restrict_restrict measurableSet_Ioc,he,← intervalIntegral.integral_of_le hp.1.le]
  simp only [sub_zero]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hc intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,smul_eq_mul,integral_log]
  ring

def extra (m : ℕ) (F : ℝ → ℝ) (p s : ℝ) :=
  2 * (Sector.weight m (F s) * drop p (kernelN s (F s)))

theorem extra_range (m : ℕ) (h : Ridge.Data F) (hp : 0 < p) (hs : s ∈ Ioc 0 Real.pi) :
    extra m F p s ∈ Icc 0 (2*toll 0 p s) := by
  have hx : limit (s-0) ≤ kernelN s (F s) := by
    rw [sub_zero]
    exact kernelN_angular_minorant (by rw [abs_of_pos hs.1]; exact hs.2)
  have hn := (Ridge.lower (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (s:=s) ⟨hs,hs.1.ne',by linarith [hs.2,Real.pi_pos]⟩ 0 (F s)).1
  have ha := drop_pos p hn
  exact ⟨mul_nonneg two_pos.le (mul_nonneg (Real.exp_pos _).le ha),
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left ha (Sector.weight_le m (h.range s hs).1)).trans
      (drop_le hp hs.1.ne' hx)) two_pos.le⟩

theorem extra_out (m : ℕ) (F : ℝ → ℝ) (hp : 0 < p) (hs : s ∈ Ioc 0 Real.pi)
    (he : p ≤ s) : extra m F p s = 0 := by
  have hx : limit s ≤ kernelN s (F s) :=
    kernelN_angular_minorant (by rw [abs_of_pos hs.1]; exact hs.2)
  have hl : limit p ≤ limit s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 2) (by positivity)
  rw [extra,drop_zero (hl.trans hx),mul_zero,mul_zero]

theorem extra_int (m : ℕ) (h : Ridge.Data F) (hp : 0 < p) : Integrable (extra m F p) phaseMeasure := by
  have ha : Integrable (toll 0 p) phaseMeasure := (toll_part 0 p 0 Real.pi).1
  have hm : Measurable (extra m F p) := by
    have hf := h.meas
    unfold extra drop kernelN Sector.weight
    fun_prop
  refine (ha.const_mul (2:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Sector.regular_ae 0] with s hs
  have he := extra_range m h hp hs.1
  rw [Real.norm_eq_abs,abs_of_nonneg he.1]
  exact he.2

def fee0 (m : ℕ) (F : ℝ → ℝ) (p : ℝ) := ∫ s, extra m F p s ∂phaseMeasure

theorem fee0_bounds (m : ℕ) (h : Ridge.Data F) (hp : p ∈ Ioc 0 Real.pi) :
    fee0 m F p ∈ Icc 0 (4*p) := by
  have ha : Integrable (toll 0 p) phaseMeasure := (toll_part 0 p 0 Real.pi).1
  constructor
  · exact integral_nonneg_of_ae ((Sector.regular_ae 0).mono fun _ hs => (extra_range m h hp.1 hs.1).1)
  refine (integral_mono_ae (extra_int m h hp.1) (ha.const_mul (2:ℝ))
    ((Sector.regular_ae 0).mono fun _ hs => (extra_range m h hp.1 hs.1).2)).trans_eq ?_
  rw [integral_const_mul,half_mass hp]
  ring

end
end VortexM2.Clip
