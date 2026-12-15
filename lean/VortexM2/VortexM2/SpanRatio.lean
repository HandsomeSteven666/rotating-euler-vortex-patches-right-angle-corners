import VortexM2.AxisRatios

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem first_poly (hz : z ∈ Icc (-1) 1) : |Dozen.poly 0 z| ≤ 102400 := by
  have he : (∑ j ∈ Finset.range 8, |(Dozen.data.getD 0 []).getD j 0|) ≤ (102400:ℤ) := by
    decide +kernel
  unfold Dozen.poly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ j ∈ Finset.range 8, |((Dozen.data.getD 0 []).getD j 0 : ℝ)|)
    (Finset.sum_le_sum ?_) (by exact_mod_cast he)
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (chebEval_abs_le_one j hz.1 hz.2)

theorem first_ratio (hs : s ∈ Ioc 0 (1/10)) : |Dozen.ratio 0 s| ≤ 1600 := by
  have hp := hs.1
  have hc : 0 ≤ Dozen.coord s := div_nonneg hp.le (by positivity)
  have hh : Dozen.coord s ≤ 1/2 := by
    rw [Dozen.coord,div_le_iff₀ (by positivity)]
    linarith only [hs.2]
  have he : Dozen.arg s ∈ Icc (-1) 1 := by
    unfold Dozen.arg
    constructor <;> linarith only [hc,hh]
  rw [Dozen.ratio,abs_div,abs_of_pos (by positivity : 0 < 1024*(s+1/4)^2),
    div_le_iff₀ (by positivity)]
  linarith only [first_poly he,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4)
    (le_add_of_nonneg_left hp.le) 2]

structure Size (P : ℝ → ℝ) : Prop where
  meas : Measurable P
  int : Integrable (fun s => |P s|) phaseMeasure
  bound : (∫ s, |P s| ∂phaseMeasure) ≤ 364

theorem size2 : Size (Dozen.ratio 0) := by
  have hi : Integrable (Dozen.ratio 0) phaseMeasure :=
    ((Dozen.ratio_cont 0).intervalIntegrable_of_Icc Real.pi_pos.le).1
  refine ⟨(ratio2 0).meas,hi.abs,?_⟩
  have ht : IntervalIntegrable (fun _ : ℝ => (1600:ℝ)) volume 0 (1/10) :=
    continuous_const.intervalIntegrable _ _
  obtain ⟨ha,hb⟩ := Tip.onPhase le_rfl (by norm_num) (by linarith [Real.pi_gt_three]) ht
  have hj := (Gram.f_int 0).abs.const_mul (10:ℝ)
  refine (integral_mono_ae hi.abs (ha.add'' hj) ?_).trans ?_
  · filter_upwards [regular_ae 0] with s hs
    change _ ≤ (Ioc 0 (1/10)).indicator (fun _ => (1600:ℝ)) s + 10 * |Gram.f 0 s|
    rcases le_or_gt s (1/10) with hx|hx
    · have hz : s ∈ Ioc 0 (1/10) := ⟨hs.1.1,hx⟩
      rw [indicator_of_mem hz]
      exact (first_ratio hz).trans (le_add_of_nonneg_right (by positivity))
    rw [indicator_of_not_mem (show s ∉ Ioc 0 (1/10) from fun h => hx.not_le h.2),
      Gram.f,abs_mul,abs_of_pos hs.1.1]
    linarith only [mul_le_mul_of_nonneg_left hx.le (abs_nonneg (Dozen.ratio 0 s))]
  rw [integral_add ha hj,hb,intervalIntegral.integral_const,smul_eq_mul,integral_const_mul]
  linarith only [Margin.abs_f_small 0]

theorem size3 : Size Solo.ratio := by
  have he : ∀ᵐ s ∂phaseMeasure, |Solo.ratio s| ≤ 50 := by
    filter_upwards [regular_ae 0] with s hs
    have hp := hs.1.1
    have ht : s ≤ 4 := hs.1.2.trans Real.pi_lt_four.le
    rw [Solo.ratio,abs_div,abs_of_pos (by positivity : 0 < 11*(s+1/4)^2),
      div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith only [sq_nonneg s,hp,ht]
  have hi : Integrable Solo.ratio phaseMeasure :=
    (const_int 50).mono' ratio3.meas.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using he)
  refine ⟨ratio3.meas,hi.abs,(integral_mono_ae hi.abs (const_int 50) he).trans ?_⟩
  rw [const_value]
  linarith only [Real.pi_lt_four]

end
end VortexM2.Span
