import VortexM2.FoldCommon

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

theorem size2 (i : Dozen.Id) : Size (Dozen.ratio i) (102/5) := by
  refine ⟨?_,(Gram.f_int i).abs,Margin.abs_f_small i⟩
  have hp : Continuous (Dozen.poly i) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (chebEval_continuous j)
  unfold Dozen.ratio
  apply Measurable.div
  · exact hp.measurable.comp (by unfold Dozen.arg Dozen.coord; fun_prop)
  fun_prop

theorem solo_le (hs : s ∈ Ioc 0 Real.pi) : major Solo.ratio s ≤ 2/3 := by
  have hp := hs.1
  have hh : 0 < 11*(s+1/4)^2 := by positivity
  rw [major,Solo.ratio,div_mul_eq_mul_div,abs_div,abs_of_pos hh,div_le_iff₀ hh,abs_le]
  constructor
  · linarith only [sq_nonneg (s-1/4),hp,sq_nonneg s,pow_pos hp 3]
  have hq : s+4 ≤ 22/3 := by linarith only [hs.2,Real.pi_lt_d2]
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg s),hp]

theorem size3 : Size Solo.ratio (21/10) := by
  have hm : Measurable Solo.ratio := by unfold Solo.ratio;fun_prop
  have hc : Integrable (fun _ => (2:ℝ)/3) phaseMeasure :=
    (continuous_const.intervalIntegrable _ _).1
  have h : ∀ᵐ s ∂phaseMeasure, major Solo.ratio s ≤ 2/3 :=
    (Sector.regular_ae 0).mono (fun _ hs => solo_le hs.1)
  have hi : Integrable (major Solo.ratio) phaseMeasure := by
    refine hc.mono' (continuous_abs.measurable.comp (hm.mul measurable_id)).aestronglyMeasurable ?_
    filter_upwards [h] with s hs
    rwa [Real.norm_of_nonneg (show 0 ≤ major Solo.ratio s from abs_nonneg _)]
  refine ⟨hm,hi,(integral_mono_ae hi hc h).trans ?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero]
  linarith only [Real.pi_lt_d2]

end
end VortexM2.Fold
