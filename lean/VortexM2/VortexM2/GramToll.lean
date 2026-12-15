import VortexM2.GramSquare
import VortexM2.SoloDensity
import VortexM2.DozenDensity

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def toll (p : ℝ → ℝ) (s : ℝ) := p s * (4 * Real.pi * Low.den s)

theorem toll_int {p : ℝ → ℝ} (h : ContinuousOn p (Icc 0 Real.pi)) :
    Integrable (toll p) phaseMeasure :=
  (h.mul (continuousOn_const.mul Solo.den_cont.continuousOn)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem den_le (hs : s ∈ Ioc 0 Real.pi) : Low.den s ≤ Real.pi * s := by
  have h := Real.log_le_sub_one_of_pos (div_pos Real.pi_pos hs.1)
  have hh : endpointWeight s ≤ Real.pi / s := by
    unfold endpointWeight
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg s)).trans_eq ?_
  have := hs.1
  field_simp
  ring

theorem toll_le (i : Dozen.Id) (hs : s ∈ Ioc 0 Real.pi) :
    |toll (Dozen.ratio i) s| ≤ 40 * |f i s| := by
  have h : 4 * Real.pi * Real.pi ≤ 40 := by nlinarith only [Real.pi_lt_d4,Real.pi_pos]
  rw [toll,abs_mul,abs_of_pos (mul_pos (by positivity) (Low.den_pos hs)),f,
    abs_mul (Dozen.ratio i s),abs_of_pos hs.1,mul_left_comm 40]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (den_le hs) (by positivity : 0 ≤ 4*Real.pi)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hs.1.le

theorem toll_two (i : Dozen.Id) : (∫ s, |toll (Dozen.ratio i) s| ∂phaseMeasure) ≤ 880 := by
  refine (integral_mono_ae (toll_int (Dozen.ratio_cont i)).abs
    ((f_int i).abs.const_mul 40) ((Sector.regular_ae 0).mono fun _ hs => toll_le i hs.1)).trans ?_
  rw [integral_const_mul]
  linarith only [abs_f i]

#print axioms toll_two

end
end VortexM2.Gram
