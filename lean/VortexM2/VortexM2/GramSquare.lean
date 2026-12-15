import VortexM2.GramArea

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

open QPoly
variable (i : Dozen.Id)

def f (i : Dozen.Id) (s : ℝ) := Dozen.ratio i s * s

theorem sub_eval (_hs : s ∈ Icc 0 Real.pi) :
    f i s ^ 2 = (eval (gram i) ∘ chart) s * slope s := by
  have he : (65/32)*chart s - 1 = Dozen.arg s := by
    unfold chart Dozen.arg
    ring
  rw [Function.comp_apply,gram_eval,he]
  unfold f Dozen.ratio chart Dozen.coord slope
  generalize s + 1/4 = a
  ring

theorem square :
    (∫ s in (0:ℝ)..Real.pi, f i s ^ 2) ≤ 140 := by
  have hc : ContinuousOn slope (uIcc 0 Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun s hs => pow_ne_zero _ (Dozen.shifted hs).ne')
  have h := intervalIntegral.integral_comp_mul_deriv (f := chart)
    (fun s hs => chart_deriv (by rwa [uIcc_of_le Real.pi_pos.le] at hs)) hc (gram_cont i)
  rw [show chart 0 = 0 by simp [chart,Dozen.coord]] at h
  refine (le_of_eq ((intervalIntegral.integral_congr ?_).trans h)).trans (mass_chart i)
  rw [uIcc_of_le Real.pi_pos.le]
  exact fun _ hs => sub_eval i hs

theorem f_int : Integrable (f i) phaseMeasure :=
  ((Dozen.ratio_cont i).mul continuousOn_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem abs_f : (∫ s, |f i s| ∂phaseMeasure) ≤ 22 := by
  have hi : Integrable (fun s => f i s ^ 2) phaseMeasure :=
    (((Dozen.ratio_cont i).mul continuousOn_id).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := square i
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at h
  have h0 : Integrable (fun _ : ℝ => (49:ℝ)) phaseMeasure :=
    (continuous_const.intervalIntegrable 0 Real.pi).1
  have he : (∫ _ : ℝ, (49:ℝ) ∂phaseMeasure) = Real.pi * 49 := by
    rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hb := integral_mono ((f_int i).abs.const_mul 14) (hi.add'' h0) (fun s => by
    change 14 * |f i s| ≤ f i s ^ 2 + 49
    nlinarith only [sq_nonneg (|f i s|-7),sq_abs (f i s)])
  rw [integral_const_mul,integral_add hi h0,he] at hb
  unfold phaseMeasure at *
  linarith only [hb,h,Real.pi_lt_d2]

#print axioms abs_f

end
end VortexM2.Gram
