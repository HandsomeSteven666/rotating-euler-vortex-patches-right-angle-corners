import VortexM2.MarginTight
import VortexM2.GramToll

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

open Gram QPoly
variable (i : Dozen.Id)

theorem square130 :
    (∫ s in (0:ℝ)..Real.pi, f i s ^ 2) ≤ 130 := by
  have hbound : (∫ x in (0:ℝ)..chart Real.pi, eval (gram i) x) ≤ 130 := by
    refine (intervalIntegral.integral_mono_interval le_rfl chart_end.1 chart_end.2
      (Filter.Eventually.of_forall (fun x => gram_nonneg i x)) ((gram_cont i).intervalIntegrable _ _)).trans ?_
    rw [integral_area]
    exact_mod_cast Margin.checked i
  have hc : ContinuousOn slope (uIcc 0 Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun s hs => pow_ne_zero _ (Dozen.shifted hs).ne')
  have h := intervalIntegral.integral_comp_mul_deriv (f := chart)
    (fun s hs => chart_deriv (by rwa [uIcc_of_le Real.pi_pos.le] at hs)) hc (gram_cont i)
  rw [show chart 0 = 0 by simp [chart,Dozen.coord]] at h
  refine (le_of_eq ((intervalIntegral.integral_congr ?_).trans h)).trans hbound
  rw [uIcc_of_le Real.pi_pos.le]
  exact fun _ hs => sub_eval i hs

theorem abs_f_small : (∫ s, |f i s| ∂phaseMeasure) ≤ 102/5 := by
  have hi : Integrable (fun s => f i s ^ 2) phaseMeasure :=
    (((Dozen.ratio_cont i).mul continuousOn_id).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := square130 i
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
  linarith only [hb,h,Real.pi_lt_d4]

theorem reduced_two : (∫ s, |toll (Dozen.ratio i) s| ∂phaseMeasure) ≤ 816 := by
  refine (integral_mono_ae (toll_int (Dozen.ratio_cont i)).abs
    ((f_int i).abs.const_mul 40) ((Sector.regular_ae 0).mono fun _ hs => toll_le i hs.1)).trans ?_
  rw [integral_const_mul]
  linarith only [abs_f_small i]

#print axioms reduced_two

end
end VortexM2.Margin
