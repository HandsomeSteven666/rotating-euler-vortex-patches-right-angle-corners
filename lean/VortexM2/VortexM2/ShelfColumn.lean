import VortexM2.ShelfControlRow

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (cut corner)
open Margin (w)
variable {M A B H L : ℝ}

def expense (M A B H L : ℝ) :=
  (2*(4+L)*Real.pi+H)*A + (8*B+M*H)*5 + (8*Real.pi*B+12*A+1/320)*Real.pi

theorem avg_angle : (∫ s : ℝ, s ∂phaseMeasure) ≤ 5 := by
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,integral_id]
  nlinarith only [Real.pi_lt_d2,Real.pi_pos]

theorem Control.column (h : Control m F P M A B H L)
    (hf : Continuous F) (hc : ContinuousOn P (Icc 0 Real.pi)) (hi : Integrable C phaseMeasure)
    (he : ∀ s ∈ Ioc 0 Real.pi, |C s - Exchange.profile m F P s| ≤ 1/320) :
    (∫ s, |C s| ∂phaseMeasure) ≤ expense M A B H L := by
  have ha := h.size.int.const_mul (2*(4+L)*Real.pi+H)
  have hb := (show Integrable (fun s : ℝ => s) phaseMeasure from
    (continuous_id'.intervalIntegrable _ _).1).const_mul (8*B+M*H)
  have hh := (show Integrable (fun _ : ℝ => 8*Real.pi*B+12*A+1/320) phaseMeasure from
    (continuous_const.intervalIntegrable _ _).1)
  have hv : (∫ s, |C s| ∂phaseMeasure) ≤ ∫ s, billRow P M A B H L s ∂phaseMeasure :=
    integral_mono_ae hi.abs ((ha.add'' hb).add'' hh)
      ((regular_ae 0).mono fun _ ht => h.row hf hc ht.1 (he _ ht.1))
  refine hv.trans ?_
  unfold billRow expense
  rw [integral_add (ha.add'' hb) hh,integral_add ha hb,constant_integral,
    integral_const_mul,integral_const_mul]
  obtain ⟨hM,hH,hL⟩ := h.positive
  have hB : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans h.integral
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.size.bound (by positivity))
    (mul_le_mul_of_nonneg_left avg_angle (by positivity))) le_rfl

theorem first_int : Integrable (Dozen.q 0) phaseMeasure ∧
    (∫ s, |Dozen.q 0 s| ∂phaseMeasure) ≤ 1000000 := by
  have hi : Integrable (Dozen.q 0) phaseMeasure :=
    (Span.mixed_bound (by decide : 2 ≤ 2) Ridge.data2 Span.size2).1
  refine ⟨hi,(control2.column (clampedCandidate_continuous oldCoefficients)
    (Dozen.ratio_cont 0) hi (fun _ hs => Exchange.bias_two 0 hs)).trans ?_⟩
  unfold expense
  nlinarith only [Real.pi_lt_d2,Real.pi_pos]

theorem solo_int : Integrable Solo.q phaseMeasure ∧
    (∫ s, |Solo.q s| ∂phaseMeasure) ≤ 1300 := by
  have hi : Integrable Solo.q phaseMeasure :=
    (Span.mixed_bound (by decide : 2 ≤ 3) Ridge.data3 Span.size3).1
  refine ⟨hi,(control3.column Solo.profile_F.cont Exchange.solo_cont hi
    (fun _ hs => Exchange.bias_three hs)).trans ?_⟩
  unfold expense
  nlinarith only [Real.pi_lt_d2,Real.pi_pos]

end
end VortexM2.Shelf
