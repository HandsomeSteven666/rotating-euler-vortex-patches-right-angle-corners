import VortexM2.ContactArcLower
import VortexM2.EdgeSegment

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem front_integral (ht : t ∈ Ioc 0 (8/5)) :
    Integrable (frontBound t) (heightMeasure (8/5)) ∧
    -(4004/1000)*t^2 ≤ ∫ y, frontBound t y ∂heightMeasure (8/5) := by
  have c : Continuous (fun z : ℝ => 364/100*t+63/10*(t-2*z)) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub
      (continuous_const.mul continuous_id')))
  have hp := ht.1
  have hh := half_pos hp
  obtain ⟨ia,ha⟩ := clip_ok (continuous_const.mul continuous_id' :
    Continuous (fun z : ℝ => 133/100*z)) ht
  obtain ⟨ib,hb⟩ := clip_ok c (show t/2 ∈ Ioc 0 (8/5) from
    ⟨hh,by linarith [ht.2]⟩)
  obtain ⟨ic,hc⟩ := crop hh.le (half_le_self hp.le) ht.2
    ((Tip.powers hh hp).1.const_mul (182/100*t^2))
  have ie : Integrable (tariff t) (heightMeasure (8/5)) := ib.add ic
  refine ⟨ia.sub ie,?_⟩
  unfold frontBound
  rw [integral_sub ia ie,ha]
  unfold tariff
  rw [integral_add ib ic,hb,hc,
    intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.sub (continuous_const.mul
        continuous_id'))).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,integral_inv_of_pos hh hp,
    show t/(t/2) = 2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (sq_nonneg t),sq_nonneg t]

end
end VortexM2.ContactArc
