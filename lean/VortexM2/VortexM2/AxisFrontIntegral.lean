import VortexM2.AxisFront

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem peak_int (d : ℝ) : IntervalIntegrable (peak d) volume 0 (2*d) :=
  (continuous_const.intervalIntegrable _ _).sub (log_shift_intervalIntegrable _ _ _)

theorem peak_mass (d : ℝ) : ∫ s in (0:ℝ)..2*d, peak d s = 2*d := by
  have hi : IntervalIntegrable (fun _ : ℝ => Real.log d) volume 0 (2*d) :=
    continuous_const.intervalIntegrable _ _
  unfold peak
  rw [intervalIntegral.integral_sub hi (log_shift_intervalIntegrable _ _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_comp_sub_right Real.log,
    integral_log,zero_sub,show 2*d-d=d by ring,Real.log_neg_eq_log]
  ring

theorem linear_peak (d : ℝ) :
    IntervalIntegrable (fun s => s*peak d s) volume 0 (2*d) ∧
      (∫ s in (0:ℝ)..2*d, s*peak d s) = 2*d^2 := by
  have hi : IntervalIntegrable (fun s => s*peak d s) volume 0 (2*d) :=
    (peak_int d).continuousOn_mul continuousOn_id
  refine ⟨hi,?_⟩
  have he (s : ℝ) : (2*d-s)*peak d (2*d-s) = 2*d*peak d s - s*peak d s := by
    rw [peak,show 2*d-s-d= -(s-d) by ring,Real.log_neg_eq_log,peak]
    ring
  have ha := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=2*d)
    (fun s => s*peak d s) (2*d)
  simp only [sub_self,sub_zero,he] at ha
  rw [intervalIntegral.integral_sub ((peak_int d).const_mul _) hi,
    intervalIntegral.integral_const_mul,peak_mass] at ha
  linarith only [ha]

theorem front_price (d : ℝ) : IntervalIntegrable (front d) volume 0 (2*d) ∧
    (∫ s in (0:ℝ)..2*d, front d s) = 89/5*d^2 := by
  have ha : IntervalIntegrable (fun s => (5:ℝ)/2*s) volume 0 (2*d) :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have hb := (linear_peak d).1.const_mul (2:ℝ)
  have hc : IntervalIntegrable (fun _ : ℝ => 22/5*d) volume 0 (2*d) :=
    continuous_const.intervalIntegrable _ _
  refine ⟨(ha.add hb).add hc,?_⟩
  unfold front
  rw [intervalIntegral.integral_add (ha.add hb) hc,intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    (linear_peak d).2,intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

end
end VortexM2.Axis
