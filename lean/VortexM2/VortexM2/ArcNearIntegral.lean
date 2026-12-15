import VortexM2.ArcNear

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem price_near (hd : 0 < d) :
    IntervalIntegrable (near d) volume 0 (2*d) ∧
    (∫ s in (0:ℝ)..(2*d), near d s) = -(708/1000)*d := by
  have hk (k : ℝ) : IntervalIntegrable (fun _ => k) volume 0 (2*d) :=
    continuous_const.intervalIntegrable _ _
  have hi := (intervalIntegral.intervalIntegrable_log'.sub (hk (Real.log (2*d)))).const_mul (4:ℝ)
  have hj := ((log_shift_intervalIntegrable d 0 (2*d)).sub (hk (Real.log d))).const_mul (1996/1000:ℝ)
  have ha := hk (228/100)
  have hb := ((continuous_pow 2).intervalIntegrable (μ := volume) 0 (2*d)).const_mul (3/5/d^2)
  have hc := ((show Continuous (fun s : ℝ => s) from continuous_id).intervalIntegrable (μ := volume) 0 (2*d)).const_mul (17/100/d)
  refine ⟨(((hi.sub hj).add ha).sub hb).add hc,?_⟩
  unfold near
  rw [intervalIntegral.integral_add (((hi.sub hj).add ha).sub hb) hc,
    intervalIntegral.integral_sub ((hi.sub hj).add ha) hb,
    intervalIntegral.integral_add (hi.sub hj) ha,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log' (hk _),
    intervalIntegral.integral_sub (log_shift_intervalIntegrable _ _ _) (hk _),
    intervalIntegral.integral_comp_sub_right Real.log,zero_sub,show 2*d-d=d by ring,
    integral_log,integral_log,Real.log_neg_eq_log,integral_pow,integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  norm_num
  field_simp
  ring

end
end VortexM2.Arc
