import VortexM2.CeilingCancel

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem credit_int (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (credit d) phaseMeasure ∧
    (∫ s, credit d s ∂phaseMeasure) = 4*d := by
  obtain ⟨i,hi⟩ := zero_turn hd
  have j : IntervalIntegrable (fun _ => Real.log d) volume 0 d :=
    continuous_const.intervalIntegrable _ _
  have k := (j.sub intervalIntegral.intervalIntegrable_log').const_mul (4:ℝ)
  obtain ⟨l,hl⟩ := Tip.onPhase le_rfl hd.1.le hd.2 k
  refine ⟨i.add l,?_⟩
  unfold credit refund
  rw [integral_add i l,hi,hl,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub j intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,smul_eq_mul,integral_log]
  ring

theorem price (hd : d ∈ Ioc 0 Real.pi) : 1/(1+d/2)*4 ≤ 1+endpointWeight d := by
  have hp := hd.1
  have h := (Edge.mean hp hd.2).1
  have ha : 4/(1+d/2) ≤ 4*Real.pi/(Real.pi+d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp.le,hp]
  rw [show 1/(1+d/2)*4 = 4/(1+d/2) by ring]
  apply ha.trans
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' hp.ne',div_le_iff₀ (by positivity)]
  linarith only [h]

theorem turn_cost (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (fun s => 1/(1+d/2)*credit d s) phaseMeasure ∧
    (∫ s, 1/(1+d/2)*credit d s ∂phaseMeasure) ≤ (1+endpointWeight d)*d := by
  obtain ⟨i,hi⟩ := credit_int hd
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,hi,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price hd) hd.1.le

end
end VortexM2.Ceiling
