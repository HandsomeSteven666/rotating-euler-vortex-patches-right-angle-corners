import VortexM2.EdgeFarLog

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem far_int (hd : d ∈ Zone) (ht : largeT d t) :
    Integrable ((Ioc (t+d) (8/5)).indicator (farFee d t)) (heightMeasure (8/5)) ∧
    (∫ y, (Ioc (t+d) (8/5)).indicator (farFee d t) y ∂heightMeasure (8/5)) ≤
      189/100*d^2 := by
  have hp := hd.1
  have ht0 := (bounds hd ht).1
  have hb := (bounds hd ht).2.2.2
  have h0 : 0 < 8/5-t := by linarith
  have h1 := add_pos ht0 hp
  obtain ⟨ia,ib,he⟩ := Tip.powers hp h0
  have ic := (Tip.powers h1 (by norm_num : (0:ℝ) < 8/5)).1
  have id' : IntervalIntegrable (fun y => (y-t)⁻¹) volume (t+d) (8/5) := by
    simpa only [sub_add_cancel,add_comm d t] using ia.comp_sub_right t
  have ie : IntervalIntegrable (fun y => ((y-t)^2)⁻¹) volume (t+d) (8/5) := by
    simpa only [sub_add_cancel,add_comm d t] using ib.comp_sub_right t
  have hi := (id'.sub ic).const_mul (2*d^2)
  have hj := ie.const_mul (d^3/4)
  have hk : IntervalIntegrable (farFee d t) volume (t+d) (8/5) := hi.add hj
  obtain ⟨il,hl⟩ := crop h1.le hb le_rfl hk
  refine ⟨il,?_⟩
  rw [hl]
  unfold farFee
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub id' ic,
    intervalIntegral.integral_comp_sub_right (fun z : ℝ => z⁻¹),
    intervalIntegral.integral_comp_sub_right (fun z : ℝ => (z^2)⁻¹),add_sub_cancel_left,
    integral_inv_of_pos hp h0,integral_inv_of_pos h1 (by norm_num)]
  have hx : d^3*d⁻¹=d^2 := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left (brief hd ht) (sq_nonneg d),
    mul_le_mul_of_nonneg_left he (pow_nonneg hp.le 3),hx]

end
end VortexM2.Edge
