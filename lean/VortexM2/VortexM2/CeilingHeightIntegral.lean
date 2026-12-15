import VortexM2.CeilingNumbers

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem lid_cost (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (lid (old d)) phaseMeasure ∧
    (∫ s, lid (old d) s ∂phaseMeasure) ≤ 4*d*(endpointWeight d-1/4) := by
  let t := old d
  have ht : 0 < t := (lt_min hd.1 (half_pos Real.pi_pos)).trans_le (minimum hd)
  have hu : t ≤ 16/5 := (Corner.size hd).2.2
  have hv : t/4 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have ha : 0 < t/4 := by positivity
  have hb : (0:ℝ) < 4/5 := by norm_num
  have h : IntervalIntegrable (fun u => Real.exp (-u)) volume 0 (t/4) :=
    (Real.continuous_exp.comp continuous_id'.neg).intervalIntegrable _ _
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl ha.le hv (h.const_mul (2*t))
  obtain ⟨ib,eb⟩ := Tip.onPhase ha.le hv le_rfl
    ((Tip.powers ha Real.pi_pos).1.const_mul (2*t))
  obtain ⟨ic,ec⟩ := Tip.onPhase hb.le (by linarith [Real.pi_gt_three] : 4/5 ≤ Real.pi)
    le_rfl ((Tip.powers hb Real.pi_pos).1.const_mul (4/5*t))
  have ip := ia.add'' ib
  refine ⟨ip.sub ic,?_⟩
  refine le_trans ?_ (scaled hd (t := t) ⟨ht,(Corner.size hd).2.1⟩)
  change (∫ s, lid t s ∂phaseMeasure) ≤ _
  unfold lid
  rw [integral_sub ip ic,integral_add ia ib,ea,eb,ec,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable _ _),
    Real.exp_zero,integral_inv_of_pos ha Real.pi_pos,integral_inv_of_pos hb Real.pi_pos]
  linarith only [mul_le_mul_of_nonneg_left (base_drop hu) ht.le,
    mul_le_mul_of_nonneg_left base_log ht.le]

end
end VortexM2.Ceiling
