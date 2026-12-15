import VortexM2.CeilingPenalty

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem scale_mono (hd : d ∈ Ioc 0 Real.pi) (ha : a ∈ Ioc 0 d) :
    a*endpointWeight a ≤ d*endpointWeight d := by
  have hh := Real.log_nonneg ((one_le_div hd.1).mpr hd.2)
  unfold endpointWeight
  rw [Real.log_div Real.pi_pos.ne' ha.1.ne']
  have hx := mul_le_mul_of_nonneg_right ha.2 hh
  rw [Real.log_div Real.pi_pos.ne' hd.1.ne'] at hx ⊢
  linarith only [hx,Tip.tangent hd.1 ha.1]

theorem penalty_cost (ha : a ∈ Ioc 0 1) :
    Integrable (penalty a) phaseMeasure ∧
    (∫ s, penalty a s ∂phaseMeasure) ≤ 5*(a*endpointWeight a) := by
  have hp := ha.1
  have h : a ≤ Real.pi := by linarith [ha.2,Real.pi_gt_three]
  have i : IntervalIntegrable (fun _ : ℝ => (3:ℝ)) volume 0 a :=
    continuous_const.intervalIntegrable _ _
  have j : IntervalIntegrable (fun _ : ℝ => Real.log a) volume 0 a :=
    continuous_const.intervalIntegrable _ _
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl hp.le h i
  obtain ⟨ib,eb⟩ := Tip.onPhase le_rfl hp.le h
    ((j.sub intervalIntegral.intervalIntegrable_log').const_mul (4:ℝ))
  obtain ⟨ic,ec⟩ := Tip.onPhase hp.le h le_rfl ((Tip.powers hp Real.pi_pos).1.const_mul (3*a))
  have he : 1 ≤ Real.log (Real.pi/a) := by
    apply (Real.le_log_iff_exp_le (div_pos Real.pi_pos hp)).mpr
    exact Wall.exp_one.trans ((by linarith [Real.pi_gt_three] : (68:ℝ)/25 ≤ Real.pi).trans
      (le_div_self Real.pi_pos.le hp ha.2))
  refine ⟨(ia.add'' ib).add ic,?_⟩
  unfold penalty refund endpointWeight
  rw [integral_add (ia.add'' ib) ic,integral_add ia ib,ea,eb,ec,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_inv_of_pos hp
      Real.pi_pos,intervalIntegral.integral_sub j intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,integral_log,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

theorem total_lower (hd : d ∈ Ioc 0 Real.pi) :
    -(5*(d*endpointWeight d)) ≤ ∫ s, Corner.J d s ∂phaseMeasure := by
  have hp := lt_min hd.1 zero_lt_one
  obtain ⟨i,h⟩ := penalty_cost (a := min d 1) ⟨hp,min_le_right _ _⟩
  have hi := integral_mono_ae i.neg (full_int hd) ((regular_ae d).mono fun _ hs =>
    penalty_point hd hs)
  simp only [Pi.neg_apply,integral_neg] at hi
  linarith only [hi,h,scale_mono hd (a := min d 1) ⟨hp,min_le_left _ _⟩]

theorem absolute (hd : d ∈ Ioc 0 Real.pi) :
    |boundaryMultiplier old d (old d)/(d*endpointWeight d)| ≤ 2/5 := by
  refine abs_le.mpr ⟨?_,upper hd⟩
  rw [boundary_two,boundary]
  change -(2/5) ≤ 1/(4*Real.pi)*(∫ s, Corner.J d s ∂phaseMeasure)/(d*endpointWeight d)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (scale_pos hd),le_div_iff₀ (by positivity)]
  linarith only [total_lower hd,
    mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (scale_pos hd).le,scale_pos hd]

#print axioms absolute

end
end VortexM2.Ceiling
