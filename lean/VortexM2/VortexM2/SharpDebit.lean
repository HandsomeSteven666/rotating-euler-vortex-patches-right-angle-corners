import VortexM2.SharpDeep

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem body_integral (hd : d ∈ Span) (ht : High d t) :
    Integrable ((Ioc t endY).indicator (bodyCost t)) (heightMeasure (8/5)) ∧
    94/100*t^2*Real.log (endY/t)+13/100*t^2 ≤
      ∫ y, (Ioc t endY).indicator (bodyCost t) y ∂heightMeasure (8/5) := by
  have h := bounds hd ht
  have hp := h.1
  have he : 0 < endY := by norm_num [endY]
  obtain ⟨hi,hj,_⟩ := Tip.powers hp he
  have hh : (∫ s in t..endY, (s^2)⁻¹) = -(endY⁻¹) - (-t⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -(s⁻¹)) _ hj
    intro s hs
    convert (hasDerivAt_inv ((lt_min hp he).trans_le hs.1).ne').neg using 1
    ring
  have i := hi.const_mul (94/100*t^2)
  have j := hj.const_mul (156/1000*t^3)
  have k : IntervalIntegrable (bodyCost t) volume t endY := i.add j
  obtain ⟨ia,ha⟩ := crop hp.le (by linarith [h.2.2.1,hd.1]) (by norm_num [endY]) k
  refine ⟨ia,?_⟩
  rw [ha]
  unfold bodyCost
  rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hh,integral_inv_of_pos hp he,add_le_add_iff_left]
  have hu : t ≤ 121/100000 := by linarith [hd.2,ht.2]
  have hs : t^3*t⁻¹ = t^2 := by field_simp; ring
  unfold endY
  norm_num
  linarith only [hs,mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t]

end
end VortexM2.Sharp
