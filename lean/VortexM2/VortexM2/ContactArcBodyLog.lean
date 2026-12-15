import VortexM2.ContactArcDebit

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem main_log (hd : d ∈ Arc.Inner) (ht : Tall m d t) : 41/10 ≤ Real.log (endY / t) := by
  have he : Real.exp (1/10) ≤ 111/100 := by
    have h := Real.exp_bound' (x := (1/10:ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have h1 : Real.exp (41/10) ≤ 61 := by
    rw [show (41/10:ℝ) = (4:ℕ)*1+1/10 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 4) he
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hp : 0 < t := (tall_bounds hd ht).1
  have he' : 0 < endY := by norm_num [endY]
  apply (Real.le_log_iff_exp_le (div_pos he' hp)).mpr
  apply h1.trans
  rw [le_div_iff₀ hp]
  unfold endY
  linarith [hd.2,ht.2]

theorem ratio_log (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Real.log ((endY-t)/d) ≤ Real.log (endY/t) + 1/5 := by
  have h := tall_bounds hd ht
  have he : 0 < endY := by norm_num [endY]
  have h0 : 0 < endY-t := by linarith [h.2.2.1,hd.1]
  have hh : Real.log (t/d) ≤ 1/5 := by
    apply (Real.log_le_iff_le_exp (div_pos h.1 hd.1)).mpr
    apply ((div_le_iff₀ hd.1).mpr ht.2).trans
    have hx := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    linarith
  rw [Real.log_div h.1.ne' hd.1.ne'] at hh
  rw [Real.log_div h0.ne' hd.1.ne',Real.log_div he.ne' h.1.ne']
  linarith only [hh,Real.log_le_log h0 (sub_le_self endY h.1.le)]

theorem body_integral (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Integrable ((Ioc t endY).indicator (bodyCost t)) (heightMeasure (8/5)) ∧
    94/100*t^2*Real.log (endY/t)+153/1000*t^2 ≤
      ∫ y, (Ioc t endY).indicator (bodyCost t) y ∂heightMeasure (8/5) := by
  have h := tall_bounds hd ht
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
  have hu : t ≤ 121/1000000 := by linarith [hd.2,ht.2]
  have hs : t^3*t⁻¹ = t^2 := by field_simp; ring
  unfold endY
  norm_num
  linarith only [hs,mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t]

end
end VortexM2.ContactArc
