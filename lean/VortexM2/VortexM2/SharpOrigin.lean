import VortexM2.SharpBend

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem log34 : Real.log 34 ≤ 353/100 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 53/100) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show (353/100:ℝ)=(3:ℕ)*1+53/100 by norm_num,Real.exp_add,Real.exp_nat_mul]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (show (2718:ℝ)/1000 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 3
  exact le_trans (by norm_num) (mul_le_mul he h (by norm_num) (by positivity))

theorem at_zero : crestValue 0 ≤ 353/100 := by
  have hp := peak_pos 0
  have hb : peak 0 ≤ 7072/10000 := by nlinarith [peak_sq 0]
  have ha : 0 < 1-peak 0 := by linarith
  have h : crestValue 0 = ray 0 (peak 0+1) - ray 0 (1-peak 0) := by
    unfold crestValue arc
    linarith only [congrArg (fun x => x*peak 0)
      (stationary (by constructor <;> norm_num : (0:ℝ) ∈ Near))]
  rw [h,ray,ray,← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_log (by positivity) ?_).trans log34
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hb,peak_sq 0]

theorem bend_bound (hv : v ∈ Near) :
    8/(peak v*(1+4*v^2)) ≤ 1132/100-18*v^2 := by
  have hp := peak_pos v
  rw [div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ hv.1 hv.2 2
  have h0 : 0 ≤ 1132/100-18*v^2 := by linarith
  have hu := mul_le_mul_of_nonneg_left (peak_range hv).1
    (show 0 ≤ (1132/100-18*v^2)*(1+4*v^2) by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_right hh (sq_nonneg v),sq_nonneg v]

theorem first_bound (hv : v ∈ Near) :
    slopeValue v ≤ -(628/100) + 1132/100*v-6*v^3 := by
  let f (x : ℝ) := 1132/100*x-6*x^3
  have h := growth (f := slopeValue) (g := f) hv.1 (by
    intro x hx
    have he : x ∈ Near := ⟨hx.1,hx.2.trans hv.2⟩
    refine ⟨_,_,slope_deriv he,((hasDerivAt_id' x).const_mul (1132/100)).sub
      ((hasDerivAt_pow 3 x).const_mul 6),?_⟩
    norm_num
    linarith only [bend_bound he])
  have h0 : slopeValue 0 = -2*Real.pi := by simp [slopeValue,bend]
  unfold f at h
  linarith only [h,h0,Real.pi_gt_d2]

end
end VortexM2.Sharp
