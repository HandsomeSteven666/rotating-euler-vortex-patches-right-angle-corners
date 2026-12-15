import VortexM2.ContactArcTail

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def tailPart (d t y : ℝ) :=
  (Ioc endY (8/5)).indicator (tailFee d t) y - tailCost d t y

theorem remainder_int (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Integrable ((Ioc endY (8/5)).indicator (tailFee d t)) (heightMeasure (8/5)) ∧
    (∫ y, (Ioc endY (8/5)).indicator (tailFee d t) y ∂heightMeasure (8/5)) ≤
      4/100*d^2 := by
  have hp := hd.1
  have hu : endY ≤ 8/5 := by norm_num [endY]
  have ha : 0 < endY-t := by linarith [(tall_bounds hd ht).2.2.1]
  have hb : 0 < 8/5-t := by linarith
  obtain ⟨_,ib,he⟩ := Tip.powers ha hb
  have i : IntervalIntegrable (fun y => ((y-t)^2)⁻¹) volume endY (8/5) := by
    simpa only [sub_add_cancel] using ib.comp_sub_right t
  have j : IntervalIntegrable (tailFee d t) volume endY (8/5) := i.const_mul _
  obtain ⟨ia,hh⟩ := crop (by norm_num [endY]) hu le_rfl j
  refine ⟨ia,?_⟩
  rw [hh]
  unfold tailFee
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun z : ℝ => (z^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 27/10*d^3)).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ ha]
  have hl : 27/10*d ≤ 4/100*(endY-t) := by unfold endY; linarith [ht.2,hd.2]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg d)]

theorem tail_integral (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Integrable (tailPart d t) (heightMeasure (8/5)) ∧
    (∫ y, tailPart d t y ∂heightMeasure (8/5)) ≤
      4/100*d^2-3198/1000*(t^2-d^2) := by
  have he : 0 < endY := by norm_num [endY]
  have hf : (0:ℝ) < 1/5 := by norm_num
  have hl : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨i,h⟩ := remainder_int hd ht
  obtain ⟨j,hj⟩ := crop he.le (by norm_num [endY] : endY ≤ 1/5) (by norm_num)
    ((Tip.powers he hf).1.const_mul (84/100*(t^2-d^2)))
  obtain ⟨k,hk⟩ := crop hf.le (by norm_num : (1:ℝ)/5 ≤ 1/2) (by norm_num)
    ((Tip.powers hf hl).1.const_mul (52/100*(t^2-d^2)))
  have l : Integrable (tailCost d t) (heightMeasure (8/5)) := j.add k
  have hs := sub_nonneg.mpr (pow_le_pow_left₀ hd.1.le (tall_bounds hd ht).2.1 2)
  refine ⟨i.sub l,?_⟩
  unfold tailPart
  rw [integral_sub i l]
  unfold tailCost
  rw [integral_add j k,hj,hk,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_inv_of_pos he hf,integral_inv_of_pos hf hl]
  linarith only [h,mul_le_mul_of_nonneg_left wide_log hs,mul_le_mul_of_nonneg_left half_log hs]

end
end VortexM2.ContactArc
