import VortexM2.EdgeLowBound

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem crop {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 8/5)
    (hi : IntervalIntegrable f volume a b) :
    Integrable ((Ioc a b).indicator f) (heightMeasure (8/5)) ∧
    (∫ s, (Ioc a b).indicator f s ∂(heightMeasure (8/5))) = ∫ s in a..b, f s := by
  have he := inter_eq_left.mpr (Ioc_subset_Ioc ha hb)
  unfold heightMeasure
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,he]
    exact hi.1
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he,
    intervalIntegral.integral_of_le hab]

theorem start_log (hd : d ∈ Zone) : 127/10 ≤ Real.log (endY / start d) := by
  have he : Real.exp (7/10) ≤ 21/10 := by
    have h := Real.exp_bound' (x := (7/10:ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have h1 : Real.exp (127/10) ≤ 350000 := by
    rw [show (127/10:ℝ) = (12:ℕ)*1+7/10 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 12) he
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have ht : 0 < endY := by norm_num [endY]
  apply (Real.le_log_iff_exp_le (div_pos ht hp)).mpr
  apply h1.trans
  rw [le_div_iff₀ hp]
  unfold start endY
  linarith [hd.2]

theorem bonus_int (hd : d ∈ Zone) :
    Integrable (bonus d) (heightMeasure (8/5)) ∧
    507/100*d^2 ≤ ∫ y, bonus d y ∂heightMeasure (8/5) := by
  have hp : 0 < start d := mul_pos (by norm_num) hd.1
  have he : 0 < endY := by norm_num [endY]
  have ha : start d ≤ endY := by unfold start endY; linarith [hd.2]
  obtain ⟨hi,hh⟩ := crop hp.le ha (by norm_num [endY])
    ((Tip.powers hp he).1.const_mul (169/500*d^2))
  have hf : (0:ℝ) < 1/5 := by norm_num
  obtain ⟨hj,hk⟩ := crop he.le (by norm_num [endY] : endY ≤ 1/5) (by norm_num)
    ((Tip.powers he hf).1.const_mul (6/25*d^2))
  refine ⟨hi.add hj,?_⟩
  unfold bonus
  rw [integral_add hi hj,hh,hk,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hp he,integral_inv_of_pos he hf]
  linarith only [mul_le_mul_of_nonneg_left (start_log hd) (sq_nonneg d),
    mul_le_mul_of_nonneg_left wide_log (sq_nonneg d),sq_nonneg d]

theorem fee_int (ht : t ∈ Ioc 0 (8/5)) :
    Integrable (fee t) (heightMeasure (8/5)) ∧
    (∫ y, fee t y ∂heightMeasure (8/5)) = 63/8*t^2 := by
  have c : Continuous (fun z : ℝ => 63/10*(t-2*z)) :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id'))
  obtain ⟨ia,ha⟩ := clip_ok (continuous_const (y := 63/10*t)) ht
  obtain ⟨ib,hb⟩ := clip_ok c (show t/2 ∈ Ioc 0 (8/5) from
    ⟨half_pos ht.1,by linarith [ht.2]⟩)
  refine ⟨ia.add ib,?_⟩
  unfold fee
  rw [integral_add ia ib,ha,hb,intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

end
end VortexM2.Edge
