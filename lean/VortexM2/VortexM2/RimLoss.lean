import VortexM2.RimWeight

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem cost :
    IntervalIntegrable loss volume high roof ∧ (∫ y in high..roof, loss y) ≤ 29/25 := by
  have he : Real.exp (7/25) ∈ Icc (13/10) (4/3) := by
    simpa using Arch.exp_bounds (arg := 7/25) (l := 13/10) (h := 4/3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hl := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<4/3)).mpr he.2
  have h := intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 4/3)
  have hi : IntervalIntegrable (fun y => Real.log (roof-y)) volume high roof := by
    simpa only [sub_zero,show roof-4/3 = high by norm_num [roof,high]] using
      (h.comp_sub_left roof).symm
  have j : IntervalIntegrable (fun _ => (21:ℝ)/50) volume high roof :=
    continuous_const.intervalIntegrable _ _
  refine ⟨j.sub (hi.const_mul _),?_⟩
  unfold loss
  rw [intervalIntegral.integral_sub j (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_comp_sub_left,sub_self,show roof-high = 4/3 by norm_num [roof,high],
    integral_log]
  norm_num
  linarith only [hl]

def bound (b y : ℝ) := (Real.pi-b) *
    ((Ioc high roof).indicator loss y - (Ioc low high).indicator (fun _ => (29:ℝ)/10) y)

theorem interval {g : ℝ → ℝ} (ha : 0 ≤ a) (hb : b ≤ roof) (hab : a ≤ b)
    (hi : IntervalIntegrable g volume a b) :
    Integrable ((Ioc a b).indicator g) (heightMeasure roof) ∧
      (∫ y, (Ioc a b).indicator g y ∂heightMeasure roof) = ∫ y in a..b, g y := by
  have he := inter_eq_left.mpr (Ioc_subset_Ioc ha hb)
  rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,integral_indicator measurableSet_Ioc,
    heightMeasure,Measure.restrict_restrict measurableSet_Ioc,he,intervalIntegral.integral_of_le hab]
  exact ⟨hi.1,rfl⟩

theorem bound_int (hb : b ≤ Real.pi) :
    Integrable (bound b) (heightMeasure roof) ∧
      (∫ y, bound b y ∂heightMeasure roof) ≤ 0 := by
  obtain ⟨i,he⟩ := interval (by norm_num [high]) le_rfl (by norm_num [high,roof]) cost.1
  obtain ⟨j,hf⟩ := interval (a := low) (b := high) (by norm_num [low])
    (by norm_num [roof,high]) (by norm_num [low,high])
    ((continuous_const (y := (29:ℝ)/10)).intervalIntegrable _ _)
  refine ⟨(i.sub j).const_mul _,?_⟩
  unfold bound
  rw [integral_const_mul,integral_sub i j,he,hf,intervalIntegral.integral_const,smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb)
  rw [show high-low = 2/5 by norm_num [low,high]]
  linarith only [cost.2]

end
end VortexM2.Rim
