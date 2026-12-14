import VortexM2.CapTwelve

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
def gap (m : ℕ) := 2/((12:ℕ):ℝ) - 2/(m:ℝ)
def err (y : ℝ) := 2*(4*weight 12 y - weight 12 y*y) - (5/2)*kernelU Real.pi y

theorem gp (hm : 12 ≤ m) : 0 ≤ gap m := sub_nonneg.mpr
  (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hm))

theorem shift (m : ℕ) (y : ℝ) : weight m y = weight 12 y * Real.exp (gap m*y) := by
  rw [weight,weight,← Real.exp_add,gap]
  congr 1
  ring

theorem ui : Continuous (kernelU Real.pi) := continuous_const.add (Real.continuous_sinh.div
  (Real.continuous_cosh.sub continuous_const) (fun y => (Npi y).ne'))

theorem ec : Continuous err := (continuous_const.mul ((continuous_const.mul
    (weight_cont 12)).sub ((weight_cont 12).mul continuous_id'))).sub (continuous_const.mul ui)

theorem U_total : 6 ≤ ∫ y in (0:ℝ)..4, kernelU Real.pi y := by
  have hd (x : ℝ) : HasDerivAt (fun y => y+Real.log (kernelN Real.pi y)) (kernelU Real.pi x) x :=
    (hasDerivAt_id' x).add (((Real.hasDerivAt_cosh x).sub_const (Real.cos Real.pi)).log (Npi x).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (ui.intervalIntegrable _ _),
    log_form,show kernelN Real.pi 0 = 2 by norm_num [kernelN]]
  have h := Real.log_le_log (Real.exp_pos 4) (le_add_of_nonneg_left zero_le_one)
  rw [Real.log_exp] at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem moment : (∫ y in (0:ℝ)..4, weight 12 y*y) =
    rectPotential (2/((12:ℕ):ℝ)) 4 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4)]
  exact rect_total (by decide) (by norm_num)

theorem E_total : (∫ y in (0:ℝ)..4, err y) ≤ -1 := by
  have hi := (weight_cont 12).intervalIntegrable (μ := volume) 0 4
  have hj := ((weight_cont 12).mul continuous_id').intervalIntegrable (μ := volume) 0 4
  unfold err
  rw [intervalIntegral.integral_sub (((hi.const_mul _).sub hj).const_mul _)
    ((ui.intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hi.const_mul _) hj,
    intervalIntegral.integral_const_mul,weight_integral (by decide),moment]
  linarith only [A12,R12,U_total]

theorem change_A (hm : 12 ≤ m) : 5*gap m ≤ height m 4 - height 12 4 := by
  have hh : (∫ y in (0:ℝ)..4, gap m*(weight 12 y*y)) ≤
      (∫ y in (0:ℝ)..4, weight m y - weight 12 y) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 4)
      ((((weight_cont 12).mul continuous_id').intervalIntegrable _ _).const_mul _)
      (((weight_cont m).sub (weight_cont 12)).intervalIntegrable _ _)
    intro y _
    rw [shift m y]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (gap m*y))
      (Vertical.wpos 12 y).le]
  rw [intervalIntegral.integral_const_mul,moment,intervalIntegral.integral_sub
    ((weight_cont m).intervalIntegrable _ _) ((weight_cont 12).intervalIntegrable _ _),
    weight_integral (by omega : 1 ≤ m),weight_integral (by decide)] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left R12 (gp hm)]
#print axioms E_total
#print axioms change_A

end
end VortexM2.Barrier
