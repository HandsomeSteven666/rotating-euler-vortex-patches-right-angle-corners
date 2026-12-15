import VortexM2.SixBudget

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def calm (y : ℝ) := roof-level + Real.log (Real.cosh (y-level)) -
  Real.log (Real.cosh (roof-y)) - shift*kernelU Real.pi y

theorem calm_int (a b : ℝ) : IntervalIntegrable (weighted calm) volume a b := by
  have h (x : ℝ) : Real.cosh x ≠ 0 := (Real.cosh_pos _).ne'
  have hc : Continuous calm := by
    apply Continuous.sub _ (continuous_const.mul Barrier.ui)
    exact (continuous_const.add ((Real.continuous_cosh.comp
      (continuous_id'.sub continuous_const)).log (fun _ => h _))).sub
      ((Real.continuous_cosh.comp (continuous_const.sub continuous_id')).log (fun _ => h _))
  exact ((weight_cont 6).mul hc).intervalIntegrable _ _

theorem log_add (v : ℝ) : Real.log (Real.cosh v) =
    Real.log (1+Real.exp (-(2*v)))+v-Real.log 2 := by
  have h := Arch.C_log 0 v
  rw [zero_sub,Real.cosh_neg,mul_zero,Real.exp_zero,one_mul,pow_two,← Real.exp_add,
    show -v+-v = -(2*v) by ring,sub_zero] at h
  exact h

theorem extra (v : ℝ) :
    (1-v)/2 ≤ Real.log (1+Real.exp (-(2*v))) := by
  let a := Real.exp (-(2*v))
  have ha : 0 < a := Real.exp_pos _
  have hh : 0 < 1+a := by positivity
  have h1 := Arch.log_line (by positivity : 0 < 4*a) hh
  have h2 := Arch.log_line (by norm_num : (0:ℝ) < 4/3) hh
  have h3 : Real.log (4*a) = 2*Real.log 2-2*v := by
    rw [Real.log_mul (by norm_num) ha.ne',show (4:ℝ)=2*2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    unfold a
    rw [Real.log_exp]
    ring
  have h4 : 1/4 ≤ Real.log (4/3) := by
    have h := Arch.log_line (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 4/3)
    rw [Real.log_one] at h
    linarith
  rw [h3] at h1
  change (1-v)/2 ≤ Real.log (1+a)
  apply le_of_mul_le_mul_right _ hh
  have h := mul_le_mul_of_nonneg_right
    (by linarith only [h4,two_thirds_lt_log_two] : 2 ≤ 2*Real.log 2+3*Real.log (4/3)) hh.le
  linarith only [h1,h2,h]

theorem calm_id (y : ℝ) :
    price false y = calm y + Real.log (1+Real.exp (-(2*(roof-y)))) := by
  simp only [price,Bool.false_eq_true,if_false,calm,log_add (roof-y)]
  ring

theorem calm_le (y : ℝ) : calm y ≤ price false y := by
  rw [calm_id]
  exact le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))

theorem cost_le (hx : x ∈ Icc 0 roof) : area calm x ≤ cost false x :=
  intervalIntegral.integral_mono_on hx.1 (calm_int _ _) (parts (full false).1 hx).1
    (fun y _ => mul_le_mul_of_nonneg_left (calm_le _) (Vertical.wpos 6 y).le)

end
end VortexM2.Six
