import VortexM2.FiveRectangle
import VortexM2.LogMean

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def logs (x v s : ℝ) := (Real.log (kernelN (s-x) v)+Real.log (kernelN (s+x) v))/2

theorem logs_cont (x : ℝ) (hv : v ≠ 0) : Continuous (logs x v) := by
  have h : Continuous (fun u => Real.log (kernelN u v)) :=
    (continuous_const.sub Real.continuous_cos).log (fun s => (kernelN_angle_pos hv s).ne')
  exact ((h.comp (continuous_id'.sub continuous_const)).add
    (h.comp (continuous_id'.add continuous_const))).div_const _

theorem cos_integral (n : ℕ) (z : ℝ) (hn : n ≠ 0) :
    (∫ s in (0:ℝ)..z, Real.cos (n*s)) = Real.sin (n*z)/n := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have h (s : ℝ) : HasDerivAt (fun u => Real.sin (n*u)/n) (Real.cos (n*s)) s := by
    convert ((Real.hasDerivAt_sin (n*s)).comp s ((hasDerivAt_id' s).const_mul (n:ℝ))).div_const
      (n:ℝ) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)]
  simp

def freq (n : ℕ) (x z : ℝ) := 2*Real.cos (n*x)*Real.sin (n*z)/(n:ℝ)^2

theorem pair_sum (hr : |r| < 1) (x z : ℝ) :
    HasSum (fun n : ℕ => freq n x z * r^n)
      (-(∫ s in (0:ℝ)..z, Real.log ‖(1:ℂ)-(r:ℂ)*polarUnit (s-x)‖ +
                             Real.log ‖(1:ℂ)-(r:ℂ)*polarUnit (s+x)‖)) := by
  have hpoint (s : ℝ) : HasSum
      (fun n : ℕ => ((2 * Real.cos ((n:ℝ)*x) * r^n)/(n:ℝ))*Real.cos ((n:ℝ)*s))
      (-(Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s-x)‖ +
        Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s+x)‖)) := by
    convert (hasSum_cos_log hr (s-x)).add (hasSum_cos_log hr (s+x)) using 1
    · funext n
      simp only [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
      ring
    · ring
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℕ) s => ((2 * Real.cos ((n:ℝ)*x) * r^n)/(n:ℝ))*Real.cos ((n:ℝ)*s))
    (a := (0:ℝ)) (b := z) (μ := volume)
    (fun n _ => 2*|r|^n)
    (fun n => (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun s _ => by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg
        (show (0:ℝ) ≤ (n:ℝ) by exact_mod_cast Nat.zero_le n), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((n:ℝ)*x)) (by norm_num : (0:ℝ) ≤ 2))
        (pow_nonneg (abs_nonneg r) n)
      simp only [mul_one] at h1
      refine (mul_le_of_le_one_right (div_nonneg (by positivity) (by positivity))
        (Real.abs_cos_le_one _)).trans ?_
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      exact div_le_self (by positivity) hn'))
    (ae_of_all _ (fun _ _ => (summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left 2))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun s _ => hpoint s))
  rw [intervalIntegral.integral_neg] at hs
  convert hs using 1
  funext n
  rw [intervalIntegral.integral_const_mul]
  by_cases h : n = 0
  · simp [freq,h]
  rw [cos_integral n z h,freq]
  ring

end
end VortexM2.Five
