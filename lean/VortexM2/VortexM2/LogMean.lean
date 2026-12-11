import VortexM2.PoissonMean
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open MeasureTheory Filter
namespace VortexM2

theorem hasSum_cos_log {r : ℝ} (hr : |r| < 1) (s : ℝ) :
    HasSum (fun n : ℕ => (r^n * Real.cos ((n:ℝ)*s))/(n:ℝ))
      (-Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖) := by
  have h : ‖(r : ℂ)*polarUnit s‖ < 1 := by
    simpa [norm_mul, polarUnit_norm, Complex.norm_real, Real.norm_eq_abs] using hr
  have H := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log h)
  simp only [ContinuousLinearMap.coe_coe, Complex.reCLM_apply, mul_pow, polarUnit_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, Complex.log_re] at H
  exact H

theorem log_norm_half_mean {r : ℝ} (hr : |r| < 1) :
    (∫ s in (0 : ℝ)..Real.pi, Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖) = 0 := by
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℕ) s => (r^n * Real.cos ((n:ℝ)*s))/(n:ℝ))
    (a := (0:ℝ)) (b := Real.pi) (μ := volume)
    (fun n _ => |r|^n)
    (fun n => ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun s _ => by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by exact_mod_cast Nat.zero_le n)]
      apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
      exact mul_le_mul_of_nonneg_left
        ((Real.abs_cos_le_one _).trans (by exact_mod_cast hn : (1:ℝ) ≤ n))
        (pow_nonneg (abs_nonneg _) _)))
    (ae_of_all _ (fun _ _ => summable_geometric_of_lt_one (abs_nonneg r) hr))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun s _ => hasSum_cos_log hr s))
  have he (n : ℕ) :
      (∫ s in (0:ℝ)..Real.pi, (r^n * Real.cos ((n:ℝ)*s))/(n:ℝ)) = 0 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, int_cos_nat_mul]
    by_cases h : n = 0 <;> simp [h]
  simp only [he, intervalIntegral.integral_neg] at hs
  simpa using hs.unique (hasSum_zero (α := ℝ) (β := ℕ))

theorem kernelN_log_half_mean {y : ℝ} (hy : 0 < y) :
    (∫ s in (0 : ℝ)..Real.pi, Real.log (kernelN s y)) =
      Real.pi * (y - Real.log 2) := by
  let r := Real.exp (-y)
  have hrpos : 0 < r := Real.exp_pos _
  have hr : |r| < 1 := by
    rw [abs_of_pos hrpos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hp : Continuous polarUnit := by
    convert (Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul (continuous_const (y := Complex.I))) using 1
    funext s
    apply Complex.ext <;> simp only [polarUnit, Function.comp_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add]
  have hC : Continuous (fun s => ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖) :=
    (continuous_const.sub (continuous_const.mul hp)).norm
  have hn (s : ℝ) : ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖ ≠ 0 := by
    intro hz
    have hz' := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hz))
    rw [norm_one, norm_mul, polarUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] at hz'
    linarith
  have hlog : Continuous (fun s => Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖) := hC.log hn
  have he (s : ℝ) : Real.log (kernelN s y) =
      (y-Real.log 2) + 2 * Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖ := by
    rw [kernelN_as_norm_square, Real.log_mul (by positivity) (pow_ne_zero _ (hn s)),
      Real.log_div (Real.exp_pos y).ne' (by norm_num), Real.log_exp, Real.log_pow]
    norm_num
  simp_rw [he]
  rw [intervalIntegral.integral_add
    ((continuous_const : Continuous (fun _ : ℝ => y-Real.log 2)).intervalIntegrable (μ := volume) 0 Real.pi)
    ((continuous_const.mul hlog).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    log_norm_half_mean hr, intervalIntegral.integral_const]
  simp

theorem log_norm_shifted_pair_mean {r : ℝ} (hr : |r| < 1) (d : ℝ) :
    (∫ s in (0 : ℝ)..Real.pi,
      Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s-d)‖ +
      Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s+d)‖) = 0 := by
  have hpoint (s : ℝ) : HasSum
      (fun n : ℕ => ((2 * Real.cos ((n:ℝ)*d) * r^n)/(n:ℝ))*Real.cos ((n:ℝ)*s))
      (-(Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s-d)‖ +
        Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s+d)‖)) := by
    convert (hasSum_cos_log hr (s-d)).add (hasSum_cos_log hr (s+d)) using 1
    · funext n
      simp only [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
      ring
    · ring
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℕ) s => ((2 * Real.cos ((n:ℝ)*d) * r^n)/(n:ℝ))*Real.cos ((n:ℝ)*s))
    (a := (0:ℝ)) (b := Real.pi) (μ := volume)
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
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((n:ℝ)*d)) (by norm_num : (0:ℝ) ≤ 2))
        (pow_nonneg (abs_nonneg r) n)
      simp only [mul_one] at h1
      refine (mul_le_of_le_one_right (div_nonneg (by positivity) (by positivity))
        (Real.abs_cos_le_one _)).trans ?_
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      exact div_le_self (by positivity) hn'))
    (ae_of_all _ (fun _ _ => (summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left 2))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun s _ => hpoint s))
  have he (n : ℕ) :
      (∫ s in (0:ℝ)..Real.pi, ((2 * Real.cos ((n:ℝ)*d) * r^n)/(n:ℝ))*Real.cos ((n:ℝ)*s)) = 0 := by
    rw [intervalIntegral.integral_const_mul, int_cos_nat_mul]
    by_cases h : n = 0 <;> simp [h]
  simp only [he, intervalIntegral.integral_neg] at hs
  simpa using hs.unique (hasSum_zero (α := ℝ) (β := ℕ))

theorem kernelN_log_shifted_pair_mean {y : ℝ} (hy : y ≠ 0) (d : ℝ) :
    (∫ s in (0 : ℝ)..Real.pi,
      Real.log (kernelN (s-d) y) + Real.log (kernelN (s+d) y)) =
      2*Real.pi*(|y|-Real.log 2) := by
  let a := |y|
  let r := Real.exp (-a)
  have ha : 0 < a := abs_pos.mpr hy
  have hrpos : 0 < r := Real.exp_pos _
  have hr : |r| < 1 := by
    rw [abs_of_pos hrpos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hp : Continuous polarUnit := by
    convert (Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul (continuous_const (y := Complex.I))) using 1
    funext s
    apply Complex.ext <;> simp only [polarUnit, Function.comp_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add]
  have hC : Continuous (fun s => ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖) :=
    (continuous_const.sub (continuous_const.mul hp)).norm
  have hn (s : ℝ) : ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖ ≠ 0 := by
    intro hz
    have hz' := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hz))
    rw [norm_one, norm_mul, polarUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] at hz'
    linarith
  have hlog : Continuous (fun s => Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖) := hC.log hn
  have hcosh : Real.cosh y = Real.cosh a := by
    rcases le_total 0 y with h | h
    · simp [a, abs_of_nonneg h]
    · simp [a, abs_of_nonpos h]
  have he (s : ℝ) : Real.log (kernelN s y) =
      (a-Real.log 2) + 2 * Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit s‖ := by
    have hEq : kernelN s y = kernelN s a := by simp only [kernelN, hcosh]
    rw [hEq, kernelN_as_norm_square, Real.log_mul (by positivity) (pow_ne_zero _ (hn s)),
      Real.log_div (Real.exp_pos a).ne' (by norm_num), Real.log_exp, Real.log_pow]
    norm_num
  have hlog2 : Continuous (fun s =>
      Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s-d)‖ + Real.log ‖(1 : ℂ)-(r:ℂ)*polarUnit (s+d)‖) :=
    (hlog.comp (continuous_id.sub continuous_const)).add (hlog.comp (continuous_id.add continuous_const))
  simp_rw [he, show ∀ A X Y : ℝ, A + 2*X + (A + 2*Y) = 2*A+2*(X+Y) from fun A X Y => by ring]
  rw [intervalIntegral.integral_add
    ((continuous_const : Continuous (fun _ : ℝ => 2*(a-Real.log 2))).intervalIntegrable (μ := volume) 0 Real.pi)
    ((continuous_const.mul hlog2).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [log_norm_shifted_pair_mean hr d, intervalIntegral.integral_const]
  simp
  ring

end VortexM2
#print axioms VortexM2.kernelN_log_half_mean

#print axioms VortexM2.kernelN_log_shifted_pair_mean
