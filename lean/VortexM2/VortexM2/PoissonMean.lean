import VortexM2.Poisson
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem polarUnit_add (a b : ℝ) : polarUnit (a+b) = polarUnit a * polarUnit b := by
  apply Complex.ext
  · simp [polarUnit, Real.cos_add, Complex.mul_re]
  · simp [polarUnit, Real.sin_add, Complex.mul_im, add_comm]

theorem polarUnit_pow (a : ℝ) (n : ℕ) : polarUnit a ^ n = polarUnit ((n : ℝ)*a) := by
  induction n with
  | zero => simp [polarUnit, Complex.ext_iff]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, polarUnit_add]

theorem hasSum_cos_geom {r : ℝ} (hr : |r| < 1) (s : ℝ) :
    HasSum (fun n : ℕ => r^n * Real.cos ((n:ℝ)*s))
      (((1 : ℂ) - (r : ℂ)*polarUnit s)⁻¹).re := by
  have h : ‖(r : ℂ)*polarUnit s‖ < 1 := by
    simpa [norm_mul, polarUnit_norm, Complex.norm_real, Real.norm_eq_abs] using hr
  have H := (Complex.reCLM.hasSum (hasSum_geometric_of_norm_lt_one h))
  simp only [ContinuousLinearMap.coe_coe, Complex.reCLM_apply, mul_pow, polarUnit_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at H
  exact H

theorem int_cos_nat_mul (n : ℕ) :
    (∫ s in (0 : ℝ)..Real.pi, Real.cos ((n:ℝ)*s)) = if n = 0 then Real.pi else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [if_neg hn]
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => Real.sin ((n:ℝ)*t)/(n:ℝ))
      (Real.cos ((n:ℝ)*s)) s := by
    convert (((Real.hasDerivAt_sin ((n:ℝ)*s)).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).div_const (n:ℝ)) using 1
    field_simp [h0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [Real.sin_nat_mul_pi]

theorem geom_re_mean {r : ℝ} (hr : |r| < 1) :
    (∫ s in (0 : ℝ)..Real.pi, (((1 : ℂ) - (r : ℂ)*polarUnit s)⁻¹).re) = Real.pi := by
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℕ) s => r^n * Real.cos ((n:ℝ)*s))
    (a := (0:ℝ)) (b := Real.pi) (μ := volume)
    (fun n _ => |r|^n)
    (fun n => (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)))
    (ae_of_all _ (fun _ _ => summable_geometric_of_lt_one (abs_nonneg r) hr))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun s _ => hasSum_cos_geom hr s))
  simp_rw [intervalIntegral.integral_const_mul, int_cos_nat_mul] at hs
  have he : (fun n : ℕ => r^n * (if n = 0 then Real.pi else 0)) =
      (fun n : ℕ => if n = 0 then Real.pi else 0) := by
    funext n
    split <;> simp_all
  rw [he] at hs
  have hs' : HasSum (fun n : ℕ => if n = 0 then Real.pi else 0) Real.pi := by
    simpa [Pi.single_apply, eq_comm] using (hasSum_single (α := ℝ) (β := ℕ)
      (f := fun n => if n = 0 then Real.pi else 0) 0 (fun b hb => if_neg hb))
  exact hs.unique hs'

theorem poisson_as_twice_re_sub_one (s y : ℝ) (hy : 0 < y) :
    Real.sinh y / kernelN s y =
    2 * (((1 : ℂ) - (Real.exp (-y) : ℂ)*polarUnit s)⁻¹).re - 1 := by
  set r := Real.exp (-y)
  have hr : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hct : ‖(r : ℂ)*polarUnit s‖ = r := by
    rw [norm_mul, polarUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos (-y))]
  have hne : (1 : ℂ) - (r : ℂ)*polarUnit s ≠ 0 := by
    intro hz
    have hz' := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_one, hct] at hz'
    linarith
  have hN := Complex.normSq_pos.mpr hne
  rw [poisson_ratio_formula, ← Complex.normSq_eq_norm_sq, Complex.inv_re]
  change (1-r^2) / Complex.normSq (1-(r:ℂ)*polarUnit s) =
    2 * ((1-(r:ℂ)*polarUnit s).re / Complex.normSq (1-(r:ℂ)*polarUnit s)) - 1
  field_simp [hN.ne']
  rw [Complex.normSq_eq_norm_sq, norm_sq_one_sub_polar]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, polarUnit, zero_mul, sub_zero]
  ring

theorem poisson_half_mean {y : ℝ} (hy : 0 < y) :
    (∫ s in (0 : ℝ)..Real.pi, Real.sinh y / kernelN s y) = Real.pi := by
  have hr : |Real.exp (-y)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hsignal : Continuous (fun s : ℝ =>
      (((1 : ℂ) - (Real.exp (-y) : ℂ)*polarUnit s)⁻¹).re) := by
    have hp : Continuous polarUnit := by
      convert (Complex.continuous_ofReal.comp Real.continuous_cos).add
        ((Complex.continuous_ofReal.comp Real.continuous_sin).mul (continuous_const (y := Complex.I))) using 1
      funext s
      apply Complex.ext <;> simp only [polarUnit, Function.comp_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add]
    have hc : Continuous (fun s : ℝ => (1 : ℂ) - (Real.exp (-y) : ℂ)*polarUnit s) :=
      continuous_const.sub (continuous_const.mul hp)
    apply Complex.continuous_re.comp
    apply hc.inv₀
    intro s hz
    have hz' := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_one, norm_mul, polarUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs] at hz'
    linarith
  simp_rw [fun s => poisson_as_twice_re_sub_one s y hy]
  rw [intervalIntegral.integral_sub (continuous_const.mul hsignal |>.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    geom_re_mean hr, intervalIntegral.integral_const]
  simp
  ring

theorem kernelU_half_mean {y : ℝ} (hy : 0 < y) :
    (∫ s in (0 : ℝ)..Real.pi, kernelU s y) = 2*Real.pi := by
  have hN : Continuous (fun s => kernelN s y) := continuous_const.sub Real.continuous_cos
  have hn (s : ℝ) : kernelN s y ≠ 0 := by
    unfold kernelN
    exact ((Real.one_lt_cosh.mpr hy.ne').trans_le' (Real.cos_le_one s) |> sub_pos.mpr).ne'
  have hdiv : Continuous (fun s : ℝ => Real.sinh y / kernelN s y) := continuous_const.div hN hn
  unfold kernelU
  rw [intervalIntegral.integral_add
    ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable (μ := volume) 0 Real.pi)
    (hdiv.intervalIntegrable _ _), poisson_half_mean hy, intervalIntegral.integral_const]
  simp
  ring

end VortexM2
#print axioms VortexM2.geom_re_mean

#print axioms VortexM2.kernelU_half_mean
