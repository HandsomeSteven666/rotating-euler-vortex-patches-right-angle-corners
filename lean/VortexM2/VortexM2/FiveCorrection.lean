import VortexM2.FiveLogSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.NormedSpace.FunctionSeries

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def decay (v : ℝ) := Real.exp (-|v|)
def corr (x z v : ℝ) := ∑' n : ℕ, freq n x z * decay v^n

theorem decay_le (v : ℝ) : decay v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

theorem freq_le (n : ℕ) (x z : ℝ) : |freq n x z| ≤ 2/(n:ℝ)^2 := by
  rw [freq,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),abs_mul,abs_mul,abs_of_pos two_pos]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    (mul_le_of_le_one_right two_pos.le (Real.abs_cos_le_one _))

theorem freq_bound (n : ℕ) (x z v : ℝ) : ‖freq n x z * decay v^n‖ ≤ 2/(n:ℝ)^2 := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by unfold decay; positivity : 0 ≤ decay v^n)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀
    (Real.exp_pos _).le (decay_le v))).trans (freq_le _ _ _)

theorem bound_sum : Summable (fun n : ℕ => 2/(n:ℝ)^2) := by
  simpa [div_eq_mul_inv] using
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (2:ℝ))

theorem corr_cont (x z : ℝ) : Continuous (corr x z) :=
  continuous_tsum (f := fun n v => freq n x z * decay v^n)
    (fun _ => by unfold decay;fun_prop) bound_sum (fun n v => freq_bound n x z v)

theorem corr_sum (x z v : ℝ) : HasSum (fun n => freq n x z * decay v^n) (corr x z v) :=
  (Summable.of_norm_bounded _ bound_sum (fun n => freq_bound n x z v)).hasSum

theorem log_integral (x z : ℝ) (hv : v ≠ 0) :
    (∫ s in (0:ℝ)..z, logs x v s) = z*(|v|-Real.log 2)-corr x z v := by
  have hr : |decay v| < 1 := by
    rw [decay,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (abs_pos.mpr hv)
  have hn (s : ℝ) : ‖(1:ℂ)-(decay v:ℂ)*polarUnit s‖ ≠ 0 := by
    intro hz
    have h := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hz))
    rw [norm_one,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    exact hr.ne h.symm
  have hh (s : ℝ) : Real.log (kernelN s v) = |v|-Real.log 2 +
      2*Real.log ‖(1:ℂ)-(decay v:ℂ)*polarUnit s‖ := by
    unfold decay at hn ⊢
    rw [show kernelN s v = kernelN s |v| by rw [kernelN,kernelN,Real.cosh_abs],
      kernelN_as_norm_square,Real.log_mul (by positivity) (pow_ne_zero _ (hn s)),
      Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp,Real.log_pow]
    norm_num
  have hi := (corr_sum x z v).unique (pair_sum hr x z)
  have he (s : ℝ) : Real.log ‖(1:ℂ)-(decay v:ℂ)*polarUnit (s-x)‖ +
      Real.log ‖(1:ℂ)-(decay v:ℂ)*polarUnit (s+x)‖ = logs x v s - (|v|-Real.log 2) := by
    rw [logs,hh,hh]; ring
  simp_rw [he] at hi
  rw [intervalIntegral.integral_sub ((logs_cont x hv).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at hi
  linarith only [hi]

end
end VortexM2.Five
