import VortexM2.AngleProduct

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def multiplier (k : ℕ) (z : ℂ) := -((z^(2*k)).re/(k:ℝ))

theorem lump_eq (n : ℕ) (z : ℂ) (j : ℕ) :
    lump n z j = ∑ k ∈ Finset.range (n+1), multiplier k z * (1/((j:ℝ)+1)^(2*k)) := by
  rw [lump,Complex.logTaylor,Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have e (a : ℂ) : (-1:ℂ)^(k+1)*(-a)^k = -(a^k) := by
    rw [pow_succ,mul_right_comm,← mul_pow,neg_mul_neg,one_mul,mul_neg_one]
  rw [atom,e,div_pow,← pow_mul,← pow_mul,← Complex.ofReal_natCast j,
    ← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_natCast k,
    Complex.div_ofReal_re,Complex.neg_re,Complex.div_ofReal_re,multiplier]
  simp only [div_eq_mul_inv,one_mul,neg_mul]
  ring

theorem lump_hasSum (n : ℕ) (z : ℂ) :
    HasSum (lump n z) (∑ k ∈ Finset.range (n+1), multiplier k z * zetaTerm k) := by
  simp_rw [funext (lump_eq n z)]
  refine hasSum_sum (fun k _ => ?_)
  rcases k.eq_zero_or_pos with rfl | h
  · simp [multiplier]
    exact hasSum_zero
  exact (zeta_shift h.ne').mul_left _

theorem lump_error (n j : ℕ) (hz : ‖z‖^2 ≤ 1/3) :
    |Real.log ‖1 + atom z j‖ - lump n z j| ≤
    ((1/3:ℝ)^n/2) * (1/((j:ℝ)+1)^2) := by
  have h := small_atom hz j
  have hh := Complex.norm_log_sub_logTaylor_le n (show ‖atom z j‖ < 1 by linarith)
  have he := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re,Complex.log_re] at he
  apply he.trans
  have hv : (1-‖atom z j‖)⁻¹ ≤ 3/2 := by
    rw [← one_div,div_le_iff₀ (by linarith : 0 < 1-‖atom z j‖)]
    linarith
  have hp := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h n)
    (show ‖atom z j‖ ≤ 1/3*(1/((j:ℝ)+1)^2) by
      rw [atom_norm]
      exact mul_le_mul_of_nonneg_right hz (by positivity)) (norm_nonneg _) (by positivity)
  rw [pow_succ,div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  have h0 : 0 ≤ ((1/3:ℝ)^n/2) * (1/((j:ℝ)+1)^2) := by positivity
  linarith only [mul_le_mul hp hv (by exact inv_nonneg.mpr (by linarith)) (by positivity),
    mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) n)]

theorem series_error (n : ℕ) (hz : ‖z‖^2 ≤ 1/3) (h0 : z ≠ 0)
    (hs : Complex.sin (Real.pi*z) ≠ 0) :
    |(Real.log ‖Complex.sin (Real.pi*z)‖ - Real.log ‖(Real.pi:ℂ)*z‖) -
      ∑ k ∈ Finset.range (n+1), multiplier k z * zetaTerm k| ≤
    ((1/3:ℝ)^n/2)*(Real.pi^2/6) := by
  have h := ((logProduct hz h0 hs).sub (lump_hasSum n z).tendsto_sum_nat).abs
  have hh := (square_sum.mul_left ((1/3:ℝ)^n/2)).tendsto_sum_nat
  apply le_of_tendsto_of_tendsto' h hh
  intro i
  simp only [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => lump_error n j hz)

end
end VortexM2.Angle
