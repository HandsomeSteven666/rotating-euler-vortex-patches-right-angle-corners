import VortexM2.FirstRegularPanel

open Set
namespace VortexM2

theorem complex_cos_re_formula (z : ℂ) : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq]
  simp [Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re]

theorem complex_cosh_re_formula (z : ℂ) : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
  rw [← Complex.cos_mul_I, complex_cos_re_formula]
  simp [Complex.mul_re,Complex.mul_im,Real.cos_neg,mul_comm]

theorem real_cosh_tiny_upper {x : ℝ} (hx : |x|≤1/64) : Real.cosh x≤(64/63:ℝ) := by
  have he1 := Real.exp_le_exp.mpr (le_abs_self x)
  have he2 := Real.exp_le_exp.mpr (by simpa only [abs_neg] using le_abs_self (-x))
  calc
    _ ≤ Real.exp |x| := by rw [Real.cosh_eq]; linarith
    _ ≤ Real.exp (1/64) := Real.exp_le_exp.mpr hx
    _ ≤ 1/(1-1/64) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = _ := by norm_num

theorem complex_panel_log_denominator {s u : ℂ} {d : ℝ}
    (hs : s.re∈Icc (1:ℝ) 2) (hsi : |s.im|≤1/64)
    (hd : d∈Icc (5/2:ℝ) Real.pi) (hui : |u.im|≤1/10) :
    (1/40:ℝ) ≤ (Complex.cosh u-Complex.cos (s-(d:ℂ))).re := by
  have hx : |s.re-d|≤Real.pi := abs_le.mpr ⟨by linarith [hs.1,hd.2],by linarith [hs.2,hd.1,Real.pi_gt_d2]⟩
  have hl : (1/2:ℝ)≤|s.re-d| := by
    rw [abs_of_neg (by linarith [hs.2,hd.1] : s.re-d<0)]
    linarith [hs.2,hd.1]
  have hcoef : (1/5:ℝ) ≤ 2/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [Real.pi_lt_d2,Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_d2)]
  have hsq : (1/4:ℝ)≤(s.re-d)^2 := by
    have h := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hl
    nlinarith [sq_abs (s.re-d)]
  have hc : Real.cos (s.re-d) ≤ 19/20 := by
    have hh := Real.cos_le_one_sub_mul_cos_sq hx
    have h := mul_le_mul hcoef hsq (by norm_num) (by positivity)
    nlinarith
  have hcos : (199/200:ℝ) ≤ Real.cos u.im := by
    have hh := Real.one_sub_sq_div_two_le_cos (x:=u.im)
    have h := mul_self_le_mul_self (abs_nonneg u.im) hui
    nlinarith [sq_abs u.im]
  have hC : (199/200:ℝ) ≤ Real.cosh u.re*Real.cos u.im := by
    have h := mul_le_mul (Real.one_le_cosh u.re) hcos (by norm_num) (by linarith [Real.one_le_cosh u.re])
    simpa only [one_mul] using h
  have hD : Real.cos (s.re-d)*Real.cosh s.im ≤ (19/20)*(64/63:ℝ) := by
    exact mul_le_mul hc (real_cosh_tiny_upper hsi) (by linarith [Real.one_le_cosh s.im]) (by norm_num)
  simp only [Complex.sub_re, complex_cosh_re_formula,complex_cos_re_formula,
    Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  linarith [hC,hD]

#print axioms complex_panel_log_denominator
end VortexM2
