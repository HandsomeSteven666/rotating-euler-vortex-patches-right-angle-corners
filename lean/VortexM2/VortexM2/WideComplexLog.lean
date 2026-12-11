import VortexM2.ConcreteTraceLogCaps

namespace VortexM2

theorem complex_wide_log_gap {u v : ℂ}
    (hx : |v.re|≤Real.pi) (hl : (49/100:ℝ)≤|v.re|)
    (hsi : |v.im|≤1/64) (hui : |u.im|≤1/5) :
    (1/80:ℝ) ≤ (Complex.cosh u-Complex.cos v).re := by
  have hcoef : (1/5:ℝ) ≤ 2/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [Real.pi_lt_d2,Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_d2)]
  have hsq : (2401/10000:ℝ)≤v.re^2 := by
    have h := mul_self_le_mul_self (by norm_num : (0:ℝ)≤49/100) hl
    nlinarith [sq_abs v.re]
  have hc : Real.cos v.re ≤ 119/125 := by
    have hh := Real.cos_le_one_sub_mul_cos_sq hx
    have h := mul_le_mul hcoef hsq (by norm_num) (by positivity)
    nlinarith
  have hcos : (49/50:ℝ) ≤ Real.cos u.im := by
    have hh := Real.one_sub_sq_div_two_le_cos (x:=u.im)
    have h := mul_self_le_mul_self (abs_nonneg u.im) hui
    nlinarith [sq_abs u.im]
  have hC : (49/50:ℝ) ≤ Real.cosh u.re*Real.cos u.im := by
    have h := mul_le_mul (Real.one_le_cosh u.re) hcos (by norm_num) (by linarith [Real.one_le_cosh u.re])
    simpa only [one_mul] using h
  have hD : Real.cos v.re*Real.cosh v.im ≤ (119/125)*(64/63:ℝ) := by
    exact mul_le_mul hc (real_cosh_tiny_upper hsi) (by linarith [Real.one_le_cosh v.im]) (by norm_num)
  simp only [Complex.sub_re, complex_cosh_re_formula,complex_cos_re_formula]
  linarith [hC,hD]

theorem complex_log_wide_caps {u v : ℂ} (hu : ‖u‖≤34) (hv : ‖v‖≤34)
    (hRe : (1/80:ℝ)≤(Complex.cosh u-Complex.cos v).re) :
    ‖Complex.log (Complex.cosh u-Complex.cos v)‖≤44 := by
  let w := Complex.cosh u-Complex.cos v
  have lo : (1/80:ℝ)≤‖w‖ := hRe.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hp : 0<‖w‖ := (by norm_num : (0:ℝ)<1/80).trans_le lo
  have hsum : ‖w‖≤Real.exp 34+Real.exp 34 :=
    (norm_sub_le _ _).trans (add_le_add
      ((complex_cosh_norm_cap u).trans (Real.exp_le_exp.mpr hu))
      ((complex_cos_norm_cap v).trans (Real.exp_le_exp.mpr hv)))
  have hi : ‖w‖≤Real.exp 40 := by
    have he : (2:ℝ)≤Real.exp 6 := by linarith [Real.add_one_le_exp 6]
    have hm := mul_le_mul_of_nonneg_left he (Real.exp_nonneg 34)
    rw [←Real.exp_add] at hm
    rw [show (34:ℝ)+6=40 by norm_num] at hm
    exact hsum.trans (by linarith)
  have lower := Real.log_le_log (by norm_num : (0:ℝ)<1/80) lo
  have h20 : (21:ℝ)≤Real.exp 20 := by linarith [Real.add_one_le_exp 20]
  have h80 : (80:ℝ)≤Real.exp 40 := by
    rw [show (40:ℝ)=20+20 by norm_num,Real.exp_add]
    have hm := mul_le_mul h20 h20 (by norm_num : (0:ℝ)≤21) (Real.exp_nonneg 20)
    nlinarith
  have h40 := Real.log_le_log (by norm_num : (0:ℝ)<80) h80
  rw [Real.log_exp] at h40
  rw [one_div,Real.log_inv] at lower
  have upper := Real.log_le_log hp hi
  rw [Real.log_exp] at upper
  have hab : |Real.log ‖w‖|≤40 := abs_le.mpr ⟨by linarith,upper⟩
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re,Complex.log_im] at h
  linarith [Complex.abs_arg_le_pi w,Real.pi_lt_d2]


#print axioms complex_wide_log_gap
#print axioms complex_log_wide_caps
end VortexM2
