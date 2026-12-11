import VortexM2.ComplexPanelLogLower
import VortexM2.ConcreteComplexPanelGeometry
import VortexM2.ConcreteTraceRealSlope

open Set Metric
namespace VortexM2

theorem complex_panel_log_numerator {s u : ℂ}
    (hs : s.re∈Icc (1:ℝ) 2) (hsi : |s.im|≤1/64) (hui : |u.im|≤1/10) :
    (1/40:ℝ) ≤ (Complex.cosh u-Complex.cos s).re := by
  have hsr : 0≤s.re := by linarith [hs.1]
  have hx : |s.re|≤Real.pi := by rw [abs_of_nonneg hsr]; linarith [hs.2,Real.pi_gt_d2]
  have hl : (1/2:ℝ)≤|s.re| := by rw [abs_of_nonneg hsr]; linarith [hs.1]
  have hcoef : (1/5:ℝ) ≤ 2/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [Real.pi_lt_d2,Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_d2)]
  have hsq : (1/4:ℝ)≤(s.re)^2 := by
    have h := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hl
    nlinarith [sq_abs (s.re)]
  have hc : Real.cos (s.re) ≤ 19/20 := by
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
  have hD : Real.cos (s.re)*Real.cosh s.im ≤ (19/20)*(64/63:ℝ) := by
    exact mul_le_mul hc (real_cosh_tiny_upper hsi) (by linarith [Real.one_le_cosh s.im]) (by norm_num)
  simp only [Complex.sub_re, complex_cosh_re_formula,complex_cos_re_formula]
  linarith [hC,hD]


theorem complex_cosh_norm_cap (z : ℂ) : ‖Complex.cosh z‖≤Real.exp ‖z‖ := by
  have h := (norm_add_le (Complex.exp z) (Complex.exp (-z))).trans
    (add_le_add (Complex.norm_exp_le_exp_norm z)
      (by simpa only [norm_neg] using Complex.norm_exp_le_exp_norm (-z)))
  rw [←Complex.two_cosh, norm_mul, Complex.norm_ofNat] at h
  linarith

theorem complex_cos_norm_cap (z : ℂ) : ‖Complex.cos z‖≤Real.exp ‖z‖ := by
  rw [←Complex.cosh_mul_I]
  simpa only [norm_mul,Complex.norm_I,mul_one] using complex_cosh_norm_cap (z*Complex.I)

theorem complex_log_difference_caps {u v : ℂ} (hu : ‖u‖≤34) (hv : ‖v‖≤34)
    (hRe : (1/40:ℝ)≤(Complex.cosh u-Complex.cos v).re) :
    ‖Complex.log (Complex.cosh u-Complex.cos v)‖≤44 := by
  let w := Complex.cosh u-Complex.cos v
  have lo : (1/40:ℝ)≤‖w‖ := hRe.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hp : 0<‖w‖ := (by norm_num : (0:ℝ)<1/40).trans_le lo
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
  have lower := Real.log_le_log (by norm_num : (0:ℝ)<1/40) lo
  have h40 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40)
  rw [one_div,Real.log_inv] at lower
  have upper := Real.log_le_log hp hi
  rw [Real.log_exp] at upper
  have hab : |Real.log ‖w‖|≤40 := abs_le.mpr ⟨by linarith,upper⟩
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re,Complex.log_im] at h
  linarith [Complex.abs_arg_le_pi w,Real.pi_lt_d2]

#print axioms complex_log_difference_caps
end VortexM2
