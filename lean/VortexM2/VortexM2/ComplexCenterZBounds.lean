import VortexM2.ComplexLogLipschitz

open Set
namespace VortexM2

theorem centerArg_regular_bounds {x : ℝ} (hx : x∈Icc (1:ℝ) 2) :
    (1/2:ℝ)≤centerArg x ∧ centerArg x≤9/10 := by
  have hp := Real.pi_pos
  have hl : (5/16:ℝ)≤x/Real.pi := (le_div_iff₀ hp).2 (by linarith [hx.1,Real.pi_lt_d2])
  have hu : x/Real.pi≤(13/20:ℝ) := (div_le_iff₀ hp).2 (by linarith [hx.2,Real.pi_gt_d2])
  have he : centerArg x=1-(1-x/Real.pi)^2 := by
    unfold centerArg centerA
    field_simp [Real.pi_ne_zero]
    ring
  rw [he]
  have hp₁ : (0:ℝ) ≤ 1-x/Real.pi := by linarith
  have hp₂ : (1-x/Real.pi)^2 ≤ (11/16:ℝ)^2 := by
    have h := mul_self_le_mul_self hp₁ (show 1-x/Real.pi≤11/16 by linarith)
    simpa only [pow_two] using h
  have hp₃ : (7/20:ℝ)^2≤(1-x/Real.pi)^2 := by
    have h := mul_self_le_mul_self (by norm_num : (0:ℝ)≤7/20) (show 7/20≤1-x/Real.pi by linarith)
    simpa only [pow_two] using h
  constructor <;> norm_num at * <;> linarith

theorem complexCenterA_regular_close {x : ℝ} {z : ℂ} (hx : x∈Icc (1:ℝ) 2)
    (hz : ‖z-(x:ℂ)‖≤1/16) :
    ‖complexCenterA z-complexCenterA (x:ℂ)‖≤‖z-(x:ℂ)‖ := by
  have he : complexCenterA z-complexCenterA (x:ℂ) = (z-(x:ℂ))*
      (1-(x:ℂ)/(Real.pi:ℂ)-(z-(x:ℂ))/(2*(Real.pi:ℂ))) := by
    unfold complexCenterA
    ring
  have hL : (1/4:ℝ)≤x/Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_d2,hx.1])
  have hU : x/Real.pi≤1 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_d2,hx.2])
  have ha : ‖1-(x:ℂ)/(Real.pi:ℂ)‖≤3/4 := by
    rw [←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hU)]
    linarith
  have hb : ‖(z-(x:ℂ))/(2*(Real.pi:ℂ))‖≤1/4 := by
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ (by positivity : 0<2*Real.pi)).2 (by linarith [Real.pi_gt_d2])
  have hh : ‖1-(x:ℂ)/(Real.pi:ℂ)-(z-(x:ℂ))/(2*(Real.pi:ℂ))‖≤1 :=
    (norm_sub_le _ _).trans (by linarith)
  rw [he,norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (norm_nonneg (z-(x:ℂ)))

theorem complexCenterArg_regular_close {x : ℝ} {z : ℂ} (hx : x∈Icc (1:ℝ) 2)
    (hz : ‖z-(x:ℂ)‖≤1/16) :
    ‖complexCenterArg z-complexCenterArg (x:ℂ)‖≤‖z-(x:ℂ)‖ := by
  have hA := complexCenterA_regular_close hx hz
  unfold complexCenterArg
  rw [←sub_div,←mul_sub,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).2
  have hnn : 0≤‖z-(x:ℂ)‖ := norm_nonneg _
  nlinarith [mul_nonneg hnn (show 0≤Real.pi-2 by linarith [Real.pi_gt_d2])]

theorem complexCenterZ_regular_close {x : ℝ} {z : ℂ} (hx : x∈Icc (1:ℝ) 2)
    (hz : ‖z-(x:ℂ)‖≤1/16) :
    ‖complexCenterZ z-complexCenterZ (x:ℂ)‖≤(5/2)*‖z-(x:ℂ)‖ := by
  let U := complexCenterArg z
  let V := complexCenterArg (x:ℂ)
  have hV := centerArg_regular_bounds hx
  have hVeq : V=(centerArg x:ℂ) := complexCenterArg_real x
  have hUclose : ‖U-V‖≤‖z-(x:ℂ)‖ := complexCenterArg_regular_close hx hz
  have hVr : (2/5:ℝ)≤V.re := by rw [hVeq,Complex.ofReal_re]; linarith [hV.1]
  have hUr : (2/5:ℝ)≤U.re := by
    have h := Complex.abs_re_le_norm (U-V)
    rw [Complex.sub_re] at h
    have hVlo : (1/2:ℝ)≤V.re := by rw [hVeq,Complex.ofReal_re]; exact hV.1
    linarith [h.trans (hUclose.trans hz),neg_abs_le (U.re-V.re),hVlo]
  have hVnorm : ‖V‖≤9/10 := by
    rw [hVeq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hV.1])]
    exact hV.2
  have hUnorm : ‖U‖≤1 := by
    have he : U=U-V+V := by ring
    calc
      _ ≤ ‖U-V‖+‖V‖ := by nth_rw 1 [he]; exact norm_add_le _ _
      _ ≤ _ := by linarith [hUclose.trans hz,hVnorm]
  have hD (w : ℂ) (hwr : 0<w.re) (hwn : ‖w‖≤1) : 1≤‖1-Complex.log w‖ := by
    have hw0 : w≠0 := by intro h; rw [h,Complex.zero_re] at hwr; linarith
    have hl := Real.log_nonpos (norm_nonneg w) hwn
    have hr := Complex.abs_re_le_norm (1-Complex.log w)
    simp only [Complex.sub_re,Complex.one_re,Complex.log_re] at hr
    exact (by linarith : (1:ℝ)≤1-Real.log ‖w‖).trans ((le_abs_self _).trans hr)
  have huD := hD U (by linarith) hUnorm
  have hvD := hD V (by linarith) (hVnorm.trans (by norm_num))
  have hu0 : 1-Complex.log U ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hv0 : 1-Complex.log V ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  change ‖(1-Complex.log U)⁻¹-(1-Complex.log V)⁻¹‖≤_
  have he : (1-Complex.log U)⁻¹-(1-Complex.log V)⁻¹ =
      (Complex.log U-Complex.log V)/((1-Complex.log U)*(1-Complex.log V)) := by
    field_simp [hu0,hv0]
  rw [he,norm_div,norm_mul]
  calc
    _ ≤ ‖Complex.log U-Complex.log V‖ := by
      have hh : 1≤‖1-Complex.log U‖*‖1-Complex.log V‖ :=
        (mul_le_mul huD hvD (by norm_num) (by positivity)).trans_eq' (by norm_num)
      exact div_le_self (norm_nonneg _) hh
    _ ≤ (5/2:ℝ)*‖U-V‖ := by
      have hh := complexLog_lipschitz_halfPlane (c := 2/5) (by norm_num) hVr hUr
      norm_num at hh ⊢
      exact hh
    _ ≤ _ := mul_le_mul_of_nonneg_left hUclose (by norm_num)

#print axioms complexCenterZ_regular_close
end VortexM2
