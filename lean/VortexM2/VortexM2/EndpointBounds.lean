import VortexM2.FarQuantitative

open Set
namespace VortexM2

theorem one_sub_cos_le_quad (s : ℝ) : 1-Real.cos s ≤ s^2/2 := by
  have hSin : |Real.sin (s/2)| ≤ |s/2| := Real.abs_sin_le_abs
  have hh := pow_le_pow_left₀ (abs_nonneg _) hSin 2
  simp only [sq_abs] at hh
  rw [show s = 2*(s/2) by ring, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (s/2)]

theorem cosh_sub_one_quad {y M : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    Real.cosh y-1 ≤ (Real.cosh M)*y^2 := by
  have hM : 0 ≤ M := hy0.trans hyM
  have h := (convex_Icc (0:ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := Real.cosh M*y) (fun p _ => (Real.hasDerivAt_cosh p).hasDerivWithinAt)
    (fun p hp => by
      rw [Real.norm_eq_abs]
      have hA := sinh_box_bound (x := p) hM (by simpa [abs_of_nonneg hp.1] using hp.2.trans hyM)
      exact hA.trans (mul_le_mul_of_nonneg_left
        (by simpa [abs_of_nonneg hp.1] using hp.2)
        (by linarith [Real.one_le_cosh M]))) ⟨le_rfl,hy0⟩ ⟨hy0,le_rfl⟩
  simp only [Real.norm_eq_abs, Real.cosh_zero, sub_zero, abs_of_nonneg hy0] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

theorem kernelUy_cone_upper {s y : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (hy0 : 0 ≤ y) (hy : y ≤ 5*s) :
    |kernelUy s y| ≤ ((51/8:ℝ)*Real.cosh (5*Real.pi)*Real.pi^4)/s^2 := by
  let C := Real.cosh (5*Real.pi)
  have hC : 0 ≤ C := (Real.one_le_cosh _).trans' zero_le_one
  have hyπ : y ≤ 5*Real.pi := hy.trans (by linarith)
  have hc0 : 0 ≤ Real.cosh y-1 := sub_nonneg.mpr (Real.one_le_cosh y)
  have hc1 : Real.cosh y ≤ C := Real.cosh_le_cosh.mpr
    (by simpa [abs_of_nonneg hy0, abs_of_nonneg (by positivity : (0:ℝ) ≤ 5*Real.pi)] using hyπ)
  have hnum : |1-Real.cosh y*Real.cos s| ≤ (51/2:ℝ)*C*s^2 := by
    rw [show 1-Real.cosh y*Real.cos s = (1-Real.cosh y)+Real.cosh y*(1-Real.cos s) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonpos (by linarith), abs_mul, abs_of_nonneg (by linarith [Real.one_le_cosh y]),
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    have hl := (cosh_sub_one_quad hy0 hyπ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy 2) hC)
    have hr := mul_le_mul hc1 (one_sub_cos_le_quad s) (sub_nonneg.mpr (Real.cos_le_one _)) hC
    nlinarith only [hl,hr]
  have hπ : |s| ≤ Real.pi := by simpa [abs_of_pos hs] using hsπ
  have hm := kernelN_angular_minorant (y := y) hπ
  have hpos : 0 < 2/Real.pi^2*s^2 := by positivity
  have hN := hpos.trans_le hm
  unfold kernelUy
  rw [abs_div, abs_of_nonneg (sq_nonneg (kernelN s y))]
  exact ((div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ hpos.le hm 2)).trans (div_le_div_of_nonneg_right hnum (by positivity))).trans_eq
      (by field_simp [Real.pi_pos.ne',hs.ne']; ring)

end VortexM2
#print axioms VortexM2.kernelUy_cone_upper
