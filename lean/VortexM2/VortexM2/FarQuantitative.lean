import VortexM2.FarTaylor

open Set
namespace VortexM2

theorem sinh_box_bound {x M : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    |Real.sinh x| ≤ Real.cosh M*|x| := by
  have h0 : (0:ℝ) ∈ Icc (-M) M := ⟨by linarith,hM⟩
  have hx' : x ∈ Icc (-M) M := abs_le.mp hx
  have h := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le (C := Real.cosh M)
    (fun p _ => (Real.hasDerivAt_sinh p).hasDerivWithinAt)
    (fun p hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.one_le_cosh p])]
      exact Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hM] using abs_le.mpr hp))
    h0 hx'
  simpa only [Real.sinh_zero, sub_zero, Real.norm_eq_abs] using h

theorem far_ray_derivative_bounds {D d t s y q : ℝ}
    (hD : |D| ≤ d) (hd : 0 ≤ d) (hs : 0 < s) (hsπ : s ≤ Real.pi) (hfar : 4*d ≤ s)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hy0 : 0 ≤ y) (hy : y ≤ 5*s) (hq : q ∈ Icc (0:ℝ) 1) :
    let C := Real.cosh (6*Real.pi)
    |rayPairSlope D t s y q| ≤ (14*C)*(d*s) ∧
      |rayPairSecond D t s y q| ≤ (5*C)*d^2 ∧
      |rayPairThird D t s y q| ≤ (50*C)*(d^3*s) := by
  let C := Real.cosh (6*Real.pi)
  have hC : 1 ≤ C := Real.one_le_cosh _
  have hqt : q*t ≤ t := mul_le_of_le_one_left ht0 hq.2
  have hqt0 : 0 ≤ q*t := mul_nonneg hq.1 ht0
  have hv : |q*t-y| ≤ 6*s := by rw [abs_le]; constructor <;> linarith
  have hvπ : |q*t-y| ≤ 6*Real.pi := hv.trans (by linarith)
  have hSh : |Real.sinh (q*t-y)| ≤ C*(6*s) :=
    (sinh_box_bound (by positivity) hvπ).trans (mul_le_mul_of_nonneg_left hv (by linarith))
  have hCh : |Real.cosh (q*t-y)| ≤ C := by
    rw [abs_of_nonneg (by linarith [Real.one_le_cosh (q*t-y)])]
    exact Real.cosh_le_cosh.mpr (by simpa [abs_of_pos (show 0 < 6*Real.pi by positivity)] using hvπ)
  have hqD : |q*D| ≤ d := by
    rw [abs_mul, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans hD
  have hSin : |Real.sin (s+q*D)| ≤ 2*s :=
    (show |Real.sin (s+q*D)| ≤ |s+q*D| from Real.abs_sin_le_abs).trans ((abs_add_le _ _).trans (by rw [abs_of_pos hs]; linarith))
  have hCos := Real.abs_cos_le_one (s+q*D)
  have hA : 0 ≤ 2*d := by positivity
  have hS : 0 ≤ 6*s := by positivity
  have hA2 : t^2 ≤ (2*d)^2 := pow_le_pow_left₀ ht0 ht _
  have hA3 : t^3 ≤ (2*d)^3 := pow_le_pow_left₀ ht0 ht _
  have hD2 : |D|^2 ≤ d^2 := pow_le_pow_left₀ (abs_nonneg _) hD _
  have hD3 : |D|^3 ≤ d^3 := pow_le_pow_left₀ (abs_nonneg _) hD _
  have h0 := mul_le_mul ht hSh (abs_nonneg _) hA
  have h1 := mul_le_mul hD hSin (abs_nonneg _) hd
  have h2 := mul_le_mul hA2 hCh (abs_nonneg _) (by positivity : 0 ≤ (2*d)^2)
  have h3 := mul_le_mul hD2 hCos (abs_nonneg _) (by positivity : 0 ≤ d^2)
  have h4 := mul_le_mul hA3 hSh (abs_nonneg _) (by positivity : 0 ≤ (2*d)^3)
  have h5 := mul_le_mul hD3 hSin (abs_nonneg _) (by positivity : 0 ≤ d^3)
  refine ⟨?_,?_,?_⟩
  · unfold rayPairSlope
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg ht0]
    nlinarith only [h0,h1,mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg hd hs.le)]
  · unfold rayPairSecond
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_nonneg ht0]
    nlinarith only [h2,h3,mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg d)]
  · unfold rayPairThird
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_nonneg ht0]
    nlinarith only [h4,h5,mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg (pow_nonneg hd 3) hs.le)]

theorem logThird_abs_bound {z p r w s d a b e c : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hc : 0 < c) (hsa : s ≤ Real.pi)
    (hz : c*s^2 ≤ z) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hp : |p| ≤ a*(d*s)) (hr : |r| ≤ b*d^2) (hw : |w| ≤ e*(d^3*s)) :
    |logThird z p r w| ≤
      (e*Real.pi^2/c+3*a*b/c^2+2*a^3/c^3)*(d^3/s^3) := by
  have hz0 : 0 < c*s^2 := by positivity
  have hzp : 0 < z := hz0.trans_le hz
  have hzw := (div_le_div_of_nonneg_left (abs_nonneg w) hz0 hz).trans
    (div_le_div_of_nonneg_right hw hz0.le)
  have hz2 : (c*s^2)^2 ≤ z^2 := pow_le_pow_left₀ hz0.le hz _
  have hz3 : (c*s^2)^3 ≤ z^3 := pow_le_pow_left₀ hz0.le hz _
  have hpr : 3*|p| * |r| ≤ 3*(a*(d*s))*(b*d^2) := by
    have h := mul_le_mul hp hr (abs_nonneg _) (by positivity : 0 ≤ a*(d*s))
    nlinarith
  have hp3 : 2*|p|^3 ≤ 2*(a*(d*s))^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp _) (by norm_num)
  have hzr := (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*|p| * |r|) (by positivity) hz2).trans
    (div_le_div_of_nonneg_right hpr (by positivity : 0 ≤ (c*s^2)^2))
  have hzp3 := (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*|p|^3) (by positivity) hz3).trans
    (div_le_div_of_nonneg_right hp3 (by positivity : 0 ≤ (c*s^2)^3))
  have hws : e*(d^3*s)/(c*s^2) ≤ (e*Real.pi^2/c)*(d^3/s^3) := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsa 2)
      (show 0 ≤ e*d^3 by positivity)
    have hEq : e*(d^3*s)/(c*s^2)*(c*s^3) = (e*d^3)*s^2 := by
      field_simp [hc.ne',hs.ne']; ring
    have hEq' : (e*Real.pi^2/c)*(d^3/s^3) = ((e*d^3)*Real.pi^2)/(c*s^3) := by ring
    rw [hEq']
    exact (le_div_iff₀ (show 0 < c*s^3 by positivity)).mpr (hEq.trans_le hh)
  have hprs : 3*(a*(d*s))*(b*d^2)/(c*s^2)^2 = (3*a*b/c^2)*(d^3/s^3) := by field_simp [hs.ne',hc.ne']; ring
  have hp3s : 2*(a*(d*s))^3/(c*s^2)^3 = (2*a^3/c^3)*(d^3/s^3) := by field_simp [hs.ne',hc.ne']; ring
  have hA := (abs_add_le (w/z-3*p*r/z^2) (2*p^3/z^3)).trans
    (add_le_add_right (abs_sub (w/z) (3*p*r/z^2)) _)
  simp only [abs_div, abs_mul, abs_pow, abs_of_pos hzp, abs_of_nonneg (by norm_num : (0:ℝ)≤3),
    abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hA
  unfold logThird
  rw [add_mul, add_mul]
  exact hA.trans (add_le_add (add_le_add (hzw.trans hws) (hzr.trans_eq hprs)) (hzp3.trans_eq hp3s))

noncomputable def farTaylorConstant : ℝ :=
  let C := Real.cosh (6*Real.pi)
  let c := 9/(8*Real.pi^2)
  2*((50*C)*Real.pi^2/c+3*(14*C)*(5*C)/c^2+2*(14*C)^3/c^3)

/-- A coarse but uniform rigorous version of the far-ray cubic remainder in (3.6).
It is sufficient for endpoint orders, not the sharp numerical Newton constants. -/
theorem far_centered_remainder_uniform {s d t y : ℝ}
    (hs : 0 < s) (hsπ : s ≤ Real.pi) (hd : 0 ≤ d) (hfar : 4*d ≤ s)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hy0 : 0 ≤ y) (hy : y ≤ 5*s) :
    |kernelCorrected d t s y - (d^2-t^2)*kernelUy s y - 2*(t-correctionH t)*kernelU s y| ≤
      farTaylorConstant*(d^3/s^3) := by
  let C := Real.cosh (6*Real.pi)
  let c : ℝ := 9/(8*Real.pi^2)
  let Q := (50*C)*Real.pi^2/c+3*(14*C)*(5*C)/c^2+2*(14*C)^3/c^3
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := (Real.one_le_cosh _).trans' zero_le_one
  apply centeredRay_remainder hs hsπ hd hfar
  · unfold farTaylorConstant
    positivity
  · intro q hq
    have hneg : |(-d)| ≤ d := by simp [abs_of_nonneg hd]
    have hpos : |d| ≤ d := by simp [abs_of_nonneg hd]
    have H₁ := far_ray_derivative_bounds hneg hd hs hsπ hfar ht0 ht hy0 hy hq
    have H₂ := far_ray_derivative_bounds hpos hd hs hsπ hfar ht0 ht hy0 hy hq
    have hw1 : c*s^2 ≤ rayPair (-d) t s y q := by
      have h := far_Dminus_pos hs.le hsπ hd hfar hq.1 hq.2 (t := t) (y := y)
      have he : c*s^2 = 9*s^2/(8*Real.pi^2) := by dsimp [c]; ring
      exact he.trans_le h
    have hw2 : c*s^2 ≤ rayPair d t s y q := by
      have h := far_Dplus_pos hs.le hsπ hd hfar hq.1 hq.2 (t := t) (y := y)
      have he : c*s^2 = 9*s^2/(8*Real.pi^2) := by dsimp [c]; ring
      exact he.trans_le h
    have hneg' : |rayLogThird (-d) t s y q| ≤ Q*(d^3/s^3) :=
      logThird_abs_bound hs hd hc hsπ hw1 (by positivity) (by positivity) H₁.1 H₁.2.1 H₁.2.2
    have hpos' : |rayLogThird d t s y q| ≤ Q*(d^3/s^3) :=
      logThird_abs_bound hs hd hc hsπ hw2 (by positivity) (by positivity) H₂.1 H₂.2.1 H₂.2.2
    have hh := (abs_sub (-rayLogThird (-d) t s y q) (rayLogThird d t s y q))
    rw [abs_neg] at hh
    refine hh.trans ((add_le_add hneg' hpos').trans_eq ?_)
    change Q*(d^3/s^3)+Q*(d^3/s^3)=(2*Q)*(d^3/s^3)
    ring

end VortexM2
#print axioms VortexM2.far_ray_derivative_bounds
#print axioms VortexM2.logThird_abs_bound

#print axioms VortexM2.far_centered_remainder_uniform
