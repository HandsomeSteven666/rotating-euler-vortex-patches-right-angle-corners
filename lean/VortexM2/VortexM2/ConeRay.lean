import VortexM2.MfoldEndpoint
import VortexM2.NearModulusBounds

/-! Extend the far-ray estimate to arbitrary linear caps. We retain the
same Taylor lemma and denominator bound. Only the numerator changes. -/
open Set
namespace VortexM2.Corner
noncomputable section
variable {k : ℝ}

theorem derivatives (hk : 1 ≤ k) {D d t s y q : ℝ}
    (hD : |D| ≤ d) (hd : 0 ≤ d) (hs : 0 < s) (hsπ : s ≤ Real.pi) (hfar : 4*d ≤ s)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hy0 : 0 ≤ y) (hy : y ≤ k*s) (hq : q ∈ Icc (0:ℝ) 1) :
    let C := k*Real.cosh (6*k*Real.pi)
    |rayPairSlope D t s y q| ≤ (14*C)*(d*s) ∧
      |rayPairSecond D t s y q| ≤ (5*C)*d^2 ∧
      |rayPairThird D t s y q| ≤ (50*C)*(d^3*s) := by
  let C := k*Real.cosh (6*k*Real.pi)
  have hk0 : 0 < k := by linarith
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hk (Real.one_le_cosh _)
  have hqt : q*t ≤ t := mul_le_of_le_one_left ht0 hq.2
  have hqt0 : 0 ≤ q*t := mul_nonneg hq.1 ht0
  have hv : |q*t-y| ≤ 6*k*s := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hk hs.le]
  have hbox : |q*t-y| ≤ 6*k*Real.pi :=
    hv.trans (mul_le_mul_of_nonneg_left hsπ (by positivity))
  have hSh : |Real.sinh (q*t-y)| ≤ C*(6*s) := by
    apply (sinh_box_bound (by positivity) hbox).trans
    rw [show C*(6*s) = Real.cosh (6*k*Real.pi)*(6*k*s) by unfold C; ring]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hCh : |Real.cosh (q*t-y)| ≤ C := by
    rw [abs_of_nonneg (by positivity)]
    exact (Real.cosh_le_cosh.mpr (by rwa [abs_of_pos (by positivity : 0 < 6*k*Real.pi)])).trans
      (le_mul_of_one_le_left (by positivity) hk)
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
  dsimp only [C] at h0 h2 h4 hC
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

def coeff (k : ℝ) : ℝ :=
  let C := k*Real.cosh (6*k*Real.pi)
  let c := 9/(8*Real.pi^2)
  2*((50*C)*Real.pi^2/c+3*(14*C)*(5*C)/c^2+2*(14*C)^3/c^3)

/-- Uniform across a cone of any fixed aperture. -/
theorem cubic (hk : 1 ≤ k) {s d t y : ℝ}
    (hs : 0 < s) (hsπ : s ≤ Real.pi) (hd : 0 ≤ d) (hfar : 4*d ≤ s)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hy0 : 0 ≤ y) (hy : y ≤ k*s) :
    |kernelCorrected d t s y - (d^2-t^2)*kernelUy s y - 2*(t-correctionH t)*kernelU s y| ≤
      coeff k*(d^3/s^3) := by
  let C := k*Real.cosh (6*k*Real.pi)
  let c : ℝ := 9/(8*Real.pi^2)
  let Q := (50*C)*Real.pi^2/c+3*(14*C)*(5*C)/c^2+2*(14*C)^3/c^3
  have hc : 0 < c := by dsimp [c]; positivity
  have hk0 : 0 < k := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  apply centeredRay_remainder hs hsπ hd hfar
  · unfold coeff
    positivity
  · intro q hq
    have hneg : |(-d)| ≤ d := by simp [abs_of_nonneg hd]
    have hpos : |d| ≤ d := by simp [abs_of_nonneg hd]
    have H₁ := derivatives hk hneg hd hs hsπ hfar ht0 ht hy0 hy hq
    have H₂ := derivatives hk hpos hd hs hsπ hfar ht0 ht hy0 hy hq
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


#print axioms cubic
end
end VortexM2.Corner
