import VortexM2.LocalTaylor

namespace VortexM2

theorem far_phase_lower {s d q : ℝ} (hs : 0 ≤ s) (hsπ : s ≤ Real.pi)
    (hd : 0 ≤ d) (hfar : 4*d ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (3*s/4 ≤ s-q*d ∧ s-q*d ≤ Real.pi) ∧
      ((s+q*d ≤ Real.pi ∧ 3*s/4 ≤ s+q*d) ∨
        (Real.pi < s+q*d ∧ 3*s/4 ≤ 2*Real.pi-(s+q*d) ∧ 2*Real.pi-(s+q*d) ≤ Real.pi)) := by
  have hqd0 : 0 ≤ q*d := mul_nonneg hq0 hd
  have hqd : q*d ≤ d := mul_le_of_le_one_left hd hq1
  constructor
  · constructor <;> linarith
  · by_cases h : s+q*d ≤ Real.pi
    · exact Or.inl ⟨h,by linarith⟩
    · exact Or.inr ⟨lt_of_not_ge h,by linarith,by linarith [lt_of_not_ge h]⟩

theorem lower_from_positive_phase {s x y : ℝ} (hs : 0 ≤ s)
    (hx : 3*s/4 ≤ x) (hπ : x ≤ Real.pi) :
    9*s^2/(8*Real.pi^2) ≤ kernelN x y := by
  have hx0 : 0 ≤ x := by linarith
  have h := kernelN_angular_minorant (y := y) (s := x) (by simpa [abs_of_nonneg hx0] using hπ)
  have hx2 : (3*s/4)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) hx _
  have hcoef : 0 ≤ 2/Real.pi^2 := by positivity
  calc
    9*s^2/(8*Real.pi^2) = (2/Real.pi^2)*(3*s/4)^2 := by ring
    _ ≤ (2/Real.pi^2)*x^2 := mul_le_mul_of_nonneg_left hx2 hcoef
    _ ≤ kernelN x y := h

theorem far_Dminus_pos {s d q t y : ℝ} (hs : 0 ≤ s) (hsπ : s ≤ Real.pi)
    (hd : 0 ≤ d) (hfar : 4*d ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    9*s^2/(8*Real.pi^2) ≤ rayPair (-d) t s y q := by
  have h := (far_phase_lower hs hsπ hd hfar hq0 hq1).1
  simpa only [rayPair, mul_neg, ← sub_eq_add_neg, kernelN] using
    lower_from_positive_phase (y := q*t-y) hs h.1 h.2

theorem far_Dplus_pos {s d q t y : ℝ} (hs : 0 ≤ s) (hsπ : s ≤ Real.pi)
    (hd : 0 ≤ d) (hfar : 4*d ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    9*s^2/(8*Real.pi^2) ≤ rayPair d t s y q := by
  rcases (far_phase_lower hs hsπ hd hfar hq0 hq1).2 with h | h
  · exact lower_from_positive_phase (y := q*t-y) hs h.2 h.1
  · have hb := lower_from_positive_phase (y := q*t-y) hs h.2.1 h.2.2
    have hc : Real.cos (2*Real.pi-(s+q*d)) = Real.cos (s+q*d) := by
      rw [show 2*Real.pi-(s+q*d) = -((s+q*d)-2*Real.pi) by ring, Real.cos_neg,
        Real.cos_sub_two_pi]
    simpa only [rayPair, kernelN, hc] using hb

theorem corrected_ray_hasDerivAt_far {s d q t y : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (hd : 0 ≤ d) (hfar : 4*d ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    HasDerivAt (fun z => kernelCorrected (z*d) (z*t) s y)
      (correctedRaySlope d t s y q) q := by
  have hb : 0 < 9*s^2/(8*Real.pi^2) := by positivity
  exact corrected_ray_hasDerivAt d t s y q
    (hb.trans_le (far_Dminus_pos hs.le hsπ hd hfar hq0 hq1)).ne'
    (hb.trans_le (far_Dplus_pos hs.le hsπ hd hfar hq0 hq1)).ne'

end VortexM2
#print axioms VortexM2.corrected_ray_hasDerivAt_far
