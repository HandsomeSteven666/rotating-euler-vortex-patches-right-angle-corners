import VortexM2.FiveLogs

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem logC (v : ℝ) : Real.log (Real.cosh v) ≤ v^2/2 :=
  (Real.log_le_iff_le_exp (Real.cosh_pos _)).mpr (Real.cosh_le_exp_half_sq _)

theorem logP (v : ℝ) : Real.log (Real.cosh v+1) ≤ Real.log 2 + v^2/4 := by
  have he : Real.cosh v+1 = 2*Real.cosh (v/2)^2 := by
    have h := Real.cosh_two_mul (v/2)
    rw [mul_div_cancel₀ v (two_ne_zero' ℝ)] at h
    linarith only [h,Real.cosh_sq_sub_sinh_sq (v/2)]
  rw [he,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith only [logC (v/2)]

theorem ratio (ha : 0 < a) (hb : a ≤ b) (hc : c ∈ Icc 0 1) :
    Real.log (a+c)-Real.log (b+c) ≤ Real.log (a+1)-Real.log (b+1) := by
  have hp := ha.trans_le hb
  have h := hc.1
  rw [← Real.log_div (by positivity) (by positivity),← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc.2)]

def pair (d s y : ℝ) := (Real.log (kernelN (s-d) (level-y)) +
    Real.log (kernelN (s+d) (level-y)))/2

theorem paired (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hb : 0 < b)
    (h : Real.cosh (level-y)-Real.cos s*Real.cos d ≤ b) :
    pair d s y ≤ Real.log b := by
  obtain ⟨_,hl,hr⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have ha : 0 < kernelN (s-d) (level-y) := sub_pos.mpr (hl.trans_le (Real.one_le_cosh _))
  have hc : 0 < kernelN (s+d) (level-y) := sub_pos.mpr (hr.trans_le (Real.one_le_cosh _))
  have hu : kernelN (s-d) (level-y) + kernelN (s+d) (level-y) ≤ 2*b := by
    rw [kernelN,kernelN,Real.cos_add,Real.cos_sub]
    linarith only [h]
  apply le_of_mul_le_mul_right _ hb
  rw [pair]
  linarith only [Arch.log_line ha hb,Arch.log_line hc hb,hu]

end
end VortexM2.Five
