import VortexM2.CeilingAngle

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def refund (d s : ℝ) := (Ioc 0 d).indicator (fun x => 4*(Real.log d-Real.log x)) s
def credit (d s : ℝ) := turn 0 d s + refund d s

theorem gap_eq (s : ℝ) : gap s = 2*(Real.sin (s/2))^2 := by
  have h := Real.cos_two_mul (s/2)
  rw [show 2*(s/2) = s by ring] at h
  unfold gap
  linarith only [h,Real.sin_sq_add_cos_sq (s/2)]

theorem ratio (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Ioc 0 d) :
    gap d*s^2 ≤ gap s*d^2 := by
  have h0 : d/2 ∈ Icc 0 Real.pi := ⟨(half_pos hd.1).le,by linarith [hd.1,hd.2]⟩
  have hh := (div_le_one hd.1).mpr hs.2
  have he := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) h0
    (sub_nonneg.mpr hh) (div_pos hs.1 hd.1).le (sub_add_cancel _ _)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add] at he
  have hp := hd.1
  rw [show s/d*(d/2) = s/2 by field_simp,div_mul_eq_mul_div,div_le_iff₀ hp] at he
  rw [gap_eq,gap_eq]
  linarith only [pow_le_pow_left₀
    (mul_nonneg hs.1.le (Real.sin_nonneg_of_nonneg_of_le_pi h0.1 h0.2)) he 2]

theorem nonneg (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    0 ≤ credit d s := by
  have hp := hs.1.1
  have hh := hd.1
  have hn : 0 < gap s := by simpa [kernelN,gap] using rate_den hs.1 0
  obtain ⟨hq,he⟩ := turn_log hd hs 0
  rw [show kernelN s 0 = gap s by simp [kernelN,gap]] at he
  unfold credit refund
  rcases le_or_gt s d with h|h
  · have ha : gap s ≤ gap d :=
      sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi hp.le hd.2 h) _
    have hy : pair s d 0 ≤ (gap d)^2 := by
      rw [zero_pair]
      linarith only [mul_le_mul_of_nonneg_left ha hn.le,sq_nonneg (gap s)]
    have hl := Real.log_le_log hq hy
    have hu := Real.log_le_log (mul_pos (hn.trans_le ha) (pow_pos hp 2))
      (ratio hd (s := s) ⟨hp,h⟩)
    rw [Real.log_pow] at hl
    rw [Real.log_mul (hn.trans_le ha).ne' (pow_pos hp 2).ne',
      Real.log_mul hn.ne' (pow_pos hh 2).ne',Real.log_pow,Real.log_pow] at hu
    rw [indicator_of_mem (show s ∈ Ioc 0 d from ⟨hp,h⟩)]
    push_cast at hu hl
    linarith only [he,hl,hu]
  have ha : gap d ≤ gap s :=
    sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi hh.le hs.1.2 h.le) _
  have hy : pair s d 0 ≤ (gap s)^2 := by
    rw [zero_pair]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ha)
      (sub_le_self _ (sub_nonneg.mpr (Real.cos_le_one d))) 2
  have hl := Real.log_le_log hq hy
  rw [Real.log_pow] at hl
  rw [indicator_of_not_mem (show s ∉ Ioc 0 d from fun e => h.not_le e.2)]
  push_cast at hl
  linarith only [he,hl]

theorem major_angle (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (v : ℝ) :
    weight 2 (old s)*turn v d s ≤ 1/(1+d/2)*credit d s := by
  have hp := nonneg hd hs
  have hw := (Vertical.wpos 2 (old s)).le
  have h0 := hd.1
  rcases le_total (2*gap s) (gap d) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hw (inward hd hs h v)).trans (by positivity)
  have hr : 0 ≤ refund d s := by
    unfold refund
    by_cases he : s ∈ Ioc 0 d
    · rw [indicator_of_mem he]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_log he.1 he.2))
    rw [indicator_of_not_mem he]
  exact (mul_le_mul_of_nonneg_left ((outward hd hs h v).trans (le_add_of_nonneg_right hr)) hw).trans
    (mul_le_mul_of_nonneg_right (angle_drop hd hs.1 h) hp)

end
end VortexM2.Ceiling
