import VortexM2.SixHarmonic
import VortexM2.CornerGridAngle

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem cos_positive (hx : x ∈ Icc 0 Arch.mid) : 0 ≤ Real.cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Arch.mid_mem.1.le).trans hx.1,hx.2⟩

theorem cos_negative (hx : x ∈ Icc Arch.mid Real.pi) : Real.cos x ≤ 0 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi Arch.mid_mem.1.le hx.2 hx.1
  rwa [Arch.mid,Real.cos_pi_div_two] at h

theorem cos_loss (hd : d ∈ Icc 0 Arch.mid) : 3/8*d^2 ≤ 1-Real.cos d := by
  have hu : d/2 ≤ 4/5 := by
    have hh := hd.2
    unfold Arch.mid at hh
    linarith [Real.pi_lt_d2]
  have hp := div_nonneg hd.1 two_pos.le
  have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 2) hd.1
  have hl : 7/16*d ≤ Real.sin (d/2) := by
    linarith only [sin_cubic_lower hp,hd.1,hx]
  have h := Ceiling.gap_eq d
  unfold Ceiling.gap at h
  have hc : 3/8*d^2 ≤ 1-Real.cos d := by
    linarith only [h,sq_nonneg d,pow_le_pow_left₀
      (mul_nonneg (by norm_num) hd.1) hl 2]
  exact hc

theorem scalar (hx : x ∈ Icc 0 Arch.mid) :
    92/100+3/2*Real.sin x-765/1000*(Real.pi/2) - 136/100*x +
      4/10*Real.cos x*Real.sin x ≤ 0 := by
  have hu : x ≤ 8/5 := hx.2.trans (by unfold Arch.mid; linarith [Real.pi_lt_d2])
  have hn := pow_nonneg hx.1 3
  have hs : Real.sin x ≤ x-14/100*x^3 := by
    linarith only [Corner.sine_upper hx.1,hn,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hu 2) hn]
  have hc : Real.cos x * Real.sin x ≤ x-3/8*x^3 := by
    linarith only [mul_le_mul_of_nonneg_left (Real.sin_le hx.1) (cos_positive hx),
      mul_le_mul_of_nonneg_right (cos_loss hx) hx.1]
  have he := mul_nonneg (sq_nonneg (x-7/10)) (show 0 ≤ x+14/10 by linarith [hx.1])
  linarith only [hu,hs,hc,he,Real.pi_gt_d2]

theorem early_int (hd : d ∈ Icc 0 Arch.mid) :
    (∫ s in d..Arch.mid, across s) +
      (∫ s in Arch.mid..Real.pi, earlyRay (Real.cos d) s) ≤ 0 := by
  have hx : Arch.mid-d ∈ Icc 0 Arch.mid := ⟨sub_nonneg.mpr hd.2,sub_le_self _ hd.1⟩
  have h := scalar hx
  rw [Arch.mid,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub] at h
  rw [across,earlyRay,harm_eq,harm_eq]
  simp only [primitive,Arch.mid,Real.sin_two_mul,Real.sin_pi,Real.sin_pi_div_two,Real.cos_pi_div_two]
  linarith only [h,Real.sin_le_one d]

end
end VortexM2.Six
