import VortexM2.AxisCloseLog

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def peak (d s : ℝ) := Real.log d - Real.log (s-d)
def front (d s : ℝ) := 5/2*s + 2*(s*peak d s) + 22/5*d

theorem origin (hd : 0 < d) (hs : 0 < s) :
    s*(Real.log (max s d)-Real.log s) ≤ d/2 := by
  rcases le_total s d with h|h
  · rw [max_eq_right h]
    have hp := Real.log_le_sub_one_of_pos (div_pos hd (show 0 < 2*s by positivity))
    rw [Real.log_div hd.ne' (by positivity),Real.log_mul two_pos.ne' hs.ne'] at hp
    have he : s*(d/(2*s)) = d/2 := by field_simp;ring
    linarith only [mul_le_mul_of_nonneg_left hp hs.le,he,
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hs.le,hs]
  rw [max_eq_left h,sub_self,mul_zero]
  positivity

theorem peak_pos (_hd : 0 < d) (hs : Regular d s) (hx : s ≤ 2*d) : 0 ≤ peak d s := by
  have hh : |s-d| ≤ d := abs_le.mpr ⟨by linarith [hs.1.1],by linarith⟩
  have h := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hs.2.1)) hh
  rw [Real.log_abs] at h
  exact sub_nonneg.mpr h

theorem close_abs (h : Close d s t y) (hs : Regular d s) (hx : s ≤ 2*d) :
    s * |kernelW d t s y| ≤ 5/2*s + 2*(s*peak d s) + 2*d := by
  have hp := h.hs
  rw [← abs_of_pos hp,← abs_mul,abs_le,abs_of_pos hp]
  have hh := mul_nonneg hp.le (peak_pos h.hp hs hx)
  unfold peak at hh ⊢
  constructor
  · linarith only [origin h.hp hp,hh,mul_le_mul_of_nonneg_left (lower h) hp.le]
  linarith only [mul_le_mul_of_nonneg_left (upper h) hp.le,h.hp]

theorem front_le (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hx : s ≤ 2*d) (hy : y ≤ 11/10*s) :
    s * |weight m y * K m d t s y| ≤ front d s := by
  have hp := g.angle.1
  have hh := close_abs (close h g hs hx hy) hs hx
  have h0 : 0 ≤ height m t := div_nonneg (sub_nonneg.mpr (weight_le m h.pos)) (by positivity)
  have hu : 0 ≤ kernelU s y :=
    add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr g.pos) g.npos.le)
  have hz := mul_le_mul ((sub_nonneg.mp (height_gap hm h.pos).1).trans h.ht.2)
    (flux_near ⟨hp,by linarith [h.arg.2]⟩ g.npos g.pos) (mul_nonneg hp.le hu)
    (by linarith only [h.arg.1] : 0 ≤ 107/100*d)
  rw [abs_mul,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (weight_le m g.pos))
    hp.le).trans ?_
  rw [K,front]
  have ha := abs_sub (kernelW d t s y) (2*height m t*kernelU s y)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg two_pos.le h0) hu)] at ha
  linarith only [hh,hz,mul_le_mul_of_nonneg_left ha hp.le,h.arg.1]

end
end VortexM2.Axis
