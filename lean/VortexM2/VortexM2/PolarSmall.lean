import VortexM2.PolarSeries

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def logStep (a b : ℕ) := LogFit.approx a b 14

theorem size (hx : x ∈ Icc (0:ℝ) (1/256)) : x^(2*14) ≤ 1/2^224 :=
  (pow_le_pow_left₀ hx.1 hx.2 _).trans (by norm_num)

theorem short_log (hb : 0 < b') (hx : x = (a':ℝ) / b') (hm : x ∈ Icc (0:ℝ) (1/256)) :
    |Real.log ((1+x)/(1-x)) - (logStep a' b':ℝ)/scale| ≤ 1/2^222 := by
  have hs : x ∈ Icc (0:ℝ) (1/3) := ⟨hm.1, hm.2.trans (by norm_num)⟩
  exact (abs_sub_le _ (2*x*oddSum (x^2) 14 0) _).trans ((add_le_add
    ((LogFit.log_tail hs 14).trans (size hm))
    (LogFit.rounded hb hx hs 14)).trans (by norm_num [scale]))

theorem alt_rounded (hb : 0 < b') (hx : x = (a':ℝ) / b') (hm : x ∈ Icc (0:ℝ) (1/256)) :
    |x*oddSum (-(x^2)) 14 0 - (angle a' b':ℝ) / scale| ≤ 5 / scale := by
  have hs : x^2 ∈ Icc (0:ℝ) (1/2) := ⟨sq_nonneg _, by nlinarith [hm.1,hm.2]⟩
  have hh := alt_error (n := 14) (k := 0) (a' := a'*a') (mul_pos hb hb)
    (show x^2 = _ by rw [hx,div_pow,sq,sq]; push_cast; rfl) hs
  have hd := LogFit.div_error (alt (a'*a') (b'*b') 14 0 * a') hb
  push_cast at hd
  rw [mul_div_assoc, ← hx] at hd
  have h := mul_le_mul hh ((abs_of_nonneg hm.1).trans_le hm.2) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  rw [← mul_div_cancel_right₀ (x*oddSum (-(x^2)) 14 0) scale_pos.ne', ← sub_div,
    abs_div, abs_of_pos scale_pos]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  unfold angle
  rw [abs_le] at h hd ⊢
  constructor <;> linarith only [h,hd]

theorem short_angle (hb : 0 < b') (hx : x = (a':ℝ) / b') (hm : x ∈ Icc (0:ℝ) (1/256)) :
    |Real.arctan x - (angle a' b':ℝ) / scale| ≤ 1/2^222 := by
  have hh := (remainder hm 14).trans (mul_le_mul_of_nonneg_left (size hm) (by norm_num))
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (alt_rounded hb hx hm)).trans
    (by norm_num [scale]))

end
end VortexM2.Polar
