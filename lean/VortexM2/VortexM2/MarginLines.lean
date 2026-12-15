import VortexM2.GramSum

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

open Gram

def cap (s : ℝ) := min (22/7) (min (line s) (11/14 + (7/5)*s))

theorem quarter (hs : 0 < s) :
    Low.den s ≤ s * (11/14 + (7/5)*s) := by
  have h := tangent (show 0 < 2*s by positivity)
  have he : Real.log (Real.pi/(2*s)) = Real.log (Real.pi/s) - Real.log 2 := by
    rw [← Real.log_div (div_pos Real.pi_pos hs).ne' (by norm_num)]
    congr 1
    ring
  unfold Low.den endpointWeight line at h
  rw [he] at h
  unfold Low.den endpointWeight
  linarith only [h,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (sq_nonneg s),sq_nonneg s]

theorem cap_le (hs : s ∈ Ioc 0 Real.pi) : Low.den s ≤ s * cap s := by
  unfold cap
  simp_rw [mul_min_of_nonneg _ _ hs.1.le]
  refine le_min ?_ (le_min (tangent hs.1) (quarter hs.1))
  rw [mul_comm s]
  exact (den_le hs).trans (mul_le_mul_of_nonneg_right Gram.pi hs.1.le)

def drop (s : ℝ) := cap s / (s+1/4)

theorem drop_anti (hs : 0 ≤ s) (ht : s ≤ t) : drop t ≤ drop s := by
  have hh := hs.trans ht
  have he (a b : ℝ) (hb : b ≤ 4*a) :
      (a+b*t)/(t+1/4) ≤ (a+b*s)/(s+1/4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hb)]
  have hd {x : ℝ} (hx : 0 ≤ x) : drop x =
      min ((22/7)/(x+1/4)) (min (fall x) ((11/14+(7/5)*x)/(x+1/4))) := by
    unfold drop cap fall
    simp only [← min_div_div_right (show (0:ℝ) ≤ x+1/4 by positivity)]
  rw [hd hh,hd hs]
  exact min_le_min (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add ht le_rfl)) (min_le_min (fall_anti hs ht)
      (he _ _ (by norm_num)))

end
end VortexM2.Margin
