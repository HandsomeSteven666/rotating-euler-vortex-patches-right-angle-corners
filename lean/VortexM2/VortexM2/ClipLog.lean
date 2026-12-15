import VortexM2.ClipToll
import VortexM2.KernelBounds

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def limit (r : ℝ) := (2/Real.pi^2) * r^2
def drop (r x : ℝ) := Real.log (max x (limit r)) - Real.log x

theorem drop_pos (r : ℝ) (hx : 0 < x) : 0 ≤ drop r x :=
  sub_nonneg.mpr (Real.log_le_log hx (le_max_left _ _))

theorem drop_zero (h : limit r ≤ x) : drop r x = 0 := by
  rw [drop,max_eq_left h,sub_self]

theorem limit_mono (hr : 0 ≤ r) (h : r ≤ |s-d|) : limit r ≤ limit (s-d) := by
  have hh := pow_le_pow_left₀ hr h 2
  rw [sq_abs] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem drop_le (hr : 0 < r) (hne : s ≠ d) (h : limit (s-d) ≤ x) :
    drop r x ≤ toll d r s := by
  rw [toll_eq hr hne]
  rcases le_total (limit r) x with hx|hx
  · rw [drop_zero hx]
    exact mul_nonneg two_pos.le (le_max_left _ _)
  have hp : 0 < 2/Real.pi^2 := by positivity
  have hn := sub_ne_zero.mpr hne
  have hh := Real.log_le_log (mul_pos hp (sq_pos_of_ne_zero hn)) h
  rw [Real.log_mul hp.ne' (pow_ne_zero _ hn),Real.log_pow,Nat.cast_ofNat] at hh
  rw [drop,max_eq_right hx,limit,Real.log_mul hp.ne' (pow_ne_zero _ hr.ne'),Real.log_pow,Nat.cast_ofNat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le)
  linarith only [hh]

end
end VortexM2.Clip
