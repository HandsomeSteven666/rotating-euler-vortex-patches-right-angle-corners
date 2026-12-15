import VortexM2.LayerShape

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

def delta (d t y : ℝ) := Real.cosh y - Real.cosh (t-y)*Real.cos d
def coeff (d t y : ℝ) := delta d t y ^ 2 + (Real.sinh (t-y)*Real.sin d)^2
def invN (y s : ℝ) := (kernelN s y)⁻¹

theorem normal (d t s : ℝ) (hy : 0 < y) :
    Q (delta d t y) (coeff d t y) (invN y s) =
      kernelN (s+d) (t-y)*kernelN (s-d) (t-y) / (kernelN s y)^2 := by
  rw [(Edge.product s d (t-y)).1]
  have hp := kernelN_angle_pos hy.ne' s
  unfold Q invN coeff delta
  field_simp
  unfold kernelN
  ring

theorem angular (m : ℕ) (d s b : ℝ) (hy : 0 < y) (hne : t ≠ y) :
    test m d t b (s,y) =
      weight m y*value (t-b) (delta d t y) (coeff d t y) (b*Real.sinh y) (invN y s) := by
  have hp := kernelN_angle_pos hy.ne' s
  have hp' := kernelN_angle_pos (sub_ne_zero.mpr hne) (s+d)
  have hp'' := kernelN_angle_pos (sub_ne_zero.mpr hne) (s-d)
  rw [value,normal d t s hy,Real.log_div (mul_pos hp' hp'').ne' (pow_pos hp 2).ne',
    Real.log_mul hp'.ne' hp''.ne',Real.log_pow,Source.test,W,V,kernelW,kernelU]
  change weight m y*(2*t+2*Real.log (kernelN s y)-Real.log (kernelN (s-d) (t-y))-
    Real.log (kernelN (s+d) (t-y)))-2*b*(weight m y*(1+Real.sinh y/kernelN s y)) = _
  unfold invN
  ring

theorem single_cross (hb : b ∈ Icc 0 t) (hy : 0 < y) (hne : t ≠ y)
    (ha : b*Real.sinh y ≤ delta d t y) (hr : 0 ≤ r) (hs : s ≤ Real.pi)
    (hrs : r ≤ s) (h : 0 ≤ test m d t b (r,y)) :
    0 ≤ test m d t b (s,y) := by
  rw [angular m d r b hy hne] at h
  rw [angular m d s b hy hne]
  have hp : 0 < Q (delta d t y) (coeff d t y) (invN y s) := by
    rw [normal d t s hy]
    exact div_pos (mul_pos (kernelN_angle_pos (sub_ne_zero.mpr hne) _)
      (kernelN_angle_pos (sub_ne_zero.mpr hne) _)) (pow_pos (kernelN_angle_pos hy.ne' _) _)
  have hu : invN y s ≤ invN y r := inv_anti₀ (kernelN_angle_pos hy.ne' r)
    (sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi hr hs hrs) _)
  exact mul_nonneg (wpos m y).le (propagate (sub_nonneg.mpr hb.2)
    (mul_nonneg hb.1 (Real.sinh_nonneg_iff.mpr hy.le)) ha
    (le_add_of_nonneg_right (sq_nonneg _)) (inv_pos.mpr (kernelN_angle_pos hy.ne' s))
    hp hu (nonneg_of_mul_nonneg_right h (wpos m y)))

end
end VortexM2.Layer
