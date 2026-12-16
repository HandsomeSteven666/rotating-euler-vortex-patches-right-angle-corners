import VortexM2.ShelfWeight

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (cut corner)
open Margin (w)
variable {M A B H L : ℝ}

theorem narrow_log (s : ℝ) (hy : y ∈ Icc (0:ℝ) (16/5)) :
    |Real.log (max (kernelN s y) (Clip.limit (corner 3)))| ≤ 21 := by
  have hl : (1:ℝ)/2^29 ≤ Clip.limit (corner 3) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Prism.lo_radius (sq_nonneg _))
    norm_num [corner]
  have hu : Clip.limit (corner 3) ≤ 2*Real.exp y := by
    have hc := Exchange.corner_mem 3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hy.1) two_pos.le)
    unfold Clip.limit
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1.le hc.2 2) two_pos.le
  have he := hl.trans (le_max_right (kernelN s y) _)
  rw [abs_le]
  refine ⟨?_,(Prism.log_hi (lt_of_lt_of_le (by positivity) he) hy
    (max_le (Prism.raw_hi _ hy) hu)).trans (by norm_num)⟩
  have hh := Prism.log_lo he
  push_cast at hh
  linarith only [hh,Real.log_two_lt_d9]

theorem weighted (hs : s ∈ Ioc 0 Real.pi) (hy : y ∈ Icc (0:ℝ) (16/5)) :
    |s*Real.log (kernelN s y)| ≤ 4*Real.pi := by
  have hp := hs.1
  have hu := Prism.log_hi (Prism.top_n hs y) hy (Prism.raw_hi s hy)
  rw [abs_le]
  refine ⟨?_,by linarith only [hs.2,mul_le_mul_of_nonneg_left hu hp.le]⟩
  have hv : 1 ≤ kernelN s y*(Real.pi/s)^2 := by
    have he : Clip.limit s ≤ kernelN s y :=
      kernelN_angular_minorant (by rw [abs_of_pos hp];exact hs.2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg (Real.pi/s)))
    unfold Clip.limit
    rw [show 2/Real.pi^2*s^2*(Real.pi/s)^2=2 by field_simp]
    norm_num
  have he := Real.log_nonneg hv
  rw [Real.log_mul (Prism.top_n hs y).ne' (by positivity),Real.log_pow] at he
  push_cast at he
  have hr := Real.log_le_sub_one_of_pos (div_pos Real.pi_pos hp)
  rw [le_sub_iff_add_le,le_div_iff₀ hp] at hr
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hr,hp,Real.pi_pos]

end
end VortexM2.Shelf
