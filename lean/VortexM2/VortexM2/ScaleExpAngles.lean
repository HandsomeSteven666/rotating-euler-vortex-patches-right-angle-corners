import VortexM2.ScaleExpRadius

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

open Orbit (noise angle)
open GlobalQ (pic tol tp Close)

def rootIndex (m n k : ℕ) := (2*pic*k+n)/m

theorem phase_err (hs : s ∈ Icc Tail.cut Real.pi) (hn : Close s n) :
    |s-(n:ℝ)/scale| ≤ 4*tol := by
  rw [abs_sub_comm,mul_comm 4]
  exact hn.trans (mul_le_mul_of_nonneg_left (hs.2.trans Real.pi_lt_four.le) tp.le)

theorem angle_err (hs : s ∈ Icc Tail.cut Real.pi) (hn : Close s n)
    (hm : 2 ≤ m) (hu : m ≤ 3) (hk : k < m) :
    |angle m k s - (rootIndex m n k:ℝ)/scale| ≤ noise s/2 := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hj : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
  have hl := GlobalQ.pic_bound
  rw [abs_sub_comm] at hl
  have hd : |2*Real.pi*k+s-((2*pic*k+n:ℕ):ℝ)/scale| ≤ 8*tol := by
    push_cast
    rw [show 2*Real.pi*k+s-(2*(pic:ℝ)*k+n)/scale =
      2*(Real.pi-(pic:ℝ)/scale)*k+(s-(n:ℝ)/scale) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    have hb := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [hb,phase_err hs hn,mul_le_mul_of_nonneg_left hj tp.le]
  have he : |angle m k s-((2*pic*k+n:ℕ):ℝ)/m/scale| ≤ 4*tol := by
    rw [angle,div_right_comm ((2*pic*k+n:ℕ):ℝ),← sub_div,abs_div,
      abs_of_pos (two_pos.trans_le hp),div_le_iff₀ (two_pos.trans_le hp)]
    linarith only [hd,mul_le_mul_of_nonneg_left hp tp.le]
  have hh := div_le_div_of_nonneg_right (LogFit.div_error (2*pic*k+n)
    (by omega : 0 < m)) scale_pos.le
  rw [← abs_of_pos scale_pos,← abs_div,sub_div,abs_of_pos scale_pos] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add he hh).trans
    ((by norm_num [scale,GlobalQ.tol] : 4*tol+1/scale ≤ 1/2^206/2).trans
      (div_le_div_of_nonneg_right (Orbit.tiny hs) (by norm_num))))

theorem roots_small (hs : s ∈ Icc Tail.cut Real.pi) (hn : Close s n)
    (hm : 2 ≤ m) (hu : m ≤ 3) (hk : k < m) :
    (rootIndex m n k:ℝ)/scale ≤ 32 := by
  have h := Orbit.range hs
  have hl := Orbit.arc_range (by omega : 1 ≤ m) hu hk h
  have hx := hl.trans (min_le_right _ _)
  have he := (abs_le.mp (angle_err hs hn hm hu hk)).1
  linarith only [hx,he,h.1,Real.pi_lt_four,Orbit.small h,
    show 16*Orbit.eps ≤ 1 by norm_num [Orbit.eps]]

end
end VortexM2.ScaleExp
