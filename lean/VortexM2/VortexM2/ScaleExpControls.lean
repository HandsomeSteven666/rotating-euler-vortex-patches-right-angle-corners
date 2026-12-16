import VortexM2.ScaleExpPhase
import VortexM2.OrbitCaps

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

open Orbit (noise)

def cosine (n : ℕ) := clip (-(scale:ℤ)) (run (phase n)).re
def sine (n : ℕ) := clip (-(scale:ℤ)) (run (phase n)).im
def radius (n : ℕ) := clip 0 (run (negative n)).re

theorem cos_lip (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  have he := abs_sin_delta_le (Real.pi/2-y) (Real.pi/2-x)
  rwa [Real.sin_pi_div_two_sub,Real.sin_pi_div_two_sub,sub_sub_sub_cancel_left,
    abs_sub_comm y] at he

theorem exp_lip (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x)-Real.exp (-y)| ≤ |x-y| := by
  have he := (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=1) (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr hz)
    (show -y ∈ Iic (0:ℝ) from neg_nonpos.mpr hy)
    (show -x ∈ Iic (0:ℝ) from neg_nonpos.mpr hx)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,neg_sub_neg,abs_sub_comm y] at he

theorem trig (hs : s ∈ Icc Tail.cut Real.pi) (hn : (n:ℝ)/scale ≤ 32)
    (ht : |x - (n:ℝ)/scale| ≤ noise s/2) :
    |read (cosine n)| ≤ 1 ∧ |read (sine n)| ≤ 1 ∧
    |Real.cos x - read (cosine n)| ≤ noise s ∧
    |Real.sin x - read (sine n)| ≤ noise s := by
  have hl : read (-(scale:ℤ)) = -1 := by
    rw [read,Int.cast_neg,Int.cast_natCast,neg_div,div_self scale_pos.ne']
  have he := phase_cost hn
  have hh : noise s/2 + 1/2^258 ≤ noise s := by
    linarith only [Orbit.tiny hs,show (2:ℝ)/2^258 ≤ 1/2^206 by norm_num]
  have hc := clip_cost (l:=-(scale:ℤ)) (i:=(run (phase n)).re)
    (show Real.cos x ∈ Icc (read (-(scale:ℤ))) 1 by rw [hl];exact abs_le.mp (Real.abs_cos_le_one _))
    ((abs_sub_le _ _ _).trans ((add_le_add ((cos_lip _ _).trans ht) he.1).trans hh))
  have ha := clip_cost (l:=-(scale:ℤ)) (i:=(run (phase n)).im)
    (show Real.sin x ∈ Icc (read (-(scale:ℤ))) 1 by rw [hl];exact abs_le.mp (Real.abs_sin_le_one _))
    ((abs_sub_le _ _ _).trans ((add_le_add ((abs_sin_delta_le _ _).trans ht) he.2).trans hh))
  rw [hl] at hc ha
  exact ⟨abs_le.mpr hc.1,abs_le.mpr ha.1,hc.2,ha.2⟩

end
end VortexM2.ScaleExp
