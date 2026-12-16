import VortexM2.ScaleExpDrift

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

variable {a b : ℝ} {C B D : ℤ}

def skew (C B D : ℤ) := atan ((scale-D)*B) ((scale-C)*(scale+D))

theorem skew_cost (h : Orbit.Ray s a b r (read C) (read B) (read D)) :
    |Orbit.turn (read C) (read B) (read D) - read (skew C B D)| ≤ 1/2^212 := by
  have hs := scale_pos
  have hc : (C:ℝ) < scale := by
    have hu := (div_lt_iff₀ hs).mp (sub_pos.mp (valid h).1)
    rwa [one_mul] at hu
  have hd : (0:ℝ) ≤ D := by
    have h₀ := (le_div_iff₀ hs).mp (show (0:ℝ) ≤ (D:ℝ)/scale from h.arg.1)
    rwa [zero_mul] at h₀
  have hp : (0:ℝ) < (((scale-C)*(scale+D):ℤ):ℝ) := by
    push_cast
    exact mul_pos (sub_pos.mpr hc) (add_pos_of_pos_of_nonneg hs hd)
  have he := atan_cost ((scale-D)*B) hp
  have hh : ((((scale-D)*B:ℤ):ℝ)/(((scale-C)*(scale+D):ℤ):ℝ)) =
      (1-read D)*read B/((1-read C)*(1+read D)) := by
    simp only [read,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    rw [one_sub_div hs.ne',one_sub_div hs.ne',one_add_div hs.ne']
    rw [div_mul_div_comm,div_mul_div_comm]
    exact (div_div_div_cancel_right₀ (by positivity : (scale:ℝ)*scale ≠ 0) _ _).symm
  rw [hh] at he
  exact he

def numeratorTerm (C B D : ℤ) :=
  (2*C^2-(scale:ℤ)^2)*drift C D + 4*C*B*skew C B D

def packet (C B D : ℤ) := numeratorTerm C B D / (scale:ℤ)^2

def approx (C B D : ℤ) :=
  (2*(read C)^2-1)*read (drift C D) + 4*read C*read B*read (skew C B D)

theorem packet_cost (C B D : ℤ) : |approx C B D - read (packet C B D)| ≤ 1/scale := by
  have hs := scale_pos
  have hp : (0:ℝ) < (((scale:ℤ)^2:ℤ):ℝ) := by push_cast; positivity
  have he := div_le_div_of_nonneg_right (GlobalQ.floor_cost (i:=numeratorTerm C B D) hp) hs.le
  rw [← abs_of_pos hs,← abs_div,sub_div,abs_of_pos hs] at he
  have hh : (numeratorTerm C B D:ℝ)/(((scale:ℤ)^2:ℤ):ℝ)/scale = approx C B D := by
    unfold numeratorTerm approx read
    push_cast
    field_simp
    ring
  rw [hh] at he
  exact he

end
end VortexM2.ScaleExp
