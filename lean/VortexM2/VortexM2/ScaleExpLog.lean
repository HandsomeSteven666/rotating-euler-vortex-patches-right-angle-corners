import VortexM2.ScaleExpEdge

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

open Orbit (gap)
variable {a b : ℝ} {C D : ℤ}

def low (C D : ℤ) := ((scale:ℤ)-D)^2 + 2*D*(scale-C)
def high (C : ℤ) := 2*(scale:ℤ)*(scale-C)
def drift (C D : ℤ) := (Polar.logNat (low C D).toNat:ℤ) - Polar.logNat (high C).toNat

theorem low_eq (C D : ℤ) :
    (low C D:ℝ) = gap (read C) (read D) * (scale:ℝ)^2 := by
  have hs := scale_pos
  simp only [low,read,gap,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Int.cast_sub,Int.cast_ofNat]
  field_simp
  ring

theorem high_eq (C : ℤ) :
    (high C:ℝ) = 2*(1-read C) * (scale:ℝ)^2 := by
  have hs := scale_pos
  simp only [high,read,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat]
  field_simp
  ring

theorem valid (h : Orbit.Ray s a b r (read C) y (read D)) :
    0 < 1-read C ∧ 0 < gap (read C) (read D) := by
  have hs := Orbit.range h.site
  have ht := hs.1
  have hp : 0 < s^2/162 := by positivity
  have he : |1-a-(1-read C)| ≤ 32*Orbit.noise s := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h.dcos.trans (by linarith only [Orbit.nn s])
  have hd := Orbit.gap_cost h.rad h.arg h.cos
    (h.drad.trans (by linarith only [Orbit.nn s] : Orbit.noise s ≤ 3*Orbit.noise s)) h.dcos
  have hu := Orbit.gap_floor h.sep hs h.rad.1
  exact ⟨(half_pos (hp.trans_le h.sep)).trans_le (Orbit.half h.sep he),
    (half_pos (hp.trans_le hu)).trans_le (Orbit.half hu hd)⟩

theorem scaled_log {i : ℤ} (hx : 0 < x) (hu : x ≤ 5) (he : (i:ℝ) = x*(scale:ℝ)^2) :
    |Real.log x + Real.log ((scale:ℝ)^2) - (Polar.logNat i.toNat:ℝ)/scale| ≤ 1/2^212 := by
  have hs := scale_pos
  have hp : (0:ℝ) < i := he.symm ▸ (by positivity : 0 < x*(scale:ℝ)^2)
  have hi : 0 < i := by exact_mod_cast hp
  have ht : (i.toNat:ℝ) = x*(scale:ℝ)^2 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hi.le,he]
  have hm : (i.toNat:ℝ) ≤ 5*(scale:ℝ)^2 :=
    ht.trans_le (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  have hv : i.toNat ≤ 5*scale^2 := by exact_mod_cast hm
  have hb := Polar.log_error (n:=i.toNat) (by omega) (hv.trans_lt (by decide +kernel))
  rw [← Real.log_mul hx.ne' (by positivity),← ht]
  exact hb

end
end VortexM2.ScaleExp
