import VortexM2.SharpStationary

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def bend (x v : ℝ) := Real.pi - 2*Real.arctan (v/x)
def arc (x v : ℝ) := x*ray v x - 2*x + v*bend x v

theorem arc_eq (hx : 0 < x) (hv : 0 < v) : arc x v = Angle.radial x v := by
  have h := Real.arctan_inv_of_pos (div_pos hx hv)
  rw [inv_div] at h
  rw [arc,ray,bend,h,Angle.radial]
  ring

theorem arc_neg (x v : ℝ) : Angle.radial (-x) v = -Angle.radial x v := by
  rw [Angle.radial,Angle.radial,neg_sq,neg_div,Real.arctan_neg]
  ring

theorem bend_deriv {f : ℝ → ℝ} (h : HasDerivAt f a v) (hx : 0 < f v) :
    HasDerivAt (fun z => bend (f z) z) (2*(v*a-f v)/((f v)^2+v^2)) v := by
  have hh := (Real.hasDerivAt_arctan _).comp v ((hasDerivAt_id' v).div h hx.ne')
  unfold bend
  convert (hh.const_mul 2).const_sub Real.pi using 1
  rw [show 1+(v/f v)^2=((f v)^2+v^2)/(f v)^2 by
    rw [div_pow,add_div,div_self (pow_ne_zero _ hx.ne')]]
  have hv : 0 < (f v)^2+v^2 := by positivity
  field_simp
  ring

theorem arc_deriv {f : ℝ → ℝ} (h : HasDerivAt f a v) (hx : 0 < f v) :
    HasDerivAt (fun z => arc (f z) z) (a*ray v (f v) + bend (f v) v) v := by
  have hv : 0 < (f v)^2+v^2 := by positivity
  have hl := ((((h.pow 2).add (hasDerivAt_pow 2 v)).div_const 2).log
    (by positivity : ((f v)^2+v^2)/2 ≠ 0))
  unfold arc ray
  convert (((h.mul hl).sub (h.const_mul 2)).add
    ((hasDerivAt_id' v).mul (bend_deriv h hx))) using 1
  simp only [Nat.cast_ofNat,pow_one,one_mul]
  field_simp
  ring

theorem peak_deriv (v : ℝ) : HasDerivAt peak (v / peak v) v := by
  unfold peak
  convert (((hasDerivAt_pow 2 v).add_const (1/2)).sqrt (by positivity :
    v^2+1/2 ≠ 0)) using 1
  norm_num
  ring

end
end VortexM2.Sharp
