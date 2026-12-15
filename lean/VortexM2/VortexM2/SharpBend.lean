import VortexM2.SharpMax

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem algebra (hr : 707/1000 ≤ r) (he : r^2 = v^2+1/2) :
    2*(v*(v/r)-(r+1))/((r+1)^2+v^2) -
    2*(v*(-(v/r))-(1-r))/((1-r)^2+v^2) -
    2*(2*(v*(v/r)-r)/(r^2+v^2)) = 8/(r*(1+4*v^2)) := by
  have hp : 0 < r := by linarith
  have hm : 0 < 2*r-1 := by linarith
  have a : (r+1)^2+v^2 = (2*r+1)^2/2 := by linarith
  have b : (1-r)^2+v^2 = (2*r-1)^2/2 := by linarith
  have c : r^2+v^2 = (2*r+1)*(2*r-1)/2 := by linarith
  have i : v*(v/r)-(r+1) = -(2*r+1)/(2*r) := by field_simp; linarith only [congrArg (fun x => x*r) he]
  have j : v*(-(v/r))-(1-r) = -(2*r-1)/(2*r) := by field_simp; linarith only [congrArg (fun x => x*r) he]
  have k : v*(v/r)-r = -1/(2*r) := by field_simp; linarith only [congrArg (fun x => x*r) he]
  rw [i,j,k,a,b,c,show 1+4*v^2=(2*r+1)*(2*r-1) by linarith]
  field_simp
  ring

theorem slope_deriv (hv : v ∈ Near) :
    HasDerivAt slopeValue (8/(peak v*(1+4*v^2))) v := by
  have hp := peak_pos v
  have hb : 0 < 1-peak v := by linarith [(peak_range hv).2]
  have i := bend_deriv ((peak_deriv v).add_const 1) (show 0 < peak v+1 by positivity)
  have j := bend_deriv ((peak_deriv v).const_sub 1) hb
  have k := bend_deriv (peak_deriv v) hp
  rw [← algebra (peak_range hv).1 (peak_sq v)]
  exact (i.sub j).sub (k.const_mul 2)

end
end VortexM2.Sharp
