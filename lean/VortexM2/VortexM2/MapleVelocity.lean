import VortexM2.MapleSlope

open Filter Set
namespace VortexM2.Maple
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (I)

def velocity (r g : ℝ) (u c : ℂ) := -(g:ℂ)*r-I*u*c

theorem radius_deriv (hd : HasDerivAt F h (d*x)) (m : ℕ) :
    HasDerivAt (fun t => rad m (F (d*t)))
      (d/m*(-h*rad m (F (d*x)))) x := by
  have hv := (((hd.comp x ((hasDerivAt_id' x).const_mul d)).div_const (m:ℝ)).neg).exp
  convert hv using 1
  simp only [rad,Function.comp_apply]
  ring

theorem direction_deriv (m k : ℕ) (d x : ℝ) :
    HasDerivAt (fun t => Clover.direction m k (d*t))
      ((d/m:ℝ)*I*Clover.direction m k (d*x)) x := by
  have hv : HasDerivAt (fun t => Orbit.angle m k (d*t)) (d/m) x := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' x).const_mul d).const_add (2*Real.pi*k)).div_const (m:ℝ))
  have hh := (hv.ofReal_comp.mul_const I).cexp
  rw [show (fun t => Clover.direction m k (d*t)) = fun t =>
    Complex.exp (((Orbit.angle m k (d*t):ℝ):ℂ)*I) from funext (fun t => Stem.polar_exp _)]
  rw [Clover.direction,Stem.polar_exp]
  convert hh using 1
  ring

theorem phase_deriv (hm : 2 ≤ m) (hd : 0 < d) (hg : HasDerivAt F h (d*x)) (k : ℕ) (u : ℂ) :
    HasDerivAt (Clover.phase m k F d u)
      (velocity (rad m (F (d*x))) h u (Clover.direction m k (d*x))) x := by
  have he := (((radius_deriv hg m).ofReal_comp.sub
    ((direction_deriv m k d x).const_mul u)).div_const ((d/m:ℝ):ℂ))
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (div_pos hd hp).ne'
  convert he using 1
  rw [velocity,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [eq_div_iff hn]
  ring

def step (e : ℝ) (u c : ℂ) := ((1-u)/(e:ℂ))*c

theorem cross (e r g : ℝ) (u c : ℂ) :
    chord e 1 c r*velocity r g u c-chord e u c r*velocity r g 1 c =
      step e u c*(r:ℂ)*((g:ℂ)+I) := by
  rw [chord,chord,velocity,velocity,step]
  ring

end
end VortexM2.Maple
