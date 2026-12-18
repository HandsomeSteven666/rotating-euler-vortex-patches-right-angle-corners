import VortexM2.LimeCone

open Filter Set
namespace VortexM2.Lime
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

structure Distances (x e : ℝ) (z v : ℂ) : Prop where
  pos : 0 < e
  x_pos : 0 < x
  shift : ‖v‖ ≤ 3*e
  re : -(2*x*e) ≤ z.re
  short : x*e/4 ≤ ‖z‖
  im : z.re < 0 → x*e/4 ≤ |z.im|

theorem distances (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (k : ℕ) (p : Bool) :
    let c := Clover.direction m k (d*x)
    let r := rad m (F (d*x))
    Distances x (d/m) ((r:ℂ)-c) ((1-vertex m F d p)*c) := by
  have hm : 1 ≤ m := le_trans (by decide) hp.order.1
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs := Clover.within hd hx
  have he : x*(d/m)/4 = d*x/(4*m:ℝ) := by ring
  let r := rad m (F (d*x))
  let c := Clover.direction m k (d*x)
  have hr : 0 < r := Real.exp_pos _
  refine ⟨div_pos hd.1 hm',Clover.floor_pos.trans_le hx.1,?_,?_,?_,?_⟩
  · rw [norm_mul,Ash.direction_norm,mul_one]
    exact near hp hd p
  · have hb := div_le_div_of_nonneg_right (cone hp hs) hm'.le
    rw [show 2*(d*x)/(m:ℝ) = 2*x*(d/m) by ring] at hb
    change _ ≤ ((r:ℂ)-c).re
    rw [Complex.sub_re,Complex.ofReal_re]
    have hu := (le_abs_self c.re).trans ((Complex.abs_re_le_norm c).trans_eq
      (Ash.direction_norm _ _ _))
    have hl : -(F (d*x)/m)+1 ≤ r := Real.add_one_le_exp _
    linarith only [hb,hu,hl]
  · rw [he]
    exact BoundaryLog.separation hm hs k hr.le
  · intro hz
    change ((r:ℂ)-c).re < 0 at hz
    rw [Complex.sub_re,Complex.ofReal_re] at hz
    have hv := BoundaryLog.separation hm hs k (hr.trans (sub_neg.mp hz)).le
    have ht : ((c.re:ℂ)-c) = ((-c.im:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    change _ ≤ ‖(c.re:ℂ)-c‖ at hv
    rw [ht,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hv
    rw [he,Complex.sub_im,Complex.ofReal_im,zero_sub]
    exact hv

end
end VortexM2.Lime
