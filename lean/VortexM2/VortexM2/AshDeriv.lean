import VortexM2.AshReduce

open Filter Set
namespace VortexM2.Ash
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Complex (I)
open Maple (scale)
open Lens (root)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def rotate (m k : ℕ) (d : ℝ) (w : Witness) : Witness :=
  ⟨fun x => w.p x/Clover.direction m k (d*x),
   fun x => Clover.direction m k (d*x)^2*w.q x⟩

variable {w : Witness} {dD dC : ℂ}

theorem first (hD : HasDerivAt w.p dD x) (m k : ℕ) (d : ℝ) :
    HasDerivAt (rotate m k d w).p
      ((dD-I*((d/m:ℝ):ℂ)*w.p x)/Clover.direction m k (d*x)) x := by
  have hc := direction_ne m k (d*x)
  convert hD.div (Maple.direction_deriv m k d x) hc using 1
  field_simp [hc]
  ring

theorem second (hC : HasDerivAt w.q dC x) (m k : ℕ) (d : ℝ) :
    HasDerivAt (rotate m k d w).q
      (Clover.direction m k (d*x)^2*rate (d/m) (w.q x) dC) x := by
  have hh := Maple.direction_deriv m k d x
  change HasDerivAt (fun t => Clover.direction m k (d*t)^2*w.q t) _ _
  simp_rw [sq]
  convert (hh.mul hh).mul hC using 1
  rw [rate]
  ring

theorem coefficient (hm : 2 ≤ m) (hd : 0 < d) (hx : 0 < x) (F : ℝ → ℝ) (k : ℕ)
    (p : Bool) (g : ℝ) (D dD : ℂ) :
    let c := Clover.direction m k (d*x)
    let e := d/m
    ‖Maple.coeff e (scale k e) (rad m (F (d*x))) g c (Maple.base m k F d x)
      (Maple.gap m k F d x p) (D/c) ((dD-I*(e:ℂ)*D)/c)‖ =
      ‖leading k e g (major m k F d x) (shift m F d p) D dD‖ := by
  dsimp only
  rw [base_eq hm hd hx,gap_eq,leading_eq (direction_ne _ _ _) (radial hm hd hx F k),
    norm_mul,direction_norm,one_mul]

theorem constant (hm : 2 ≤ m) (hd : 0 < d) (hx : 0 < x) (F : ℝ → ℝ) (k : ℕ)
    (p : Bool) (g : ℝ) (D C dC : ℂ) :
    let c := Clover.direction m k (d*x)
    let e := d/m
    ‖Maple.rest (scale k e) (rad m (F (d*x))) g c (Maple.base m k F d x)
      (Maple.gap m k F d x p) (D/c) (c^2*rate e C dC)‖ =
      ‖trailing k e g (major m k F d x) (shift m F d p) D C dC‖ := by
  dsimp only
  rw [base_eq hm hd hx,gap_eq,trailing_eq (direction_ne _ _ _) (radial hm hd hx F k),
    norm_mul,norm_pow,direction_norm,one_pow,one_mul]

end
end VortexM2.Ash
