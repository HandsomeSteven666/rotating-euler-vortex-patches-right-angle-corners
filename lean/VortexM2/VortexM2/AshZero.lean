import VortexM2.AshPath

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

theorem weighted (hm : 2 ≤ m) (hd : 0 < d) (hx : 0 < x)
    (F : ℝ → ℝ) (k : ℕ) (p : Bool) :
    Clover.direction m k (d*x)*(major m k F d x+(scale k (d/m):ℂ)*shift m F d p) =
    (scale k (d/m):ℂ)*Clover.phase m k F d (vertex m F d p) x := by
  rw [mul_add,← base_eq hm hd hx,mul_left_comm _ (↑(scale k (d/m)):ℂ),← gap_eq,
    Maple.base,Clover.phase,Clover.phase,Maple.shifted _ (vertex m F d p),Maple.gap,mul_add]

theorem diagonal (m : ℕ) (F : ℝ → ℝ) (d : ℝ) : weight m 0 F d 1 true = 0 := by
  simp [weight,major,scale,shift,foot,Maple.pick]

theorem reflected (hm : 2 ≤ m) (F : ℝ → ℝ) :
    weight m (m-1) F Real.pi 1 false = 0 := by
  have hn : 1 ≤ m := by omega
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : Real.pi/m+Orbit.angle m (m-1) Real.pi = 2*Real.pi := by
    rw [Orbit.angle,Nat.cast_sub hn,Nat.cast_one]
    field_simp
    ring
  have hu : polarUnit (2*Real.pi) = 1 := by
    apply Complex.ext <;> simp [polarUnit]
  have hz : Clover.phase m (m-1) F Real.pi (vertex m F Real.pi false) 1 = 0 := by
    simp only [Clover.phase,chord,vertex,Bool.false_eq_true,if_false,mul_one,mfoldPolarPoint,
      Clover.direction,mul_assoc,← polarUnit_add,he,hu,rad,sub_self,zero_div]
  have hh := weighted hm Real.pi_pos zero_lt_one F (m-1) false
  rw [hz,mul_zero] at hh
  have hc := (mul_eq_zero.mp hh).resolve_left (direction_ne _ _ _)
  simp only [weight,hc,zero_mul]

theorem free {p : Bool} (hz : weight m k F d x p = 0) (D C : ℂ) :
    endValue m k F d x p D C = flux m k d x C := by
  change Clover.direction m k (d*x)^2*(weight m k F d x p*D*response m k F d x p+C) = _
  rw [hz,zero_mul,zero_mul,zero_add,flux]

end
end VortexM2.Ash
