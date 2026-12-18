import VortexM2.FirCenter

open Filter Set
namespace VortexM2.Fir
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (log)

def delta (p : Bool) (A B : ℂ) := base p+smallLog A (target p)-smallLog B origin

theorem compare {p : Bool} (ha : Near Z (target p)) (hb : Near W origin) :
    ‖log Z-log W-delta p Z W‖ ≤ 1/2^64 := by
  rw [show log Z-log W-delta p Z W =
    (log (target p)-log origin-base p)+
      (log Z-(log (target p)+smallLog Z (target p)))-
      (log W-(log origin+smallLog W origin)) by rw [delta];ring]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (base_bound p) ha.eval))
    hb.eval).trans (by norm_num)

theorem cancel (hp : Profile m F M) (hd : late d) (p : Bool) :
    let B := major m 0 F d (1/2)
    let A := B+shift m F d p
    Ash.response m 0 F d (1/2) p = A*(log A-log B) := by
  have hm := hp.order.1
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hc := rotation hp.order hd
  have ha := Ash.weighted hm hd.1 hx F 0 p
  have hb := Ash.base_eq hm hd.1 hx F 0
  rw [Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,one_mul] at ha
  rw [Maple.base,Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul] at hb
  dsimp only
  rw [Ash.response,Clover.response,← ha,hb,(base_near hp hd).move hc,
    (shifted_near hp hd p).move hc,add_sub_add_right_eq_sub,mul_assoc,
    mul_div_cancel_left₀ _ (Ash.direction_ne _ _ _)]

def approx (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (p : Bool) :=
  let B := major m 0 F d (1/2)
  let A := B+shift m F d p
  A*delta p A B

theorem error (hp : Profile m F M) (hd : late d) (p : Bool) :
    ‖Ash.response m 0 F d (1/2) p-approx m F d p‖ ≤ 1/2^62 := by
  have ha := shifted_near hp hd p
  have hb := base_near hp hd
  rw [cancel hp hd p]
  simp only [approx,← mul_sub,norm_mul]
  exact (mul_le_mul ha.max (compare ha hb) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def edge (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (p : Bool) (D C : ℂ) :=
  Ash.flux m 0 d (1/2) (Ash.weight m 0 F d (1/2) p*D*approx m F d p+C)

theorem estimate (hp : Profile m F M) (hd : late d) (p : Bool) (D C : ℂ) :
    ‖Ash.endValue m 0 F d (1/2) p D C-edge m F d p D C‖ ≤
      ‖Ash.weight m 0 F d (1/2) p*D‖/2^62 := by
  change ‖Clover.direction m 0 (d*(1/2))^2*
    (Ash.weight m 0 F d (1/2) p*D*Ash.response m 0 F d (1/2) p+C)-_‖ ≤ _
  rw [edge,Ash.flux,← mul_sub,add_sub_add_right_eq_sub,← mul_sub,norm_mul,norm_pow,
    Ash.direction_norm,one_pow,one_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (error hp hd p) (norm_nonneg _)).trans_eq (by ring)

end
end VortexM2.Fir
