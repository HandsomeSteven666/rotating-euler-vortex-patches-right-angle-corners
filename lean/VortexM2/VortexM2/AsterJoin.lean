import VortexM2.AsterRatio

open Filter Set
namespace VortexM2.Aster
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

open Myrica (site)
open Willow (Close)
open Acacia (Pair)
open Complex (log)
open Fir (origin target base base_bound)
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


theorem rotation (hp : Profile m F M) (hd : Cotinus.window d) :
    ‖Clover.direction m 0 (d*(1/2))-1‖ ≤ 1/16 := by
  have hu : polarUnit 0 = 1 := by apply Complex.ext <;> simp [polarUnit]
  rw [Maple.zero_direction,← hu]
  refine (Stem.polar_lip _ _).trans ?_
  have he := hd.ratio hp.order.1
  rw [sub_zero,show d*(1/2)/m=d/(m:ℝ)*(1/2) by ring,abs_of_pos (mul_pos he.1 (by norm_num))]
  linarith only [he.2]

theorem cancel (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hd : Cotinus.window (site y)) (p : Bool) :
    let B := major m 0 F (site y) (1/2)
    let A := B+shift m F (site y) p
    Ash.response m 0 F (site y) (1/2) p = A*(log A-log B) := by
  have hm := hp.order.1
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hc := rotation hp hd
  have ha := Ash.weighted hm hd.1 hx F 0 p
  have hb := Ash.base_eq hm hd.1 hx F 0
  rw [Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,one_mul] at ha
  rw [Maple.base,Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul] at hb
  dsimp only
  rw [Ash.response,Clover.response,← ha,hb,(base_near hp hy).move hc,
    (shifted_near hp hy p).move hc,add_sub_add_right_eq_sub,mul_assoc,
    mul_div_cancel_left₀ _ (Ash.direction_ne _ _ _)]

end
end VortexM2.Aster
