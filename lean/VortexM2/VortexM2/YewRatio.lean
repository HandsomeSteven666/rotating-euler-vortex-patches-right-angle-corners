import VortexM2.YewModels

open Filter Set
namespace VortexM2.Yew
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

structure Ratio (z R N : ℂ) : Prop where
  small : ‖z‖ ≤ 1/2
  denom : 1 ≤ ‖R‖
  err : ‖R*z-N‖ ≤ 1/2^68

theorem stable (h : Fir.Near Z U) (he : ‖2*Z-W‖ ≤ 1/2^68) :
    Ratio ((Z-U)/U) (2*U) (W-2*U) := by
  have hn : U ≠ 0 := norm_pos_iff.mp (by linarith only [h.min])
  constructor
  · rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith only [h.close,h.min]
  · rw [norm_mul,Complex.norm_ofNat]
    linarith only [h.min]
  rw [show 2*U*((Z-U)/U)-(W-2*U) = 2*Z-W by
    field_simp
    ring]
  exact he

def fixed (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  major m 0 F (Willow.phase y) (1/2)

theorem fixed_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    2*fixed m F y = Maple.vector m F (Willow.phase y*(1/2)) := by
  rw [fixed,major,Ash.foot,if_pos rfl]
  push_cast
  ring

theorem center (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Ratio ((fixed m F y-Fir.origin)/Fir.origin) (2*Fir.origin)
      (low m y-2*Fir.origin) := by
  apply stable (Fir.base_near hp (later hy))
  rw [← fixed,fixed_eq]
  exact (small hp hy).gap.trans (by norm_num)

theorem side (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Ratio ((fixed m F y+shift m F (Willow.phase y) p-Fir.target p)/Fir.target p)
      (2*Fir.target p) (low m y+2*turn m p y-2*Fir.target p) := by
  apply stable (Fir.shifted_near hp (later hy) p)
  rw [mul_add,← fixed,fixed_eq,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [(small hp hy).gap,(direction hp hy p).gap]

end
end VortexM2.Yew
