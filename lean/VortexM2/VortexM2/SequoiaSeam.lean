import VortexM2.SequoiaJoint

open Filter Set
namespace VortexM2.Sequoia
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

open Laurel (band)
open Ginkgo (Rows Pair Tile unpack entry packet data)
open Willow (edge)

theorem late8 (hy : y ∈ Icc (-1:ℝ) 1) : late (Laurel.phase y) := by
  rw [Laurel.phase_eq]
  exact Elm.later (by decide : 8 ≤ 8) hy

theorem weight (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc start 8) (p : Bool) :
    ‖Ash.weight m 0 F d x p‖ ≤ 2592 := by
  rcases le_total x 1 with h|h
  · exact (Reed.small_weight hp hd ⟨hx.1,h⟩ p).trans (by norm_num)
  exact Rowan.weight hp hd ⟨h,hx.2⟩ p

theorem join_bound (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc start 8) (u v : Packet)
    (hh : ∀ p, ‖(Oak.packet u 0 p).p x-(Oak.packet v 0 p).p x‖ ≤ 1/2^79 ∧
      ‖(Oak.packet u 0 p).q x-(Oak.packet v 0 p).q x‖ ≤ 1/2^75) :
    |Oak.value m F u d x-Oak.value m F v d x| ≤ 1/2^50 := by
  have he (p : Bool) : Ash.cost m 0 F d x p (Oak.packet u 0 p) (Oak.packet v 0 p) ≤
      2592*(1/2^79) := by
    rw [Ash.cost,norm_mul]
    exact mul_le_mul (weight hp hd hx p) (hh p).1 (norm_nonneg _) (by norm_num)
  have hm := Elm.seam hp hd (show x ∈ Icc start 96 from
    ⟨hx.1,hx.2.trans (by norm_num)⟩) he
  have ht : |Ash.term m 0 d x (Oak.packet u) (Oak.packet v)| ≤ 2*(1/2^75) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Ash.flux,norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hh false).2 (hh true).2)
  unfold Oak.value
  rw [abs_le] at hm ht ⊢
  constructor <;> linarith only [hm.1,hm.2,ht.1,ht.2]

theorem seam (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 7) (hn : j ≠ 3) :
    let d := Laurel.phase y
    let x := cut (j+1)
    |Oak.value m F (packet m j y) d x-Oak.value m F (packet m (j+1) y) d x| ≤ 1/2^50 :=
  join_bound hp (late8 hy) ⟨starts (by omega : j+1 ≤ 8),(walls hj hn).2.2⟩ _ _
    (boundary hp hy hj hn)

end
end VortexM2.Sequoia
