import VortexM2.GinkgoModels
import VortexM2.GinkgoPiece

open Filter Set
namespace VortexM2.Ginkgo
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

theorem all_pieces (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 8)
    (hl : Real.exp (Flax.lo (Laurel.band j)) ≤ a)
    (hr : b ≤ Real.exp (Flax.hi (Laurel.band j))) (hb : b ≤ 96) :
    Oak.Piece m F (Laurel.phase y) a b (packet m j y) :=
  piece hp hy hj (passed hp.order hj) hl hr hb

theorem val_d (hm : m ∈ Icc 2 3) (hj : j < 8) (p : Bool)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(data m j p).d.val x y‖ ≤ 4 := by
  have hs := sizes_ok hm hj p
  simp only [sized,Bool.and_eq_true] at hs
  have hh := norm (packed_ok j _) hs.1.1.1 hx hy
  exact hh.trans (by unfold boundD;split <;> norm_num)

theorem val_h (hm : m ∈ Icc 2 3) (hj : j < 8) (p : Bool)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(data m j p).h.val x y‖ ≤ 6 := by
  have hs := sizes_ok hm hj p
  simp only [sized,Bool.and_eq_true] at hs
  have hh := norm (packed_ok j _) hs.1.2 hx hy
  exact hh.trans (by norm_num)

end
end VortexM2.Ginkgo
