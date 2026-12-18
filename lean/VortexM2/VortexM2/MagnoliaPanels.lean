import VortexM2.MagnoliaPiece
import VortexM2.MagnoliaCheck200
import VortexM2.MagnoliaCheck201
import VortexM2.MagnoliaCheck21
import VortexM2.MagnoliaCheck22
import VortexM2.MagnoliaCheck23
import VortexM2.MagnoliaCheck24
import VortexM2.MagnoliaCheck25
import VortexM2.MagnoliaCheck26
import VortexM2.MagnoliaCheck270
import VortexM2.MagnoliaCheck271
import VortexM2.MagnoliaCheck30
import VortexM2.MagnoliaCheck31
import VortexM2.MagnoliaCheck32
import VortexM2.MagnoliaCheck33
import VortexM2.MagnoliaCheck34
import VortexM2.MagnoliaCheck35
import VortexM2.MagnoliaCheck36
import VortexM2.MagnoliaCheck37

open Filter Set
namespace VortexM2.Magnolia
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

theorem passed (hm : m ∈ Icc 2 3) (hj : j < 8) (p : Bool) : Good m j p := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j <;> cases p
  · exact ⟨aux200,fast200⟩
  · exact ⟨aux201,fast201⟩
  · exact ⟨aux210,fast210⟩
  · exact ⟨aux211,fast211⟩
  · exact ⟨aux220,fast220⟩
  · exact ⟨aux221,fast221⟩
  · exact ⟨aux230,fast230⟩
  · exact ⟨aux231,fast231⟩
  · exact ⟨aux240,fast240⟩
  · exact ⟨aux241,fast241⟩
  · exact ⟨aux250,fast250⟩
  · exact ⟨aux251,fast251⟩
  · exact ⟨aux260,fast260⟩
  · exact ⟨aux261,fast261⟩
  · exact ⟨aux270,fast270⟩
  · exact ⟨aux271,fast271⟩
  · exact ⟨aux300,fast300⟩
  · exact ⟨aux301,fast301⟩
  · exact ⟨aux310,fast310⟩
  · exact ⟨aux311,fast311⟩
  · exact ⟨aux320,fast320⟩
  · exact ⟨aux321,fast321⟩
  · exact ⟨aux330,fast330⟩
  · exact ⟨aux331,fast331⟩
  · exact ⟨aux340,fast340⟩
  · exact ⟨aux341,fast341⟩
  · exact ⟨aux350,fast350⟩
  · exact ⟨aux351,fast351⟩
  · exact ⟨aux360,fast360⟩
  · exact ⟨aux361,fast361⟩
  · exact ⟨aux370,fast370⟩
  exact ⟨aux371,fast371⟩

theorem all_pieces (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 8)
    (hl : Real.exp (Flax.lo (Laurel.band j)) ≤ a)
    (hr : b ≤ Real.exp (Flax.hi (Laurel.band j))) (hb : b ≤ 96) :
    Oak.Piece m F (Cassis.phase y) a b (packet m j y) :=
  piece hp hy hj (passed hp.order hj) hl hr hb

end
end VortexM2.Magnolia
