import VortexM2.AucubaPiece
import VortexM2.AucubaCheck200
import VortexM2.AucubaCheck201
import VortexM2.AucubaCheck210
import VortexM2.AucubaCheck211
import VortexM2.AucubaCheck220
import VortexM2.AucubaCheck221
import VortexM2.AucubaCheck23
import VortexM2.AucubaCheck24
import VortexM2.AucubaCheck25
import VortexM2.AucubaCheck26
import VortexM2.AucubaCheck270
import VortexM2.AucubaCheck271
import VortexM2.AucubaCheck300
import VortexM2.AucubaCheck301
import VortexM2.AucubaCheck310
import VortexM2.AucubaCheck311
import VortexM2.AucubaCheck320
import VortexM2.AucubaCheck321
import VortexM2.AucubaCheck33
import VortexM2.AucubaCheck34
import VortexM2.AucubaCheck35
import VortexM2.AucubaCheck36
import VortexM2.AucubaCheck370
import VortexM2.AucubaCheck371

open Filter Set
namespace VortexM2.Aucuba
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
  · exact ⟨aux200,Or.inl fast200⟩
  · exact ⟨aux201,Or.inl fast201⟩
  · exact ⟨aux210,Or.inl fast210⟩
  · exact ⟨aux211,Or.inl fast211⟩
  · exact ⟨aux220,Or.inl fast220⟩
  · exact ⟨aux221,Or.inl fast221⟩
  · exact ⟨aux230,Or.inl fast230⟩
  · exact ⟨aux231,Or.inl fast231⟩
  · exact ⟨aux240,Or.inl fast240⟩
  · exact ⟨aux241,Or.inl fast241⟩
  · exact ⟨aux250,Or.inl fast250⟩
  · exact ⟨aux251,Or.inl fast251⟩
  · exact ⟨aux260,Or.inl fast260⟩
  · exact ⟨aux261,Or.inl fast261⟩
  · exact ⟨aux270,Or.inr ⟨temp270,fast270⟩⟩
  · exact ⟨aux271,Or.inr ⟨temp271,fast271⟩⟩
  · exact ⟨aux300,Or.inl fast300⟩
  · exact ⟨aux301,Or.inl fast301⟩
  · exact ⟨aux310,Or.inl fast310⟩
  · exact ⟨aux311,Or.inl fast311⟩
  · exact ⟨aux320,Or.inl fast320⟩
  · exact ⟨aux321,Or.inl fast321⟩
  · exact ⟨aux330,Or.inl fast330⟩
  · exact ⟨aux331,Or.inl fast331⟩
  · exact ⟨aux340,Or.inl fast340⟩
  · exact ⟨aux341,Or.inl fast341⟩
  · exact ⟨aux350,Or.inl fast350⟩
  · exact ⟨aux351,Or.inl fast351⟩
  · exact ⟨aux360,Or.inl fast360⟩
  · exact ⟨aux361,Or.inl fast361⟩
  · exact ⟨aux370,Or.inr ⟨temp370,fast370⟩⟩
  exact ⟨aux371,Or.inr ⟨temp371,fast371⟩⟩

theorem all_pieces (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 8)
    (hl : Real.exp (Flax.lo (Laurel.band j)) ≤ a)
    (hr : b ≤ Real.exp (Flax.hi (Laurel.band j))) (hb : b ≤ 96) :
    Oak.Piece m F (Sorbus.site y) a b (packet m j y) :=
  piece hp hy hj (passed hp.order hj) hl hr hb

end
end VortexM2.Aucuba
