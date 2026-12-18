import VortexM2.GinkgoWitness
import VortexM2.GinkgoWide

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

open Laurel (point band)
def Good (m j : ℕ) (p : Bool) (z : Tile) :=
  Pass m j p z ∨ (sized j z = true ∧ ∃ a, fast m j p z a = true ∨ (j = 0 ∧ wide m j p z a = true))

theorem good_size {p : Bool} {z : Tile} (h : Good m j p z) : sized j z = true := by
  rcases h with h|h
  · exact h.size
  exact h.1

theorem recover {p : Bool} {z : Tile} (hp : Profile m F M) (hj : j < 8)
    (hc : Good m j p z) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ha : point j x ≤ 96) :
    Oak.Check (witness j z y (Laurel.turn m p y)) m 0 F (Laurel.phase y) (point j x) p
      (1/2^59) (1/2^52) := by
  have hv := derivatives j z (Flax.tau (band j) x) y (Laurel.turn m p y)
  simp only [coordinate] at hv
  simp only [Oak.Check,point,Flax.step,Real.log_exp]
  refine ⟨_,_,hv.1,hv.2,?_⟩
  simp only [witness,coordinate,major,Ash.foot,if_true]
  have hw := Myrtle.models hp.order hj hx hy
  rcases hc with hc|⟨hs,a,ht⟩
  · exact Laurel.restore hp hj p hx hy ha hw (success hj hc hx hy)
  rcases ht with ht|⟨hj₀,ht⟩
  · exact split_restore hp hj p hx hy ha hw (split_success hj hs ht hx hy)
  exact split_restore hp hj p hx hy ha hw (wide_success hj hs hj₀ ht hx hy)

end
end VortexM2.Ginkgo
