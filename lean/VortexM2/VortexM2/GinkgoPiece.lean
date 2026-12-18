import VortexM2.GinkgoRecover
import VortexM2.GinkgoTiles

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

open Laurel (band)
def packet (m j : ℕ) (y : ℝ) : Packet :=
  fun _ p => witness j (data m j p) y (Laurel.turn m p y)

def Valid (m j : ℕ) := ∀ p, Good m j p (data m j p)

theorem piece (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 8)
    (hc : Valid m j) (hl : Real.exp (Flax.lo (band j)) ≤ a)
    (hr : b ≤ Real.exp (Flax.hi (band j))) (hb : b ≤ 96) :
    Oak.Piece m F (Laurel.phase y) a b (packet m j y) := by
  intro u hu p
  have hn := (Real.exp_pos _).trans_le (hl.trans hu.1)
  have hv := (Real.le_log_iff_exp_le hn).mpr (hl.trans hu.1)
  have ht := (Real.log_le_iff_le_exp hn).mpr (hu.2.trans hr)
  have hx := inside j ⟨hv,ht⟩
  have he : Laurel.point j (Flax.coord (band j) (Real.log u)) = u := by
    rw [Laurel.point,Flax.step,inverse,Real.exp_log hn]
  have hh := recover hp hj (hc p) hx hy (he.le.trans (hu.2.trans hb))
  rwa [he] at hh

end
end VortexM2.Ginkgo
