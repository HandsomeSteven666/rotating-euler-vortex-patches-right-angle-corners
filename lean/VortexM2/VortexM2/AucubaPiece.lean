import VortexM2.AucubaSplice
import VortexM2.GinkgoWitness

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

open Ginkgo (Tile witness derivatives coordinate inside inverse)
open Linden (sized)
open Laurel (point band)

def packet (m j : ℕ) (y : ℝ) : Packet :=
  fun _ p => witness j (data m j p) y (Tamarix.turn m p y)

def Good (m j : ℕ) (p : Bool) := ∃ a, fast m j p (data m j p) a = true ∨
  ∃ w, partitioned m j p (data m j p) a w = true

theorem recover {p : Bool} (hp : Profile m F M) (hj : j < 8)
    (hc : Good m j p) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ha : point j x ≤ 96) :
    Oak.Check (witness j (data m j p) y (Tamarix.turn m p y)) m 0 F (Sorbus.site y) (point j x) p
      (1/2^59) (1/2^52) := by
  have hv := derivatives j (data m j p) (Flax.tau (band j) x) y (Tamarix.turn m p y)
  simp only [coordinate] at hv
  simp only [Oak.Check,point,Flax.step,Real.log_exp]
  refine ⟨_,_,hv.1,hv.2,?_⟩
  simp only [witness,coordinate,major,Ash.foot,if_true]
  obtain ⟨a,h⟩ := hc
  have hw := Tamarix.models hp.order hj hx hy
  apply Tamarix.split_restore (N:=a.d.val x y) (P:=a.h.val x y) hp hj p hx hy ha hw
  rcases h with h|h
  · exact split_success hj (sizes_ok hp.order hj p) h hx hy
  obtain ⟨w,h⟩ := h
  exact parts_ok hj (sizes_ok hp.order hj p) h hx hy

theorem piece (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 8)
    (hc : ∀ p, Good m j p) (hl : Real.exp (Flax.lo (band j)) ≤ a)
    (hr : b ≤ Real.exp (Flax.hi (band j))) (hb : b ≤ 96) :
    Oak.Piece m F (Sorbus.site y) a b (packet m j y) := by
  intro u hu p
  have hn := (Real.exp_pos _).trans_le (hl.trans hu.1)
  have hv := (Real.le_log_iff_exp_le hn).mpr (hl.trans hu.1)
  have ht := (Real.log_le_iff_le_exp hn).mpr (hu.2.trans hr)
  have hx := inside j ⟨hv,ht⟩
  have he : Laurel.point j (Flax.coord (band j) (Real.log u)) = u := by
    rw [Laurel.point,Flax.step,inverse,Real.exp_log hn]
  have hh := recover hp hj (hc p) hx hy (he.le.trans (hu.2.trans hb))
  rwa [he] at hh

theorem val_d (hm : m ∈ Icc 2 3) (hj : j < 8) (p : Bool)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(data m j p).d.val x y‖ ≤ 4 := by
  have hs := sizes_ok hm hj p
  simp only [sized,Bool.and_eq_true] at hs
  have hh := Ginkgo.norm (Ginkgo.packed_ok j _) hs.1.1.1 hx hy
  exact hh.trans (by unfold Ginkgo.boundD;split <;> norm_num)

theorem val_h (hm : m ∈ Icc 2 3) (hj : j < 8) (p : Bool)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(data m j p).h.val x y‖ ≤ 6 := by
  have hs := sizes_ok hm hj p
  simp only [sized,Bool.and_eq_true] at hs
  exact Linden.energy_ok (Ginkgo.packed_ok j _) hs.1.2 hx hy

end
end VortexM2.Aucuba
