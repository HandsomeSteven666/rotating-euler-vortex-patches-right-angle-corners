import VortexM2.SequoiaSeam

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

theorem run (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hi : i = 0 ∨ i = 4) (hj : j < 4) :
    Oak.Chain m F (Laurel.phase y) (cut i) (cut (i+j+1)) (packet m i y) (packet m (i+j) y)
      0 (Oak.loss (cut i) (cut (i+j+1)) Oak.tolerance+j*(1/2^50)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact segment hp hy (show i < 8 by omega)
  | succ j ih =>
    have hs : i+j < 7 := by omega
    have ht : i+j+1 < 8 := by omega
    have hh : cut i ≤ cut (i+j+1) := ordered (show i+(j+1) ≤ 8 by omega)
    have he := seam hp hy hs (by omega)
    have hu := Oak.join hh (ranges ht).2.1 (ih (by omega)) (segment hp hy ht)
      (y:=0) (η:=1/2^50) (by rw [sub_zero];exact he)
    rw [zero_add,zero_add,show ∀ a b : ℝ, a+j*(1/2^50)+b+1/2^50 =
      a+b+((j+1:ℕ):ℝ)*(1/2^50) by intros;push_cast;ring,Oak.combine] at hu
    exact hu

theorem lower (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (Laurel.phase y) start (1/2) (packet m 0 y) (packet m 3 y)
      0 (Oak.loss start (1/2) Oak.tolerance+3*(1/2^50)) := by
  have h := run hp hy (Or.inl (rfl : 0 = (0:ℕ))) (show 3 < 4 by decide)
  rw [Nat.cast_ofNat] at h
  exact h

theorem upper (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (Laurel.phase y) (1/2) 96 (packet m 4 y) (packet m 7 y)
      0 (Oak.loss (1/2) 96 Oak.tolerance+3*(1/2^50)) := by
  have h := run hp hy (Or.inr (rfl : 4 = (4:ℕ))) (show 3 < 4 by decide)
  rw [Nat.cast_ofNat] at h
  exact h

end
end VortexM2.Sequoia
