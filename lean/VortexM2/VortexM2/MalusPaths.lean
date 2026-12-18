import VortexM2.MalusJoin

open Filter Set
namespace VortexM2.Malus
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
open Cotinus (window)
open Catalpa (single)
open Sequoia (cut starts ranges ends ordered)
open Ligustrum (packet)

theorem subinterval (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 7) :
    Oak.Chain m F (site y) (cut j) (cut (j+1)) (packet m j y) (packet m j y)
      0 (Oak.loss (cut j) (cut (j+1)) Oak.tolerance) := by
  have h := ranges (show j < 8 by omega)
  have he := ends (show j+1 ≤ 8 by omega)
  exact single hp hd.full (starts (by omega : j ≤ 8)) h.2.1 he (Ligustrum.all_pieces hp hy hj h.1 h.2.2 he)

theorem run (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1)
    (hi : i = 0 ∨ i = 4) (hj : i+j < 7 ∧ (i = 0 → j ≤ 3)) :
    Oak.Chain m F (site y) (cut i) (cut (i+j+1)) (packet m i y) (packet m (i+j) y)
      0 (Oak.loss (cut i) (cut (i+j+1)) Oak.tolerance+j*(1/2^50)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact subinterval hp hd hy (show i < 7 by omega)
  | succ j ih =>
    have hs : i+j < 6 := by omega
    have ht : i+j+1 < 7 := by omega
    have hh : cut i ≤ cut (i+j+1) := ordered (show i+(j+1) ≤ 8 by omega)
    have he := join_at hp hd hy hs (by omega)
    have hu := Oak.join hh (ranges (by omega : i+j+1 < 8)).2.1 (ih (by omega)) (subinterval hp hd hy ht)
      (y:=0) (η:=1/2^50) (by rw [sub_zero];exact he)
    rw [zero_add,zero_add,show ∀ a b : ℝ, a+j*(1/2^50)+b+1/2^50 =
      a+b+((j+1:ℕ):ℝ)*(1/2^50) by intros;push_cast;ring,Oak.combine] at hu
    exact hu

theorem lower (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (site y) start (1/2) (packet m 0 y) (packet m 3 y)
      0 (Oak.loss start (1/2) Oak.tolerance+3*(1/2^50)) := by
  have h := run hp hd hy (Or.inl (rfl : 0 = (0:ℕ))) (show 0+3 < 7 ∧ ((0:ℕ) = 0 → 3 ≤ 3) by decide)
  rw [Nat.cast_ofNat] at h
  exact h

theorem right_path (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (site y) (1/2) (Real.exp 2) (packet m 4 y) (packet m 6 y)
      0 (Oak.loss (1/2) (Real.exp 2) Oak.tolerance+2*(1/2^50)) := by
  have h := run hp hd hy (Or.inr (rfl : 4 = (4:ℕ))) (show 4+2 < 7 ∧ ((4:ℕ) = 0 → 2 ≤ 3) by decide)
  rw [Nat.cast_ofNat] at h
  exact h

end
end VortexM2.Malus
