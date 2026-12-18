import VortexM2.AcaciaJoint
import VortexM2.AcaciaPaths

open Filter Set
namespace VortexM2.Acacia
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

open Sorbus (site window)
open Catalpa (single)
open Sequoia (cut starts ranges ends ordered)
open Aucuba (packet)

theorem subinterval (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 8) :
    Oak.Chain m F (site y) (cut j) (cut (j+1)) (packet m j y) (packet m j y)
      0 (Oak.loss (cut j) (cut (j+1)) Oak.tolerance) := by
  have h := ranges hj
  have he := ends (show j+1 ≤ 8 by omega)
  have hd := (window hy).full
  exact single hp hd (starts hj.le) h.2.1 he (Aucuba.all_pieces hp hy hj h.1 h.2.2 he)

theorem run (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hi : i = 0 ∨ i = 4) (hj : j < 4) :
    Oak.Chain m F (site y) (cut i) (cut (i+j+1)) (packet m i y) (packet m (i+j) y)
      0 (Oak.loss (cut i) (cut (i+j+1)) Oak.tolerance+j*(1/2^50)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact subinterval hp hy (show i < 8 by omega)
  | succ j ih =>
    have hs : i+j < 7 := by omega
    have ht : i+j+1 < 8 := by omega
    have hh : cut i ≤ cut (i+j+1) := ordered (show i+(j+1) ≤ 8 by omega)
    have he := join_at hp hy hs (by omega)
    have hu := Oak.join hh (ranges ht).2.1 (ih (by omega)) (subinterval hp hy ht)
      (y:=0) (η:=1/2^50) (by rw [sub_zero];exact he)
    rw [zero_add,zero_add,show ∀ a b : ℝ, a+j*(1/2^50)+b+1/2^50 =
      a+b+((j+1:ℕ):ℝ)*(1/2^50) by intros;push_cast;ring,Oak.combine] at hu
    exact hu

theorem lower (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (site y) start (1/2) (packet m 0 y) (packet m 3 y)
      0 (Oak.loss start (1/2) Oak.tolerance+3*(1/2^50)) := by
  have h := run hp hy (Or.inl (rfl : 0 = (0:ℕ))) (show 3 < 4 by decide)
  rw [Nat.cast_ofNat] at h
  exact h

theorem right_path (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (site y) (1/2) 96 (packet m 4 y) (packet m 7 y)
      0 (Oak.loss (1/2) 96 Oak.tolerance+3*(1/2^50)) := by
  have h := run hp hy (Or.inr (rfl : 4 = (4:ℕ))) (show 3 < 4 by decide)
  rw [Nat.cast_ofNat] at h
  exact h

def result (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Fir.output m F (site y) (packet m 0 y) (packet m 3 y)
    (packet m 4 y) (packet m 7 y) 0 0

theorem finish (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hc : |result m F y-t| ≤ 18/10^14) :
    Track (main m F (site y)) start 96 t (55/10^14) := by
  apply finish_at hp hy (lower hp hy) (right_path hp hy)
    (edge hp hy) (top_edge hp hy) (charge hp hy)
  unfold result at hc
  linarith only [hc]

theorem track (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (main m F (site y)) start 96 (result m F y) (55/10^14) :=
  finish hp hy (by rw [sub_self,abs_zero];norm_num)

end
end VortexM2.Acacia
