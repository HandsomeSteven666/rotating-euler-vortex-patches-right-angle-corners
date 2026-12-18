import VortexM2.SorbusChain

open Filter Set
namespace VortexM2.Sorbus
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

open Ulmus (mix powerSum)
open Acer (moment)
open Prunus (tableAt liftP rateP slope valueB Within)
variable {B₀ B₁ : ℕ → ℂ} {δ ε : ℝ}

def correction (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  primitive m F (site y) 96-linear m F (site y) start

theorem other (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (layer m F (site y)) start 96 (correction m F y) (59/10^15) := by
  have hl := inside hy
  have h := Track.join hl.1 hl.2 (tip hp (window hy) hl.1 hl.2) (bulk hp hy)
  have he : primitive m F (site y) (cut (site y)) = linear m F (site y) (cut (site y)) := by
    rw [primitive,at_cut,show Salix.loc 20 = 1 by norm_num [Salix.loc],linear]
  rw [he,show ∀ u v w : ℝ, u-v+(w-u)=w-v by intros;ring,show (58:ℝ)/10^15+1/10^15 = 59/10^15 by norm_num] at h
  exact h

theorem complete (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (ht : Track (main m F (site y)) start 96 s (55/10^14))
    (hc : |s+correction m F y-table m 6 y| ≤ 18/10^14) :
    let d := Limit.angle (place 6 y)
    Track (ray m F d) start (ceiling d) (table m 6 y) (79/10^14) := by
  change Track (ray m F (site y)) start (ceiling (site y)) _ _
  rw [(window hy).full.ceiling_eq]
  have h := attach (G:=ray m F (site y)) ht (other hp hy)
  apply h.round
  linarith only [hc]

theorem two_other (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (layer 2 initialNewtonProfile (site y)) start 96
      (correction 2 initialNewtonProfile y) (59/10^15) :=
  other Aspen.two hy

theorem three_other (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (layer 3 Solo.F (site y)) start 96 (correction 3 Solo.F y) (59/10^15) :=
  other Aspen.three hy

end
end VortexM2.Sorbus
