import VortexM2.OakChain

open Filter Set
namespace VortexM2.Oak
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {l r₀ w v : Packet} {ε δ : ℝ}

def estimate (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (v l r₀ w : Packet) (s t : ℝ) :=
  Elm.top m F (packet w) d-Elm.bottom m (packet v) d+
    (s+t+(value m F l d (1/2)-value m F r₀ d (1/2)))

theorem finish (hp : Profile m F M) (hd : late d)
    (hl : Chain m F d start (1/2) v l s (loss start (1/2) tolerance+ε))
    (hr : Chain m F d (1/2) 96 r₀ w t (loss (1/2) 96 tolerance+δ))
    (ha : Elm.edge m F (packet v) d start (12*start))
    (hb : Elm.edge m F (packet w) d 96 (2^36))
    (he : ε+δ+|estimate m F d v l r₀ w s t-y| ≤ 20/10^14) :
    Track (main m F d) start 96 y (55/10^14) := by
  have ht := split_join (by norm_num [start] : start ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 96) hl hr
  apply Elm.finish hp hd ht ha hb
  change loss start (1/2) tolerance+ε+(loss (1/2) 96 tolerance+δ)+
    |estimate m F d v l r₀ w s t-y| ≤ _
  linarith only [he,combine start (1/2) 96 tolerance,total]

theorem late_window (hp : Profile m F M) (hi : 8 ≤ i) (hx : x ∈ Icc (-1:ℝ) 1)
    (hd : d = Limit.angle (place i x))
    (hl : Chain m F d start (1/2) v l s (loss start (1/2) tolerance+ε))
    (hr : Chain m F d (1/2) 96 r₀ w t (loss (1/2) 96 tolerance+δ))
    (ha : Elm.edge m F (packet v) d start (12*start))
    (hb : Elm.edge m F (packet w) d 96 (2^36))
    (he : ε+δ+|estimate m F d v l r₀ w s t-table m i x| ≤ 20/10^14) :
    Clover.Target m F i x := by
  subst d
  have hu := Elm.later hi hx
  have hs := Elm.transfer hp hu (finish hp hu hl hr ha hb he)
  exact (Track.join Lime.begins (Lime.before hu.phase)
    (Lime.first_interval hp hu.phase) hs).round (by norm_num)

end
end VortexM2.Oak
