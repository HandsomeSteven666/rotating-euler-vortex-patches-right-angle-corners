import VortexM2.IlexAnchor

open Filter Set
namespace VortexM2.Ilex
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

open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def baseAt (p : Bool) (y : ℝ) :=
  if p then anchor true else anchor false+view off y

def baseCode (p : Bool) :=
  if p then fixed true else add (fixed false) (first off)

theorem baseCode_ok (p : Bool) : Represents (baseCode p) (2^103) (baseAt p) := by
  cases p
  · exact add_ok (fixed_ok false) (first_ok off)
  exact fixed_ok true

theorem approx (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Willow.Close (Fir.base p) (baseAt p y) 8 (1/2^100+1/2^65) := by
  cases p
  · have hh := (anchor_close false).add (offset hy)
    rw [show (6:ℝ)+2 = 8 by norm_num] at hh
    exact hh
  have hh := anchor_close true
  exact ⟨hh.exact.trans (by norm_num),hh.approx.trans (by norm_num),hh.gap.trans (by norm_num)⟩

def delta (m : ℕ) (p : Bool) (y : ℝ) :=
  baseAt p y+view (join m p) y-view (ctr m) y

def deltaCode (m : ℕ) (p : Bool) :=
  sub (add (baseCode p) (first (join m p))) (first (ctr m))

theorem deltaCode_ok (m : ℕ) (p : Bool) : Represents (deltaCode m p) (2^103) (delta m p) :=
  sub_ok (add_ok (baseCode_ok p) (first_ok _)) (first_ok _)

theorem delta_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Willow.Close (Fir.delta p (Yew.fixed m F y+shift m F (Willow.phase y) p) (Yew.fixed m F y))
      (delta m p y) 12 (1/2^63) := by
  have hh := ((approx hy p).add (shifted hp hy p)).sub (center hp hy)
  exact ⟨hh.exact.trans (by norm_num),hh.approx.trans (by norm_num),hh.gap.trans (by norm_num)⟩

end
end VortexM2.Ilex
