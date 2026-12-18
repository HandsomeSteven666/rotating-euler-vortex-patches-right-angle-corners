import VortexM2.IlexData0
import VortexM2.IlexData2
import VortexM2.IlexData3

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

def ctr (m : ℕ) := if m = 2 then b2 else b3
def join (m : ℕ) (p : Bool) :=
  if m = 2 then (if p then s12 else s02) else (if p then s13 else s03)
def endp (m : ℕ) (p : Bool) :=
  if m = 2 then (if p then u12 else u02) else (if p then u13 else u03)

theorem passed (hm : m ∈ Icc 2 3) (p : Bool) :
    valid origin (base m) 32 (ctr m) = true ∧
    valid (target p) (side m p) 32 (join m p) = true ∧
    valid (upper m) (turn m p) 32 (endp m p) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases he with rfl|rfl <;> cases p
  · exact ⟨cb2,cs02,cu02⟩
  · exact ⟨cb2,cs12,cu12⟩
  · exact ⟨cb3,cs03,cu03⟩
  exact ⟨cb3,cs13,cu13⟩

theorem center (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Willow.Close (Fir.smallLog (Yew.fixed m F y) Fir.origin) (view (ctr m) y) 2 (1/2^65) :=
  sound origin_ok (base_ok m) hy (Yew.center hp hy) (passed hp.order false).1

theorem shifted (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Willow.Close (Fir.smallLog (Yew.fixed m F y+shift m F (Willow.phase y) p) (Fir.target p))
      (view (join m p) y) 2 (1/2^65) :=
  sound (target_ok p) (side_ok m p) hy (Yew.side hp hy p) (passed hp.order p).2.1

theorem finalLog (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Willow.Close (Complex.logTaylor 33 (shift m F (Willow.phase y) p/Yew.upper m F y))
      (view (endp m p) y) 2 (1/2^65) :=
  sound (upper_ok m) (turn_ok m p) hy (Yew.endRatio hp hy p) (passed hp.order p).2.2

theorem offset (hy : y ∈ Icc (-1:ℝ) 1) :
    Willow.Close (Complex.logTaylor 81 Fir.offset) (view off y) 2 (1/2^65) := by
  have hr : Yew.Ratio Fir.offset 2 (-I) := by
    refine ⟨Fir.offset_norm.le,by norm_num,?_⟩
    rw [Fir.offset,show 2*(-I/2)- -I = 0 by ring,norm_zero]
    positivity
  exact sound two_ok negI_ok hy hr coff

end
end VortexM2.Ilex
