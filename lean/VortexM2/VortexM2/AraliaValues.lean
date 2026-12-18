import VortexM2.AraliaRotate
import VortexM2.AcaciaIntegral

open Filter Set
namespace VortexM2.Aralia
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

open Willow (Close)
open Laurel (band)
def Bounds (m : ℕ) (p : Bool) (y : ℝ) :=
  let v := Acacia.data m p
  let z := Aucuba.data m 3 p
  let l := Flax.coord (band 3) (Real.log (1/2))
  let w := Aucuba.data m 4 p
  let r := Flax.coord (band 4) (Real.log (1/2))
  let k := Aucuba.data m 7 p
  let u := Flax.coord (band 7) (Real.log 96)
  Close (z.d.val l y) (v.left.d.val y) 5 (1/2^83) ∧
  Close (z.h.val l y) (v.left.h.val y) 7 (1/2^83) ∧
  Close (w.d.val r y) (v.right.d.val y) 5 (1/2^83) ∧
  Close (w.h.val r y) (v.right.h.val y) 7 (1/2^83) ∧
  Close (k.d.val u y) (v.top.d.val y) 5 (1/2^83) ∧
  Close (k.h.val u y) (v.top.h.val y) 7 (1/2^83)

theorem values (hm : m ∈ Icc 2 3) (p : Bool) (hy : y ∈ Icc (-1:ℝ) 1) :
    Bounds m p y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Acacia.sliced hm p hy
  have ha := Sage.left.real
  have hb := Spruce.right.real
  have hc := Spruce.upper.real
  exact ⟨Willow.close (Aucuba.val_d hm (by decide : 3 < 8) p ha hy) h₁ (by norm_num),
    Willow.close (Aucuba.val_h hm (by decide : 3 < 8) p ha hy) h₂ (by norm_num),
    Willow.close (Aucuba.val_d hm (by decide : 4 < 8) p hb hy) h₃ (by norm_num),
    Willow.close (Aucuba.val_h hm (by decide : 4 < 8) p hb hy) h₄ (by norm_num),
    Willow.close (Aucuba.val_d hm (by decide : 7 < 8) p hc hy) h₅ (by norm_num),
    Willow.close (Aucuba.val_h hm (by decide : 7 < 8) p hc hy) h₆ (by norm_num)⟩

end
end VortexM2.Aralia
