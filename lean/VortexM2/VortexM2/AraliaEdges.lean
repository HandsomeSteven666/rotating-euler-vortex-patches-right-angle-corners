import VortexM2.AraliaValues
import VortexM2.IlexForm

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

open Ilex (form)
theorem upper_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) (p : Bool) (D T H : ℂ) :
    let d := Sorbus.site y
    let V := Maple.vector m F (d*96)
    let S := shift m F d p
    let L := Complex.logTaylor 33 (S/Acacia.upper m F y)
    Elm.approx m F d p (D/↑(Real.exp (Real.log 96))) (Hazel.adjust (Real.exp (Real.log 96)) T H) =
      Ash.flux m 0 d 96 (form (96*V+S) V D L (96*T) H) := by
  dsimp only
  simp only [Real.exp_log (by norm_num : (0:ℝ) < 96),Elm.approx,Ash.weight,Maple.scale,if_true,
    Complex.ofReal_one,one_mul,Elm.logPart,Hazel.adjust,form,Acacia.upper]
  rw [← Acacia.upper,Acacia.upper_eq]
  congr 1
  push_cast
  ring

theorem lower_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) (p : Bool) (D B T H K : ℂ) :
    let d := Sorbus.site y
    let V := Maple.vector m F (d*(1/2))
    let S := shift m F d p
    let L := Fir.delta p (Acacia.fixed m F y+S) (Acacia.fixed m F y)
    let x := Real.exp (Real.log (1/2))
    Fir.edge m F d p (D-B) (Hazel.adjust x T H-Hazel.adjust x T K) =
      Ash.flux m 0 d (1/2) (form (V+2*S) V (D-B) L (4*T) (H-K)/8) := by
  dsimp only
  simp only [Real.exp_log (by norm_num : (0:ℝ) < 1/2),Fir.edge,Ash.weight,Maple.scale,if_true,
    Complex.ofReal_one,one_mul,Fir.approx,Hazel.adjust,form,Acacia.fixed]
  rw [← Acacia.fixed_eq,Acacia.fixed]
  congr 1
  push_cast
  ring

end
end VortexM2.Aralia
