import VortexM2.IlexCompare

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

def cost (v : Sage.Pair) :=
  decide ((pair v).re.cost+(pair v).im.cost ≤ 4*2^103)
def size (v : Sage.End) := cost v.d && cost v.h
def sized (m : ℕ) (p : Bool) :=
  let v := Sage.data m p
  size v.left && size v.right && size v.top

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem accept2 : accept 2 = true := by decide +kernel
theorem accept3 : accept 3 = true := by decide +kernel
theorem size2 : (sized 2 false && sized 2 true) = true := by decide +kernel
theorem size3 : (sized 3 false && sized 3 true) = true := by decide +kernel

theorem ready (hm : m ∈ Icc 2 3) : accept m = true ∧ ∀ p, sized m p = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases he with rfl|rfl
  · refine ⟨accept2,fun p => ?_⟩
    cases p
    · exact (Bool.and_eq_true_iff.mp size2).1
    exact (Bool.and_eq_true_iff.mp size2).2
  refine ⟨accept3,fun p => ?_⟩
  cases p
  · exact (Bool.and_eq_true_iff.mp size3).1
  exact (Bool.and_eq_true_iff.mp size3).2

end
end VortexM2.Ilex
