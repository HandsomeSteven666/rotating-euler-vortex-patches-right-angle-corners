import VortexM2.IlexLocal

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

def add (u v : Pair) : Pair :=
  ⟨Block.plus field u.re v.re,Block.plus field u.im v.im⟩

theorem add_ok (hu : Represents q₁ a f) (hv : Represents q₂ a g) :
    Represents (add q₁ q₂) a (fun y => f y+g y) := by
  constructor
  · apply (hu.re.plus hv.re).congr
    intro y
    rw [Complex.add_re,mul_add]
  · apply (hu.im.plus hv.im).congr
    intro y
    rw [Complex.add_im,mul_add]

theorem int_ok (hu : Represents q₁ a f) (l : ℤ) :
    Represents (mul q₁ l) a (fun y => l*f y) := by
  constructor
  · apply (hu.re.scale _).congr
    intro y
    rw [Complex.mul_re]
    simp
    ring
  · apply (hu.im.scale _).congr
    intro y
    rw [Complex.mul_im]
    simp
    ring

theorem repack (hu : Represents q₁ a f) (he : ∀ y, f y = g y) :
    Represents q₁ a g := (funext he : f = g) ▸ hu

def code (w : ℕ) := Frond.cheb field 32 (Sage.row w)
def pair (w : Sage.Pair) : Pair := ⟨code w.r,code w.i⟩

theorem code_ok (w : ℕ) : Exact field (code w) (fun y => 2^103*Sage.atY w y) := by
  apply (Frond.exact_cheb field (D:=32) (Frond.length 33 w)).congr
  intro y
  unfold Sage.atY Sage.row Calyx.value
  ring

theorem pair_ok (w : Sage.Pair) : Represents (pair w) (2^103) w.val :=
  ⟨code_ok w.r,code_ok w.i⟩

def number (u v : ℤ) : Pair := ⟨scalar u,scalar v⟩

theorem number_ok {l r : ℤ} (hr : (l:ℝ) = a*Z.re) (hi : (r:ℝ) = a*Z.im) :
    Represents (number l r) a (fun _ => Z) :=
  ⟨(scalar_ok field l).congr fun _ => hr,(scalar_ok field r).congr fun _ => hi⟩

end
end VortexM2.Ilex
