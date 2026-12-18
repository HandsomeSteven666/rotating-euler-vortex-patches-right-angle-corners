import VortexM2.BuxusScale

open Filter Set
namespace VortexM2.Daphne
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
open Petal (sub sub_ok mul mul_ok bounded entries)
open Ilex (add add_ok int_ok number number_ok repack)
open Buxus (input index eAt speedAt point ratio v pointCode ratioCode)
open Laburnum (tableAt atX liftP)
open Cassis (Vector)
open Density (mass)
open Bud (scalar scalar_ok)
open Calyx (image)
variable {u₀ w₀ : ℕ} {p : Bool} {c : Vector} {w : List Vector}

def encode (q : Poly) := Frond.cheb field (q.length-1) q
def raw (u : ℕ) := encode (entries u)
def code (v₀ : Vector) : Pair := ⟨raw v₀.r,raw v₀.i⟩

def vec (m j : ℕ) : Pair :=
  ⟨encode (Calyx.row (input m j).r),encode (Calyx.row (input m j).i)⟩
def angle (m j : ℕ) : Pair :=
  ⟨encode (Calyx.row (input m j).e),scalar 0⟩
def lam (m j : ℕ) (p : Bool) : Pair := if p then number (2*ratioCode j) 0 else angle m j
def fixed (j : ℕ) := number (2*pointCode j) 0

theorem exact_input (q : Poly) :
    Exact field (encode q) (fun z => 2*(terms 0 q).eval z) :=
  Frond.exact_cheb field (show q.length ≤ q.length-1+1 by omega)

theorem exact_raw (u : ℕ) : Exact field (raw u) (fun z => 2^101*atX u z) := by
  apply (exact_input _).congr
  intro z
  rw [atX]
  ring

theorem exact_image (u : ℕ) :
    Exact field (encode (Calyx.row u)) (fun z => 2^109*image u z) := by
  apply (exact_input _).congr
  intro z
  rw [Calyx.image]
  ring

theorem code_ok (v₀ : Vector) : Represents (code v₀) (2^101) (liftP v₀) :=
  ⟨exact_raw _,exact_raw _⟩

theorem vec_ok (m j : ℕ) : Represents (vec m j) (2^109) (v m j) :=
  ⟨exact_image _,exact_image _⟩

theorem angle_ok (m j : ℕ) :
    Represents (angle m j) (2^109) (fun z => (eAt m j z:ℂ)) := by
  refine ⟨exact_image _,?_⟩
  exact (scalar_ok _ _).congr fun _ => by simp

theorem lam_ok (m j : ℕ) (p : Bool) :
    Represents (lam m j p) (2^109) (fun z => (speedAt m j p z:ℂ)) := by
  cases p
  · exact angle_ok _ _
  change Represents (number (2*ratioCode j) 0) (2^109) (fun _ => (ratio j:ℂ))
  apply number_ok
  · rw [Complex.ofReal_re,ratio]
    push_cast
    ring
  simp

theorem fixed_ok (j : ℕ) : Represents (fixed j) (2^109) (fun _ => (point j:ℂ)) := by
  apply number_ok
  · rw [Complex.ofReal_re,point]
    push_cast
    ring
  simp

end
end VortexM2.Daphne
