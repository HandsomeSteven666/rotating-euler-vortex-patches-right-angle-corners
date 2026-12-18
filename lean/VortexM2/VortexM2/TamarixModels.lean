import VortexM2.TamarixData20
import VortexM2.TamarixData21
import VortexM2.TamarixData22
import VortexM2.TamarixData23
import VortexM2.TamarixData24
import VortexM2.TamarixData25
import VortexM2.TamarixData26
import VortexM2.TamarixData27
import VortexM2.TamarixData30
import VortexM2.TamarixData31
import VortexM2.TamarixData32
import VortexM2.TamarixData33
import VortexM2.TamarixData34
import VortexM2.TamarixData35
import VortexM2.TamarixData36
import VortexM2.TamarixData37

open Filter Set
namespace VortexM2.Tamarix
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

open Laurel (band State)
open Cassis (Panel Input Near)
open Linden (Plan)

def panels2 : ℕ → Panel
  | 0 => p20
  | 1 => p21
  | 2 => p22
  | 3 => p23
  | 4 => p24
  | 5 => p25
  | 6 => p26
  | _ => p27

def panels3 : ℕ → Panel
  | 0 => p30
  | 1 => p31
  | 2 => p32
  | 3 => p33
  | 4 => p34
  | 5 => p35
  | 6 => p36
  | _ => p37

def panels (m j : ℕ) := if m = 2 then panels2 j else panels3 j

def masks2 : ℕ → Plan
  | 0 => c20
  | 1 => c21
  | 2 => c22
  | 3 => c23
  | 4 => c24
  | 5 => c25
  | 6 => plan26
  | _ => plan27

def masks3 : ℕ → Plan
  | 0 => c30
  | 1 => c31
  | 2 => c32
  | 3 => c33
  | 4 => c34
  | 5 => c35
  | 6 => plan36
  | _ => plan37

def masks (m j : ℕ) := if m = 2 then masks2 j else masks3 j

def approx (m j : ℕ) := Linden.state (panels m j) (masks m j)

theorem pass_grid (hm : m ∈ Icc 2 3) (hj : j < 8) :
    allInputs m j (panels m j) (masks m j) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34
  · exact pass35
  · exact pass36
  exact pass37

theorem models (hm : m ∈ Icc 2 3) (hj : j < 8)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (reference m j (time j x y)) (approx m j x y) :=
  checked_grid (pass_grid hm hj) hx hy

end
end VortexM2.Tamarix
