import VortexM2.MyrtleData20
import VortexM2.MyrtleData21
import VortexM2.MyrtleData22
import VortexM2.MyrtleData23
import VortexM2.MyrtleData24
import VortexM2.MyrtleData25
import VortexM2.MyrtleData26
import VortexM2.MyrtleData27
import VortexM2.MyrtleData30
import VortexM2.MyrtleData31
import VortexM2.MyrtleData32
import VortexM2.MyrtleData33
import VortexM2.MyrtleData34
import VortexM2.MyrtleData35
import VortexM2.MyrtleData36
import VortexM2.MyrtleData37

open Filter Set
namespace VortexM2.Myrtle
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

open Laurel (Near time ideal band)

def order2 : ℕ → Panel
  | 0 => p20
  | 1 => p21
  | 2 => p22
  | 3 => p23
  | 4 => p24
  | 5 => p25
  | 6 => p26
  | _ => p27

def order3 : ℕ → Panel
  | 0 => p30
  | 1 => p31
  | 2 => p32
  | 3 => p33
  | 4 => p34
  | 5 => p35
  | 6 => p36
  | _ => p37

def data (m j : ℕ) := if m = 2 then order2 j else order3 j

theorem passed (hm : m ∈ Icc 2 3) (hj : j < 8) : check m j (data m j) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  exact c37

theorem models (hm : m ∈ Icc 2 3) (hj : j < 8)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (ideal m (time (band j) x y)) ((data m j).val x y) :=
  checked (passed hm hj) hx hy

end
end VortexM2.Myrtle
