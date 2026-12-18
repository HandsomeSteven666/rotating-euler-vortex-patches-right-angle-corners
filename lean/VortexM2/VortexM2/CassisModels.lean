import VortexM2.CassisData20
import VortexM2.CassisData21
import VortexM2.CassisData22
import VortexM2.CassisData23
import VortexM2.CassisData24
import VortexM2.CassisData25
import VortexM2.CassisData26
import VortexM2.CassisData27
import VortexM2.CassisData30
import VortexM2.CassisData31
import VortexM2.CassisData32
import VortexM2.CassisData33
import VortexM2.CassisData34
import VortexM2.CassisData35
import VortexM2.CassisData36
import VortexM2.CassisData37

open Filter Set
namespace VortexM2.Cassis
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

open Laurel (band)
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

def panel (m j : ℕ) := if m = 2 then order2 j else order3 j

theorem pass_grid (hm : m ∈ Icc 2 3) (hj : j < 8) : allInputs m j (panel m j) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact panel26
  · exact panel27
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact panel36
  exact panel37

theorem models (hm : m ∈ Icc 2 3) (hj : j < 8)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (ideal m (time (band j) x y)) ((panel m j).val x y) :=
  checked_grid (pass_grid hm hj) hx hy

end
end VortexM2.Cassis
