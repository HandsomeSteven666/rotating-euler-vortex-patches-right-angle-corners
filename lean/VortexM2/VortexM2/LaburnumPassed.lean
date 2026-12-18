import VortexM2.LaburnumCheck30
import VortexM2.LaburnumCheck31
import VortexM2.LaburnumCheck33
import VortexM2.LaburnumCheck35
import VortexM2.LaburnumCheck37
import VortexM2.LaburnumCheck20
import VortexM2.LaburnumCheck23
import VortexM2.LaburnumCheck26

open Filter Set
namespace VortexM2.Laburnum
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

theorem passed (hm : m ∈ Icc 2 3) (hi : i < 9) : check m i = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · interval_cases i
    · exact c2_0
    · exact c2_1
    · exact c2_2
    · exact c2_3
    · exact c2_4
    · exact c2_5
    · exact c2_6
    · exact c2_7
    · exact c2_8
  · interval_cases i
    · exact c3_0
    · exact c3_1
    · exact c3_2
    · exact c3_3
    · exact c3_4
    · exact c3_5
    · exact c3_6
    · exact c3_7
    · exact c3_8

theorem joint_passed (hm : m ∈ Icc 2 3) (hi : i < 8) : joined m i = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · interval_cases i
    · exact j2_0
    · exact j2_1
    · exact j2_2
    · exact j2_3
    · exact j2_4
    · exact j2_5
    · exact j2_6
    · exact j2_7
  · interval_cases i
    · exact j3_0
    · exact j3_1
    · exact j3_2
    · exact j3_3
    · exact j3_4
    · exact j3_5
    · exact j3_6
    · exact j3_7

end
end VortexM2.Laburnum
