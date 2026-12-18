import VortexM2.CamelliaCharge

open Filter Set
namespace VortexM2.Camellia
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
open Platanus (turn turn_ok)
open Ilex (add add_ok)
open Acer (moment baseInt slopeInt cubicInt)

def m2 (m : ℕ) :=
  let r := turn m false
  let s := turn m true
  add (r.times r) (s.times s)

def m3 (m : ℕ) :=
  let r := turn m false
  let s := turn m true
  add ((r.times r).times r) ((s.times s).times s)

theorem second (m : ℕ) : Represents (m2 m) (2^206)
    (fun y => moment 2 ((Tilia.here m).val y)) := by
  have hr := turn_ok m false
  have hs := turn_ok m true
  rw [show (2:ℝ)^206 = 2^103*2^103 by norm_num]
  apply Ilex.repack (add_ok (hr.times hr) (hs.times hs))
  intro y
  rw [moment,sq,sq]
  rfl

theorem third (m : ℕ) : Represents (m3 m) (2^309)
    (fun y => moment 3 ((Tilia.here m).val y)) := by
  have hr := turn_ok m false
  have hs := turn_ok m true
  rw [show (2:ℝ)^309 = 2^103*2^103*2^103 by norm_num]
  apply Ilex.repack (add_ok ((hr.times hr).times hr) ((hs.times hs).times hs))
  intro y
  simp only [moment,Tilia.turn,pow_succ,pow_zero,one_mul]

def lengthCode : ℤ := 96*2^56-1
def midCode : ℤ := 1+96*2^56

def adjCode (m : ℕ) :=
  let E := Cypress.code (Cassis.column m).e
  let A := (m2 m).re
  let B := (m3 m).re
  let p := (E.times A).scale (baseInt m*lengthCode*2^271)
  let q := ((E.times E).times A).scale (slopeInt m*lengthCode*midCode*2^103)
  let r := ((E.times E).times B).scale (cubicInt m*lengthCode*2^57)
  Block.plus field (Block.plus field p q) r

set_option exponentiation.threshold 4096 in
theorem adjCode_ok (m : ℕ) :
    Exact field (adjCode m) (fun y => 36*2^644*adj m y) := by
  have he := theta_ok m
  have ha := (second m).re
  have hb := (third m).re
  apply ((((he.times ha).scale _).plus (((he.times he).times ha).scale _)).plus
    (((he.times he).times hb).scale _)).congr
  intro y
  rw [adj,Acer.charge,Acer.value,lengthCode,midCode,Lime.start]
  push_cast
  ring

end
end VortexM2.Camellia
