import VortexM2.PrunusData

open Filter Set
namespace VortexM2.Prunus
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
open Petal (sub bounded mul sub_ok mul_ok)
open Ilex (add add_ok number number_ok int_ok)
open Bud (scalar scalar_ok)
open Cassis (Vector)
open Polynomial (derivative)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def tableAt (m n : ℕ) : Cassis.Vector :=
  (if m = 2 then data2 else data3).getD n ⟨0,0⟩

def unit := number (2^121) 0
def nullCode := number 0 0
def axis (m : ℕ) (tip : Bool) :=
  if tip then unit else Salix.plus (Salix.data m)
def bCode (m : ℕ) (tip : Bool) (n : ℕ) :=
  if tip then finish (tableAt m n) else code (tableAt m n)

def sign (m : ℕ) (q : Pair) := if m = 2 then conjCode q else mul (conjCode q) (-1)

def startCode (m : ℕ) (q : Pair) (v : ℕ → Pair) :=
  sub (q.times (v 0)) (mul (sign m q) (2^105))

def twoCode (q : Pair) (v : ℕ → Pair) (n : ℕ) :=
  add ((add q unit).times (v (n+1))) (mul (v n) (2^121))

def denom (q : Pair) := add (q.times q) (mul (add q unit) (2^121))

def coef (q : Pair) (n : ℕ) :=
  if n = 0 then add (mul q 2) unit else add q (mul unit 2)
def prev (v : ℕ → Pair) (n : ℕ) := if n = 0 then nullCode else v (n-1)

def threeCode (q : Pair) (v : ℕ → Pair) (n : ℕ) :=
  let h := add ((coef q n).times (v n)) (mul (prev v n) (2^121))
  add ((denom q).times (v (n+1))) (mul h (2^121))

def small (z : Pair) := bounded z 361 (2^149)
def large (z : Pair) := bounded z 569 (2^270)

def step (m : ℕ) (q : Pair) (v : ℕ → Pair) (n : ℕ) :=
  if m = 2 then small (twoCode q v n) else large (threeCode q v n)

def check (m : ℕ) (tip : Bool) :=
  let q := axis m tip
  let v := bCode m tip
  small (startCode m q v) && (List.range 5).all (step m q v)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem c2 : check 2 false = true := by decide +kernel
theorem c2t : check 2 true = true := by decide +kernel
theorem c3 : check 3 false = true := by decide +kernel
theorem c3t : check 3 true = true := by decide +kernel

theorem passed (hm : m ∈ Icc 2 3) (p : Bool) : check m p = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> cases p
  · exact c2
  · exact c2t
  · exact c3
  exact c3t

end
end VortexM2.Prunus
