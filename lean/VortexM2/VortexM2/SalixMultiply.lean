import VortexM2.SalixFit

open Filter Set
namespace VortexM2.Salix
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
open Ilex (add add_ok number number_ok)
open Bud (scalar scalar_ok)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def testMul (u v w : Pair) :=
  bounded (sub (u.times v) (mul w (2^121))) 417 (2^150)

theorem mul_bound {q₃ : Pair} {h₁ : ℝ → ℂ}
    (hu : Represents q₁ (2^121) f) (hv : Represents q₂ (2^121) g)
    (hw : Represents q₃ (2^121) h₁)
    (hc : testMul q₁ q₂ q₃ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f y*g y-h₁ y‖ ≤ 1/2^82 := by
  have ht := mul_ok hw (2^121)
  rw [Int.cast_pow,Int.cast_ofNat] at ht
  have he := Petal.packed (sub_ok (hu.times hv) ht) (by positivity) hc hy
  push_cast at he
  linarith only [he]

def block (w : ℕ) := Frond.cheb field 104 (entries w)

theorem code_ok (w : ℕ) : Exact field (block w) (fun x => 2^121*poly w x) := by
  apply (Frond.exact_cheb field (D:=104) (Frond.length 105 w)).congr
  intro x
  unfold poly entries Calyx.value
  ring

def Vector.code (v : Vector) : Pair := ⟨block v.r,block v.i⟩
def freq (q : Model) : Pair := ⟨block q.e,scalar 0⟩
def last (q : Model) : Pair := ⟨block q.s,scalar (2^121)⟩
def plus (q : Model) := add (number (2^121) 0) q.u.code

theorem vector_ok (v : Vector) : Represents v.code (2^121) v.eval :=
  ⟨code_ok _,code_ok _⟩

theorem first_ok (q : Model) :
    Represents (freq q) (2^121) (fun x => (poly q.e x:ℂ)) := by
  refine ⟨code_ok _,?_⟩
  apply (scalar_ok field _).congr
  intro y
  simp

theorem last_ok (q : Model) :
    Represents (last q) (2^121) (fun x => (poly q.s x:ℂ)+I) := by
  constructor
  · apply (code_ok q.s).congr
    intro y
    simp
  · apply (scalar_ok field _).congr
    intro y
    norm_num

theorem plus_ok (q : Model) :
    Represents (plus q) (2^121) (fun y => 1+q.u.eval y) :=
  add_ok (number_ok (by norm_num) (by norm_num)) (vector_ok q.u)

def valid (q : Model) :=
  testMul (freq q) q.v.code q.u.code && testMul (plus q) (last q) q.g.code

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem v2 : valid data2 = true := by decide +kernel
theorem v3 : valid data3 = true := by decide +kernel

theorem verified (hm : m ∈ Icc 2 3) : valid (data m) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · exact v2
  exact v3

end
end VortexM2.Salix
