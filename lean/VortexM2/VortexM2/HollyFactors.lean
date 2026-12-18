import VortexM2.HollyMultiply

open Filter Set
namespace VortexM2.Holly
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

structure Factors where
  e : Word
  real : ℕ
  imag : ℕ
  slope : ℕ
  u : Field
  g : Field
  sq : Field
  vg : Field
  vu : Field

def Factors.v (p : Factors) (m : ℕ) : Field :=
  ⟨⟨re m,p.real⟩,⟨im m,p.imag⟩⟩

def raw (p : Factors) (m : ℕ) : Word := ⟨grad m,p.slope⟩

def first (p : Factors) := Frond.Pair.mk (Petal.code p.e.tight) (Bud.scalar 0)
def last (p : Factors) := Frond.Pair.mk (Petal.code p.slope) (Bud.scalar (2^121))

def initial (m : ℕ) (p : Factors) :=
  check 0 2048 (Petal.entries frequency) (Petal.entries p.e.wide) 120 m &&
    p.e.test && (p.v m).test && (raw p m).test

def relation (m : ℕ) (p : Factors) :=
  let v := (p.v m).code
  testMul (first p) v p.u.code && testMul (plus p.u) (last p) p.g.code &&
  testMul v v p.sq.code && testMul v p.g.code p.vg.code && testMul v p.u.code p.vu.code

def limit (m : ℕ) (p : Factors) :=
  (p.v m).size 3 && p.u.size 1 && p.g.size 3 && p.sq.size 5 && p.vg.size 5 && p.vu.size 1

def valid (m : ℕ) (p : Factors) :=
  initial m p && relation m p && limit m p &&
    (p.u.test && p.g.test && p.sq.test && p.vg.test && p.vu.test)

theorem first_ok (p : Factors) :
    Frond.Represents (first p) (2^121) (fun x => (p.e.eval x:ℂ)) := by
  refine ⟨Petal.code_ok _,?_⟩
  apply (Bud.scalar_ok field _).congr
  intro y
  simp

theorem last_ok (m : ℕ) (p : Factors) :
    Frond.Represents (last p) (2^121) (fun x => ((raw p m).eval x:ℂ)+I) := by
  constructor
  · apply (Petal.code_ok p.slope).congr
    intro y
    simp [raw,Word.eval]
  · apply (Bud.scalar_ok field _).congr
    intro y
    norm_num

end
end VortexM2.Holly
