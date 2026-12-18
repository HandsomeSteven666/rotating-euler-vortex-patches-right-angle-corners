import VortexM2.AzaleaError

open Filter Set
namespace VortexM2.Azalea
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
open Aralia (pair pair_ok code code_ok turn_ok turn)
open Acacia (atY)
open Sorbus (site)

def powerCode (m : ℕ) : ℕ → Pair
  | 0 => turn m true
  | n+1 => (pair (spin m)).times (powerCode m n)

theorem power_ok (m n : ℕ) :
    Represents (powerCode m n) (2^(103*(n+1))) (value m n) := by
  induction n with
  | zero =>
    have he : value m 0 = Acacia.turn m true := by
      funext y
      simp [value,strand]
    rw [he]
    exact turn_ok m true
  | succ n ih =>
    have he : value m (n+1) = fun y => (spin m).val y*value m n y := by
      funext y
      simp only [value,strand,pow_succ',mul_assoc]
    rw [he,show 103*(n+1+1) = 103+103*(n+1) by omega,pow_add]
    exact (pair_ok _).times ih

def combination (m n : ℕ) (a b : ℤ) :=
  Block.plus field ((code (column m n)).scale a) ((code (column m (n+1))).scale b)

def component (m n : ℕ) (a b : ℤ) :=
  (((powerCode m (n+1)).re.times (combination m n a b)).scale (2^(103*(4-n))))

theorem combo_ok (m n : ℕ) (a b : ℤ) :
    Exact field (combination m n a b) (fun y => 2^103*
      (a*atY (column m n) y+b*atY (column m (n+1)) y)) := by
  apply (((code_ok _).scale a).plus ((code_ok _).scale b)).congr
  intro y
  ring

theorem component_ok (m : ℕ) (hn : n ≤ 4) (a b : ℤ) :
    Exact field (component m n a b) (fun y => 2^721*((value m (n+1) y).re*
      (a*atY (column m n) y+b*atY (column m (n+1)) y))) := by
  apply (((power_ok m (n+1)).re.times (combo_ok m n a b)).scale (2^(103*(4-n)))).congr
  intro y
  push_cast
  rw [show (721:ℕ) = 103*(4-n)+(103*(n+1+1)+103) by omega,
    pow_add (2:ℝ) (103*(4-n)),pow_add (2:ℝ) (103*(n+1+1))]
  ring

def adjCode (m : ℕ) :=
  let t := component m
  let a := Block.plus field (t 0 (-30) 60) (t 1 (-40) (-20))
  let b := Block.plus field (t 2 15 10) (t 3 (-8) (-6))
  (Block.plus field (Block.plus field a b) (t 4 5 4)).scale 192

theorem adj_ok (m : ℕ) : Exact field (adjCode m) (fun y => 60*2^721*adj m y) := by
  have a := (component_ok m (by decide : 0 ≤ 4) (-30) 60).plus
    (component_ok m (by decide : 1 ≤ 4) (-40) (-20))
  have b := (component_ok m (by decide : 2 ≤ 4) 15 10).plus
    (component_ok m (by decide : 3 ≤ 4) (-8) (-6))
  apply (((a.plus b).plus (component_ok m (by decide : 4 ≤ 4) 5 4)).scale 192).congr
  intro y
  norm_num [adj,pieces,term]
  ring

end
end VortexM2.Azalea
