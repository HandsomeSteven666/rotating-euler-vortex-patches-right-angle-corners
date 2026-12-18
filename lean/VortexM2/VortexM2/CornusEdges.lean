import VortexM2.CornusEstimate

open Filter Set
namespace VortexM2.Cornus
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

open Cytisus (hi lo hiCode loCode hi_ok lo_ok)
open Aralia (pair pair_ok)
open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok form formula formula_ok)

set_option exponentiation.threshold 4096

def finalHi (m : ℕ) (p : Bool) (y : ℝ) := factor m true y*hi m p y
def finalLo (m : ℕ) (p : Bool) (y : ℝ) := factor m false y*lo m p y
def finalHiCode (m : ℕ) (p : Bool) := (pair (unit m true)).times (hiCode m p)
def finalLoCode (m : ℕ) (p : Bool) := (pair (unit m false)).times (loCode m p)

theorem high_ok (m : ℕ) (p : Bool) :
    Represents (finalHiCode m p) (2^618) (finalHi m p) := by
  rw [show (2:ℝ)^618 = 2^103*2^515 by norm_num]
  exact (pair_ok _).times (hi_ok m p)

theorem low_ok (m : ℕ) (p : Bool) :
    Represents (finalLoCode m p) (2^618) (finalLo m p) := by
  rw [show (2:ℝ)^618 = 2^103*2^515 by norm_num]
  exact (pair_ok _).times (lo_ok m p)

def output (m : ℕ) (y : ℝ) :=
  (finalHi m false y+finalHi m true y).re+(finalLo m false y/8+finalLo m true y/8).re

def total (m : ℕ) :=
  add (mul (add (finalHiCode m false) (finalHiCode m true)) 8)
    (add (finalLoCode m false) (finalLoCode m true))

open Myrica (site)
open Cotinus (window)
open Aster (topX)

theorem upper_eq (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hd : window (site y))
    (p : Bool) (D T H : ℂ) :
    let d := site y
    let V := Aster.upper m F y
    let S := shift m F d p
    let L := Complex.log (1+S/V)
    Ash.endValue m 0 F d topX p D (Hazel.adjust topX T H) =
      Ash.flux m 0 d topX (form (V+S) V D L (topX*T) H) := by
  dsimp only
  simp only [Ash.endValue,Maple.scale,if_true,Complex.ofReal_one,one_mul,
    Ash.flux,Hazel.adjust,form,Aster.upper,Aster.response_form hp (Aster.band hd hy)]
  ring

theorem lower_eq (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hd : window (site y))
    (p : Bool) (D B T H K : ℂ) :
    let d := site y
    let V := Maple.vector m F (d*(1/2))
    let S := shift m F d p
    let L := Complex.log (Aster.fixed m F y+S)-Complex.log (Aster.fixed m F y)
    let x := Real.exp (Real.log (1/2))
    Ash.endValue m 0 F d (1/2) p (D-B) (Hazel.adjust x T H-Hazel.adjust x T K) =
      Ash.flux m 0 d (1/2) (form (V+2*S) V (D-B) L (4*T) (H-K)/8) := by
  dsimp only
  simp only [Real.exp_log (by norm_num : (0:ℝ) < 1/2),Ash.endValue,Maple.scale,if_true,
    Complex.ofReal_one,one_mul,Aster.cancel hp hy hd p,Hazel.adjust,form,Aster.fixed,Ash.flux]
  rw [← Aster.fixed_eq,Aster.fixed]
  push_cast
  ring

end
end VortexM2.Cornus
