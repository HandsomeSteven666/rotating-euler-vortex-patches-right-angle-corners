import VortexM2.SalixBound
import VortexM2.SorbusComplete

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

open Calyx (value)
open Salix (entries poly arg check sound)
variable {l₀ : ℤ}

def loc (t : ℝ) := (t-17)/8
def center (i : ℕ) : ℤ := if i = 6 then -72 else 56
def radius (i : ℕ) : ℤ := if i = 6 then 56 else 72
def low (i : ℕ) : ℤ := if i = 6 then 16 else -56
def span (i : ℕ) : ℤ := if i = 6 then 112 else 72

structure Site (i : ℕ) (x t : ℝ) : Prop where
  local_eq : position i t = arg (low i) (span i) x
  common : loc t = arg (center i) (radius i) x
  inside : x ∈ Icc (-1:ℝ) 1
  mem : t ∈ Icc (knot i) (knot (i+1))
  range : i ∈ Icc 6 7

theorem cover (ht : t ∈ Icc (9:ℝ) 25) : ∃ i x, Site i x t := by
  rcases le_total t 16 with ha|ha
  · refine ⟨6,(2*t-25)/7,?_⟩
    constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
    all_goals first | ring1 | constructor <;> linarith only [ht.1,ha]
  refine ⟨7,(2*t-41)/9,?_⟩
  constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
  all_goals first | ring1 | constructor <;> linarith only [ha,ht.2]

theorem inside (ht : t ∈ Icc (9:ℝ) 25) : loc t ∈ Icc (-1:ℝ) 1 := by
  rw [loc]
  constructor <;> linarith only [ht.1,ht.2]

def fits (i w : ℕ) (p : Poly) (l : ℤ) :=
  check (center i) (radius i) (low i) (span i) (entries w) p l

def atTime (w : ℕ) (t : ℝ) := poly w (loc t)

theorem fits_ok {w : ℕ} (ht : Site i x t) (hc : fits i w A l₀ = true) :
    |l₀*atTime w t-value A 120 (position i t)| ≤ 1/2^84 := by
  unfold fits at hc
  have hh := sound hc ht.inside
  rw [← ht.common,← ht.local_eq] at hh
  exact hh

end
end VortexM2.Tamarix
