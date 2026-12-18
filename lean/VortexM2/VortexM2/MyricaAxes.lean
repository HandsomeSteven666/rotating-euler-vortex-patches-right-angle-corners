import VortexM2.GenistaComplete

open Filter Set
namespace VortexM2.Myrica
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

open Salix (arg entries poly check sound)
open Calyx (value)
variable {l₀ : ℤ}

def loc (t : ℝ) := (t-13/2)/4
def center (i : ℕ) : ℤ := if i = 4 then -104 else if i = 5 then -16 else 64
def radius (i : ℕ) : ℤ := if i = 4 then 24 else if i = 5 then 64 else 16
def low (i : ℕ) : ℤ := if i = 4 then 32 else if i = 6 then -112 else 0
def span (i : ℕ) : ℤ := if i = 4 then 96 else if i = 6 then 16 else 128

structure Site (i : ℕ) (x t : ℝ) : Prop where
  local_eq : position i t = arg (low i) (span i) x
  common : loc t = arg (center i) (radius i) x
  inside : x ∈ Icc (-1:ℝ) 1
  mem : t ∈ Icc (knot i) (knot (i+1))
  range : i ∈ Icc 4 6

theorem cover (ht : t ∈ Icc (5/2:ℝ) 9) : ∃ i x, Site i x t := by
  rcases le_total t 4 with ha|ha
  · refine ⟨4,(4*t-13)/3,?_⟩
    constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
    all_goals first | ring1 | constructor <;> linarith only [ht.1,ha]
  rcases le_total t 8 with hb|hb
  · refine ⟨5,(t-6)/2,?_⟩
    constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
    all_goals first | ring1 | constructor <;> linarith only [ha,hb]
  refine ⟨6,2*t-17,?_⟩
  constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
  all_goals first | ring1 | constructor <;> linarith only [hb,ht.2]

theorem inside (ht : t ∈ Icc (5/2:ℝ) 9) : loc t ∈ Icc (-1:ℝ) 1 := by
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
end VortexM2.Myrica
