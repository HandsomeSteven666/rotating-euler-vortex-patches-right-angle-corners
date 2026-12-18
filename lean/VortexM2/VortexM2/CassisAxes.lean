import VortexM2.CassisCompare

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

open Calyx (scan bit value)
open Holly (arg width scale transform trans_ok)
open Petal (entries)
variable {l₀ c₀ r₀ a₀ b₀ : ℤ} {P₀ : Poly}


def loc (t : ℝ) := (t-46)/32

def center : ℕ → ℤ
  | 6 => -1984
  | 7 => -1408
  | 8 => 128
  | _ => 1600

def radius : ℕ → ℤ
  | 6 => 64
  | 7 => 512
  | 8 => 1024
  | _ => 448

def low (i : ℕ) : ℤ := if i = 6 then 1536 else if i = 9 then -1600 else 0
def span (i : ℕ) : ℤ := if i = 6 then 512 else if i = 9 then 448 else 2048

structure Site (i : ℕ) (x t : ℝ) : Prop where
  local_eq : position i t = arg (low i) (span i) x
  common : loc t = arg (center i) (radius i) x
  inside : x ∈ Icc (-1:ℝ) 1
  mem : t ∈ Icc (knot i) (knot (i+1))
  range : i ∈ Icc 6 9

theorem cover (ht : t ∈ Icc (14:ℝ) 78) : ∃ i x, Site i x t := by
  rcases le_total t 16 with ha|ha
  · refine ⟨6,t-15,?_⟩
    constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
    all_goals first | ring1 | constructor <;> linarith only [ht.1,ha]
  rcases le_total t 32 with hb|hb
  · refine ⟨7,(t-24)/8,?_⟩
    constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
    all_goals first | ring1 | constructor <;> linarith only [ha,hb]
  rcases le_total t 64 with hc|hc
  · refine ⟨8,(t-48)/16,?_⟩
    constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
    all_goals first | ring1 | constructor <;> linarith only [hb,hc]
  refine ⟨9,(t-71)/7,?_⟩
  constructor <;> norm_num [low,span,center,radius,arg,position,loc,Sap.span,knot]
  all_goals first | ring1 | constructor <;> linarith only [hc,ht.2]

theorem inside (ht : t ∈ Icc (14:ℝ) 78) : loc t ∈ Icc (-1:ℝ) 1 := by
  rw [loc]
  constructor <;> linarith only [ht.1,ht.2]

def fits (i w : ℕ) (p : Poly) (l : ℤ) :=
  check (center i) (radius i) (low i) (span i) (entries w) p l

def atTime (w : ℕ) (t : ℝ) := Petal.poly w (loc t)

theorem fits_ok {w : ℕ} (ht : Site i x t) (hc : fits i w A l₀ = true) :
    |l₀*atTime w t-value A 120 (position i t)| ≤ 1/2^84 := by
  unfold fits at hc
  have hh := sound hc ht.inside
  rw [← ht.common,← ht.local_eq] at hh
  exact hh

end
end VortexM2.Cassis
