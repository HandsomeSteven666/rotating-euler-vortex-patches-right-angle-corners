import VortexM2.LaurelControls

open Filter Set
namespace VortexM2.Laurel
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
variable {q w : State} {r₀ : Region}
open Flax (Range tau coord step lo hi)

def band (j : ℕ) : Range :=
  if j < 4 then Flax.band j else
    if j = 4 then ⟨-16,16,Larch.exp0⟩ else
    if j = 5 then ⟨16,16,Willow.digits⟩ else
    if j = 6 then ⟨48,16,Larch.exp1⟩ else ⟨106,42,Rowan.digits⟩

def outer (y : ℝ) := 58+19*y
def phase (y : ℝ) := Limit.angle (1+outer y)
def time (p : Range) (x y : ℝ) := outer y-tau p x

theorem phase_eq (y : ℝ) : phase y = Limit.angle (place 8 y) := by
  rw [phase,show place 8 y = 40+(78-40)*((y+1)/2) from rfl,outer]
  congr 1
  ring

theorem site_eq (j : ℕ) (x y : ℝ) :
    phase y*step (band j) x = Grove.angle (time (band j) x y) := by
  rw [phase,Limit.angle,Grove.angle,time,step,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem outer_eq (y : ℝ) : phase y = Grove.angle (outer y) := by
  rw [phase,Limit.angle,Grove.angle]
  congr 2
  ring

theorem limits (j : ℕ) :
    16 ≤ ((band j).span:ℝ) ∧ -39 ≤ lo (band j) ∧ hi (band j) ≤ 5 := by
  by_cases h : j < 4
  · rw [band,if_pos h]
    have hc := (Flax.verified h).1
    exact ⟨hc.span,hc.lower,hc.upper.trans (by norm_num)⟩
  simp only [band,if_neg h]
  split_ifs <;> norm_num [lo,hi,tau]

theorem pos (j : ℕ) : 0 < ((band j).span:ℝ) := lt_of_lt_of_le (by norm_num) (limits j).1

theorem mem (j : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    time (band j) x y ∈ Icc (32:ℝ) 128 := by
  obtain ⟨_,hl,hr⟩ := limits j
  rw [lo,tau] at hl
  rw [hi,tau] at hr
  rw [time,outer,tau]
  constructor <;> linarith only [hy.1,hy.2,hl,hr,mul_le_mul_of_nonneg_left hx.1 (pos j).le,
    mul_le_mul_of_nonneg_left hx.2 (pos j).le]

end
end VortexM2.Laurel
