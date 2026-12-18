import VortexM2.LaurelAxis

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
def point (j : ℕ) (x : ℝ) := step (band j) x
def estimate (j : ℕ) (x : ℝ) := Stem.poly (band j).digits x

theorem four (x : ℝ) : point 4 x = Larch.step false x := by
  norm_num [point,band,step,tau,Larch.step,Larch.tau,Larch.base,Alder.inner]
  ring

theorem five (x : ℝ) : point 5 x = Real.exp (Alder.inner x) := by
  norm_num [point,band,step,tau,Alder.inner]
  ring

theorem six (x : ℝ) : point 6 x = Larch.step true x := by
  norm_num [point,band,step,tau,Larch.step,Larch.tau,Larch.base,Alder.inner]
  ring

theorem seven (x : ℝ) : point 7 x = Real.exp (Rowan.inner x) := by
  norm_num [point,band,step,tau,Rowan.inner]
  ring

theorem low (hj : j < 7) (hx : x ∈ Icc (-1:ℝ) 1) :
    |estimate j x-point j x| ≤ 1/2^76 := by
  by_cases h : j < 4
  · rw [estimate,point,band,if_pos h]
    exact (Flax.verified h).2.1 x hx
  have he : j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases he with rfl|rfl|rfl
  · rw [four]
    exact (Larch.step_error false hx).trans (by norm_num)
  · rw [five]
    exact (Willow.growth Willow.checked hx).trans (by norm_num)
  rw [six]
  exact (Larch.step_error true hx).trans (by norm_num)

theorem short (hj : j < 5) (hx : x ∈ Icc (-1:ℝ) 1) : point j x ≤ 1 := by
  by_cases h : j < 4
  · rw [point,band,if_pos h,step,Real.exp_le_one_iff]
    have hh := (Flax.verified h).1
    exact (hh.interval hx).2.trans hh.upper
  rw [show j = 4 by omega,four,Larch.step,Real.exp_le_one_iff]
  norm_num [Larch.tau,Larch.base,Alder.inner]
  linarith only [hx.2]

theorem middle (hj : j < 7) (hx : x ∈ Icc (-1:ℝ) 1) : point j x ≤ 15/2 := by
  by_cases h : j < 5
  · exact (short h hx).trans (by norm_num)
  rcases (show j = 5 ∨ j = 6 by omega) with rfl|rfl
  · rw [five]
    exact (Willow.step_mem hx).2.trans (by norm_num)
  rw [six]
  exact (Larch.step_mem true hx).2

end
end VortexM2.Laurel
