import VortexM2.YewClose

open Filter Set
namespace VortexM2.Yew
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

open Alder (outer)
open Calyx (arg)
open Juniper (loc)

theorem mid_fit (hy : y ∈ Icc (-1:ℝ) 1) : Fit (outer y) y base := by
  norm_num [Fit,arg,radY,base,loc,outer,abs_le]
  constructor
  · constructor <;> linarith only [hy.1,hy.2]
  constructor <;> constructor <;> linarith only [hy.1,hy.2]

theorem half_fit (hy : y ∈ Icc (-1:ℝ) 1) : Fit (outer y+Real.log 2) y left := by
  have h₁ := Calyx.log2.1
  have h₂ := Calyx.log2.2
  norm_num [Calyx.l2] at h₁ h₂
  norm_num [Fit,arg,radY,left,Calyx.l2,base,loc,outer,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hy.1,hy.2,h₁,h₂]

theorem top_fit (hy : y ∈ Icc (-1:ℝ) 1) : Fit (outer y-Real.log 96) y right := by
  have h₁ := Calyx.log96.1
  have h₂ := Calyx.log96.2
  norm_num [Calyx.l96] at h₁ h₂
  norm_num [Fit,arg,radY,right,Calyx.l96,base,loc,outer,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hy.1,hy.2,h₁,h₂]

theorem mid_eq (y : ℝ) : Grove.angle (outer y) = Willow.phase y := by
  rw [Willow.phase,Limit.angle,Grove.angle]
  congr 2
  ring

theorem half_eq (y : ℝ) : Grove.angle (outer y+Real.log 2) = Willow.phase y*(1/2) := by
  rw [Grove.angle,show -(outer y+Real.log 2) = -outer y+-Real.log 2 by ring,Real.exp_add,Real.exp_neg (Real.log 2),
    Real.exp_log (by norm_num : (0:ℝ) < 2),← mid_eq,Grove.angle]
  ring

theorem top_eq (y : ℝ) : Grove.angle (outer y-Real.log 96) = Willow.phase y*96 := by
  rw [Grove.angle,neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 96),
    ← mid_eq,Grove.angle]
  ring

end
end VortexM2.Yew
