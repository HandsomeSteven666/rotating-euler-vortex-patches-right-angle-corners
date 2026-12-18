import VortexM2.LarchSeam

open Filter Set
namespace VortexM2.Larch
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

open Willow (shiftAt phase angle_close shift_close small Close close same norm_slope norm_vector)
theorem exp_bound : Real.exp 2 ≤ 8 := by
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  have hh : Real.exp 1 ≤ 11/4 := by linarith only [Real.exp_one_lt_d9]
  exact (mul_le_mul hh hh (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

def allowance := Oak.loss (1/2) (Real.exp 2) Oak.tolerance+1/2^60

theorem chain (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (Hazel.phase y) (1/2) (Real.exp 2) (packet m false y) (packet m true y)
      0 allowance := by
  have hd : late (Hazel.phase y) := Elm.later (by decide : 8 ≤ 9) hy
  have h₀ : (1:ℝ)/2 ≤ 1 := by norm_num
  have h₁ : 1 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₂ : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have hl := Oak.single hp hd (by norm_num [Lime.start]) h₀ (by norm_num) (left hp hy)
  have hr := Oak.single hp hd (by unfold Lime.start;linarith only [h₁]) h₂
    (exp_bound.trans (by norm_num)) (right hp hy)
  have hm := Hazel.chain hp hy
  have hs := Oak.join h₀ h₁ hl hm (y:=0) (η:=1/2^61)
    (by rw [sub_zero];exact seam hp hy false)
  have hu := Oak.join (h₀.trans h₁) h₂ hs hr (y:=0) (η:=1/2^61)
    (by rw [sub_zero,abs_sub_comm];exact seam hp hy true)
  simp only [add_zero] at hu
  rw [Oak.combine,show ∀ a b : ℝ, a+1/2^61+b+1/2^61 = a+b+1/2^60 by intros;ring,
    Oak.combine] at hu
  exact hu

theorem budget_bound {s : ℝ} (hs : s ≤ 1/2^105) :
    allowance+60*s*(Real.exp 2-1/2) ≤ 8/10^15 := by
  have ha : 1/2 ≤ Real.exp 2 :=
    le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (Real.one_le_exp_iff.mpr (by norm_num))
  rw [allowance,Oak.loss,Oak.tolerance,Real.log_exp,Real.log_div one_ne_zero
    (by norm_num : (2:ℝ) ≠ 0),Real.log_one]
  linarith only [Real.log_two_lt_d9,mul_le_mul hs (sub_le_sub_right exp_bound (1/2))
    (sub_nonneg.mpr ha) (by norm_num)]

end
end VortexM2.Larch
