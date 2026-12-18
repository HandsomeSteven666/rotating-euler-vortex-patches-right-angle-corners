import VortexM2.TiliaTests

open Filter Set
namespace VortexM2.Tilia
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

open Calyx (value arg)
open Juniper (check)
open Cassis (loc)
open Spruce (row atY Pair)
variable {w : ℕ} {a₀ : ℤ}

def Fit (t y : ℝ) (a : ℤ) :=
  t ∈ Icc (14:ℝ) 78 ∧ arg a radY y ∈ Icc (-1:ℝ) 1 ∧
  |loc t-arg a radY y| ≤ 1/2^100

theorem pull (ht : Fit t y a₀) (hu : y ∈ Icc (-1:ℝ) 1)
    (hc : check a₀ radY A (row w) 102 1 = true) (hm : Density.mass A ≤ 32*2^120) :
    |value A 120 (loc t)-atY w y| ≤ 1/2^76 := by
  have hh := Juniper.sound hc hu
  rw [Int.cast_one,one_mul] at hh
  refine (abs_sub_le _ _ _).trans ((add_le_add le_rfl hh).trans ?_)
  obtain ⟨ht,hy,he⟩ := ht
  have hx : loc t ∈ Icc (-1:ℝ) 1 := by
    rw [loc]
    constructor <;> linarith only [ht.1,ht.2]
  have hl : 0+A.length ≤ 77 := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    simpa only [Nat.zero_add] using hc.1.1.1
  have hv : (Density.mass A:ℝ) ≤ 32*2^120 := by exact_mod_cast hm
  have hg := (Calyx.terms_lip hx hy hl).trans
    (mul_le_mul hv (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8192))
      (by positivity) (by positivity))
  rw [value,value,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^120)]
  linarith only [hg]

theorem vector {v : Pair} (hp : Profile m F M) (ht : Fit t y a₀)
    (hy : y ∈ Icc (-1:ℝ) 1) (hc : pair m a₀ v = true) :
    ‖Maple.vector m F (Grove.angle t)-v.val y‖ ≤ 1/2^74 := by
  simp only [pair,one,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hr := pull ht hy hc.1.1 hc.1.2
  have hi := pull ht hy hc.2.1 hc.2.2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Cassis.fit hp ht.1).motion le_rfl).trans ?_)
  refine (add_le_add le_rfl (Complex.norm_le_abs_re_add_abs_im _)).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add le_rfl (add_le_add hr hi)).trans (by norm_num)

open Cassis (outer)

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

theorem mid_eq (y : ℝ) : Grove.angle (outer y) = Cassis.phase y :=
  (Cassis.outer_eq y).symm

theorem half_eq (y : ℝ) : Grove.angle (outer y+Real.log 2) = Cassis.phase y*(1/2) := by
  rw [Grove.angle,show -(outer y+Real.log 2) = -outer y+-Real.log 2 by ring,Real.exp_add,Real.exp_neg (Real.log 2),
    Real.exp_log (by norm_num : (0:ℝ) < 2),← mid_eq,Grove.angle]
  ring

theorem top_eq (y : ℝ) : Grove.angle (outer y-Real.log 96) = Cassis.phase y*96 := by
  rw [Grove.angle,neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 96),
    ← mid_eq,Grove.angle]
  ring

end
end VortexM2.Tilia
