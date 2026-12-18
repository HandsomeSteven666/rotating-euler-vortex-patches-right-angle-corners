import VortexM2.RowanAlign

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Rows Pair unpack entry)
open Larch (face atEnd)
open Willow (edge)
variable {v₁ v₂ : Rows} {c₁ c₂ : Pair}

theorem face_ok (hv : Hazel.sized v₁ = true) (s : Bool) :
    Exact field (Frond.cheb field 32 (face s v₁)) (fun y => 2^103*entry v₁ (atEnd s) y) := by
  have hh : (face s v₁).length ≤ 32+1 := by
    simpa [face,edge] using (Hazel.rows_ok hv).2
  apply (Frond.exact_cheb field hh).congr
  intro y
  rw [face,Willow.edge_eq,entry,atEnd]
  ring



theorem anchor_close : |anchor-Real.exp 2| ≤ 1/2^98 := by
  have h := Larch.step_error true (show 1 ∈ Icc (-1:ℝ) 1 by norm_num)
  rw [Larch.coeff,if_pos rfl,Stem.poly,Sap.ends_right,Larch.step,
    show Larch.tau true 1 = 2 by norm_num [Larch.tau,Larch.base,Alder.inner]] at h
  exact h

theorem align (hv : Hazel.sized v₁ = true) (hu : Hazel.sized v₂ = true)
    (hc : residualAt v₁ v₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |anchor*entry v₁ 1 y-entry v₂ (-1) y| ≤ 1/2^84 := by
  have h := ((face_ok hv true).scale pivot).plus ((face_ok hu false).scale (-(2^120)))
  have hh := h.bound hc hy
  push_cast at hh
  rw [abs_le,show atEnd true = 1 from rfl,show atEnd false = -1 from rfl] at hh
  rw [abs_le,anchor]
  constructor <;> linarith only [hh.1,hh.2]

theorem pair (hv : Hazel.valid c₁ = true) (hu : Hazel.valid c₂ = true)
    (hc : (residualAt c₁.r c₂.r && residualAt c₁.i c₂.i) = true)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖c₁.val 1 y-c₂.val (-1) y/Real.exp 2‖ ≤ 1/2^83 := by
  have hz := (Hazel.norm hv (show 1 ∈ Icc (-1:ℝ) 1 by norm_num) hy).1
  rw [Hazel.valid,Bool.and_eq_true] at hv hu
  rw [Bool.and_eq_true] at hc
  have hr : ‖(anchor:ℂ)*c₁.val 1 y-c₂.val (-1) y‖ ≤ 1/2^83 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    exact (add_le_add (align hv.1 hu.1 hc.1 hy) (align hv.2 hu.2 hc.2 hy)).trans (by norm_num)
  have hx : (Real.exp 2:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 2).ne'
  rw [sub_div' hx,mul_comm (c₁.val 1 y),norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  have hh : 2 ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add le_rfl hr).trans ?_)
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  linarith only [mul_le_mul anchor_close hz (norm_nonneg _) (by norm_num),hh]

end
end VortexM2.Rowan
