import VortexM2.RowanFace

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
open Hazel (Rows Pair entry)
variable {v₁ v₂ : Rows} {c₁ c₂ : Pair}

theorem alignH (hv : Hazel.sized v₁ = true) (hu : Hazel.sized v₂ = true)
    (hc : secondAt v₁ v₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |4*entry v₁ 1 y-entry v₂ (-1) y| ≤ 1/2^84 := by
  have h := ((face_ok hv true).scale 4).plus ((face_ok hu false).scale (-1))
  have hh := h.bound hc hy
  push_cast at hh
  rw [abs_le,show Larch.atEnd true = 1 from rfl,show Larch.atEnd false = -1 from rfl] at hh
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2]

theorem pairH (hv : Hazel.valid c₁ = true) (hu : Hazel.valid c₂ = true)
    (hc : (secondAt c₁.r c₂.r && secondAt c₁.i c₂.i) = true)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖4*c₁.val 1 y-c₂.val (-1) y‖ ≤ 1/2^83 := by
  rw [Hazel.valid,Bool.and_eq_true] at hv hu
  rw [Bool.and_eq_true] at hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  norm_num [Complex.mul_re,Complex.mul_im,Pair.val]
  exact (add_le_add (alignH hv.1 hu.1 hc.1 hy) (alignH hv.2 hu.2 hc.2 hy)).trans (by norm_num)

theorem boundary (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    let x := Real.exp 2
    let u := Oak.packet (Larch.packet m true y) 0 p
    let v := Oak.packet (packet m y) 0 p
    ‖u.p x-v.p x‖ ≤ 1/2^83 ∧ ‖u.q x-v.q x‖ ≤ 1/2^78 := by
  have hv := Larch.passed hp.order true p
  have hu := passed hp.order p
  have he := joined hp.order p
  rw [joinTest,Bool.and_eq_true] at he
  have hD := pair hv.d hu.d he.1 hy
  have hH := pairH hv.h hu.h he.2 hy
  have ht := (Larch.inputs true hp (show 0 ∈ Icc (-1:ℝ) 1 by norm_num) hy p).offset.approx
  simp only [Oak.packet,Oak.retime,packet,Larch.packet,witness,Larch.witness,
    Function.comp_apply,Real.log_exp,show Larch.param true 2 = 1 by
      norm_num [Larch.param,Larch.base,Hazel.coord],
    show coord 2 = -1 by norm_num [coord]]
  refine ⟨hD,?_⟩
  rw [Hazel.adjust,Hazel.adjust,← mul_sub,norm_mul,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (mul_le_mul Larch.exp_bound ht (norm_nonneg _) (by norm_num))
    hH (norm_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.Rowan
