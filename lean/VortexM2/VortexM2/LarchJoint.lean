import VortexM2.LarchMatch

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
def joint (b : Bool) := if b then Real.exp 1 else (1:ℝ)

theorem joint_mem (b : Bool) : joint b ∈ Icc (1:ℝ) 3 := by
  cases b <;> norm_num [joint]
  linarith only [Real.exp_one_lt_d9]

theorem adjacent (b : Bool) : param b (Real.log (joint b)) = atEnd (!b) ∧
    Hazel.coord (Real.log (joint b)) = atEnd b := by
  cases b <;> norm_num [joint,param,Hazel.coord,atEnd,base,Real.log_exp]

theorem boundary (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (b p : Bool) :
    let x := joint b
    let u := Oak.packet (packet m b y) 0 p
    let v := Oak.packet (Hazel.packet m y) 0 p
    ‖u.p x-v.p x‖ ≤ 1/2^87 ∧ ‖u.q x-v.q x‖ ≤ 1/2^83 := by
  have hv := passed hp.order b p
  have hu := Hazel.passed hp.order p
  have he := matches_ends hp.order b p
  rw [aligned,Bool.and_eq_true] at he
  have hD := closePair hv.d hu.d he.1 hy
  have hH := closePair hv.h hu.h he.2 hy
  rw [Bool.not_not,Int.cast_one,one_mul] at hD
  rw [Bool.not_not,Int.cast_ofNat] at hH
  have hh := joint_mem b
  have hn : 0 < joint b := zero_lt_one.trans_le hh.1
  have ht := (inputs b hp (show 0 ∈ Icc (-1:ℝ) 1 by norm_num) hy p).offset.approx
  simp only [Oak.packet,Oak.retime,packet,Hazel.packet,witness,Hazel.witness,
    Function.comp_apply,(adjacent b).1,(adjacent b).2,Real.exp_log hn]
  refine ⟨hD,?_⟩
  rw [Hazel.adjust,Hazel.adjust,← mul_sub,norm_mul,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  exact (mul_le_mul (mul_le_mul hh.2 ht (norm_nonneg _) (by norm_num)) hH
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.Larch
