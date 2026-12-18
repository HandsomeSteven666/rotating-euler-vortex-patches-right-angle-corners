import VortexM2.ReedModels
import VortexM2.ReedLinks2
import VortexM2.ReedLinks3

open Filter Set
namespace VortexM2.Reed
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

open Flax (band)
theorem matched (hm : m ∈ Icc 2 3) (hj : j < 3) (p : Bool) :
    aligned true (data m j p) (data m (j+1) p) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> interval_cases j <;> cases p
  · exact match200
  · exact match201
  · exact match210
  · exact match211
  · exact match220
  · exact match221
  · exact match300
  · exact match301
  · exact match310
  · exact match311
  · exact match320
  · exact match321

theorem tight_0 (hm : m ∈ Icc 2 3) (p : Bool) :
    tight (data m 0 p).d = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p
  · exact tight200
  · exact tight201
  · exact tight300
  · exact tight301

theorem tight_3 (hm : m ∈ Icc 2 3) (p : Bool) :
    tight (data m 3 p).d = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p
  · exact tight230
  · exact tight231
  · exact tight330
  · exact tight331

theorem adjacent (hj : j < 3) :
    Flax.hi (band j) = Flax.lo (band (j+1)) := by
  interval_cases j
  · exact Flax.end0
  · exact Flax.end1
  exact Flax.end2

theorem one (hj : j < 4) : Real.exp (Flax.hi (band j)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (Flax.verified hj).1.upper

theorem boundary (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 3) (p : Bool) :
    let x := Real.exp (Flax.hi (band j))
    let u := Oak.packet (packet m j y) 0 p
    let v := Oak.packet (packet m (j+1) y) 0 p
    ‖u.p x-v.p x‖ ≤ 1/2^79 ∧ ‖u.q x-v.q x‖ ≤ 1/2^77 := by
  have h₁ : j < 4 := by omega
  have h₂ : j+1 < 4 := by omega
  have hv := passed hp.order h₁ p
  have hu := passed hp.order h₂ p
  have he := matched hp.order hj p
  rw [aligned,Bool.and_eq_true] at he
  have hD := closePair hv.d hu.d he.1 hy
  have hH := closePair hv.h hu.h he.2 hy
  simp only [atEnd,Bool.not_true,Bool.false_eq_true,if_true,if_false,Int.cast_one,one_mul] at hD hH
  have ht : ‖Willow.shiftAt m p y‖ ≤ 3 :=
    (Flax.inputs hp h₁ (show 0 ∈ Icc (-1:ℝ) 1 by norm_num) hy p).offset.approx
  have hr : Flax.coord (band j) (Flax.hi (band j)) = 1 :=
    (Flax.verified h₁).1.coordinate 1
  have hl : Flax.coord (band (j+1)) (Flax.hi (band j)) = -1 := by
    rw [adjacent hj];exact (Flax.verified h₂).1.coordinate (-1)
  simp only [Oak.packet,Oak.retime,packet,witness,Function.comp_apply,Real.log_exp,hr,hl]
  refine ⟨hD,?_⟩
  rw [Hazel.adjust,Hazel.adjust,← mul_sub,norm_mul,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (mul_le_mul (one h₁) ht (norm_nonneg _) (by norm_num)) hH
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.Reed
