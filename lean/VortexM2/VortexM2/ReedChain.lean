import VortexM2.ReedSeam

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
def cut : ℕ → ℝ
  | 0 => start
  | 1 => Real.exp (-16)
  | 2 => Real.exp (-6)
  | 3 => Real.exp (-2)
  | _ => 1/2

theorem start_log : Real.log start = -56*Real.log 2 := by
  rw [Lime.start,one_div,Real.log_inv,Real.log_pow]
  push_cast
  ring

theorem half_log : Real.log (1/2) = -Real.log 2 := by rw [one_div,Real.log_inv]

theorem ranges (hj : j < 4) :
    Real.exp (Flax.lo (band j)) ≤ cut j ∧ cut j ≤ cut (j+1) ∧
      cut (j+1) ≤ Real.exp (Flax.hi (band j)) := by
  interval_cases j
  · change Real.exp (Flax.lo Flax.band0) ≤ start ∧ start ≤ Real.exp (-16) ∧
      Real.exp (-16) ≤ Real.exp (Flax.hi Flax.band0)
    have hs : 0 < start := by norm_num [Lime.start]
    rw [← Real.le_log_iff_exp_le hs,← Real.log_le_iff_le_exp hs,start_log,Real.exp_le_exp]
    norm_num [Flax.lo,Flax.hi,Flax.tau,Flax.band0]
    constructor <;> linarith only [Real.log_two_lt_d9,Real.log_two_gt_d9]
  · norm_num [cut,band,Flax.lo,Flax.hi,Flax.tau,Flax.band1,Real.exp_le_exp]
  · norm_num [cut,band,Flax.lo,Flax.hi,Flax.tau,Flax.band2,Real.exp_le_exp]
  change Real.exp (Flax.lo Flax.band3) ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ 1/2 ∧
    1/2 ≤ Real.exp (Flax.hi Flax.band3)
  have hs : (0:ℝ) < 1/2 := by norm_num
  rw [Real.exp_le_exp,← Real.le_log_iff_exp_le hs,← Real.log_le_iff_le_exp hs,half_log]
  norm_num [Flax.lo,Flax.hi,Flax.tau,Flax.band3]
  constructor <;> linarith only [Real.log_two_lt_d9,Real.log_two_gt_d9]

theorem cut_eq (hj : j < 3) : cut (j+1) = Real.exp (Flax.hi (band j)) := by
  interval_cases j <;> norm_num [cut,band,Flax.hi,Flax.tau,Flax.band0,Flax.band1,Flax.band2]

theorem starts (hj : j ≤ 4) : start ≤ cut j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (ih (by omega)).trans (ranges (by omega : j < 4)).2.1

theorem on_segment (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 4) :
    Oak.Chain m F (Hazel.phase y) (cut j) (cut (j+1)) (packet m j y) (packet m j y)
      0 (Oak.loss (cut j) (cut (j+1)) Oak.tolerance) := by
  have h := ranges hj
  have hh := h.2.2.trans (one hj)
  exact Oak.single hp (Elm.later (by decide : 8 ≤ 9) hy) (starts hj.le) h.2.1
    (hh.trans (by norm_num)) (piece hp hy hj h.1 h.2.2)

theorem run (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 4) :
    Oak.Chain m F (Hazel.phase y) start (cut (j+1)) (packet m 0 y) (packet m j y)
      0 (Oak.loss start (cut (j+1)) Oak.tolerance+j*(1/2^60)) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact on_segment hp hy hj
  | succ j ih =>
    have hs : j < 3 := by omega
    have hh := starts (show j+1 ≤ 4 by omega)
    have he := seam hp hy hs (by rw [← cut_eq hs];exact hh)
    dsimp only at he
    rw [← cut_eq hs] at he
    have hu := Oak.join hh (ranges hj).2.1 (ih (by omega)) (on_segment hp hy hj)
      (y:=0) (η:=1/2^60) (by rw [sub_zero];exact he)
    rw [zero_add,zero_add,show ∀ a b : ℝ, a+j*(1/2^60)+b+1/2^60 =
      a+b+((j+1:ℕ):ℝ)*(1/2^60) by intros;push_cast;ring,Oak.combine] at hu
    exact hu

theorem lower (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (Hazel.phase y) start (1/2) (packet m 0 y) (packet m 3 y)
      0 (Oak.loss start (1/2) Oak.tolerance+3*(1/2^60)) := by
  have h := run hp hy (show 3 < 4 by decide)
  rw [Nat.cast_ofNat] at h
  exact h

end
end VortexM2.Reed
