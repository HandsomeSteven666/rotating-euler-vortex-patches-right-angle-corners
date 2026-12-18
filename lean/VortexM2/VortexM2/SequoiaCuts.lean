import VortexM2.SequoiaTests

open Filter Set
namespace VortexM2.Sequoia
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

open Laurel (band)
open Ginkgo (Rows Pair Tile unpack entry packet data)
open Willow (edge)
def cut : ℕ → ℝ
  | 0 => start
  | 1 => Real.exp (-16)
  | 2 => Real.exp (-6)
  | 3 => Real.exp (-2)
  | 4 => 1/2
  | 5 => 1
  | 6 => Real.exp 1
  | 7 => Real.exp 2
  | _ => 96

theorem ranges (hj : j < 8) :
    Real.exp (Flax.lo (band j)) ≤ cut j ∧ cut j ≤ cut (j+1) ∧
      cut (j+1) ≤ Real.exp (Flax.hi (band j)) := by
  by_cases h : j < 4
  · rw [band,if_pos h]
    have hh := Reed.ranges h
    interval_cases j <;> exact hh
  have ht : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ht with rfl|rfl|rfl|rfl
  · norm_num [band,cut,Flax.lo,Flax.hi,Flax.tau]
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 1/2),Reed.half_log]
    linarith only [Real.log_two_lt_d9]
  · norm_num [band,cut,Flax.lo,Flax.hi,Flax.tau,Real.one_le_exp_iff]
  · norm_num [band,cut,Flax.lo,Flax.hi,Flax.tau,Real.exp_le_exp]
  norm_num [band,cut,Flax.lo,Flax.hi,Flax.tau]
  exact ⟨Larch.exp_bound.trans (by norm_num),
    (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 96)).mp
      (Calyx.log96.2.trans (by norm_num [Calyx.l96]))⟩

theorem starts (hj : j ≤ 8) : start ≤ cut j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (ih (by omega)).trans (ranges (show j < 8 by omega)).2.1

theorem ordered (hj : j+k ≤ 8) : cut j ≤ cut (j+k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih (by omega)).trans (ranges (show j+k < 8 by omega)).2.1

theorem ends (hj : j ≤ 8) : cut j ≤ 96 := by
  have hh := ordered (show j+(8-j) ≤ 8 by omega)
  rw [show j+(8-j)=8 by omega] at hh
  exact hh

theorem walls (hj : j < 7) (hn : j ≠ 3) :
    cut (j+1) = Real.exp (Flax.hi (band j)) ∧
    Flax.hi (band j) = Flax.lo (band (j+1)) ∧ cut (j+1) ≤ 8 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [band,Flax.band,Flax.hi,Flax.lo,Flax.tau,cut,
    Flax.band0,Flax.band1,Flax.band2,Flax.band3]
  all_goals apply le_trans _ Larch.exp_bound
  all_goals rw [Real.exp_le_exp]
  all_goals norm_num

theorem segment (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 8) :
    Oak.Chain m F (Laurel.phase y) (cut j) (cut (j+1)) (packet m j y) (packet m j y)
      0 (Oak.loss (cut j) (cut (j+1)) Oak.tolerance) := by
  have h := ranges hj
  have he := ends (show j+1 ≤ 8 by omega)
  have hd : late (Laurel.phase y) := by rw [Laurel.phase_eq];exact Elm.later (by decide : 8 ≤ 8) hy
  exact Oak.single hp hd (starts hj.le) h.2.1 he (Ginkgo.all_pieces hp hy hj h.1 h.2.2 he)

end
end VortexM2.Sequoia
