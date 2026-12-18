import VortexM2.RowanUpper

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
open MeasureTheory

def result (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Oak.value m F (packet m y) (Hazel.phase y) 96-
  Oak.value m F (Larch.packet m false y) (Hazel.phase y) (1/2)

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in ((1:ℝ)/2)..96, Clover.ray m F (Hazel.phase y) s)-result m F y| ≤
      15/10^15 := by
  have hd : late (Hazel.phase y) := Elm.later (by decide : 8 ≤ 9) hy
  have ha : (1:ℝ)/2 ≤ 96 := by norm_num
  have hs : start ≤ 1/2 := by norm_num [Lime.start]
  have hb : (96:ℝ) ≤ 96 := le_rfl
  have ht := upper hp hy
  rw [Oak.Chain,add_zero] at ht
  have hi := Clover.integrable hp.order.1 hp.graph.frame hd.phase
  rw [hd.ceiling_eq] at hi
  have hj : IntervalIntegrable (Clover.ray m F (Hazel.phase y)) volume (1/2) 96 := by
    apply hi.mono_set
    rw [uIcc_of_le ha,uIcc_of_le (Clover.floor_le.trans (by norm_num))]
    exact Icc_subset_Icc (Lime.begins.trans hs) hb
  have hc := Elm.perturb ht (fun _ h => Elm.deficit hp hd (Icc_subset_Icc hs hb h))
  refine (hc.sound hj).trans ?_
  have hh : Hazel.phase y ≤ 1/2^105 := by
    rw [Hazel.phase,← Willow.phase_eq]
    exact (Willow.small hy).2
  have hl : Real.log 96 ≤ 37/8 := Calyx.log96.2.trans (by norm_num [Calyx.l96])
  rw [error,Oak.loss,Oak.tolerance,Real.log_div one_ne_zero
    (by norm_num : (2:ℝ) ≠ 0),Real.log_one]
  linarith only [hl,Real.log_two_lt_d9,hh]

theorem two (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in ((1:ℝ)/2)..96, Clover.ray 2 initialNewtonProfile (Hazel.phase y) s)-
      result 2 initialNewtonProfile y| ≤ 15/10^15 := integral Aspen.two hy

theorem three (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in ((1:ℝ)/2)..96, Clover.ray 3 Solo.F (Hazel.phase y) s)-
      result 3 Solo.F y| ≤ 15/10^15 := integral Aspen.three hy

end
end VortexM2.Rowan
