import VortexM2.LarchChain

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
open MeasureTheory

def result (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Oak.value m F (packet m true y) (Hazel.phase y) (Real.exp 2)-
  Oak.value m F (packet m false y) (Hazel.phase y) (1/2)

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in ((1:ℝ)/2)..Real.exp 2, Clover.ray m F (Hazel.phase y) s)-result m F y| ≤
      8/10^15 := by
  have hd : late (Hazel.phase y) := Elm.later (by decide : 8 ≤ 9) hy
  have ha : 1/2 ≤ Real.exp 2 :=
    le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (Real.one_le_exp_iff.mpr (by norm_num))
  have hs : start ≤ 1/2 := by norm_num [Lime.start]
  have hb := exp_bound.trans (by norm_num : (8:ℝ) ≤ 96)
  have ht := chain hp hy
  rw [Oak.Chain,add_zero] at ht
  have hi := Clover.integrable hp.order.1 hp.graph.frame hd.phase
  rw [hd.ceiling_eq] at hi
  have hj : IntervalIntegrable (Clover.ray m F (Hazel.phase y)) volume (1/2) (Real.exp 2) := by
    apply hi.mono_set
    rw [uIcc_of_le ha,uIcc_of_le (Clover.floor_le.trans (by norm_num))]
    exact Icc_subset_Icc (Lime.begins.trans hs) hb
  have hc := Elm.perturb ht (fun _ h => Elm.deficit hp hd (Icc_subset_Icc hs hb h))
  refine (hc.sound hj).trans (budget_bound ?_)
  rw [Hazel.phase,← Willow.phase_eq]
  exact (Willow.small hy).2

theorem two (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in ((1:ℝ)/2)..Real.exp 2, Clover.ray 2 initialNewtonProfile (Hazel.phase y) s)-
      result 2 initialNewtonProfile y| ≤ 8/10^15 := integral Aspen.two hy

theorem three (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in ((1:ℝ)/2)..Real.exp 2, Clover.ray 3 Solo.F (Hazel.phase y) s)-
      result 3 Solo.F y| ≤ 8/10^15 := integral Aspen.three hy

end
end VortexM2.Larch
