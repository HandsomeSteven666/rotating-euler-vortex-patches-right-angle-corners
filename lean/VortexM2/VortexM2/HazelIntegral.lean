import VortexM2.HazelModels

open Set hiding prod
namespace VortexM2.Hazel
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

open MeasureTheory
variable {F : ℝ → ℝ} {M : ℝ}

def result (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Oak.value m F (packet m y) (phase y) (Real.exp 1)-
  Oak.value m F (packet m y) (phase y) 1

theorem integral (hp : Aspen.Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in (1:ℝ)..Real.exp 1, Clover.ray m F (phase y) s)-result m F y| ≤ 3/10^15 := by
  have hd : Elm.late (phase y) := Elm.later (by decide : 8 ≤ 9) hy
  have ha : 1 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hb : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have ht := chain hp hy
  rw [Oak.Chain,add_zero] at ht
  have hi := Clover.integrable hp.order.1 hp.graph.frame hd.phase
  rw [hd.ceiling_eq] at hi
  have hj : IntervalIntegrable (Clover.ray m F (phase y)) volume 1 (Real.exp 1) := by
    apply hi.mono_set
    rw [uIcc_of_le ha,uIcc_of_le (Clover.floor_le.trans (by norm_num))]
    exact Icc_subset_Icc Clover.floor_le (by linarith only [hb])
  have hc := Elm.perturb ht (fun _ hs => Elm.deficit hp hd (Icc_subset_Icc
    (by norm_num [Lime.start] : Lime.start ≤ 1) (by linarith only [hb]) hs))
  refine (hc.sound hj).trans ?_
  have hh : phase y ≤ 1/2^105 := by
    rw [phase,← Willow.phase_eq]
    exact (Willow.small hy).2
  rw [Oak.loss,Oak.tolerance,Real.log_exp,Real.log_one]
  linarith only [mul_le_mul hh (by linarith only [hb] : Real.exp 1-1 ≤ 2)
    (sub_nonneg.mpr ha) (by norm_num)]

theorem two (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in (1:ℝ)..Real.exp 1, Clover.ray 2 initialNewtonProfile (phase y) s)-
      result 2 initialNewtonProfile y| ≤ 3/10^15 := integral Aspen.two hy

theorem three (hy : y ∈ Icc (-1:ℝ) 1) :
    |(∫ s in (1:ℝ)..Real.exp 1, Clover.ray 3 Solo.F (phase y) s)-
      result 3 Solo.F y| ≤ 3/10^15 := integral Aspen.three hy

end
end VortexM2.Hazel
