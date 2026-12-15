import VortexM2.ArchPrefix

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Barrier

theorem top_range (hy : y ∈ Ioo edge roof) : 1 ≤ main y ∧
    Real.log (Real.cosh (roof-y)) - Real.log (kernelN 0 (roof-y)) ≤ main y := by
  have hf : 0 ≤ factor := by linarith [height_bounds.1]
  have ha := mul_le_mul_of_nonneg_left (U_upper y) hf
  have hn := Real.log_nonneg (show 1 ≤ 1+Real.exp (-y) by linarith [Real.exp_pos (-y)])
  have hv := sub_pos.mpr hy.2
  have he : Real.log (Real.cosh (roof-y)) ≤ roof-y := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos _),Real.cosh_eq]
    linarith only [Real.exp_le_exp.mpr (neg_le_self hv.le)]
  have hj : 7/2 < y := hy.1
  rw [main,B,N_log]
  constructor <;> linarith only [ha,height_bounds.2,hn,hj,he,log_zero hv,Real.log_two_lt_d9]

def positive0Data : Wall.Poly := [0,292,-225]

theorem positive0 (hx : x ∈ Icc 0 1) :
    0 ≤ ded0 x := by
  have h : Wall.scan positive0Data 0 8 8 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val positive0Data x = 160 * ((ded0 x) - (0)) := by
    norm_num [positive0Data,Wall.val,ded0]
    ring
  linarith only [he,hh]

def positive1Data : Wall.Poly := [0,159960,-464130,531297,-223414]

theorem positive1 (hx : x ∈ Icc 0 1) :
    0 ≤ ded1 x := by
  have h : Wall.scan positive1Data 0 8 8 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val positive1Data x = 40000 * ((ded1 x) - (0)) := by
    norm_num [positive1Data,Wall.val,ded1]
    ring
  linarith only [he,hh]

theorem top_ded (hy : y ∈ Ioo edge roof) : ded0 (Real.exp (-y)) ≤ 1 ∧ ded1 (Real.exp (-y)) ≤ 1 := by
  have hp : 0 < Real.exp (-y) := Real.exp_pos _
  have hu : Real.exp (-y) ≤ 1/10 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 7/2 by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    linarith only [he,Real.exp_le_exp.mpr (show 7/2 ≤ y from hy.1.le)]
  unfold ded0 ded1
  constructor <;> linarith only [hu,sq_nonneg (Real.exp (-y)),
    pow_le_pow_left₀ hp.le hu 3,pow_nonneg hp.le 4]

end
end VortexM2.Arch
