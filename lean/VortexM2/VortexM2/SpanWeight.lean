import VortexM2.AxisProfiles
import VortexM2.CeilingWeight

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem unweighted (hs : s ∈ Ioc 0 Real.pi) (hy : 0 ≤ y) (hn : 0 < kernelN s y) :
    s*kernelU s y ≤ Ceiling.massPrice s := by
  have hp := hs.1
  rcases le_total s (Real.pi/2) with hl|hl
  · have hv : s^2 ≤ 3 := by nlinarith only [hl,hp,Real.pi_lt_d2]
    have he : s ≤ (1+s^2/3)*Real.sin s := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sin_cubic_lower hp.le) (by positivity))
      linarith only [mul_le_mul_of_nonneg_right hv (pow_pos hp 3).le]
    refine (flux_mul hn hy he (by positivity)).trans_eq ?_
    unfold Ceiling.massPrice
    ring
  have hc : Real.cos s ≤ 0 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (half_pos Real.pi_pos).le hs.2 hl
    rwa [Real.cos_pi_div_two] at h
  have hu : kernelU s y ≤ 2 := by
    rw [kernelU]
    have hh : Real.sinh y ≤ kernelN s y := by
      rw [kernelN,Real.sinh_eq,Real.cosh_eq]
      linarith only [hc,Real.exp_pos (-y)]
    linarith only [(div_le_one hn).mpr hh]
  unfold Ceiling.massPrice
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,sq_nonneg (s-3/2)]

theorem weight2 (hs : s ∈ Ioc 0 Real.pi) :
    s * weight 2 (Scalar.old s) * kernelU s (Scalar.old s) ≤ 1 := by
  have g := source2 s hs
  rw [mul_comm s, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (unweighted hs g.pos g.npos)
    (show 0 ≤ weight 2 (Scalar.old s) from (Real.exp_pos _).le)).trans (Ceiling.weight_all hs)

theorem weight3 (g : Source m s y) :
    s * weight m y * kernelU s y ≤ 3 := by
  have hp := g.angle.1
  rw [mul_comm s, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (unweighted g.angle g.pos g.npos)
    (show 0 ≤ weight m y from (Real.exp_pos _).le)).trans ?_
  rw [weight,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ 3/10*s by positivity) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hu := g.angle.2.trans Real.pi_lt_d2.le
  unfold Ceiling.massPrice
  linarith only [he,Real.exp_le_exp.mpr g.speed,mul_nonneg (sq_nonneg (s-3)) (show 0 ≤ s+6 by positivity),
    mul_le_mul_of_nonneg_right hu hp.le,hu]

end
end VortexM2.Span
