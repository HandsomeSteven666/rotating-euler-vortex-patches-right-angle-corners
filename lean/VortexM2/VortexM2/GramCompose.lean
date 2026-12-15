import VortexM2.GramToll
import VortexM2.RankTest

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}
variable {r : ℕ} {A T : Op} {C D Z : ℝ}

def V (p : Factors r) : Op := identity + p.U.comp p.W

theorem compose (p : Factors r) (ha : ‖A‖ ≤ D) (hc : 0 ≤ C)
    (hu : ∀ x, (∑ i, |(p.u i).1 x|) ≤ 1)
    (hv : ∀ i f, |pair (p.v i) (A f)| ≤ C*‖f‖) :
    ‖(V p).comp A‖ ≤ D+C := by
  have hd := (norm_nonneg A).trans ha
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hd hc)
  intro f
  change ‖(A f + p.U.comp p.W (A f)).1‖ ≤ _
  apply (ContinuousMap.norm_le _ (mul_nonneg (add_nonneg hd hc) (norm_nonneg f))).mpr
  intro x
  change |(A f).1 x + (p.U.comp p.W (A f)).1 x| ≤ _
  rw [p.row,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousMap.norm_coe_le_norm (A f).1 x).trans
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg f)))
  unfold Factors.kernel
  rw [pair_sum (K := fun i s => (p.u i).1 x * p.v i s) (fun i => (p.iv i).const_mul _)]
  simp_rw [pair_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |(p.u i).1 x| * (C*‖f‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i f) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (mul_nonneg hc (norm_nonneg _)) (hu x)

theorem control {j p : ℝ → ℝ} (hi : Integrable (toll p) phaseMeasure)
    (hc : (∫ s, |toll p s| ∂phaseMeasure) ≤ C)
    (h : ∀ (f : WeightedBanach) (s : ℝ), s ∈ Ioc 0 Real.pi →
      j s * (A f).1 (clampPhase s) = -(toll p s * f.1 (clampPhase s))) (f : WeightedBanach) :
    |pair j (A f)| ≤ C * ‖f‖ := by
  have he : pair j (A f) = -pair (toll p) f := by
    rw [pair,pair,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Sector.regular_ae 0] with s hs
    exact h f s hs.1
  rw [he,abs_neg]
  exact (pairing hi f).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

theorem defect (p : Factors r) {R : Rows} (hj : Joint R) (hr : Valid R)
    (he : ∀ f x, (T f).1 x = pair (R x) f) (hz : Mass (p.error R) Z) :
    ‖identity - (V p).comp (identity + T)‖ ≤ Z := by
  have hb := dual_mass hr he
  have hh := hz.op (p.error_int hj hr hb) (p.error_row hj hr hb he)
  exact (norm_neg (identity - (V p).comp (identity + T))).symm.trans_le hh

end
end VortexM2.Gram
