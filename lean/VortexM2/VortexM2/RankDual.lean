import VortexM2.RankSign
import VortexM2.RankMix

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}
open Filter Topology

theorem norming (h : Integrable K phaseMeasure) :
    ∃ u : ℕ → WeightedBanach, (∀ n, ‖u n‖ ≤ 1) ∧
      Tendsto (fun n => pair K (u n)) atTop (𝓝 (∫ s, |K s| ∂phaseMeasure)) := by
  obtain ⟨g,hg,hl⟩ := dense h
  let u := signTest hg
  refine ⟨u,sign_norm hg,?_⟩
  have hd (n : ℕ) : ∀ᵐ s ∂phaseMeasure, ‖K s * (u n).1 (clampPhase s)‖ ≤ |K s| := by
    filter_upwards with s
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ((ContinuousMap.norm_coe_le_norm
      (u n).1 _).trans (sign_norm hg n))
  apply tendsto_integral_of_dominated_convergence (μ := phaseMeasure)
    (fun s => |K s|) (fun n => (pair_int h (u n)).aestronglyMeasurable) h.abs hd
  filter_upwards [hl,ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioc 0 Real.pi) measurableSet_Ioc] with s ht hs
  rw [show clampPhase s = (⟨s,hs.1.le,hs.2⟩ : PhaseInterval) from
    clampPhase_at_interval ⟨s,hs.1.le,hs.2⟩]
  exact clip_limit hs.1 ht

theorem dual_mass (hr : Valid R) (he : ∀ f x, (T f).1 x = pair (R x) f) :
    Mass R ‖T‖ := by
  intro x
  obtain ⟨u,hu,ht⟩ := norming (hr x)
  apply le_of_tendsto ht
  filter_upwards with n
  rw [← he]
  exact (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm (T (u n)).1 x).trans
    ((T.le_opNorm (u n)).trans (mul_le_of_le_one_right (norm_nonneg T) (hu n))))

#print axioms dual_mass

end
end VortexM2.Rank
