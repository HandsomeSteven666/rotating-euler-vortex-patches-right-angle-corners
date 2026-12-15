import VortexM2.RankPairs
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}
open Filter Topology

def delta (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity
theorem delta_zero : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem dense (h : Integrable K phaseMeasure) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧
      ∀ᵐ s ∂phaseMeasure, Tendsto (fun n => g n s) atTop (𝓝 (K s)) := by
  have hl := memLp_one_iff_integrable.mpr h
  have ha := fun n : ℕ => hl.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ENNReal.ofReal_pos.mpr (delta_pos n)).ne'
  choose g hg hi using ha
  have ht : TendstoInMeasure phaseMeasure (fun n => (g n : ℝ → ℝ)) atTop K := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (hi n).aestronglyMeasurable) h.aestronglyMeasurable ?_
    have he : Tendsto (fun n => ENNReal.ofReal (delta n)) atTop (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal delta_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => zero_le _) ?_
    intro n
    exact (eLpNorm_sub_comm (g n) K 1 phaseMeasure).trans_le (hg n)
  obtain ⟨φ,_,hφ⟩ := ht.exists_seq_tendsto_ae
  exact ⟨fun n => g (φ n),fun n => (g (φ n)).continuous,hφ⟩

end
end VortexM2.Rank
