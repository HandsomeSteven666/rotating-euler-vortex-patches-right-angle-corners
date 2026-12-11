import VortexM2.PhaseUniformRows
import VortexM2.DerivativeProfileContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace VortexM2
open Filter Set MeasureTheory
open scoped Topology

theorem source_apply_phaseBumpSeq_pointwise (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (c d : PhaseInterval) (hc : c ≠ zeroPhase) :
    Tendsto (fun n => (newCenter_sourceGraphOperator x hx (phaseBumpSeq c hc n)).1 d)
      atTop (𝓝 0) := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have g := newCenter_goodProfile x hx
  simp_rw [newCenter_sourceGraphOperator_apply]
  change Tendsto (fun n => continuousSourceRow G (sourceDirection (phaseBumpSeq c hc n)) d) atTop (𝓝 0)
  by_cases hd : (d:ℝ) = 0
  · simpa only [continuousSourceRow,hd,if_true] using tendsto_const_nhds
  have hdp : 0 < (d:ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hd)
  let K := fun s : ℝ => Real.exp (-(G s))*kernelCorrected d (G d) s (G s)
  let H := fun n => sourceDirection (phaseBumpSeq c hc n)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 Real.pi)
  have hKi : Integrable (fun s => |s * K s|) μ := by
    have hh := source_tangent_intervalIntegrable g.continuous.measurable (H:=fun s : ℝ => s)
      measurable_id d.2 (g.nonneg d ⟨hdp,d.2.2⟩) (by norm_num : (0:ℝ) ≤ 1) g.nonneg g.cap g.cone
      (fun s hs => by rw [abs_of_nonneg hs.1.le,one_mul])
    exact hh.abs.1
  have hnI (n : ℕ) : Integrable (fun s => H n s * K s) μ := by
    have hm : Measurable (H n) :=
      (extendedPerturbation_continuous (weightedBanachEquiv (phaseBumpSeq c hc n))).measurable
    refine (source_tangent_intervalIntegrable g.continuous.measurable hm d.2
      (g.nonneg d ⟨hdp,d.2.2⟩) (by norm_num : (0:ℝ) ≤ 1) g.nonneg g.cap g.cone ?_).1
    intro s hs
    have hh := extendedPerturbation_abs_le (weightedBanachEquiv (phaseBumpSeq c hc n)) hs.1.le
    change |H n s| ≤ ‖phaseBumpSeq c hc n‖ * s at hh
    simpa only [phaseBumpSeq_norm,one_mul] using hh
  have hL : Tendsto (fun n => ∫ s, H n s * K s ∂μ) atTop (𝓝 0) := by
    have hne : ∀ᵐ s ∂μ, s ≠ (c : ℝ) := ae_restrict_of_ae (by
      rw [ae_iff]; simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton (c:ℝ))
    have hmem : ∀ᵐ s ∂μ, s ∈ Ioc (0:ℝ) Real.pi := ae_restrict_mem measurableSet_Ioc
    have ht := tendsto_integral_of_dominated_convergence (μ:=μ) (fun s => |s*K s|)
      (fun n => (hnI n).aestronglyMeasurable) hKi ?_ (f:=fun _ => (0:ℝ)) ?_
    · simpa only [integral_zero] using ht
    · intro n
      filter_upwards [hmem] with s hs
      have hb : |H n s| ≤ s := by
        have hh := extendedPerturbation_abs_le (weightedBanachEquiv (phaseBumpSeq c hc n)) hs.1.le
        change |H n s| ≤ ‖phaseBumpSeq c hc n‖ * s at hh
        simpa only [phaseBumpSeq_norm,one_mul] using hh
      rw [Real.norm_eq_abs]
      calc
        |H n s * K s| = |H n s| * |K s| := abs_mul _ _
        _ ≤ s * |K s| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ = |s * K s| := by rw [abs_mul s (K s), abs_of_nonneg hs.1.le]
    · filter_upwards [hmem,hne] with s hs hsne
      have hcs : clampPhase s = (⟨s,hs.1.le,hs.2⟩ : PhaseInterval) :=
        clampPhase_at_interval ⟨s,hs.1.le,hs.2⟩
      have hsc : clampPhase s ≠ c := by
        rw [hcs]; exact fun h => hsne (congrArg Subtype.val h)
      apply tendsto_const_nhds.congr'
      filter_upwards [phaseBumpSeq_eventually_zero c (clampPhase s) hc hsc] with n hn
      change 0 = (s * (phaseBumpSeq c hc n).1 (clampPhase s)) * K s
      rw [hn,mul_zero,zero_mul]
  simp only [continuousSourceRow,if_neg hd,sourceDerivativeRow,intervalIntegral.integral_of_le Real.pi_pos.le]
  simpa only [μ,H,K,mul_zero] using hL.const_mul (1/(4*Real.pi*(d:ℝ)^2*endpointWeight d))

#print axioms source_apply_phaseBumpSeq_pointwise
end VortexM2
