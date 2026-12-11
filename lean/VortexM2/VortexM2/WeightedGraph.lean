import VortexM2.Geometry
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter Topology
namespace VortexM2
noncomputable section

/-- The true half-cell domain from (2.2). -/
abbrev PhaseInterval := Set.Icc (0 : ℝ) Real.pi

def zeroPhase : PhaseInterval := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩

/-- The continuous quotient h=ψ/d, constrained to vanish at d=0. -/
def weightedGraphSet : Set C(PhaseInterval, ℝ) := {h | h zeroPhase = 0}
abbrev WeightedGraph := ↥weightedGraphSet

theorem weightedGraph_closed : IsClosed weightedGraphSet :=
  isClosed_eq (continuous_eval_const zeroPhase) continuous_const

instance : CompleteSpace WeightedGraph := weightedGraph_closed.isComplete.completeSpace_coe

/-- Recover the actual perturbation in the manuscript's weighted norm. -/
def perturbation (h : WeightedGraph) (d : PhaseInterval) : ℝ := (d : ℝ) * h.1 d

theorem perturbation_continuous (h : WeightedGraph) :
    Continuous (perturbation h) := continuous_subtype_val.mul h.1.continuous

theorem perturbation_at_zero (h : WeightedGraph) : perturbation h zeroPhase = 0 := by
  simp [perturbation, zeroPhase]

theorem perturbation_quotient (h : WeightedGraph) (d : PhaseInterval) (hd : 0 < (d : ℝ)) :
    perturbation h d / (d : ℝ) = h.1 d := by
  unfold perturbation
  exact mul_div_cancel_left₀ _ (ne_of_gt hd)

theorem weighted_bound_iff (h : WeightedGraph) {M : ℝ} (hM : 0 ≤ M) :
    ‖h.1‖ ≤ M ↔ ∀ d : PhaseInterval, 0 < (d : ℝ) →
      |perturbation h d| / (d : ℝ) ≤ M := by
  rw [ContinuousMap.norm_le h.1 hM]
  constructor
  · intro hbound d hd
    rw [← abs_of_pos hd, ← abs_div, perturbation_quotient h d hd]
    simpa only [Real.norm_eq_abs] using hbound d
  · intro hbound d
    by_cases hd : 0 < (d : ℝ)
    · have hq := hbound d hd
      rw [← abs_of_pos hd, ← abs_div, perturbation_quotient h d hd] at hq
      simpa only [Real.norm_eq_abs] using hq
    · have he : d = zeroPhase := Subtype.ext (le_antisymm (le_of_not_gt hd) d.2.1)
      subst d
      have hh : h.1 zeroPhase = 0 := h.2
      simpa [hh] using hM

theorem quotient_tendsto_zero (h : WeightedGraph) :
    Tendsto (fun d : PhaseInterval => perturbation h d / (d : ℝ)) (𝓝 zeroPhase) (𝓝 0) := by
  have hq : ∀ d : PhaseInterval, perturbation h d / (d : ℝ) = h.1 d := by
    intro d
    by_cases hd : 0 < (d : ℝ)
    · exact perturbation_quotient h d hd
    · have he : d = zeroPhase := Subtype.ext (le_antisymm (le_of_not_gt hd) d.2.1)
      subst d
      have hh : h.1 zeroPhase = 0 := h.2
      rw [perturbation_at_zero, zero_div, hh]
  simp only [hq]
  have hh : h.1 zeroPhase = 0 := h.2
  have hf : Tendsto (fun d : PhaseInterval => h.1 d) (𝓝 zeroPhase) (𝓝 (h.1 zeroPhase)) := h.1.continuous.continuousAt.tendsto
  simpa only [hh] using hf

def clampPhase (t : ℝ) : PhaseInterval :=
  ⟨max 0 (min Real.pi t), le_max_left _ _, max_le Real.pi_pos.le (min_le_left _ _)⟩

theorem clampPhase_continuous : Continuous clampPhase :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clampPhase_zero : clampPhase 0 = zeroPhase := by
  apply Subtype.ext
  simp [clampPhase, zeroPhase, min_eq_right Real.pi_pos.le]

theorem clampPhase_at_interval (d : PhaseInterval) : clampPhase (d : ℝ) = d := by
  apply Subtype.ext
  change max 0 (min Real.pi (d : ℝ)) = d.val
  rw [min_eq_right d.2.2, max_eq_right d.2.1]

def extendedPerturbation (h : WeightedGraph) (t : ℝ) : ℝ := t * h.1 (clampPhase t)

theorem extended_matches (h : WeightedGraph) (d : PhaseInterval) :
    extendedPerturbation h d = perturbation h d := by
  simp only [extendedPerturbation, clampPhase_at_interval, perturbation]

theorem extended_zero_deriv (h : WeightedGraph) : HasDerivAt (extendedPerturbation h) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hg : Continuous (fun t : ℝ => h.1 (clampPhase t)) :=
    h.1.continuous.comp clampPhase_continuous
  have hhz : h.1 zeroPhase = 0 := h.2
  have hlim : Tendsto (fun t : ℝ => h.1 (clampPhase t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hlim' : Tendsto (fun t : ℝ => h.1 (clampPhase t)) (𝓝 0) (𝓝 (h.1 (clampPhase 0))) :=
      hg.continuousAt.tendsto
    simpa only [clampPhase_zero, hhz] using hlim'
  have heq : slope (extendedPerturbation h) 0 =ᶠ[𝓝[≠] 0] fun t => h.1 (clampPhase t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rw [slope_def_field, extendedPerturbation, extendedPerturbation, zero_mul, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ hn]
  exact (hlim.mono_left nhdsWithin_le_nhds).congr' heq.symm

def trialProfile (G0 : ℝ → ℝ) (h : WeightedGraph) (d : ℝ) : ℝ :=
  G0 d + extendedPerturbation h d

theorem trialProfile_endpoint_deriv {G0 : ℝ → ℝ} {g : ℝ}
    (h0 : HasDerivWithinAt G0 g (Ici 0) 0) (h : WeightedGraph) :
    HasDerivWithinAt (trialProfile G0 h) g (Ici 0) 0 := by
  simpa [trialProfile] using h0.add (extended_zero_deriv h).hasDerivWithinAt

theorem trialProfile_endpoint {G0 : ℝ → ℝ} (h : WeightedGraph) :
    trialProfile G0 h 0 = G0 0 := by simp [trialProfile, extendedPerturbation]

theorem trialProfile_pos_of_cone {G0 : ℝ → ℝ} (h : WeightedGraph) {κ r : ℝ}
    (hr : ‖h.1‖ ≤ r) (hκ : r < κ)
    (hc : ∀ d : PhaseInterval, κ*(d : ℝ) ≤ G0 d) :
    ∀ t : ℝ, 0 < t → t ≤ Real.pi → 0 < trialProfile G0 h t := by
  intro t ht hπ
  let d : PhaseInterval := ⟨t, ht.le, hπ⟩
  have hh : |h.1 d| ≤ r := by
    simpa only [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm h.1 d).trans hr
  have hc' : κ*t ≤ G0 t := hc d
  have hlow : -r ≤ h.1 d := (abs_le.mp hh).1
  have hmul := mul_le_mul_of_nonneg_left hlow ht.le
  have hgap := mul_pos (sub_pos.mpr hκ) ht
  have hcl : clampPhase t = d := clampPhase_at_interval d
  unfold trialProfile extendedPerturbation
  rw [hcl]
  nlinarith [hmul, hgap, hc']

end
end VortexM2
#print axioms VortexM2.weightedGraph_closed
#print axioms VortexM2.instCompleteSpaceWeightedGraph
#print axioms VortexM2.weighted_bound_iff
#print axioms VortexM2.quotient_tendsto_zero

#print axioms VortexM2.trialProfile_endpoint_deriv

#print axioms VortexM2.trialProfile_pos_of_cone
