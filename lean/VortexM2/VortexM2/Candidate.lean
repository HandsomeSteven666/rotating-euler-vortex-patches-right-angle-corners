import VortexM2.WeightedGraph
import VortexM2.CandidateData
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Filter Topology
namespace VortexM2
noncomputable section

def chebEval : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | n+2, z => 2*z*chebEval (n+1) z-chebEval n z

theorem chebEval_continuous (n : ℕ) : Continuous (chebEval n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n h0 h1 =>
    exact ((continuous_const.mul continuous_id).mul h1).sub h0

def centerPolynomial (c : List ℚ) (z : ℝ) : ℝ :=
  (Finset.range c.length).sum fun n => (c.getD n 0 : ℝ) * chebEval n (2*z-1)

theorem centerPolynomial_continuous (c : List ℚ) : Continuous (centerPolynomial c) := by
  unfold centerPolynomial
  exact continuous_finset_sum _ fun n _ =>
    continuous_const.mul ((chebEval_continuous n).comp ((continuous_const.mul continuous_id).sub continuous_const))

def centerA (d : ℝ) : ℝ := d*(1-d/(2*Real.pi))
def centerArg (d : ℝ) : ℝ := 2*centerA d/Real.pi
def centerZ (d : ℝ) : ℝ :=
  if d = 0 then 0 else (1-Real.log (centerArg d))⁻¹
def candidateProfile (c : List ℚ) (d : ℝ) : ℝ :=
  centerA d * (1-centerZ d*centerPolynomial c (centerZ d))
def oldCenter : ℝ → ℝ := candidateProfile oldCoefficients
def newCenter : ℝ → ℝ := candidateProfile newCoefficients

@[simp] theorem candidate_zero (c : List ℚ) : candidateProfile c 0 = 0 := by
  simp [candidateProfile, centerA]

theorem centerZ_tendsto_right : Tendsto centerZ (𝓝[>] 0) (𝓝 0) := by
  have ha : Continuous centerArg :=
    (continuous_const.mul (continuous_id.mul (continuous_const.sub (continuous_id.div_const _)))).div_const _
  have hlim : Tendsto centerArg (𝓝 0) (𝓝 0) := by
    have hc : centerArg 0 = 0 := by simp [centerArg, centerA]
    simpa only [hc] using (ha.continuousAt (x := (0 : ℝ))).tendsto
  have hsmall : ∀ᶠ d : ℝ in 𝓝 0, d < Real.pi :=
    continuousAt_id.eventually_lt continuousAt_const Real.pi_pos
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, centerArg d ∈ Ioi 0 := by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hd hp
    have hdpos : 0 < d := hp
    have hden : 0 < 2 * Real.pi := by positivity
    have hh : d / (2*Real.pi) < 1 := (div_lt_iff₀ hden).mpr (by linarith [Real.pi_pos])
    exact div_pos (mul_pos (by norm_num) (mul_pos hdpos (sub_pos.mpr hh))) Real.pi_pos
  have ha' : Tendsto centerArg (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.mono_left nhdsWithin_le_nhds, hp⟩
  have hg := Real.tendsto_log_nhdsGT_zero.comp ha'
  have hneg := tendsto_neg_atBot_atTop.comp hg
  have hadd := tendsto_atTop_add_const_left _ (1 : ℝ) hneg
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hadd
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hn : d ≠ 0 := ne_of_gt (show 0 < d from hd)
  simp [Function.comp_def, centerZ, hn, sub_eq_add_neg]

theorem candidate_right_derivative (c : List ℚ) :
    HasDerivWithinAt (candidateProfile c) 1 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext d
    simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun hd => ⟨hd.le, ne_of_gt hd⟩⟩
  rw [hset]
  have ha : Tendsto (fun d : ℝ => 1-d/(2*Real.pi)) (𝓝[>] 0) (𝓝 1) := by
    have ha' : Continuous (fun d : ℝ => 1-d/(2*Real.pi)) :=
      continuous_const.sub (continuous_id.div_const _)
    have hlim := (ha'.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using hlim
  have hP := ((centerPolynomial_continuous c).continuousAt (x := (0 : ℝ))).tendsto.comp centerZ_tendsto_right
  have hp := centerZ_tendsto_right.mul hP
  have hp0 : Tendsto (fun d => centerZ d * centerPolynomial c (centerZ d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using hp
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have hh := ha.mul (hc.sub hp0)
  have hg : Tendsto (fun d => (1-d/(2*Real.pi))*(1-centerZ d*centerPolynomial c (centerZ d))) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using hh
  refine hg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hn : d ≠ 0 := ne_of_gt (show 0 < d from hd)
  rw [slope_def_field, candidate_zero, sub_zero, sub_zero, candidateProfile, centerA]
  field_simp
  ring
end
end VortexM2
#print axioms VortexM2.candidate_right_derivative
