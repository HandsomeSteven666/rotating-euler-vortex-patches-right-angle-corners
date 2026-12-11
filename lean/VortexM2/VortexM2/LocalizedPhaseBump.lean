import VortexM2.DerivativeLowerBound
import VortexM2.DiagonalOperator

namespace VortexM2
open Filter
open scoped Topology

noncomputable def phaseBump (d : PhaseInterval) (r : ℝ) (hr : 0 < r)
    (hc : r ≤ dist zeroPhase d) : WeightedBanach :=
  ⟨⟨fun t => max 0 (1 - dist t d / r),
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const |>.div_const _))⟩, by
      change max 0 (1 - dist zeroPhase d / r) = 0
      exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).2 (by simpa using hc)))⟩

theorem phaseBump_at (d : PhaseInterval) (r : ℝ) (hr : 0 < r)
    (hc : r ≤ dist zeroPhase d) : (phaseBump d r hr hc).1 d = 1 := by
  change max 0 (1 - dist d d / r) = 1
  simp

theorem phaseBump_outside (d t : PhaseInterval) (r : ℝ) (hr : 0 < r)
    (hc : r ≤ dist zeroPhase d) (ht : r ≤ dist t d) : (phaseBump d r hr hc).1 t = 0 := by
  change max 0 (1 - dist t d / r) = 0
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).2 (by simpa using ht)))

theorem phaseBump_norm (d : PhaseInterval) (r : ℝ) (hr : 0 < r)
    (hc : r ≤ dist zeroPhase d) : ‖phaseBump d r hr hc‖ = 1 := by
  let b := phaseBump d r hr hc
  apply le_antisymm
  · change ‖b.1‖ ≤ 1
    apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1)).2
    intro t
    change |max 0 (1 - dist t d / r)| ≤ 1
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (sub_le_self _ (div_nonneg dist_nonneg hr.le))
  · have h := ContinuousMap.norm_coe_le_norm b.1 d
    simpa only [b,phaseBump_at,Real.norm_eq_abs,abs_one] using h

#print axioms phaseBump_norm
end VortexM2

namespace VortexM2
open Filter
open scoped Topology

noncomputable def phaseRadius (d : PhaseInterval) (n : ℕ) : ℝ :=
  dist zeroPhase d * (((n : ℝ) + 1)⁻¹)

theorem phaseRadius_pos {d : PhaseInterval} (hd : d ≠ zeroPhase) (n : ℕ) :
    0 < phaseRadius d n :=
  mul_pos (dist_pos.mpr (Ne.symm hd)) (by positivity)

theorem phaseRadius_le (d : PhaseInterval) (n : ℕ) : phaseRadius d n ≤ dist zeroPhase d := by
  unfold phaseRadius
  exact mul_le_of_le_one_right dist_nonneg (inv_le_one_of_one_le₀ (by have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith))

theorem phaseRadius_tendsto (d : PhaseInterval) :
    Tendsto (phaseRadius d) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    by simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [phaseRadius,mul_zero] using h.const_mul (dist zeroPhase d)

noncomputable def phaseBumpSeq (d : PhaseInterval) (hd : d ≠ zeroPhase) (n : ℕ) :
    WeightedBanach := phaseBump d (phaseRadius d n) (phaseRadius_pos hd n) (phaseRadius_le d n)

theorem phaseBumpSeq_norm (d : PhaseInterval) (hd : d ≠ zeroPhase) (n : ℕ) :
    ‖phaseBumpSeq d hd n‖ = 1 := phaseBump_norm .. 

theorem phaseBumpSeq_eventually_zero (d t : PhaseInterval) (hd : d ≠ zeroPhase) (ht : t ≠ d) :
    ∀ᶠ n in atTop, (phaseBumpSeq d hd n).1 t = 0 := by
  filter_upwards [(phaseRadius_tendsto d).eventually_lt_const (dist_pos.mpr ht)] with n hn
  exact phaseBump_outside d t _ (phaseRadius_pos hd n) (phaseRadius_le d n) hn.le

theorem weightedMultiply_phaseBumpSeq_tendsto (m : C(PhaseInterval,ℝ)) (d : PhaseInterval)
    (hd : d ≠ zeroPhase) (hm : m d = 0) :
    Tendsto (fun n => weightedMultiply m (phaseBumpSeq d hd n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hδm⟩ := Metric.continuousAt_iff.mp m.continuous.continuousAt (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((phaseRadius_tendsto d).eventually_lt_const hδ)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_zero_right]
  change ‖(weightedMultiply m (phaseBumpSeq d hd n)).1‖ < ε
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro t
  rw [weightedMultiply_apply]
  by_cases ht : phaseRadius d n ≤ dist t d
  · rw [show (phaseBumpSeq d hd n).1 t = 0 from
      phaseBump_outside d t _ (phaseRadius_pos hd n) (phaseRadius_le d n) ht,mul_zero,norm_zero]
    exact (half_pos hε).le
  · have htδ : dist t d < δ := (lt_of_not_ge ht).trans (hN n hn)
    have hmt := hδm htδ
    rw [hm,dist_zero_right] at hmt
    have hbt := ContinuousMap.norm_coe_le_norm (phaseBumpSeq d hd n).1 t
    change ‖(phaseBumpSeq d hd n).1 t‖ ≤ ‖phaseBumpSeq d hd n‖ at hbt
    rw [phaseBumpSeq_norm] at hbt
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hbt).trans hmt.le

#print axioms phaseBumpSeq_eventually_zero
#print axioms weightedMultiply_phaseBumpSeq_tendsto
end VortexM2
