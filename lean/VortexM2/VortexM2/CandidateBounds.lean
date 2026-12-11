import VortexM2.Candidate

open Set Filter Topology
namespace VortexM2
noncomputable section

theorem chebEval_cos (n : ℕ) (θ : ℝ) : chebEval n (Real.cos θ) = Real.cos ((n : ℝ)*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebEval]
  | one => simp [chebEval]
  | more n h0 h1 =>
    simp only [chebEval, h0, h1]
    have ha : ((n+2 : ℕ) : ℝ)*θ = ((n+1 : ℕ) : ℝ)*θ + θ := by push_cast; ring
    have hb : (n : ℝ)*θ = ((n+1 : ℕ) : ℝ)*θ - θ := by push_cast; ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    ring

theorem chebEval_abs_le_one (n : ℕ) {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    |chebEval n x| ≤ 1 := by
  have hx := Real.cos_arccos hlo hhi
  conv_lhs => rw [← hx]
  rw [chebEval_cos]
  exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

def coeffMajorant (c : List ℚ) : ℚ := c.headD 0 + (c.tail.map abs).sum

theorem list_abs_sum (cs : List ℚ) :
    (Finset.range cs.length).sum (fun n => |cs.getD n 0|) = (cs.map abs).sum := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

theorem centerPolynomial_le_majorant (c : List ℚ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    centerPolynomial c z ≤ (coeffMajorant c : ℝ) := by
  cases c with
  | nil => simp [centerPolynomial, coeffMajorant]
  | cons a cs =>
    unfold centerPolynomial
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, chebEval, mul_one, coeffMajorant,
      List.headD_cons, List.tail_cons, Rat.cast_add]
    rw [← list_abs_sum cs, Rat.cast_sum, add_comm]
    refine add_le_add le_rfl (Finset.sum_le_sum fun n _ => ?_)
    have hT := chebEval_abs_le_one (n+1) (x := 2*z-1) (by linarith) (by linarith)
    calc
      (cs.getD n 0 : ℝ) * chebEval (n+1) (2*z-1)
          ≤ |(cs.getD n 0 : ℝ) * chebEval (n+1) (2*z-1)| := le_abs_self _
      _ ≤ |(cs.getD n 0 : ℝ)| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hT
      _ = ↑|(cs.getD n 0)| := by exact_mod_cast (rfl : |cs.getD n 0| = |cs.getD n 0|)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem oldCoeff_neg : coeffMajorant oldCoefficients < 0 := by
  norm_num [coeffMajorant, oldCoefficients, List.map, List.sum, abs_eq_max_neg, max_def]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem newCoeff_neg : coeffMajorant newCoefficients < 0 := by
  norm_num [coeffMajorant, newCoefficients, List.map, List.sum, abs_eq_max_neg, max_def]

theorem centerZ_range {d : ℝ} (hd : 0 < d) (hπ : d ≤ Real.pi) :
    0 < centerZ d ∧ centerZ d ≤ 1 := by
  have hπ0 := Real.pi_pos
  have h2π : 0 < 2 * Real.pi := by positivity
  have ha : 0 < centerA d := by
    apply mul_pos hd
    exact sub_pos.mpr ((div_lt_iff₀ h2π).mpr (by linarith))
  have harg : 0 < centerArg d := div_pos (mul_pos (by norm_num) ha) hπ0
  have harg1 : centerArg d ≤ 1 := by
    unfold centerArg centerA
    apply (div_le_iff₀ hπ0).mpr
    rw [mul_sub, mul_one, mul_sub, one_mul]
    have hmul : 2 * (d * (d / (2 * Real.pi))) = d^2 / Real.pi := by field_simp; ring
    rw [hmul]
    have hSq : 2*d-Real.pi ≤ d^2/Real.pi := (le_div_iff₀ hπ0).mpr (by nlinarith [sq_nonneg (d-Real.pi)])
    linarith
  have hlog := Real.log_nonpos harg.le harg1
  have hden : 1 ≤ 1 - Real.log (centerArg d) := by linarith
  rw [centerZ, if_neg hd.ne']
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hden⟩

theorem candidate_lower_cone (c : List ℚ) (hc : coeffMajorant c < 0)
    {d : ℝ} (hd : 0 ≤ d) (hπ : d ≤ Real.pi) : d/2 ≤ candidateProfile c d := by
  rcases eq_or_lt_of_le hd with rfl | hu
  · simp
  · obtain ⟨hz, hz1⟩ := centerZ_range hu hπ
    have hp := centerPolynomial_le_majorant c hz.le hz1
    have hc' : (coeffMajorant c : ℝ) < 0 := by exact_mod_cast hc
    have hsgn := mul_nonpos_of_nonneg_of_nonpos hz.le (hp.trans hc'.le)
    have ha : d/2 ≤ centerA d := by
      unfold centerA
      have hden : 0 < 2 * Real.pi := by positivity
      have h := (div_le_iff₀ hden).mpr (show d ≤ (1 / 2 : ℝ) * (2 * Real.pi) by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h hd]
    unfold candidateProfile
    exact ha.trans (le_mul_of_one_le_right (by linarith) (by linarith))

theorem oldCenter_lower_cone (d : PhaseInterval) : (d : ℝ)/2 ≤ oldCenter d :=
  candidate_lower_cone oldCoefficients oldCoeff_neg d.2.1 d.2.2
theorem newCenter_lower_cone (d : PhaseInterval) : (d : ℝ)/2 ≤ newCenter d :=
  candidate_lower_cone newCoefficients newCoeff_neg d.2.1 d.2.2
theorem centerArg_pos {d : ℝ} (h0 : 0 < d) (hπ : d ≤ Real.pi) :
    0 < centerArg d := by
  have hp : 0 < 2*Real.pi := by positivity
  have he : d/(2*Real.pi) < 1 := (div_lt_iff₀ hp).mpr (by linarith [Real.pi_pos])
  exact div_pos (mul_pos (by norm_num) (mul_pos h0 (sub_pos.mpr he))) Real.pi_pos

theorem centerArg_comp_square (d : ℝ) : 1 - centerArg d = (1-d/Real.pi)^2 := by
  unfold centerArg centerA
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Exact radial multiplier used by the displacement certificate for m=2. -/
theorem displacement_radial_weight {d : ℝ} (hd : 0 < d) (hπ : d ≤ Real.pi) :
    1 - d/(2*Real.pi) = (1 + Real.sqrt (1-Real.exp (1-(centerZ d)⁻¹)))/2 := by
  have he : Real.exp (1-(centerZ d)⁻¹) = centerArg d := by
    rw [centerZ, if_neg hd.ne', inv_inv, sub_sub_cancel, Real.exp_log (centerArg_pos hd hπ)]
  have hnon : 0 ≤ 1-d/Real.pi :=
    sub_nonneg.mpr ((div_le_iff₀ Real.pi_pos).mpr (by simpa using hπ))
  rw [he, centerArg_comp_square, Real.sqrt_sq_eq_abs, abs_of_nonneg hnon]
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

theorem candidate_continuous_on (c : List ℚ) : ContinuousOn (candidateProfile c) (Icc 0 Real.pi) := by
  intro d hd
  by_cases h : d = 0
  · subst d
    exact (candidate_right_derivative c).continuousWithinAt.mono fun _ ht => ht.1
  · have hd' : 0 < d := lt_of_le_of_ne hd.1 (Ne.symm h)
    have ha : Continuous centerA :=
      continuous_id.mul (continuous_const.sub (continuous_id.div_const _))
    have harg : Continuous centerArg := (continuous_const.mul ha).div_const _
    have hlog := harg.continuousAt.log (centerArg_pos hd' hd.2).ne'
    have hh : (1 - Real.log (centerArg d)) ≠ 0 := by
      have hp := (centerZ_range hd' hd.2).1
      rw [centerZ, if_neg h] at hp
      exact (inv_pos.mp hp).ne'
    have hz0 : ContinuousAt (fun y => (1 - Real.log (centerArg y))⁻¹) d :=
      (continuousAt_const.sub hlog).inv₀ hh
    have hEv : centerZ =ᶠ[𝓝 d] fun y => (1 - Real.log (centerArg y))⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show d ∈ ({0} : Set ℝ)ᶜ from h)] with y hy
      have hy0 : y ≠ 0 := hy
      simp [centerZ, hy0]
    have hz : ContinuousAt centerZ d := hz0.congr hEv.symm
    exact (ha.continuousAt.mul (continuousAt_const.sub
      (hz.mul ((centerPolynomial_continuous c).continuousAt.comp hz)))).continuousWithinAt

def clampedCandidate (c : List ℚ) (d : ℝ) : ℝ := candidateProfile c (clampPhase d)

theorem clampedCandidate_continuous (c : List ℚ) : Continuous (clampedCandidate c) :=
  (candidate_continuous_on c).restrict.comp clampPhase_continuous

theorem clampedCandidate_matches (c : List ℚ) (d : PhaseInterval) :
    clampedCandidate c d = candidateProfile c d := by
  rw [clampedCandidate, clampPhase_at_interval]

@[simp] theorem clampedCandidate_at_zero (c : List ℚ) : clampedCandidate c 0 = 0 := by
  rw [clampedCandidate, clampPhase_zero]
  exact candidate_zero c

theorem clampedCandidate_right_derivative (c : List ℚ) :
    HasDerivWithinAt (clampedCandidate c) 1 (Ici 0) 0 := by
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext d
    simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun hd => ⟨hd.le, ne_of_gt hd⟩⟩
  have hraw := (hasDerivWithinAt_iff_tendsto_slope.mp (candidate_right_derivative c))
  rw [hset] at hraw
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  apply hraw.congr'
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t < Real.pi :=
    continuousAt_id.eventually_lt continuousAt_const Real.pi_pos
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d ht hpos
  have hd : d ∈ Icc (0 : ℝ) Real.pi := ⟨(show 0 < d from hpos).le, ht.le⟩
  rw [slope_def_field, slope_def_field, candidate_zero, clampedCandidate_at_zero]
  rw [show clampedCandidate c d = candidateProfile c d from
    clampedCandidate_matches c (⟨d, hd⟩ : PhaseInterval)]

theorem clamped_new_center_margin (h : WeightedGraph) (hr : ‖h.1‖ ≤ 1/200000000) :
    trialProfile (clampedCandidate newCoefficients) h 0 = 0 ∧
    HasDerivWithinAt (trialProfile (clampedCandidate newCoefficients) h) 1 (Ici 0) 0 ∧
    ∀ t, 0 < t → t ≤ Real.pi → 0 < trialProfile (clampedCandidate newCoefficients) h t := by
  refine ⟨by simp [trialProfile_endpoint],
    trialProfile_endpoint_deriv (clampedCandidate_right_derivative newCoefficients) h, ?_⟩
  apply trialProfile_pos_of_cone h hr (κ := (1 / 2 : ℝ)) (by norm_num)
  intro d
  rw [clampedCandidate_matches]
  simpa [newCenter, div_eq_mul_inv, mul_comm] using newCenter_lower_cone d

end
end VortexM2
#print axioms VortexM2.oldCenter_lower_cone
#print axioms VortexM2.newCenter_lower_cone

#print axioms VortexM2.displacement_radial_weight
#print axioms VortexM2.clampedCandidate_continuous

#print axioms VortexM2.clamped_new_center_margin
