import VortexM2.SubgraphLeibniz

open Set
namespace VortexM2

theorem chebEval_contDiff_one (n : ℕ) : ContDiff ℝ 1 (chebEval n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact contDiff_id
  | more n h0 h1 => exact ((contDiff_const.mul contDiff_id).mul h1).sub h0

theorem centerPolynomial_contDiff_one (c : List ℚ) : ContDiff ℝ 1 (centerPolynomial c) := by
  unfold centerPolynomial
  apply ContDiff.sum
  intro n _
  exact contDiff_const.mul ((chebEval_contDiff_one n).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem centerA_contDiff_one : ContDiff ℝ 1 centerA := by
  exact contDiff_id.mul (contDiff_const.sub (contDiff_id.div_const _))

theorem centerZ_contDiffOn : ContDiffOn ℝ 1 centerZ (Ioo (0:ℝ) Real.pi) := by
  have hArg : ContDiff ℝ 1 centerArg := by
    exact (contDiff_const.mul centerA_contDiff_one).div_const _
  have hp (x : ℝ) (hx : x∈Ioo (0:ℝ) Real.pi) : 0 < centerArg x := by
    have hA : 0 < centerA x := by
      unfold centerA
      exact mul_pos hx.1 (sub_pos.mpr ((div_lt_iff₀ (by positivity : 0<2*Real.pi)).2
        (by linarith [hx.2,Real.pi_pos])))
    unfold centerArg
    exact div_pos (mul_pos (by norm_num) hA) Real.pi_pos
  have hh : ContDiffOn ℝ 1 (fun x => 1-Real.log (centerArg x)) (Ioo (0:ℝ) Real.pi) :=
    contDiffOn_const.sub (hArg.contDiffOn.log (fun x hx => (hp x hx).ne'))
  have hden (x : ℝ) (hx : x∈Ioo (0:ℝ) Real.pi) : 1-Real.log (centerArg x) ≠ 0 := by
    have h := (centerZ_range hx.1 hx.2.le).1
    rw [show centerZ x = (1-Real.log (centerArg x))⁻¹ by simp [centerZ,hx.1.ne']] at h
    exact (inv_pos.mp h).ne'
  refine (hh.inv hden).congr ?_
  intro x hx
  simp [centerZ,hx.1.ne']

theorem initialNewtonProfile_contDiffOn : ContDiffOn ℝ 1 initialNewtonProfile (Ioo (0:ℝ) Real.pi) := by
  have hA := centerA_contDiff_one
  have hRaw : ContDiffOn ℝ 1 newCenter (Ioo (0:ℝ) Real.pi) := by
    exact hA.contDiffOn.mul (contDiffOn_const.sub (centerZ_contDiffOn.mul
      ((centerPolynomial_contDiff_one newCoefficients).comp_contDiffOn centerZ_contDiffOn)))
  refine hRaw.congr ?_
  intro y hy
  have hy' : y∈Icc (0:ℝ) Real.pi := ⟨hy.1.le,hy.2.le⟩
  change clampedCandidate newCoefficients y + extendedPerturbation
      (weightedBanachEquiv (0 : WeightedBanach)) y = newCenter y
  rw [show clampedCandidate newCoefficients y = newCenter y from
      clampedCandidate_matches newCoefficients (⟨y,hy'⟩ : PhaseInterval)]
  simp [extendedPerturbation,weightedBanachEquiv]

theorem initial_subgraph_upperLimit_hasDeriv
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : ℝ} (hs : s∈Ioo (0:ℝ) Real.pi) :
    HasDerivAt (fun x => ∫ y in (0:ℝ)..initialNewtonProfile x, f (x,y))
      ((∫ y in (0:ℝ)..initialNewtonProfile s, fderiv ℝ f (s,y) (1,0)) +
        deriv initialNewtonProfile s*f (s,initialNewtonProfile s)) s := by
  let r := min s (Real.pi-s)/2
  have hr : 0<r := div_pos (lt_min hs.1 (sub_pos.mpr hs.2)) (by norm_num)
  have hrl : r<s := by
    have h := min_le_left s (Real.pi-s)
    unfold r
    linarith [hs.1]
  have hrr : r<Real.pi-s := by
    have h := min_le_right s (Real.pi-s)
    unfold r
    linarith [hs.2]
  let clip (x : ℝ) := max (s-r) (min (s+r) x)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hdom : MapsTo clip univ (Ioo 0 Real.pi) := by
    intro x _
    change 0 < max (s-r) (min (s+r) x) ∧ max (s-r) (min (s+r) x) < Real.pi
    constructor
    · exact (by linarith : 0<s-r).trans_le (le_max_left _ _)
    · exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))
  have hdc := initialNewtonProfile_contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hGp : Continuous (deriv initialNewtonProfile ∘ clip) :=
    continuous_iff_continuousOn_univ.mpr (hdc.comp hclip.continuousOn hdom)
  have hclipid (x : ℝ) (hx : x∈Metric.ball s r) : clip x=x := by
    have hh := abs_lt.mp (by simpa only [Metric.mem_ball,Real.dist_eq] using hx)
    exact max_eq_right (by rw [min_eq_right (by linarith [hh.2])]; linarith [hh.1]) |>.trans
      (min_eq_right (by linarith [hh.2]))
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have hG := (newCenter_goodProfile 0 hzero).continuous
  have hh := subgraph_upperLimit_hasDeriv hf hG hGp hr (fun x hx => by
    have hp := hdom (mem_univ x)
    rw [hclipid x hx] at hp
    simpa only [Function.comp_apply,hclipid x hx] using initial_profile_hasDeriv hp.1 hp.2)
  simpa only [Function.comp_apply,hclipid s (Metric.mem_ball_self hr)] using hh

#print axioms initialNewtonProfile_contDiffOn
#print axioms initial_subgraph_upperLimit_hasDeriv
end VortexM2
