import VortexM2.PositiveMonotoneFactor
import Mathlib.Data.List.GetD

namespace VortexM2
open QPoly Set Filter
open scoped Topology BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def monoTailWeight (n : ℕ) : ℚ :=
  |newCoefficients.getD (16+n) 0| * (2+2*((16+n:ℕ):ℚ)^2)

theorem monoTail_total_small :
    ((List.range 80).map monoTailWeight).sum ≤ (1/5:ℚ) := by decide +kernel

theorem shortCoeffs_getD (n : ℕ) (hn : n < 16) :
    shortMonoCoeffs.getD n 0 = newCoefficients.getD n 0 := by
  have h₁ : n < shortMonoCoeffs.length := by
    change n < 16
    exact hn
  have h₂ : n < newCoefficients.length := by
    change n < 96
    omega
  rw [List.getD_eq_getElem _ _ h₁,List.getD_eq_getElem _ _ h₂]
  exact List.getElem_take

theorem monoExpr_new_lower {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (3/10:ℝ) ≤ monoExpr newCoefficients z := by
  have hShort := short_mono_min hz0.le hz1.le
  rw [short_mono_factor_eq] at hShort
  have hC : (Finset.range 16).sum (fun n => (newCoefficients.getD n 0 : ℝ)*monoTerm n z) =
      (Finset.range 16).sum (fun n => (shortMonoCoeffs.getD n 0 : ℝ)*monoTerm n z) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [shortCoeffs_getD n (Finset.mem_range.mp hn)]
  have hTailS : (Finset.range 80).sum (fun n => (newCoefficients.getD (16+n) 0 : ℝ)*monoTerm (16+n) z)
      ≤ (1/5:ℝ) := by
    have hr : (List.range 80).toFinset = Finset.range 80 := by ext n; simp
    have hSum : (Finset.range 80).sum (fun n => (monoTailWeight n : ℝ)) ≤ (1/5:ℝ) := by
      have H : (((List.range 80).map monoTailWeight).sum : ℝ) ≤ (1/5:ℝ) := by
        have hh : ((((List.range 80).map monoTailWeight).sum : ℚ) : ℝ) ≤ ((1/5:ℚ):ℝ) :=
          Rat.cast_le.mpr monoTail_total_small
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hh
      simp only [Rat.cast_list_sum,List.map_map,Function.comp_apply] at H
      rw [← List.sum_toFinset _ List.nodup_range,hr] at H
      exact H
    refine le_trans (Finset.sum_le_sum ?_) hSum
    intro n _
    unfold monoTailWeight
    push_cast
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add,Nat.cast_ofNat] using monoTerm_bound (16+n) hz0 hz1) (abs_nonneg _)
  unfold monoExpr at hShort ⊢
  change (1/2:ℝ) ≤ 1-(Finset.range 16).sum (fun n => (shortMonoCoeffs.getD n 0:ℝ)*monoTerm n z) at hShort
  change (3/10:ℝ) ≤ 1-(Finset.range (16+80)).sum (fun n => (newCoefficients.getD n 0:ℝ)*monoTerm n z)
  rw [Finset.sum_range_add,hC]
  linarith

theorem centerZ_lt_one_interior {d : ℝ} (hd : 0 < d) (hπ : d < Real.pi) : centerZ d < 1 := by
  have hAp : 0 < centerA d := by
    unfold centerA
    exact mul_pos hd (sub_pos.mpr ((div_lt_iff₀ (by positivity : 0<2*Real.pi)).2 (by linarith [Real.pi_pos])))
  have hArgp : 0 < centerArg d := by unfold centerArg; positivity
  have hArglt : centerArg d < 1 := by
    have hEq : centerArg d = 1-(1-d/Real.pi)^2 := by
      unfold centerArg centerA
      field_simp [Real.pi_ne_zero]
      ring
    rw [hEq]
    exact sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr ((div_lt_iff₀ Real.pi_pos).2 (by simpa using hπ))))
  have hl := Real.log_neg hArgp hArglt
  simp only [centerZ,hd.ne',if_false]
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem initial_profile_deriv_nonneg {d : ℝ} (hd : 0<d) (hπ : d<Real.pi) :
    0 ≤ deriv initialNewtonProfile d := by
  let z := centerZ d
  have hz0 : 0<z := (centerZ_range hd hπ.le).1
  have hz1 : z<1 := centerZ_lt_one_interior hd hπ
  have hEq : initialNewtonProfile =ᶠ[𝓝 d] newCenter := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hd,hπ⟩] with y hy
    have hd' : y∈Icc (0:ℝ) Real.pi := ⟨hy.1.le,hy.2.le⟩
    change clampedCandidate newCoefficients y + extendedPerturbation
      (weightedBanachEquiv (0:WeightedBanach)) y = newCenter y
    rw [show clampedCandidate newCoefficients y = newCenter y from
      clampedCandidate_matches newCoefficients (⟨y,hd'⟩ : PhaseInterval)]
    simp [extendedPerturbation,weightedBanachEquiv]
  have h := candidateProfile_deriv_of_polynomial hd hπ.le
    (centerPolynomial_hasDerivAt newCoefficients z)
  change HasDerivAt newCenter _ d at h
  have h' := h.congr_of_eventuallyEq hEq
  rw [h'.deriv]
  have hP := (centerPolynomial_hasDerivAt newCoefficients z).deriv
  rw [← hP,← monoExpr_eq]
  exact mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ Real.pi_pos).2 (by simpa using hπ.le)))
    ((by norm_num : (0:ℝ)≤3/10).trans (monoExpr_new_lower hz0 hz1))

#print axioms monoExpr_new_lower
#print axioms initial_profile_deriv_nonneg
end VortexM2
