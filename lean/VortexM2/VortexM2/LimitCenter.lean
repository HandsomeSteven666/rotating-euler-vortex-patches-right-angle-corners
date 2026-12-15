import VortexM2.SpanBand
import VortexM2.NormalizedDirectional
import VortexM2.ActualResidualTraceBridge

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

structure Zone (d : ℝ) : Prop where
  phase : d ∈ Ioc 0 Real.pi
  large : 10^7 ≤ endpointWeight d

theorem Zone.pos (h : Zone d) : 0 < endpointWeight d := by linarith only [h.large]
theorem Zone.prod (h : Zone d) : d*endpointWeight d ≤ Real.pi := by
  have hp := h.phase.1
  have he := Real.log_le_sub_one_of_pos (div_pos Real.pi_pos hp)
  rw [endpointWeight]
  linarith only [mul_le_mul_of_nonneg_left he hp.le,mul_div_cancel₀ Real.pi hp.ne']

theorem Zone.tiny (h : Zone d) : d ≤ 1/1000000 := by
  linarith only [mul_le_mul_of_nonneg_left h.large h.phase.1.le,h.prod,Real.pi_lt_four]

theorem Zone.zprod (h : Zone d) : centerZ d * endpointWeight d ≤ 2 := by
  have hp := h.phase.1
  have hx := Real.log_le_log (Wall.arg h.phase).1
    (show centerArg d ≤ 2*d/Real.pi by
      rw [centerArg];exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Wall.qrange (Ioc_subset_Icc_self h.phase)).2 two_pos.le)
        Real.pi_pos.le)
  rw [Real.log_div (by positivity) Real.pi_pos.ne',Real.log_mul two_pos.ne' hp.ne'] at hx
  have hl := h.large
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' hp.ne'] at hl
  rw [centerZ,if_neg hp.ne',inv_mul_le_iff₀
    (show 0 < 1-Real.log (centerArg d) by linarith only [hl,hx,Real.log_two_lt_d9]),
    endpointWeight,Real.log_div Real.pi_pos.ne' hp.ne']
  linarith only [hl,hx,Real.log_two_lt_d9]

structure CloseToRay (d t : ℝ) : Prop extends Zone d where
  error : |t-d| * endpointWeight d ≤ 7*d

theorem CloseToRay.target (h : CloseToRay d t) : Target d t := by
  have hp := h.phase.1
  have he := (mul_le_mul_of_nonneg_left h.large (abs_nonneg (t-d))).trans h.error
  exact ⟨⟨hp,h.tiny⟩,by linarith only [he,neg_abs_le (t-d),hp],
    by linarith only [he,le_abs_self (t-d),hp]⟩

theorem center {c : List ℚ} (hc : (c.map abs).sum ≤ 3) (h : Zone d) :
    CloseToRay d (candidateProfile c d) := by
  have hp := h.phase.1
  have ha := Wall.qrange (Ioc_subset_Icc_self h.phase)
  have hx := (half_pos hp).le.trans ha.1
  have hz := centerZ_range hp h.phase.2
  have hh := weighted_abs_tail c 0 hz.1.le hz.2
  rw [QPoly.eval_weightedCheb] at hh
  simp only [zero_add,centerPolynomial] at hh
  have ht : |centerPolynomial c (centerZ d)| ≤ 3 := hh.trans (by exact_mod_cast hc)
  have hc' : (d-centerA d)*endpointWeight d ≤ d/2 := by
    rw [centerA]
    have hd : d/(2*Real.pi)*endpointWeight d ≤ 1/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [h.prod]
    linarith only [mul_le_mul_of_nonneg_left hd hp.le]
  have hv : centerA d * centerZ d * |centerPolynomial c (centerZ d)| * endpointWeight d ≤ d*2*3 := by
    have hu := mul_le_mul ha.2 h.zprod (mul_nonneg hz.1.le h.pos.le) hp.le
    linarith only [mul_le_mul hu ht (abs_nonneg _) (by positivity)]
  refine ⟨h,?_⟩
  rw [candidateProfile,show centerA d*(1-centerZ d*centerPolynomial c (centerZ d))-d =
    (centerA d-d) - centerA d*centerZ d*centerPolynomial c (centerZ d) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) h.pos.le).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr ha.2),abs_mul,
    abs_of_nonneg (mul_nonneg hx hz.1.le)]
  linarith only [hc',hv,hp]

theorem ray2 (h : Zone d) : CloseToRay d (initialNewtonProfile d) := by
  have he : initialNewtonProfile d = candidateProfile newCoefficients d := by
    change clampedCandidate newCoefficients d + d * (0:WeightedBanach).1 (clampPhase d) = _
    simpa using clampedCandidate_matches newCoefficients (⟨d,Ioc_subset_Icc_self h.phase⟩ : PhaseInterval)
  rw [he]
  exact center newCoefficient_sum_le_three h

theorem ray3 (h : Zone d) : CloseToRay d (Solo.F d) := by
  change CloseToRay d (Low.graph Low.c3 0 d)
  rw [Arc.value _ (Ioc_subset_Icc_self h.phase)]
  exact center (c:=Low.c3) (Low.c3_sum.trans (by norm_num)) h

end
end VortexM2.Limit
