import VortexM2.CornerBelow

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

def J (d s : ℝ) := weight 2 (old s)*kernelW d (old d) s (old s)
def minor (d s : ℝ) := (Ioc 0 d).indicator (Tip.core d) s +
  (Ioc d (1/100)).indicator (Tip.ring1 d) s

theorem full_int (hd : d ∈ Zone) : Integrable (J d) phaseMeasure := by
  have hm := (clampedCandidate_continuous oldCoefficients).measurable
  have hi := weightedBoundary_intervalIntegrable hm
    (show d ∈ Icc 0 Real.pi from ⟨hd.1.le,(Arc.phase (inner hd)).2⟩)
    (size (Arc.phase (inner hd))).1 (fun _ h => (size h).1) (fun _ h => (size h).2.2)
  unfold J
  simp_rw [weight_two]
  exact hi.1

theorem below (hd : d ∈ Zone) (hs : Regular d s) : minor d s ≤ J d s := by
  have hj : weight 2 (old s)*Tip.delta d (old d) s (old s) ≤ J d s := by
    unfold J Tip.delta
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg two_pos.le
      (size (Arc.phase (inner hd))).1)) (Real.exp_pos _).le
  apply le_trans _ hj
  unfold minor
  rcases le_or_gt s d with hl|hl
  · rw [indicator_of_mem (show s ∈ Ioc 0 d from ⟨hs.1.1,hl⟩),
      indicator_of_not_mem (show s ∉ Ioc d (1/100) from fun h => h.1.not_le hl),add_zero]
    exact core hd hs hl
  rw [indicator_of_not_mem (show s ∉ Ioc 0 d from fun h => hl.not_le h.2),zero_add]
  rcases le_or_gt s (1/100) with hu|hu
  · rw [indicator_of_mem (show s ∈ Ioc d (1/100) from ⟨hl,hu⟩)]
    exact annulus hd hs hu
  rw [indicator_of_not_mem (show s ∉ Ioc d (1/100) from fun h => hu.not_le h.2)]
  exact remote hd hs hu

theorem log_ratio (hd : 0 < d) :
    endpointWeight d - 15/2 ≤ Real.log ((1/100)/d) := by
  have h : Real.log 100 ≤ 5 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (100:ℝ) ≤ (27/10)^5) (pow_le_pow_left₀ (by norm_num) Tip.exp1 _)
  have hh : Real.log Real.pi ≤ 3/2 := by
    have h2 := Real.log_le_log Real.pi_pos (show Real.pi ≤ 2*2 by linarith [Real.pi_lt_d2])
    rw [Real.log_mul (by norm_num) (by norm_num)] at h2
    linarith only [h2,Real.log_two_lt_d9]
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' hd.ne',
    Real.log_div (by norm_num) hd.ne',one_div,Real.log_inv]
  linarith

theorem charge (hd : 0 < d) :
    IntervalIntegrable (Tip.ring1 d) volume d (1/100) ∧
    (139/100*(endpointWeight d - 15/2)-7/2)*d ≤ ∫ s in d..(1/100), Tip.ring1 d s := by
  have hq : (0:ℝ) < 1/100 := by norm_num
  obtain ⟨h,h',hu⟩ := Tip.powers hd hq
  have hi := h.const_mul (139/100*d)
  have hj := h'.const_mul (7/2*d^2)
  refine ⟨hi.sub hj,?_⟩
  unfold Tip.ring1
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_inv_of_pos hd hq]
  have he : d^2 * d⁻¹ = d := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left (log_ratio hd) hd.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg d),he]

theorem lower (hd : d ∈ Zone) :
    3/40*(d*endpointWeight d)*(4*Real.pi) ≤ ∫ s, J d s ∂phaseMeasure := by
  have h := charge hd.1
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl hd.1.le (Arc.phase (inner hd)).2 (Tip.core_int d).1
  obtain ⟨ib,eb⟩ := Tip.onPhase hd.1.le (by linarith [small hd])
    (by linarith [Real.pi_gt_three]) h.1
  have hi : Integrable (minor d) phaseMeasure := ia.add'' ib
  refine le_trans ?_ (integral_mono_ae hi (full_int hd) ((regular_ae d).mono fun _ hs => below hd hs))
  unfold minor
  rw [integral_add ia ib,ea,eb,(Tip.core_int d).2]
  have hl : 0 ≤ endpointWeight d := by linarith only [credit hd]
  linarith only [h.2,mul_le_mul_of_nonneg_left (credit hd) hd.1.le,hd.1,
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (mul_nonneg hd.1.le hl)]

#print axioms lower

end
end VortexM2.Corner
