import VortexM2.CeilingLogs
import VortexM2.CeilingFar

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem price_middle (hd : d ∈ Zone) :
    IntervalIntegrable (middle d) volume (2*d) (1/4) ∧
    (159/100*W d-16375/10000)*old d ≤
      ∫ s in (2*d)..(1/4), middle d s := by
  have hp := hd.1
  have ht := (old_bounds (phase hd)).1.1
  have h0 : 0 < 2*d := by positivity
  have h1 : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨h,h',hu⟩ := Tip.powers h0 h1
  have hi := h.const_mul (159/100*old d)
  have hj := h'.const_mul (18/10*old d*d)
  have hk : IntervalIntegrable (fun _ => 295/100*old d) volume (2*d) (1/4) :=
    continuous_const.intervalIntegrable _ _
  refine ⟨(hi.sub hj).sub hk,?_⟩
  unfold middle
  rw [intervalIntegral.integral_sub (hi.sub hj) hk,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos h0 h1,intervalIntegral.integral_const,smul_eq_mul]
  have he : old d*d*(2*d)⁻¹ = old d/2 := by field_simp; ring
  unfold W
  linarith only [mul_le_mul_of_nonneg_left hu (mul_pos ht hp).le,he,mul_pos ht hp]

def minor (d s : ℝ) := base d s + (Ioc 0 (2*d)).indicator (cusp d) s +
  (Ioc (2*d) (1/4)).indicator (middle d) s

theorem point (hd : d ∈ Zone) (hs : Regular d s) :
    minor d s ≤ Corner.J d s := by
  have hb := base_le hd hs.1
  suffices h : (Ioc 0 (2*d)).indicator (cusp d) s +
      (Ioc (2*d) (1/4)).indicator (middle d) s ≤
      weight 2 (old s)*Tip.delta d (old d) s (old s) by
    unfold minor Corner.J
    unfold Tip.delta at h
    linarith only [h,hb]
  rcases le_or_gt s (2*d) with h|h
  · rw [indicator_of_mem (show s ∈ Ioc 0 (2*d) from ⟨hs.1.1,h⟩),
      indicator_of_not_mem (show s ∉ Ioc (2*d) (1/4) from fun e => e.1.not_le h),add_zero]
    exact cusp_le hd hs h
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (2*d) from fun e => h.not_le e.2),zero_add]
  rcases le_or_gt s (1/4) with he|he
  · rw [indicator_of_mem (show s ∈ Ioc (2*d) (1/4) from ⟨h,he⟩)]
    exact middle_le hd hs h he
  rw [indicator_of_not_mem (show s ∉ Ioc (2*d) (1/4) from fun e => he.not_le e.2)]
  exact far hd hs he

theorem lower (hd : d ∈ Zone) :
    1/40*(d*endpointWeight d)*(4*Real.pi) ≤ ∫ s, Corner.J d s ∂phaseMeasure := by
  have hp := hd.1
  have h0 : 0 < 2*d := by positivity
  have ha : 2*d ≤ 1/4 := by linarith [hd.2]
  have hb : (1:ℝ)/4 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨ik,ek⟩ := base_int hd
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl h0.le (ha.trans hb) (price_cusp hp).1
  obtain ⟨ib,eb⟩ := Tip.onPhase h0.le ha hb (price_middle hd).1
  have hi : Integrable (minor d) phaseMeasure := (ik.add'' ia).add ib
  refine le_trans ?_ (integral_mono_ae hi (full_int (phase hd))
    ((regular_ae d).mono fun _ hs => point hd hs))
  unfold minor
  rw [integral_add (ik.add'' ia) ib,integral_add ik ia,ea,eb,(price_cusp hp).2]
  linarith only [ek,(price_middle hd).2,payment hd]

theorem local_diag (hd : d ∈ Zone) :
    Low.diag 2 old d ∈ Icc (1/40:ℝ) (2/5) := by
  rw [Low.diag,if_neg hd.1.ne',← boundary_two]
  refine ⟨?_,upper (phase hd)⟩
  rw [boundary_two,boundary]
  change 1/40 ≤ 1/(4*Real.pi)*(∫ s, Corner.J d s ∂phaseMeasure)/(d*endpointWeight d)
  rw [one_div (4*Real.pi),inv_mul_eq_div,le_div_iff₀ (scale_pos (phase hd)),le_div_iff₀ (by positivity)]
  exact lower hd

#print axioms local_diag

end
end VortexM2.Ceiling
