import VortexM2.CornerOffset
import VortexM2.CornerLower
import VortexM2.CornerCuspIntegral

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

def outer (d s : ℝ) := 37/10*d*s⁻¹
def roof (d s : ℝ) := 214/100*d + (Ioc 0 (8*d)).indicator (cusp d) s +
  (Ioc (8*d) Real.pi).indicator (outer d) s

theorem above (hd : d ∈ Zone) (hs : Regular d s) : J d s ≤ roof d s := by
  have hh : weight 2 (old s)*(2*old d) ≤ 214/100*d := by
    linarith only [mul_le_mul_of_nonneg_right (weight_le 2 (size hs.1).1)
      (size (Arc.phase (inner hd))).1,(target hd).2]
  suffices h : weight 2 (old s)*Tip.delta d (old d) s (old s) ≤
      (Ioc 0 (8*d)).indicator (cusp d) s + (Ioc (8*d) Real.pi).indicator (outer d) s by
    unfold Tip.delta at h
    unfold J roof
    linarith only [h,hh]
  rcases le_or_gt s (8*d) with e|e
  · rw [indicator_of_mem (show s ∈ Ioc 0 (8*d) from ⟨hs.1.1,e⟩),
      indicator_of_not_mem (show s ∉ Ioc (8*d) Real.pi from fun h => h.1.not_le e),add_zero]
    exact close_bound hd hs e
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (8*d) from fun h => e.not_le h.2),
    indicator_of_mem (show s ∈ Ioc (8*d) Real.pi from ⟨e,hs.1.2⟩),zero_add,outer,
    ← div_eq_mul_inv,mul_div_assoc]
  exact (le_or_gt s (1/100)).elim (medium hd hs e) (distant hd hs)

theorem outer_cost (hd : 0 < d) :
    IntervalIntegrable (outer d) volume (8*d) Real.pi ∧
    (∫ s in (8*d)..Real.pi, outer d s) ≤ 37/10*d*(endpointWeight d-1) := by
  have ha : 0 < 8*d := by positivity
  refine ⟨(Tip.powers ha Real.pi_pos).1.const_mul _,?_⟩
  unfold outer
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha Real.pi_pos,
    endpointWeight,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos Real.pi_pos ha)
    (div_le_div_of_nonneg_left Real.pi_pos.le hd (by linarith))) (by positivity)

theorem upper (hd : d ∈ Zone) :
    (∫ s, J d s ∂phaseMeasure) ≤ 2/5*(d*endpointWeight d)*(4*Real.pi) := by
  have ha : 0 < 8*d := by linarith [hd.1]
  have hb : 8*d ≤ Real.pi := by linarith [small hd,Real.pi_gt_three]
  have h := cusp_cost hd.1
  have h' := outer_cost hd.1
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl ha.le hb h.1
  obtain ⟨ib,eb⟩ := Tip.onPhase ha.le hb le_rfl h'.1
  have ik : Integrable (fun _ : ℝ => 214/100*d) phaseMeasure :=
    (continuous_const.intervalIntegrable 0 Real.pi).1
  have ek : (∫ _ : ℝ, 214/100*d ∂phaseMeasure) = Real.pi*(214/100*d) := by
    rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hi : Integrable (roof d) phaseMeasure := (ik.add'' ia).add'' ib
  refine (integral_mono_ae (full_int hd) hi ((regular_ae d).mono fun _ hs => above hd hs)).trans ?_
  unfold roof
  rw [integral_add (ik.add'' ia) ib,integral_add ik ia,ek,ea,eb]
  have hl : 0 ≤ endpointWeight d := by linarith only [credit hd]
  linarith only [h.2,h'.2,mul_le_mul_of_nonneg_left (credit hd) hd.1.le,hd.1,
    mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (mul_nonneg hd.1.le hl),
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hd.1.le]

#print axioms upper

end
end VortexM2.Corner
