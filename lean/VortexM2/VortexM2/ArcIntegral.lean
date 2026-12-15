import VortexM2.ArcNearIntegral
import VortexM2.ArcCosts
import VortexM2.ArcBase

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

/-- A minorant for the weighted boundary kernel, with a separate
integrable profile at the moving logarithmic singularity. -/
def minor (d s : ℝ) :=
  base d s + (Ioc 0 (2*d)).indicator (near d) s +
    (Ioc (2*d) (3/10)).indicator (middle d) s +
    (Ioc (3/10) Real.pi).indicator (far d) s

theorem point (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Inner) (hs : Regular d s) :
    minor d s ≤ weight m (graph c 0 s)*kernelW d (graph c 0 d) s (graph c 0 s) := by
  have hb := base_le hm hc hd hs.1
  suffices h : (Ioc 0 (2*d)).indicator (near d) s +
      (Ioc (2*d) (3/10)).indicator (middle d) s +
      (Ioc (3/10) Real.pi).indicator (far d) s ≤
      weight m (graph c 0 s)*Tip.delta d (graph c 0 d) s (graph c 0 s) by
    unfold minor
    unfold Tip.delta at h
    linarith only [h,hb]
  rcases le_or_gt s (2*d) with e|e
  · rw [indicator_of_mem (show s ∈ Ioc 0 (2*d) from ⟨hs.1.1,e⟩),
      indicator_of_not_mem (show s ∉ Ioc (2*d) (3/10) from fun h => h.1.not_le e),
      indicator_of_not_mem (show s ∉ Ioc (3/10) Real.pi from fun h => by linarith [hd.2,h.1]),
      add_zero,add_zero]
    exact near_le hm hc hd hs e
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (2*d) from fun h => e.not_le h.2),zero_add]
  rcases le_or_gt s (3/10) with f|f
  · rw [indicator_of_mem (show s ∈ Ioc (2*d) (3/10) from ⟨e,f⟩),
      indicator_of_not_mem (show s ∉ Ioc (3/10) Real.pi from fun h => h.1.not_le f),add_zero]
    exact middle_le hm hc hd hs e f
  rw [indicator_of_not_mem (show s ∉ Ioc (2*d) (3/10) from fun h => f.not_le h.2),zero_add,
    indicator_of_mem (show s ∈ Ioc (3/10) Real.pi from ⟨f,hs.1.2⟩)]
  exact far_le hm hc hd hs f

theorem total (hd : d ∈ Inner) : Integrable (minor d) phaseMeasure ∧
    114/1000*(d*endpointWeight d) ≤ 1/(4*Real.pi) * ∫ s, minor d s ∂phaseMeasure := by
  have hp := hd.1
  have h0 : 0 < 2*d := by positivity
  have ha : 2*d ≤ 3/10 := by linarith [hd.2]
  have hb : (3:ℝ)/10 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨ik,ek⟩ := price_base hp
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl h0.le (ha.trans hb) (price_near hp).1
  obtain ⟨ib,eb⟩ := Tip.onPhase h0.le ha hb (price_middle hp).1
  obtain ⟨ic,ec⟩ := Tip.onPhase (by norm_num) hb le_rfl (price_far hp).1
  have hh := credit hd
  have hl : 0 < endpointWeight d := by linarith
  refine ⟨((ik.add'' ia).add'' ib).add'' ic,?_⟩
  unfold minor
  rw [integral_add ((ik.add'' ia).add'' ib) ic,integral_add (ik.add'' ia) ib,integral_add ik ia,
    ea,eb,ec,(price_near hp).2,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [ek,(price_middle hp).2,(price_far hp).2,hp,mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (mul_pos hp hl).le]

end
end VortexM2.Arc
