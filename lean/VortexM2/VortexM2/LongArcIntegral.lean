import VortexM2.LongArcCost
import VortexM2.LongArcCuspIntegral

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

/-- A minorant for the weighted boundary kernel, with a separate
integrable profile at the moving logarithmic singularity. -/
def minor (w u v b d s : ℝ) :=
  base w u v d s + (Ioc 0 (2*d)).indicator (cusp b d) s +
    (Ioc (2*d) (3/10)).indicator (Arc.middle d) s +
    (Ioc (3/10) Real.pi).indicator (tail w u v d) s

theorem point (hm : 3 ≤ m) (hc : Arc.Shape c) (h1 : b ≤ 1) (h2 : Peak c b)
    (h3 : Line m c w u v) (hd : d ∈ Domain) (hs : Regular d s) :
    minor w u v b d s ≤ weight m (graph c 0 s)*kernelW d (graph c 0 d) s (graph c 0 s) := by
  have hb := base_le hc h3 hd hs.1
  suffices h : (Ioc 0 (2*d)).indicator (cusp b d) s +
      (Ioc (2*d) (3/10)).indicator (Arc.middle d) s +
      (Ioc (3/10) Real.pi).indicator (tail w u v d) s ≤
      weight m (graph c 0 s)*Tip.delta d (graph c 0 d) s (graph c 0 s) by
    unfold minor
    unfold Tip.delta at h
    linarith only [h,hb]
  rcases le_or_gt s (2*d) with e|e
  · rw [indicator_of_mem (show s ∈ Ioc 0 (2*d) from ⟨hs.1.1,e⟩),
      indicator_of_not_mem (show s ∉ Ioc (2*d) (3/10) from fun h => h.1.not_le e),
      indicator_of_not_mem (show s ∉ Ioc (3/10) Real.pi from fun h => by linarith [hd.2,h.1]),
      add_zero,add_zero]
    exact cusp_le hm hc h1 h2 hd hs e
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (2*d) from fun h => e.not_le h.2),zero_add]
  rcases le_or_gt s (3/10) with f|f
  · rw [indicator_of_mem (show s ∈ Ioc (2*d) (3/10) from ⟨e,f⟩),
      indicator_of_not_mem (show s ∉ Ioc (3/10) Real.pi from fun h => h.1.not_le f),add_zero]
    exact middle_le hm hc hd hs e f
  rw [indicator_of_not_mem (show s ∉ Ioc (2*d) (3/10) from fun h => f.not_le h.2),zero_add,
    indicator_of_mem (show s ∈ Ioc (3/10) Real.pi from ⟨f,hs.1.2⟩)]
  exact tail_le hc h3 hd hs

def coeff (w u v b d : ℝ) :=
  baseCoeff w u v + cuspCoeff b + (194/100*(endpointWeight d-405/100)-1191/1000) +
    tailCoeff w u v

theorem total (b : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : d ∈ Domain) : Integrable (minor w u v b d) phaseMeasure ∧
    coeff w u v b d*d ≤ ∫ s, minor w u v b d s ∂phaseMeasure := by
  have hp := hd.1
  have h0 : 0 < 2*d := by positivity
  have ha : 2*d ≤ 3/10 := by linarith [hd.2]
  have hb : (3:ℝ)/10 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨ik,ek⟩ := price_base w u v d
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl h0.le (ha.trans hb) (price_cusp b hp).1
  obtain ⟨ib,eb⟩ := Tip.onPhase h0.le ha hb (Arc.price_middle hp).1
  obtain ⟨ic,ec⟩ := Tip.onPhase (by norm_num) hb le_rfl (price_tail hw hu hv hd).1
  refine ⟨((ik.add'' ia).add'' ib).add'' ic,?_⟩
  unfold minor
  rw [integral_add ((ik.add'' ia).add'' ib) ic,integral_add (ik.add'' ia) ib,integral_add ik ia,
    ea,eb,ec,(price_cusp b hp).2]
  unfold coeff
  linarith only [ek,(Arc.price_middle hp).2,(price_tail hw hu hv hd).2]

end
end VortexM2.LongArc
