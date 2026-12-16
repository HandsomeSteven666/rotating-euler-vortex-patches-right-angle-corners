import VortexM2.ShelfFar

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Axis
open Span (middle_price)

def assembled (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  (Ioc 0 (2*d)).indicator (Span.front d) s +
  (Ioc (2*d) (1/100)).indicator (column d (17/100) 5) s +
  (Ioc (1/100) Real.pi).indicator (far m F d) s

theorem assembled_price (h : Prism.Order m F) (hd : d ∈ Ioc 0 (1/1000000)) :
    Integrable (assembled m F d) phaseMeasure ∧
    (∫ s, assembled m F d s ∂phaseMeasure) ≤ (131/10+((cost m:ℝ)/100+3/20)+17/100*endpointWeight d)*d^2 := by
  have hp : 0 ≤ 2*d := by linarith [hd.1]
  have ha : 2*d ≤ 1/100 := by linarith [hd.2]
  have hb : (1:ℝ)/100 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨i,ei⟩ := Tip.onPhase le_rfl hp (ha.trans hb) (Span.front_price hd.1).1
  obtain ⟨j,ej⟩ := Tip.onPhase hp ha hb (middle_price hd).1
  obtain ⟨k,ek⟩ := Tip.onPhase (by norm_num) hb le_rfl (far_price h hd).1
  refine ⟨(i.add'' j).add'' k,?_⟩
  unfold assembled
  rw [integral_add (i.add'' j) k,integral_add i j,ei,ej,ek,(Span.front_price hd.1).2]
  linarith only [(middle_price hd).2,(far_price h hd).2]

theorem direct_bound (hm : 2 ≤ m) (hv : Prism.Order m F)
    (hi : Clip.SourceInt m F d) (h : Target d (F d))
    (g : ∀ s ∈ Ioc 0 Real.pi, Source m s (F s))
    (hy : ∀ s ∈ Ioc 0 (2*d), F s ≤ 11/10*s) :
    direct m F d ≤ (131/10+((cost m:ℝ)/100+3/20)+17/100*endpointWeight d)*d^2 := by
  obtain ⟨hj,hu⟩ := assembled_price hv h.arg
  unfold Clip.SourceInt at hi
  refine (integral_mono_ae hi.abs hj ?_).trans hu
  filter_upwards [regular_ae d] with s hs
  change |s * Low.density m F d s| ≤ _
  rw [abs_mul,abs_of_pos hs.1.1]
  have ha : 2*d ≤ 1/100 := by linarith only [h.arg.2]
  unfold assembled
  rcases le_or_gt s (2*d) with hl|hl
  · rw [indicator_of_mem (show s ∈ Ioc 0 (2*d) from ⟨hs.1.1,hl⟩),
      indicator_of_not_mem (show s ∉ Ioc (2*d) (1/100) from fun e => e.1.not_le hl),
      indicator_of_not_mem (show s ∉ Ioc (1/100) Real.pi from fun e => e.1.not_le (hl.trans ha)),
      add_zero,add_zero]
    exact Span.front_le hm h (g s hs.1) hs hl (hy s ⟨hs.1.1,hl⟩)
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (2*d) from fun e => hl.not_le e.2),zero_add]
  rcases le_or_gt s (1/100) with hu|hu
  · rw [indicator_of_mem (show s ∈ Ioc (2*d) (1/100) from ⟨hl,hu⟩),
      indicator_of_not_mem (show s ∉ Ioc (1/100) Real.pi from fun e => e.1.not_le hu),add_zero]
    exact first_column hm h (g s hs.1) hs hl.le hu
  rw [indicator_of_not_mem (show s ∉ Ioc (2*d) (1/100) from fun e => hu.not_le e.2),
    indicator_of_mem (show s ∈ Ioc (1/100) Real.pi from ⟨hu,hs.1.2⟩),zero_add]
  exact far_bound hm h (g s hs.1) hs hu.le

end
end VortexM2.Shelf
