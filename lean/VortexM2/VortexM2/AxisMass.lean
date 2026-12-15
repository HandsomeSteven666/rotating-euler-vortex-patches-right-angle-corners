import VortexM2.AxisFrontIntegral
import VortexM2.AxisTail
import VortexM2.ClipTransfer

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def majorant (d s : ℝ) :=
  (Ioc 0 (2*d)).indicator (front d) s +
  (Ioc (2*d) (1/100)).indicator (column d (17/100) 5) s +
  (Ioc (1/100) Real.pi).indicator (column d (11/20) 1500) s

theorem majorant_price (hd : d ∈ Ioc 0 (1/1000000)) :
    Integrable (majorant d) phaseMeasure ∧
    (∫ s, majorant d s ∂phaseMeasure) ≤ (37+17/100*endpointWeight d)*d^2 := by
  have hp : 0 ≤ 2*d := by linarith [hd.1]
  have ha : 2*d ≤ 1/100 := by linarith [hd.2]
  have hb : (1:ℝ)/100 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨i,ei⟩ := Tip.onPhase le_rfl hp (ha.trans hb) (front_price d).1
  obtain ⟨j,ej⟩ := Tip.onPhase hp ha hb (first_price hd).1
  obtain ⟨k,ek⟩ := Tip.onPhase (by norm_num) hb le_rfl (last_price hd).1
  refine ⟨(i.add'' j).add'' k,?_⟩
  unfold majorant
  rw [integral_add (i.add'' j) k,integral_add i j,ei,ej,ek,(front_price d).2]
  linarith only [(first_price hd).2,(last_price hd).2]

theorem point (hm : 2 ≤ m) (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hy : s ≤ 2*d → y ≤ 11/10*s) :
    s * |weight m y * K m d t s y| ≤ majorant d s := by
  have ha : 2*d ≤ 1/100 := by linarith only [h.arg.2]
  unfold majorant
  rcases le_or_gt s (2*d) with hl|hl
  · rw [indicator_of_mem (show s ∈ Ioc 0 (2*d) from ⟨hs.1.1,hl⟩),
      indicator_of_not_mem (show s ∉ Ioc (2*d) (1/100) from fun e => e.1.not_le hl),
      indicator_of_not_mem (show s ∉ Ioc (1/100) Real.pi from fun e => e.1.not_le (hl.trans ha)),
      add_zero,add_zero]
    exact front_le hm h g hs hl (hy hl)
  rw [indicator_of_not_mem (show s ∉ Ioc 0 (2*d) from fun e => hl.not_le e.2),zero_add]
  rcases le_or_gt s (1/100) with hu|hu
  · rw [indicator_of_mem (show s ∈ Ioc (2*d) (1/100) from ⟨hl,hu⟩),
      indicator_of_not_mem (show s ∉ Ioc (1/100) Real.pi from fun e => e.1.not_le hu),add_zero]
    exact first_column hm h g hs hl.le hu
  rw [indicator_of_not_mem (show s ∉ Ioc (2*d) (1/100) from fun e => hu.not_le e.2),
    indicator_of_mem (show s ∈ Ioc (1/100) Real.pi from ⟨hu,hs.1.2⟩),zero_add]
  exact last_column hm h g hs hu.le

def direct (m : ℕ) (F : ℝ → ℝ) (d : ℝ) := ∫ s, |s*Low.density m F d s| ∂phaseMeasure

theorem direct_bound (hm : 2 ≤ m) (hi : Clip.SourceInt m F d) (h : Target d (F d))
    (g : ∀ s ∈ Ioc 0 Real.pi, Source m s (F s))
    (hy : ∀ s ∈ Ioc 0 (2*d), F s ≤ 11/10*s) :
    direct m F d ≤ (37+17/100*endpointWeight d)*d^2 := by
  obtain ⟨hj,he⟩ := majorant_price h.arg
  unfold Clip.SourceInt at hi
  refine (integral_mono_ae hi.abs hj ?_).trans he
  filter_upwards [regular_ae d] with s hs
  change |s * Low.density m F d s| ≤ _
  rw [abs_mul,abs_of_pos hs.1.1]
  exact point hm h (g s hs.1) hs (fun h' => hy s ⟨hs.1.1,h'⟩)

end
end VortexM2.Axis
