import VortexM2.ShelfSum

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box tick node bottom box pp Frame Enclosed Weigh)
local notation "R" => (prec:ℝ)
variable {S : Box} {i j : ℕ}

theorem fee (h : Prism.Order m F) :
    IntervalIntegrable (value m F) volume (1/100) Real.pi ∧
    (∫ s in ((1:ℝ)/100)..Real.pi, value m F s) ≤ (cost m:ℝ)/100 := by
  have hh := table h (n:=110) le_rfl
  rw [show (110:ℕ)+18=128 by decide,Ridge.node_last] at hh
  have hp := Ridge.node_pos (show 0 < 18 by decide)
  have ha : node 18 ≤ 1/100 := by
    norm_num [node,tick]; linarith only [Real.pi_lt_d2]
  have hb : (1:ℝ)/100 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have he : Measurable (value m F) := by
    have hg := h.hf.meas
    unfold value flux weight kernelU kernelN
    fun_prop
  obtain ⟨hi,hu⟩ := hh.sound (F:=value m F) hp.le le_rfl he.aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ hx => hx)
  have hc : Pass m := by rcases h.small with rfl|rfl;exact pass2;exact pass3
  have hs := Ioc_subset_Ioc ha (le_refl Real.pi)
  have hj : IntegrableOn (value m F) (Ioc (node 18) Real.pi) := hi.1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hj.mono_set hs),
    le_trans ?_ (hu.2.trans (exact_bill hc))⟩
  rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le (ha.trans hb)]
  apply setIntegral_mono_set hj _ (Eventually.of_forall fun s hx => hs hx)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=node 18) (b:=Real.pi))] with s hx
  have hd : s ∈ Ioc 0 Real.pi := ⟨hp.trans hx.1,hx.2⟩
  exact mul_nonneg hd.1.le (flux_nonneg (h.hf.range _ hd).1 (Prism.top_n hd (F s)))

end
end VortexM2.Shelf
