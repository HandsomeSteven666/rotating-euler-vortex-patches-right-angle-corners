import VortexM2.ExchangeTable

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

variable {R : ℝ → ℝ → ℝ → Prop}

theorem Table.sound (ht : Table R a b u v) (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hf : AEStronglyMeasurable F phaseMeasure)
    (h : ∀ᵐ t ∂phaseMeasure, ∀ l k, R t l k → F t ∈ Icc l k) :
    IntervalIntegrable F volume a b ∧ (∫ t in a..b, F t) ∈ Icc u v := by
  induction ht with
  | @leaf a b u v y z hab he =>
    have hm : volume.restrict (Ioc a b) ≤ phaseMeasure :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc ha hb)
    obtain ⟨hl,el⟩ := line_integral u v a b hab
    obtain ⟨hu,eu⟩ := line_integral y z a b hab
    have hv : ∀ᵐ t ∂volume.restrict (Ioc a b), F t ∈ Icc (line u v t) (line y z t) := by
      filter_upwards [ae_mono hm h,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))]
        with t hh hx
      exact hh _ _ (he t hx)
    obtain ⟨hi,hh⟩ := trap (hf.mono_measure hm) hl hu hv
    rw [intervalIntegral.integral_of_le hab,← el,← eu]
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi,hh⟩
  | @join a b x l k w j hx _ _ ih ij =>
    obtain ⟨hl,el⟩ := ih ha (hx.2.trans hb)
    obtain ⟨hu,eu⟩ := ij (ha.trans hx.1) hb
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hu]
    exact ⟨hl.trans hu,add_le_add el.1 eu.1,add_le_add el.2 eu.2⟩

theorem Table.integral (ht : Table R 0 Real.pi u v)
    (hf : AEStronglyMeasurable F phaseMeasure)
    (h : ∀ᵐ t ∂phaseMeasure, ∀ l k, R t l k → F t ∈ Icc l k) :
    Integrable F phaseMeasure ∧ (∫ t, F t ∂phaseMeasure) ∈ Icc u v := by
  obtain ⟨hi,he⟩ := ht.sound le_rfl le_rfl hf h
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at he
  exact ⟨hi.1,he⟩

end
end VortexM2.Exchange
