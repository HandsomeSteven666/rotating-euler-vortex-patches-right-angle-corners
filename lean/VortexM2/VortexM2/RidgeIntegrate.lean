import VortexM2.RidgeFirst
import VortexM2.ScalarPhysical

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

def integrand (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  Sector.weight m (F s) * kernelW d (F d) s (F s)

structure Data (F : ℝ → ℝ) : Prop where
  meas : Measurable F
  range : ∀ s ∈ Ioc 0 Real.pi, F s ∈ Icc 0 (16/5)

theorem Data.int (hf : Data F) (m : ℕ) (hd : d ∈ Icc 0 Real.pi) :
    Integrable (integrand m F d) phaseMeasure := by
  refine (kernelWEnvelope_intervalIntegrable d |F d| (16/5)).1.mono'
    ((((Sector.weight_cont m).measurable.comp hf.meas).mul
      (measurable_kernelW_phase d (F d) hf.meas)).aestronglyMeasurable) ?_
  filter_upwards [Sector.regular_ae d] with s hs
  exact Sector.hw hd hs le_rfl (hf.range s hs.1).1 (hf.range s hs.1).2

theorem part {f : ℝ → ℝ} (hi : Integrable f phaseMeasure)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (IntegrableOn.mono_set hi (Ioc_subset_Ioc ha hb))

theorem compare {f g : ℝ → ℝ} (hi : Integrable f phaseMeasure)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) (hg : IntervalIntegrable g volume a b)
    (he : ∀ s ∈ Icc a b, Sector.Regular d s → g s ≤ f s) :
    (∫ s in a..b, g s) ≤ ∫ s in a..b, f s := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_ae_restrict hg.1 (part hi ha hab hb).1
  have hreg : ∀ᵐ s ∂(volume.restrict (Ioc a b)), Sector.Regular d s :=
    (Sector.regular_ae d).filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl))
  filter_upwards [hreg,ae_restrict_mem measurableSet_Ioc] with s hs ht
  exact he s (Ioc_subset_Icc_self ht) hs

theorem first_row (hf : Data F) (m : ℕ) (hd : d ∈ Ioc 0 Real.pi) :
    tick * (-(64*27)) ≤ ∫ s in (0:ℝ)..node 3, integrand m F d s := by
  have h3 := range_node (j:=3) ⟨by decide,by decide⟩
  exact first_bound.trans (compare (hf.int m (Ioc_subset_Icc_self hd)) le_rfl h3.1.le h3.2 first_int
    (d:=d) (fun s _ hs => first_le m (Ioc_subset_Icc_self hd) hs (hf.range d hd).1
      (hf.range s hs.1).1))

end
end VortexM2.Ridge
