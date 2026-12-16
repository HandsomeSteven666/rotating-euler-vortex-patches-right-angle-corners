import VortexM2.BoundaryLogCut
import VortexM2.TipIntegrals

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {P : ℝ → ℝ}

def cost (m n : ℕ) (d : ℝ) := (Ioc d Real.pi).indicator (fun s => price m n*s⁻¹)

theorem cost_eq (hd : d ∈ Ioc 0 Real.pi) (m n : ℕ) :
    Integrable (cost m n d) phaseMeasure ∧
    (∫ s, cost m n d s ∂phaseMeasure) = price m n*Real.log (Real.pi/d) := by
  have he : Ioc d Real.pi ∩ Ioc 0 Real.pi = Ioc d Real.pi :=
    inter_eq_left.mpr (Ioc_subset_Ioc_left hd.1.le)
  unfold cost phaseMeasure
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,he]
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.2).mp
    exact (Tip.powers hd.1 Real.pi_pos).1.const_mul _
  · rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he,
      ← intervalIntegral.integral_of_le hd.2,intervalIntegral.integral_const_mul,
      integral_inv_of_pos hd.1 Real.pi_pos]

theorem envelope (hm : 1 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Ioc 0 Real.pi) (n : ℕ) :
    ‖balancedDensity m F d s - cut m n F d s‖ ≤ cost m n d s := by
  rw [Real.norm_eq_abs,cut,cost]
  split
  · rename_i hl
    rw [indicator_of_mem (show s ∈ Ioc d Real.pi from
      ⟨by linarith only [hd.1,hl],hs.2⟩)]
    exact pointwise hm hf hd hs hl.le n
  rw [sub_self,abs_zero]
  by_cases h : s ∈ Ioc d Real.pi
  · rw [indicator_of_mem h,price]
    have hp := hs.1
    positivity
  simp [indicator,h]

def approximation (m n : ℕ) (F : ℝ → ℝ) (d : ℝ) := ∫ s, cut m n F d s ∂phaseMeasure

theorem integral_bound (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (n : ℕ) :
    Integrable (cut m n F d) phaseMeasure ∧
    |Primitive.total m F d-approximation m n F d| ≤ price m n*Real.log (Real.pi/d) := by
  obtain ⟨hi,he⟩ := balanced_eq hm hf hd
  have ha : ∀ᵐ s ∂phaseMeasure, ‖balancedDensity m F d s-cut m n F d s‖ ≤ cost m n d s :=
    (regular_ae d).mono (fun _ hs => envelope (by omega : 1 ≤ m) hf hd hs.1 n)
  obtain ⟨hg,hh⟩ := cost_eq hd m n
  have hj : Integrable (fun s => balancedDensity m F d s-cut m n F d s) phaseMeasure := by
    refine hg.mono' ?_ ha
    have hx : (fun s => balancedDensity m F d s-cut m n F d s) =
        (Ioi (96*d)).indicator (balancedDensity m F d-truncated m n F d) := by
      funext s
      simp only [cut,indicator,mem_Ioi,Pi.sub_apply]
      split <;> simp
    rw [hx]
    exact (hi.aestronglyMeasurable.sub
      (trunc_meas hf.meas m n d).aestronglyMeasurable).indicator measurableSet_Ioi
  have hk : Integrable (cut m n F d) phaseMeasure :=
    (hi.sub hj).congr (Filter.Eventually.of_forall (fun _ => sub_sub_cancel _ _))
  refine ⟨hk,?_⟩
  rw [← he,balancedResidual,approximation,← integral_sub hi hk,← Real.norm_eq_abs,← hh]
  exact norm_integral_le_of_norm_le hg ha

end
end VortexM2.BoundaryLog
