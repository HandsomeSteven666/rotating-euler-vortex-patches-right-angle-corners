import VortexM2.DozenHats

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def w (s : ℝ) := Sector.weight 2 (old s)
def W (s t : ℝ) := kernelW s (old s) t (old t)
def scaled (i : Id) (s t : ℝ) := (ratio i s * s) * (w t * W s t)

theorem scale_int (i : Id) (hs : s ∈ Icc 0 Real.pi) :
    Integrable (scaled i s) phaseMeasure := by
  have hf := (clampedCandidate_continuous oldCoefficients).measurable
  have hw : Integrable (fun t => w t * W s t) phaseMeasure := by
    refine (kernelWEnvelope_intervalIntegrable s |old s| (16/5)).1.mono'
      ((((Sector.weight_cont 2).measurable.comp hf).mul
        (measurable_kernelW_phase s (old s) hf)).aestronglyMeasurable) ?_
    filter_upwards [Sector.regular_ae s] with t ht
    exact Sector.hw hs ht le_rfl (oldCenter_wide_cone ht.1).1 (oldCenter_wide_cone ht.1).2.2
  exact hw.const_mul (ratio i s * s)

theorem scale_integral (i : Id) (s : ℝ) : ∫ t, scaled i s t ∂phaseMeasure = v i s := by
  unfold scaled
  rw [integral_const_mul,v,mul_assoc]
  rfl

theorem product_int (e : oldMultiplierAbs) (i : Id) :
    Integrable (Rank.product R (v i)) (phaseMeasure.prod phaseMeasure) := by
  have hm := (clampedCandidate_continuous oldCoefficients).measurable
  have he : ∀ f x, (m2T e f).1 x = pair (R x) f :=
    fun f x => (Slice.raw_eq _ f x).trans (raw_two x f)
  exact prod_int (joint_physical 2 hm) old_valid (dual_mass old_valid he) (v_int i)

theorem product_apply (e : oldMultiplierAbs) (i : Id) (ht : t ∈ Ioc 0 Real.pi) (s : ℝ) :
    Rank.product R (v i) (t,s) = -ratio i t * (s * Low.density 2 old t s) := by
  have he : clampPhase t = (⟨t,ht.1.le,ht.2⟩ : PhaseInterval) :=
    clampPhase_at_interval ⟨t,ht.1.le,ht.2⟩
  rw [Rank.product,he]
  change ratio i t * (t*B t) * (- (t*B t)⁻¹ * (s * Low.density 2 old t s)) = _
  rw [← mul_assoc,mul_neg,mul_assoc (ratio i t),mul_inv_cancel₀ (dne e ht),mul_one]

end
end VortexM2.Dozen
