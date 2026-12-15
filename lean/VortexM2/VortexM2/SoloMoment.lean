import VortexM2.SoloFactor

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

def w (s : ℝ) := Sector.weight 3 (F s)
def W (s t : ℝ) := kernelW s (F s) t (F t)
def scaled (s t : ℝ) := (ratio s * s) * (w t * W s t)

theorem profile_F : Sector.Profile F := profile c3_sum Low.mem
theorem cap_F : Sector.Cap F (2*Real.pi) 5 := Low.cap profile_F (tight c3_sum Low.mem)

theorem scale_int (hs : s ∈ Icc 0 Real.pi) :
    Integrable (scaled s) phaseMeasure := by
  have hf := profile_F.cont.measurable
  have hw : Integrable (fun t => w t * W s t) phaseMeasure := by
    refine (kernelWEnvelope_intervalIntegrable s |F s| (2*Real.pi)).1.mono'
      ((((Sector.weight_cont 3).measurable.comp hf).mul
        (measurable_kernelW_phase s (F s) hf)).aestronglyMeasurable) ?_
    filter_upwards [Sector.regular_ae s] with t ht
    exact Sector.hw hs ht le_rfl (cap_F t ht.1).1 (cap_F t ht.1).2.1
  exact hw.const_mul (ratio s * s)

theorem scale_integral (s : ℝ) : ∫ t, scaled s t ∂phaseMeasure = v s := by
  unfold scaled
  rw [integral_const_mul,v,mul_assoc]
  rfl

theorem product_int (e : Low.e3) :
    Integrable (Rank.product R v) (phaseMeasure.prod phaseMeasure) := by
  have hm := profile_F.cont.measurable
  have hi := physical_int (m := 3) (by decide) hm cap_F
  have he : ∀ f x, (T3 e f).1 x = pair (R x) f :=
    fun f x => physical_row 3 F x f
  exact prod_int (joint_physical _ hm) hi (dual_mass hi he) v_int

theorem product_apply (e : Low.e3) {t : ℝ} (ht : t ∈ Ioc 0 Real.pi) (s : ℝ) :
    Rank.product R v (t,s) = -ratio t * (s * Low.density 3 F t s) := by
  have he : clampPhase t = (⟨t,ht.1.le,ht.2⟩ : PhaseInterval) :=
    clampPhase_at_interval ⟨t,ht.1.le,ht.2⟩
  rw [Rank.product,he]
  change ratio t * (t*B t) * (- (t*B t)⁻¹ * (s * Low.density 3 F t s)) = _
  rw [← mul_assoc,mul_neg,mul_assoc (ratio t),mul_inv_cancel₀ (dne e ht),mul_one]

end
end VortexM2.Solo
