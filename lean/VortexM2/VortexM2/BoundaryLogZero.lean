import VortexM2.BoundaryLogPair

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

def Vanishes (f : ℝ → ℝ) : Prop :=
  Integrable f phaseMeasure ∧ (∫ s, f s ∂phaseMeasure) = 0

theorem vanish {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 Real.pi)
    (he : (∫ s in (0:ℝ)..Real.pi, f s) = 0) : Vanishes f := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at he
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hi,he⟩

theorem base_zero : Vanishes (fun s => Primitive.poly s 0 0) := by
  have hN : IntervalIntegrable (fun s => Real.log (kernelN s 0)) volume 0 Real.pi := by
    simpa only [sub_zero] using log_kernelN_shift_variable_integrable (g := fun _ => 0)
      (a := 0) (b := Real.pi) (M := 0) (d := 0) Real.pi_pos.le le_rfl measurable_const
      (fun s hs => by simpa only [sub_zero, abs_of_pos hs.1] using hs.2) (fun _ _ => by simp)
  simp_rw [Primitive.poly_zero,sub_zero]
  refine vanish ((continuous_const.intervalIntegrable _ _).add hN) ?_
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hN,
    intervalIntegral.integral_const,kernelN_log_half_mean_zero,sub_zero,smul_eq_mul]
  ring

theorem Vanishes.sub {f g : ℝ → ℝ} (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun s => f s - g s) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  rw [integral_sub hf.1 hg.1,hf.2,hg.2,sub_zero]

theorem Vanishes.scale {f : ℝ → ℝ} (hf : Vanishes f) (w : ℝ) :
    Vanishes (fun s => w*f s) := by
  refine ⟨hf.1.const_mul _,?_⟩
  rw [integral_const_mul,hf.2,mul_zero]

theorem Vanishes.replace {f g : ℝ → ℝ} (hf : Vanishes f)
    (he : ∀ s ∈ Ioc 0 Real.pi, f s = g s) : Vanishes g := by
  have ha : f =ᵐ[phaseMeasure] g := (regular_ae 0).mono (fun s hs => he s hs.1)
  exact ⟨hf.1.congr ha,(integral_congr_ae ha.symm).trans hf.2⟩

end
end VortexM2.BoundaryLog
