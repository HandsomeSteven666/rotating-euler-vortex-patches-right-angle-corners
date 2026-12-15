import VortexM2.DozenCancel
import VortexM2.DozenSize

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def Bound : Prop := ∀ d ∈ Ioc 0 Real.pi,
  (∫ s, |defect d s| ∂phaseMeasure) ≤ |d * B d| * (107/125)

theorem error_bound (e : oldMultiplierAbs) (h : Bound) :
    Rank.Mass (correction.error R) (107/125) := by
  intro x
  rcases x.2.1.eq_or_lt with hz|hp
  · have hx : x = zeroPhase := Subtype.ext hz.symm
    rw [hx]
    norm_num [error_zero]
  have hx : (x:ℝ) ∈ Ioc 0 Real.pi := ⟨hp,x.2.2⟩
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (dne e hx))
  rw [← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h x hx)
  filter_upwards [error_eq e x hp] with s hs
  rw [← hs,abs_mul (-(x.val * B x)),abs_neg]

theorem rows_of_mass (h : Ceiling.Exterior) (hs : Size) (hb : Bound)
    (hr : Rank.Mass R 3) : Rank.TwoRows :=
  ⟨h,hr,12,correction,size_bound hs,error_bound (multiplier h) hb⟩

theorem q_int (e : oldMultiplierAbs) (i : Id) : Integrable (q i) phaseMeasure :=
  ((v_int i).add (product_int e i).integral_prod_right).congr (coeff_eq e i)

theorem blend_int (e : oldMultiplierAbs) (d : ℝ) : Integrable (blend d) phaseMeasure :=
  integrable_finset_sum _ fun i _ => (q_int e i).const_mul (hat i d)

theorem blend_eq (e : oldMultiplierAbs) (x : PhaseInterval) :
    ∀ᵐ s ∂phaseMeasure, correction.error R x s = R x s + blend x s := by
  filter_upwards [ae_all_iff.mpr (coeff_eq e)] with s hs
  exact congrArg (R x s + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (hat i x * ·) (hs i))

#print axioms rows_of_mass

end
end VortexM2.Dozen
