import VortexM2.DozenSymmetry

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

theorem coeff_eq (e : oldMultiplierAbs) (i : Id) :
    ∀ᵐ s ∂phaseMeasure, correction.coeff R i s = q i s := by
  filter_upwards [(product_int e i).prod_left_ae,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 Real.pi) measurableSet_Ioc]
    with s hi hs
  have he : ∀ᵐ t ∂phaseMeasure,
      moment i s t = scaled i s t + Rank.product R (v i) (t,s) := by
    filter_upwards [Sector.regular_ae s] with t ht
    exact moment_eq i e s ht.1
  rw [q,integral_congr_ae he,integral_add (scale_int i ⟨hs.1.le,hs.2⟩) hi,scale_integral]
  rfl

def blend (d s : ℝ) := ∑ i : Id, hat i d * q i s
def defect (d s : ℝ) := s * Low.density 2 old d s - (d * B d) * blend d s

theorem error_zero (s : ℝ) : correction.error R zeroPhase s = 0 := by
  rw [Factors.error,R,physical_zero]
  change 0 + (∑ i : Id, hat i 0 * correction.coeff R i s) = 0
  simp [hat_zero]

theorem error_eq (e : oldMultiplierAbs) (x : PhaseInterval) (hp : 0 < (x:ℝ)) :
    ∀ᵐ s ∂phaseMeasure, - ((x:ℝ) * B x) * correction.error R x s = defect x s := by
  filter_upwards [ae_all_iff.mpr (coeff_eq e)] with s hs
  have he : (∑ i, (correction.u i).1 x * correction.coeff R i s) = blend x s :=
    Finset.sum_congr rfl fun i _ => congrArg (hat i x * ·) (hs i)
  rw [Factors.error,he,defect]
  let a := (x:ℝ) * B x
  change -a * (-a⁻¹ * (s * Low.density 2 old x s) + blend x s) = _
  have ha : a ≠ 0 := dne e ⟨hp,x.2.2⟩
  rw [mul_add,← mul_assoc,neg_mul_neg,mul_inv_cancel₀ ha,one_mul,neg_mul,sub_eq_add_neg]

end
end VortexM2.Dozen
