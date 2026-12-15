import VortexM2.SoloSymmetry

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

theorem coeff_eq (e : Low.e3) :
    ∀ᵐ s ∂phaseMeasure, correction.coeff R 0 s = q s := by
  filter_upwards [(product_int e).prod_left_ae,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 Real.pi) measurableSet_Ioc]
    with s hi hs
  have he : ∀ᵐ t ∂phaseMeasure,
      moment s t = scaled s t + Rank.product R v (t,s) := by
    filter_upwards [Sector.regular_ae s] with t ht
    exact moment_eq e s ht.1
  rw [q,integral_congr_ae he,integral_add (scale_int ⟨hs.1.le,hs.2⟩) hi,scale_integral]
  rfl

def defect (d s : ℝ) :=
  s * Low.density 3 F d s - (d * B d) * u d * q s

theorem error_zero (s : ℝ) : correction.error R zeroPhase s = 0 := by
  rw [Factors.error,Fin.sum_univ_one,R,physical_zero]
  change 0 + u 0 * _ = 0
  simp [u]

theorem error_eq (e : Low.e3) (x : PhaseInterval) (hp : 0 < (x:ℝ)) :
    ∀ᵐ s ∂phaseMeasure, - ((x:ℝ) * B x) * correction.error R x s = defect x s := by
  filter_upwards [coeff_eq e] with s hs
  rw [Factors.error,Fin.sum_univ_one,hs,defect]
  let a := (x:ℝ) * B x
  change -a * (-a⁻¹ * (s * Low.density 3 F x s) + u x * q s) = _
  have ha : a ≠ 0 := dne e ⟨hp,x.2.2⟩
  rw [mul_add,← mul_assoc,neg_mul_neg,mul_inv_cancel₀ ha,one_mul]
  unfold a
  ring

end
end VortexM2.Solo
