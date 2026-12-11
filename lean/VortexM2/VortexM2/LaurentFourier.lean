import VortexM2.RegularPanelJoukowski
import Mathlib.Analysis.Fourier.AddCircle

open Set MeasureTheory Complex
open scoped Topology
namespace VortexM2

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable def unitCircleTrace (H : ℂ→ℂ) (x : AddCircle (2*Real.pi)) : ℂ :=
  H (fourier 1 x)

theorem fourier_eq_circleMap_zpow (k : ℤ) (θ : ℝ) :
    @fourier (2*Real.pi) k (θ : AddCircle (2*Real.pi)) = (circleMap 0 1 θ)^k := by
  rw [fourier_coe_apply]
  rw [circleMap,zero_add,Complex.ofReal_one,one_mul,← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

theorem annularCoeff_eq_fourierCoeff (H : ℂ→ℂ) (k : ℤ) :
    annularCoeff H 1 k = fourierCoeff (unitCircleTrace H) k := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add,unitCircleTrace,fourier_eq_circleMap_zpow,zpow_one,Complex.real_smul]
  unfold annularCoeff circleIntegral
  simp only [deriv_circleMap,smul_eq_mul]
  have hh (θ : ℝ) :
      (circleMap 0 1 θ * Complex.I)*(H (circleMap 0 1 θ)*(circleMap 0 1 θ)^(-(k+1))) =
      Complex.I*((circleMap 0 1 θ)^(-k)*H (circleMap 0 1 θ)) := by
    have hz : circleMap 0 1 θ ≠ 0 := circleMap_ne_center (by norm_num)
    calc
      _ = Complex.I*((circleMap 0 1 θ)^(1:ℤ)*(circleMap 0 1 θ)^(-(k+1))*H (circleMap 0 1 θ)) := by
        rw [zpow_one]
        ring
      _ = _ := by rw [← zpow_add₀ hz]; congr 3; omega
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul]
  push_cast
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero]; ring

#print axioms annularCoeff_eq_fourierCoeff
end VortexM2
