import VortexM2.LayerEnvelope
import VortexM2.Stage9

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

open Wall

def prefix8 : List ℤ :=
  [-14790313680995317000000000000,4401185093081361000000000000,
    4266235159906460000000000000,-2293337042365729000000000000,
    -155636398604342640000000000,598713327808726440000000000,
    -228254460517946160000000000,-17006413786082470000000000]

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem short_list : Low.decode prefix8 = oldCoefficients.take 8 := by decide +kernel

theorem tail_small : ((oldCoefficients.drop 8).map abs).sum ≤ 1/100 := by decide +kernel

def poly := Arc.factor prefix8

theorem validated :
    scan (add poly [0,-8100*tick]) unit 12 12 = true ∧
    Layer.cells (mul (-1) (mul (-1) poly)) (18100*tick) 16 8 8 = true := by
  decide +kernel

theorem err (hz : z ∈ Icc 0 1) :
    |1-z*centerPolynomial oldCoefficients z-P poly z| ≤ z*(1/100) := by
  have ht := (weighted_abs_tail (oldCoefficients.drop 8) (oldCoefficients.take 8).length
    hz.1 hz.2).trans (Rat.cast_le (K := ℝ) |>.mpr tail_small)
  have he (a : List ℚ) : QPoly.eval (QPoly.weightedCheb 0 a) z = centerPolynomial a z := by
    rw [QPoly.eval_weightedCheb]
    simp [centerPolynomial]
  have ha := weighted_append (oldCoefficients.take 8) (oldCoefficients.drop 8) 0 z
  rw [List.take_append_drop,he,he,zero_add] at ha
  rw [poly,Arc.factor_eq,short_list,ha]
  rw [show ∀ a b : ℝ, 1-z*(a+b)-(1-z*a) = -(z*b) from by intros; ring,
    abs_neg,abs_mul,abs_of_nonneg hz.1]
  push_cast at ht
  exact mul_le_mul_of_nonneg_left ht hz.1

theorem near_factor (hz : z ∈ Icc 0 1) :
    1+8/10*z ≤ 1-z*centerPolynomial oldCoefficients z := by
  have h := scan_ok validated.1 (by decide) (by decide) (z := z) (by norm_num; exact hz)
  rw [sum_val,val,val,val] at h
  have he := (abs_le.mp (err hz)).1
  unfold P unit at he
  norm_num [unit,tick] at h he
  linarith only [h,he]

theorem far_factor (hz : z ∈ Icc (1/2) 1) :
    18/10 ≤ 1-z*centerPolynomial oldCoefficients z := by
  have he := (abs_le.mp (err (z := z) ⟨by linarith [hz.1],hz.2⟩)).1
  have hh := Layer.cells_ok (p := mul (-1) poly) (l := -18100) (n := 16) (a := 8) (j := 8)
    (by decide) (by decide) (by simpa using validated.2)
    (z := z) (by norm_num; exact hz)
  unfold P at hh he
  rw [mul_val] at hh
  norm_num [unit] at hh he
  linarith only [he,hh,hz.2]

end
end VortexM2.Ceiling
