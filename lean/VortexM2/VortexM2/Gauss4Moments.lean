import VortexM2.ArchiveForcingFormula
import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Finset
namespace VortexM2

theorem integral_unit_monomial_sum (n k : ℕ) (c : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, (Finset.range n).sum (fun i => c i*x^(i+k))) =
    (Finset.range n).sum (fun i => c i/((i:ℝ)+(k:ℝ)+1)) := by
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num [Nat.cast_add,div_eq_mul_inv,mul_assoc]
  · intro i hi
    exact (continuous_const.mul (continuous_id.pow (i+k))).intervalIntegrable _ _

noncomputable def gauss4Coeffs (i : ℕ) : ℝ := ([1/70,-2/7,9/7,-2,1] : List ℝ).getD i 0

noncomputable def gauss4NodePoly (x : ℝ) : ℝ := x^4-2*x^3+9/7*x^2-2/7*x+1/70

noncomputable def gauss4SquareCoeffs (i : ℕ) : ℝ :=
  ([1/4900,-2/245,29/245,-194/245,692/245,-40/7,46/7,-4,1] : List ℝ).getD i 0

theorem gauss4NodePoly_sum (x : ℝ) :
    gauss4NodePoly x = (Finset.range 5).sum (fun i => gauss4Coeffs i*x^i) := by
  norm_num [gauss4NodePoly,gauss4Coeffs,Finset.sum_range_succ]
  ring

theorem gauss4NodePoly_sq_sum (x : ℝ) :
    gauss4NodePoly x ^ 2 = (Finset.range 9).sum (fun i => gauss4SquareCoeffs i*x^i) := by
  norm_num [gauss4NodePoly,gauss4SquareCoeffs,Finset.sum_range_succ]
  ring

theorem gauss4NodePoly_orthogonal (k : ℕ) (hk : k < 4) :
    (∫ x in (0:ℝ)..1, x^k*gauss4NodePoly x) = 0 := by
  have he : (fun x : ℝ => x^k*gauss4NodePoly x) =
      fun x => (Finset.range 5).sum (fun i => gauss4Coeffs i*x^(i+k)) := by
    funext x
    rw [gauss4NodePoly_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  rw [he,integral_unit_monomial_sum]
  interval_cases k <;> norm_num [gauss4Coeffs,Finset.sum_range_succ]

theorem gauss4NodePoly_square_integral :
    (∫ x in (0:ℝ)..1, gauss4NodePoly x^2) = 1/44100 := by
  have he : (fun x : ℝ => gauss4NodePoly x^2) =
      fun x => (Finset.range 9).sum (fun i => gauss4SquareCoeffs i*x^(i+0)) := by
    funext x
    simpa only [Nat.add_zero] using gauss4NodePoly_sq_sum x
  rw [he,integral_unit_monomial_sum]
  norm_num [gauss4SquareCoeffs,Finset.sum_range_succ]

#print axioms gauss4NodePoly_orthogonal
#print axioms gauss4NodePoly_square_integral
end VortexM2
