import VortexM2.PositiveQuadratureError

open Finset MeasureTheory
namespace VortexM2

/-- Coefficients of the shifted Legendre polynomial (P_{32}(2x-1)). -/
def gauss32Coeffs (i : ℕ) : ℚ :=
  (-1:ℚ)^(32-i)*(Nat.choose 32 i:ℚ)*(Nat.choose (32+i) i:ℚ)

noncomputable def gauss32Legendre (x : ℝ) : ℝ :=
  (Finset.range 33).sum (fun i => ((gauss32Coeffs i:ℚ):ℝ)*x^i)

theorem gauss32_moments_exact (k : Fin 32) :
    ((Finset.range 33).sum (fun i => gauss32Coeffs i/((i:ℚ)+(k.val:ℚ)+1))) = 0 := by
  fin_cases k <;> decide +kernel

theorem gauss32_orthogonal_monomial (k : ℕ) (hk : k<32) :
    (∫ x in (0:ℝ)..1, x^k*gauss32Legendre x) = 0 := by
  have he : (fun x : ℝ => x^k*gauss32Legendre x) =
      fun x => (Finset.range 33).sum (fun i => (gauss32Coeffs i:ℝ)*x^(i+k)) := by
    funext x
    rw [gauss32Legendre,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  rw [he,integral_unit_monomial_sum]
  exact_mod_cast gauss32_moments_exact (⟨k,hk⟩ : Fin 32)

#print axioms gauss32_moments_exact
#print axioms gauss32_orthogonal_monomial
end VortexM2
