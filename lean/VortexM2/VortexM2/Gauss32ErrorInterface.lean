import VortexM2.ExactGauss32

open Set MeasureTheory Polynomial Finset
namespace VortexM2

/-- Arithmetic/interface for the archived 32-node, radius-2 signed rule.
    The analytic Taylor/Chebyshev coefficients must be enclosed separately. -/
theorem gauss32_radius_two_error
    {f : ℝ→ℝ} (hf : IntervalIntegrable f volume 0 1)
    {p : ℝ[X]} (hp : p.natDegree<64)
    {a : ℝ→ℕ→ℝ} {M : ℝ}
    (hTail : ∀ s∈Icc (0:ℝ) 1, f s-p.eval s=∑' k, a s k)
    (hCoeff : ∀ s∈Icc (0:ℝ) 1, ∀ k, ‖a s k‖≤(2*M)*(1/2:ℝ)^(64+k)) :
    |(∫ s in (0:ℝ)..1, f s)-(∑ i : Fin 32, gauss32Weight i*f (gauss32Node i))| ≤
        (8/2^64)*M := by
  have hE (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : |f s-p.eval s|≤(2*M)*(1/2:ℝ)^64/(1-1/2) := by
    rw [hTail s hs,← Real.norm_eq_abs]
    exact quadrature_geometric_tail (by norm_num) (by norm_num) (hCoeff s hs)
  have h := quadrature_positive_truncation_error (J:=Finset.univ) (p:=p.eval)
    (by norm_num : (0:ℝ)≤1) hf ((quad_poly_continuous p).intervalIntegrable _ _)
      (fun i _ => gauss32Weight_nonnegative i)
      (fun i _ => Ioo_subset_Icc_self (gauss32Node_interior i))
      (by simpa only [sub_zero] using gauss32Weight_mass)
      (gauss32_exact_polynomial hp) hE
  convert h using 1
  ring

#print axioms gauss32_radius_two_error
end VortexM2
