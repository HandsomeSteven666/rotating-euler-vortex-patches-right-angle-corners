import VortexM2.ShortMonotoneCertificate

namespace VortexM2
open QPoly
open scoped BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem short_mono_leaf1 :
    lowerCheckShort (linearComp (1/2) (1/4) shortMonoFactor) 18 (1/2) = true := by
  decide +kernel

theorem short_mono_leaf2 :
    lowerCheckShort (linearComp (3/4) (1/4) shortMonoFactor) 18 (1/2) = true := by
  decide +kernel

theorem short_mono_min {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1/2:ℝ) ≤ eval shortMonoFactor z := by
  by_cases h : z ≤ 1/2
  · have H := lowerCheckShort_sound _ _ _ short_mono_leaf0 (t:=2*z) (by linarith) (by linarith)
    rw [eval_linearComp] at H
    norm_num at H ⊢
    convert H using 1; ring
  by_cases h' : z ≤ 3/4
  · have H := lowerCheckShort_sound _ _ _ short_mono_leaf1 (t:=4*z-2) (by linarith) (by linarith)
    rw [eval_linearComp] at H
    norm_num at H ⊢
    convert H using 1; ring
  · have H := lowerCheckShort_sound _ _ _ short_mono_leaf2 (t:=4*z-3) (by linarith) (by linarith)
    rw [eval_linearComp] at H
    norm_num at H ⊢
    convert H using 1; ring

noncomputable def monoTerm (n : ℕ) (z : ℝ) : ℝ :=
  (z+z^2)*chebEval n (2*z-1)+2*z^3*deriv (chebEval n) (2*z-1)

noncomputable def monoExpr (c : List ℚ) (z : ℝ) : ℝ :=
  1-(Finset.range c.length).sum (fun n => (c.getD n 0 : ℝ)*monoTerm n z)

theorem monoTerm_bound (n : ℕ) {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    |monoTerm n z| ≤ 2+2*(n:ℝ)^2 := by
  have hx : |2*z-1|<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have ht' := chebEval_abs_le_one n (x:=2*z-1) (by linarith) (by linarith)
  have hd := chebEval_deriv_abs_le n hx
  have hA : 0 ≤ z+z^2 := by positivity
  have hB : 0 ≤ 2*z^3 := by positivity
  have hA' : z+z^2 ≤ 2 := by nlinarith [sq_nonneg (1-z)]
  have hz3 : z^3 ≤ 1 := by exact pow_le_one₀ h0.le h1.le
  unfold monoTerm
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB]
  have h₁ := mul_le_mul hA' ht' (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  have h₂ := mul_le_mul (show 2*z^3≤2 by linarith) hd (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  linarith

theorem centerPolynomial_hasDerivAt (c : List ℚ) (z : ℝ) :
    HasDerivAt (centerPolynomial c)
      ((Finset.range c.length).sum fun n => (c.getD n 0 : ℝ)*2*deriv (chebEval n) (2*z-1)) z := by
  unfold centerPolynomial
  apply HasDerivAt.sum
  intro n _
  have hi : HasDerivAt (fun x : ℝ => 2*x-1) 2 z := by
    simpa only [id,mul_one] using ((hasDerivAt_id z).const_mul 2).sub_const 1
  have h := (((chebEval_differentiable n).differentiableAt.hasDerivAt).comp z hi).const_mul
    (c.getD n 0 : ℝ)
  convert h using 1
  ring

theorem monoExpr_eq (c : List ℚ) (z : ℝ) :
    monoExpr c z = 1-z*centerPolynomial c z-
      z^2*(centerPolynomial c z+z*deriv (centerPolynomial c) z) := by
  rw [(centerPolynomial_hasDerivAt c z).deriv]
  unfold monoExpr monoTerm centerPolynomial
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have h₁ := Finset.mul_sum (s:=Finset.range c.length)
    (f:=fun n => (c.getD n 0 : ℝ)*chebEval n (2*z-1)) (a:=z+z^2)
  have h₂ := Finset.mul_sum (s:=Finset.range c.length)
    (f:=fun n => (c.getD n 0 : ℝ)*2*deriv (chebEval n) (2*z-1)) (a:=z^3)
  -- Pull out the two scalar factors by pointwise ring normalization.
  have h1 : (Finset.range c.length).sum
     (fun n => (c.getD n 0 : ℝ)*((z+z^2)*chebEval n (2*z-1))) =
     (z+z^2)*(Finset.range c.length).sum (fun n => (c.getD n 0 : ℝ)*chebEval n (2*z-1)) := by
    rw [h₁]; apply Finset.sum_congr rfl; intro n hn; ring
  have h2 : (Finset.range c.length).sum
     (fun n => (c.getD n 0 : ℝ)*(2*z^3*deriv (chebEval n) (2*z-1))) =
      z^3*(Finset.range c.length).sum (fun n => (c.getD n 0 : ℝ)*2*deriv (chebEval n) (2*z-1)) := by
    rw [h₂]; apply Finset.sum_congr rfl; intro n hn; ring
  rw [h1,h2]
  ring

theorem short_mono_factor_eq (z : ℝ) : eval shortMonoFactor z = monoExpr shortMonoCoeffs z := by
  have hD := eval_hasDerivAt shortMonoProfile z
  have hEq : eval shortMonoProfile = centerPolynomial shortMonoCoeffs :=
    funext shortMonoProfile_eval
  rw [monoExpr_eq,← hEq, hD.deriv]
  simp only [shortMonoFactor,eval_add,eval_scale,eval,Rat.cast_one,Rat.cast_zero,Rat.cast_neg,
    zero_mul,add_zero,zero_add,neg_mul,one_mul,sub_eq_add_neg]
  ring

#print axioms short_mono_min
#print axioms monoTerm_bound
#print axioms short_mono_factor_eq
end VortexM2
