import VortexM2.RatChebDerivative
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Set Polynomial
namespace VortexM2
open Polynomial.Chebyshev

theorem chebEval_eq_poly (n : ℕ) (x : ℝ) : chebEval n x = (T ℝ (n:ℤ)).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebEval,T_zero]
  | one => simp [chebEval,T_one]
  | more n h0 h1 =>
    have h1' : chebEval (n+1) x = (T ℝ ((n:ℤ)+1)).eval x := by exact_mod_cast h1
    have he : ((n+2:ℕ):ℤ)=(n:ℤ)+2 := by norm_cast
    rw [he,T_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_ofNat,chebEval,h0,h1']

theorem U_add_two_balanced (n : ℤ) : U ℝ (n+2) = U ℝ n + 2*T ℝ (n+2) := by
  have h1 := U_add_two ℝ n
  have h2 := T_eq_U_sub_X_mul_U ℝ (n+2)
  rw [show n+2-1=n+1 by omega] at h2
  linear_combination -h1-2*h2

theorem T_poly_deriv_abs (n : ℕ) {x : ℝ} (hx : |x|<1) :
    |(T ℝ (n:ℤ)).derivative.eval x| ≤ (n:ℝ)^2 := by
  have h := chebEval_deriv_abs_le n hx
  rw [show chebEval n = fun y => (T ℝ (n:ℤ)).eval y from funext (chebEval_eq_poly n),
    Polynomial.deriv] at h
  exact h

theorem U_poly_deriv_abs (n : ℕ) {x : ℝ} (hx : |x|<1) :
    |(U ℝ (n:ℤ)).derivative.eval x| ≤ ((n:ℝ)+1)^3 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U_zero]
  | one => norm_num [U_one,derivative_mul]
  | more n ih _ =>
    have he : ((n+2:ℕ):ℤ)=(n:ℤ)+2 := by norm_cast
    rw [he,U_add_two_balanced,derivative_add,derivative_mul]
    simp only [derivative_ofNat,zero_mul,zero_add,eval_add,eval_mul,eval_ofNat]
    refine (abs_add_le _ _).trans ?_
    have H := T_poly_deriv_abs (n+2) hx
    rw [he] at H
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    push_cast at H ⊢
    nlinarith [ih,H,sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]

theorem T_poly_second_deriv_abs (n : ℕ) {x : ℝ} (hx : |x|<1) :
    |(T ℝ (n:ℤ)).derivative.derivative.eval x| ≤ (n:ℝ)^4 := by
  cases n with
  | zero => simp [T_zero]
  | succ n =>
    have h := T_derivative_eq_U (R:=ℝ) (n+1:ℤ)
    rw [show ((n:ℤ)+1)-1=(n:ℤ) by omega] at h
    have he : ((n+1:ℕ):ℤ)=(n:ℤ)+1 := by norm_cast
    have hscalar : (((n:ℤ)+1:ℤ):ℝ[X]) = C ((n:ℝ)+1) := by
      push_cast
      simp only [map_add,map_natCast,map_one]
    rw [he,h,hscalar,derivative_C_mul,eval_mul,eval_C,abs_mul]
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)]
    calc
      _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^3 := mul_le_mul_of_nonneg_left (U_poly_deriv_abs n hx) (by positivity)
      _ = _ := by push_cast; ring

#print axioms T_poly_second_deriv_abs
end VortexM2
