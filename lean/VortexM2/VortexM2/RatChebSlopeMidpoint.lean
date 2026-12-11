import VortexM2.ChebSecondDerivative

open Set Finset Polynomial
namespace VortexM2
open RatInterval Polynomial.Chebyshev

theorem cheb_deriv_as_poly (n : ℕ) (x : ℝ) :
    deriv (chebEval n) x = (T ℝ (n:ℤ)).derivative.eval x := by
  rw [show chebEval n = fun y => (T ℝ (n:ℤ)).eval y from funext (chebEval_eq_poly n),
    Polynomial.deriv]

theorem centerPolynomial_hasDeriv_deriv (c : List ℚ) (x : ℝ) :
    HasDerivAt (deriv (centerPolynomial c))
      ((Finset.range c.length).sum fun n =>
        (c.getD n 0:ℝ)*4*(T ℝ (n:ℤ)).derivative.derivative.eval (2*x-1)) x := by
  have h (z : ℝ) : deriv (centerPolynomial c) z = (Finset.range c.length).sum
      (fun n => (c.getD n 0:ℝ)*2*(T ℝ (n:ℤ)).derivative.eval (2*z-1)) := by
    rw [(centerPolynomial_hasDerivAt c z).deriv]
    simp_rw [cheb_deriv_as_poly]
  rw [funext h]
  apply HasDerivAt.sum
  intro n _
  have hi : HasDerivAt (fun t : ℝ => 2*t-1) 2 x := by
    simpa only [id,mul_one] using ((hasDerivAt_id x).const_mul 2).sub_const 1
  have H := (((T ℝ (n:ℤ)).derivative.hasDerivAt (2*x-1)).comp x hi).const_mul
    ((c.getD n 0:ℝ)*2)
  convert H using 1
  ring

def absSecondWeight (n : ℕ) : ℚ := 4*|(newCoefficients.getD n 0)| *(n:ℚ)^4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem absSecondWeight_cap : (Finset.range 96).sum absSecondWeight≤900 := by decide +kernel

theorem newCenterPolynomial_second_bound {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    ‖deriv (deriv (centerPolynomial newCoefficients)) x‖≤900 := by
  rw [(centerPolynomial_hasDeriv_deriv _ _).deriv,show newCoefficients.length=96 by decide,Real.norm_eq_abs]
  have hq : |2*x-1|<1 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ht : (Finset.range 96).sum (fun n => (absSecondWeight n:ℝ))≤900 := by exact_mod_cast absSecondWeight_cap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans ht)
  have he : (absSecondWeight n:ℝ) = 4*|(newCoefficients.getD n 0:ℝ)| *(n:ℝ)^4 := by
    unfold absSecondWeight
    push_cast
    rfl
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  have H := mul_le_mul_of_nonneg_left (T_poly_second_deriv_abs n hq)
    (show 0≤|(newCoefficients.getD n 0:ℝ)| *4 by positivity)
  nlinarith

theorem newCenterPolynomial_deriv_lipschitz {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    |deriv (centerPolynomial newCoefficients) y-deriv (centerPolynomial newCoefficients) x|≤900*|y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (centerPolynomial_hasDeriv_deriv newCoefficients t).differentiableAt)
      (fun _ ht => newCenterPolynomial_second_bound ht) hx hy

def centerPolyDerivMidpoint (bits : ℕ) (z : RatInterval) : RatInterval :=
  ((centerPolyDerivGrid (bits+128) newCoefficients (point z.midpoint)).widen
    (900*(z.hi-z.lo)/2)).snap bits

theorem centerPolyDerivMidpoint_sound (bits : ℕ) {z : RatInterval} {x : ℝ}
    (hx : z.Encloses x) (hl : 0<z.lo) (hu : z.hi<1) :
    (centerPolyDerivMidpoint bits z).Encloses (deriv (centerPolynomial newCoefficients) x) := by
  have h0 : 0<(z.lo:ℝ) := by exact_mod_cast hl
  have h1 : (z.hi:ℝ)<1 := by exact_mod_cast hu
  have hq := midpoint_le_bounds (a:=z) (by exact_mod_cast hx.1.trans hx.2)
  have hql : (z.lo:ℝ)≤(z.midpoint:ℝ) := by exact_mod_cast hq.1
  have hqu : (z.midpoint:ℝ)≤(z.hi:ℝ) := by exact_mod_cast hq.2
  have H := newCenterPolynomial_deriv_lipschitz ⟨h0.trans_le hql,hqu.trans_lt h1⟩
      ⟨h0.trans_le hx.1,hx.2.trans_lt h1⟩
  have hd : |x-(z.midpoint:ℝ)|≤((z.hi:ℝ)-z.lo)/2 := by
    unfold RatInterval.midpoint
    push_cast
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  apply encloses_snap
  apply encloses_widen (centerPolyDerivGrid_sound _ _ (encloses_point _))
  push_cast
  exact H.trans (by linarith [mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤900)])

#print axioms centerPolyDerivMidpoint_sound
end VortexM2
