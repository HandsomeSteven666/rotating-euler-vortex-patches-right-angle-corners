import VortexM2.RatActualProfile
import VortexM2.ConcreteTraceRealSlope

open Set Finset
namespace VortexM2
open RatInterval

theorem newCenterPolynomial_deriv_bound {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    ‖deriv (centerPolynomial newCoefficients) x‖≤21 := by
  rw [(centerPolynomial_hasDerivAt _ _).deriv,show newCoefficients.length=96 by decide,Real.norm_eq_abs]
  have hq : |2*x-1|<1 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ht : (Finset.range 96).sum (fun n => (absoluteRealSlopeWeight n:ℝ))≤21 := by
    exact_mod_cast absoluteRealSlopeWeight_cap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans ht)
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have he : (absoluteRealSlopeWeight n:ℝ) = |(newCoefficients.getD n 0:ℝ)| *(2+2*(n:ℝ)^2) := by
    unfold absoluteRealSlopeWeight
    push_cast
    rfl
  rw [he]
  have hh := chebEval_deriv_abs_le n hq
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤|(newCoefficients.getD n 0:ℝ)| *2 by positivity),
    abs_nonneg (newCoefficients.getD n 0:ℝ)]

theorem newCenterPolynomial_lipschitz {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    |centerPolynomial newCoefficients y-centerPolynomial newCoefficients x|≤21*|y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (centerPolynomial_hasDerivAt newCoefficients t).differentiableAt)
      (fun _ ht => newCenterPolynomial_deriv_bound ht) hx hy

def centerPolyMidpoint (bits : ℕ) (z : RatInterval) : RatInterval :=
  ((centerPolyFast (bits+128) newCoefficients (point z.midpoint)).widen
    (21*(z.hi-z.lo)/2)).snap bits

theorem centerPolyMidpoint_sound (bits : ℕ) {z : RatInterval} {x : ℝ}
    (hx : z.Encloses x) (hl : 0<z.lo) (hu : z.hi<1) :
    (centerPolyMidpoint bits z).Encloses (centerPolynomial newCoefficients x) := by
  have h0 : 0<(z.lo:ℝ) := by exact_mod_cast hl
  have h1 : (z.hi:ℝ)<1 := by exact_mod_cast hu
  have hq := midpoint_le_bounds (a:=z) (by exact_mod_cast hx.1.trans hx.2)
  have hql : (z.lo:ℝ)≤(z.midpoint:ℝ) := by exact_mod_cast hq.1
  have hqu : (z.midpoint:ℝ)≤(z.hi:ℝ) := by exact_mod_cast hq.2
  have H := newCenterPolynomial_lipschitz ⟨h0.trans_le hql,hqu.trans_lt h1⟩
      ⟨h0.trans_le hx.1,hx.2.trans_lt h1⟩
  have hd : |x-(z.midpoint:ℝ)|≤((z.hi:ℝ)-z.lo)/2 := by
    unfold RatInterval.midpoint
    push_cast
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  apply encloses_snap
  apply encloses_widen (centerPolyFast_sound _ _ (encloses_point _))
  push_cast
  exact H.trans (by linarith [mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤21)])

#print axioms centerPolyMidpoint_sound
end VortexM2
