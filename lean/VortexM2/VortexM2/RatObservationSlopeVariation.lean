import VortexM2.RatChebSlopeMidpoint
import VortexM2.TraceObservationVariation

open Set Finset
namespace VortexM2

theorem regularCenterZ_lipschitz {d₁ d₂ : ℝ} (h₁ : d₁∈Ico (5/2:ℝ) Real.pi)
    (h₂ : d₂∈Ico (5/2:ℝ) Real.pi) : |centerZ d₂-centerZ d₁|≤|d₂-d₁| := by
  have hd (d : ℝ) (h : d∈Ico (5/2:ℝ) Real.pi) : HasDerivAt centerZ
      ((1-d/Real.pi)/centerA d * centerZ d^2) d :=
    centerZ_deriv (by linarith [h.1]) h.2.le
  have hb (d : ℝ) (h : d∈Ico (5/2:ℝ) Real.pi) : ‖deriv centerZ d‖≤1 := by
    have hd0 : 0<d := by linarith [h.1]
    have hq0 : 0≤1-d/Real.pi := sub_nonneg.mpr ((div_le_iff₀ Real.pi_pos).2 (by simpa using h.2.le))
    have hq1 : 1-d/Real.pi≤1 := by linarith [div_pos hd0 Real.pi_pos]
    have hA : 1≤centerA d := by
      have hf : d/(2*Real.pi)≤1/2 := (div_le_iff₀ (by positivity : 0<2*Real.pi)).2 (by linarith [h.2])
      unfold centerA
      have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-d/(2*Real.pi) by linarith) hd0.le
      linarith [h.1]
    have hZ := centerZ_range hd0 h.2.le
    have hZ2 : centerZ d^2≤1 := pow_le_one₀ hZ.1.le hZ.2
    rw [(hd d h).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul ((div_le_iff₀ (by linarith : 0<centerA d)).2
      (by simpa only [one_mul] using hq1.trans hA)) hZ2 (sq_nonneg _) zero_le_one).trans_eq (by norm_num)
  simpa only [Real.norm_eq_abs,one_mul] using (convex_Ico (5/2:ℝ) Real.pi).norm_image_sub_le_of_norm_deriv_le
    (fun d h => (hd d h).differentiableAt) hb h₁ h₂

theorem regularInitialHeight_lipschitz {d₁ d₂ : ℝ} (h₁ : d₁∈Ico (5/2:ℝ) Real.pi)
    (h₂ : d₂∈Ico (5/2:ℝ) Real.pi) : |initialNewtonProfile d₂-initialNewtonProfile d₁|≤22*|d₂-d₁| := by
  simpa only [Real.norm_eq_abs] using (convex_Ico (5/2:ℝ) Real.pi).norm_image_sub_le_of_norm_deriv_le
    (fun d h => (initial_profile_hasDeriv (by linarith [h.1]) h.2).differentiableAt)
    (fun d h => by rw [Real.norm_eq_abs]; exact initial_real_slope_bound ⟨by linarith [h.1],h.2⟩) h₁ h₂

set_option maxRecDepth 10000 in
theorem absNewCenterCoeff_cap : (Finset.range 96).sum (fun n => |newCoefficients.getD n 0|)≤3 := by
  decide +kernel

theorem regularCenterPoly_bound {z : ℝ} (h : z∈Ioo (0:ℝ) 1) : |centerPolynomial newCoefficients z|≤3 := by
  unfold centerPolynomial
  rw [show newCoefficients.length=96 by decide]
  have hc : (Finset.range 96).sum (fun n => (|newCoefficients.getD n 0|:ℝ))≤3 := by
    exact_mod_cast absNewCenterCoeff_cap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans hc)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (chebEval_abs_le_one k (by linarith [h.1]) (by linarith [h.2]))

theorem abs_diff_mul_obs (a b c d : ℝ) :
    |a*b-c*d|≤|a| *|b-d|+|d| *|a-c| := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,mul_comm |a-c| |d|])

theorem regularMonoExpr_lipschitz {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    |monoExpr newCoefficients y-monoExpr newCoefficients x|≤1014*|y-x| := by
  let P := centerPolynomial newCoefficients
  have hh (z : ℝ) : monoExpr newCoefficients z = 1-(z+z^2)*P z-z^3*deriv P z := by
    rw [monoExpr_eq]
    unfold P
    ring
  have hP := newCenterPolynomial_lipschitz hx hy
  have hPd := newCenterPolynomial_deriv_lipschitz hx hy
  have hPx : |P x|≤3 := regularCenterPoly_bound hx
  have hPdx : |deriv P x|≤21 := by simpa only [P,Real.norm_eq_abs] using newCenterPolynomial_deriv_bound hx
  have hx0 := hx.1.le
  have hy0 := hy.1.le
  have h0 : |y+y^2|≤2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [hy.1,hy.2,(pow_le_one₀ hy.1.le hy.2.le : y^2≤1)]
  have h1 : |y^3|≤1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hy.1.le hy.2.le
  have h2 : |(y+y^2)-(x+x^2)|≤3*|y-x| := by
    rw [show (y+y^2)-(x+x^2)=(1+y+x)*(y-x) by ring,abs_mul,abs_of_nonneg (by linarith [hx.1,hy.1])]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2,hy.2]) (abs_nonneg _)
  have h3 : |y^3-x^3|≤3*|y-x| := by
    rw [show y^3-x^3=(y*y+y*x+x*x)*(y-x) by ring,abs_mul,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hm := mul_le_mul hy.2.le hx.2.le hx.1.le (by norm_num : (0:ℝ)≤1)
    nlinarith only [hm,(pow_le_one₀ hx.1.le hx.2.le : x^2≤1),(pow_le_one₀ hy.1.le hy.2.le : y^2≤1)]
  have e1 := (abs_diff_mul_obs (y+y^2) (P y) (x+x^2) (P x)).trans
    (add_le_add (mul_le_mul h0 hP (abs_nonneg _) (by norm_num))
      (mul_le_mul hPx h2 (abs_nonneg _) (by norm_num)))
  have e2 := (abs_diff_mul_obs (y^3) (deriv P y) (x^3) (deriv P x)).trans
    (add_le_add (mul_le_mul h1 hPd (abs_nonneg _) (by norm_num))
      (mul_le_mul hPdx h3 (abs_nonneg _) (by norm_num)))
  rw [hh,hh,show 1-(y+y^2)*P y-y^3*deriv P y-(1-(x+x^2)*P x-x^3*deriv P x) =
      -((y+y^2)*P y-(x+x^2)*P x+(y^3*deriv P y-x^3*deriv P x)) by ring,abs_neg]
  exact (abs_add_le _ _).trans (by linarith only [e1,e2])

#print axioms regularCenterZ_lipschitz
#print axioms regularMonoExpr_lipschitz

theorem regularMonoExpr_abs {z : ℝ} (hz : z∈Ioo (0:ℝ) 1) :
    |monoExpr newCoefficients z|≤28 := by
  let P := centerPolynomial newCoefficients
  have hEq : monoExpr newCoefficients z = 1-(z+z^2)*P z-z^3*deriv P z := by
    rw [monoExpr_eq]
    unfold P
    ring
  have hz0 := hz.1.le
  have hA : |z+z^2|≤2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hz.2,(pow_le_one₀ hz0 hz.2.le : z^2≤1)]
  have hB : |z^3|≤1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hz0 hz.2.le
  have hP : |P z|≤3 := regularCenterPoly_bound hz
  have hPd : |deriv P z|≤21 := by simpa only [P,Real.norm_eq_abs] using newCenterPolynomial_deriv_bound hz
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  have h1 := abs_sub (1:ℝ) ((z+z^2)*P z)
  rw [abs_mul] at h1
  rw [abs_mul]
  simp only [abs_one] at h1
  have h2 := mul_le_mul hA hP (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  have h3 := mul_le_mul hB hPd (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  linarith only [h1,h2,h3]

theorem regularInitialSlope_lipschitz {d₁ d₂ : ℝ} (h₁ : d₁∈Ico (5/2:ℝ) Real.pi)
    (h₂ : d₂∈Ico (5/2:ℝ) Real.pi) :
    |deriv initialNewtonProfile d₂-deriv initialNewtonProfile d₁|≤1100*|d₂-d₁| := by
  have hd₁ : d₁∈Ioo (0:ℝ) Real.pi := ⟨by linarith [h₁.1],h₁.2⟩
  have hd₂ : d₂∈Ioo (0:ℝ) Real.pi := ⟨by linarith [h₂.1],h₂.2⟩
  have hZ₁ : centerZ d₁∈Ioo (0:ℝ) 1 := ⟨(centerZ_range hd₁.1 h₁.2.le).1,centerZ_lt_one_interior hd₁.1 h₁.2⟩
  have hZ₂ : centerZ d₂∈Ioo (0:ℝ) 1 := ⟨(centerZ_range hd₂.1 h₂.2.le).1,centerZ_lt_one_interior hd₂.1 h₂.2⟩
  have hM := (regularMonoExpr_lipschitz hZ₁ hZ₂).trans
    (mul_le_mul_of_nonneg_left (regularCenterZ_lipschitz h₁ h₂) (by norm_num : (0:ℝ)≤1014))
  have hQ : |1-d₂/Real.pi|≤1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ Real.pi_pos).2 (by simpa using h₂.2.le)))]
    linarith [div_pos hd₂.1 Real.pi_pos]
  have hD : |(1-d₂/Real.pi)-(1-d₁/Real.pi)|≤|d₂-d₁| := by
    rw [show (1-d₂/Real.pi)-(1-d₁/Real.pi)=-(d₂-d₁)/Real.pi by ring,abs_div,abs_neg,
      abs_of_pos Real.pi_pos]
    exact div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_d2])
  rw [initial_profile_deriv_eq_mono hd₂,initial_profile_deriv_eq_mono hd₁]
  exact (abs_diff_mul_obs _ _ _ _).trans (by
    have H1 := mul_le_mul hQ hM (abs_nonneg _) zero_le_one
    have H2 := mul_le_mul (regularMonoExpr_abs hZ₁) hD (abs_nonneg _) (by norm_num : (0:ℝ)≤28)
    linarith only [H1,H2,abs_nonneg (d₂-d₁)])

#print axioms regularInitialSlope_lipschitz
end VortexM2
