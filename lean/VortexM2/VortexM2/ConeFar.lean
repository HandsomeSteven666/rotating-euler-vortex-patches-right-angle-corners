import VortexM2.ConeRay

/-! Integrate the leading term in the source height before estimating it.
The primitive of the unweighted U_y has fixed sign. The difference made
by dropping the weight contributes a bounded multiple of d². -/
open Set MeasureTheory
namespace VortexM2.Corner
open Sector
noncomputable section
variable {m : ℕ} {k s d t y b c : ℝ}

def base (k : ℝ) := 4*(3*Real.pi+2)+25*k
def lead (s b : ℝ) := kernelU s b - 1
def gamma (k c : ℝ) := c/(Real.cosh (k*Real.pi)*k^2+1)

theorem lead_pos (hk : 1 ≤ k) (hc : 0 < c) (hs : s ∈ Ioc 0 Real.pi)
    (hl : c*s ≤ b) (hb : b ≤ k*s) : gamma k c*s⁻¹ ≤ lead s b := by
  have hs0 := hs.1
  have hk0 : 0 < k := by linarith
  have hb0 := (mul_pos hc hs0).trans_le hl
  have hn : 0 < kernelN s b := kernelN_angle_pos hb0.ne' s
  have hu := cosh_sub_one_quad hb0.le (hb.trans (mul_le_mul_of_nonneg_left hs.2 hk0.le))
  have he : kernelN s b ≤ (Real.cosh (k*Real.pi)*k^2+1)*s^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hb 2)
      (by positivity : 0 ≤ Real.cosh (k*Real.pi))
    unfold kernelN
    nlinarith only [hu,h,one_sub_cos_le_quad s,sq_nonneg s]
  unfold gamma lead kernelU
  rw [add_sub_cancel_left,← div_eq_mul_inv]
  apply le_trans _ (div_le_div_of_nonneg_right (hl.trans (Real.self_le_sinh_iff.mpr hb0.le)) hn.le)
  convert div_le_div_of_nonneg_left (mul_pos hc hs0).le hn he using 1
  field_simp
  ring

theorem point (hm : 2 ≤ m) (hk : 1 ≤ k) (hs : s ∈ Ioc 0 Real.pi)
    (hd : 0 < d) (hfar : 4*d ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hy0 : 0 ≤ y) (hy : y ≤ k*s) :
    s * |weight m y * K m d t s y - (d^2-t^2)*kernelUy s y| ≤
      base k*d^2 + coeff k*d^3*(s^2)⁻¹ := by
  let A := (d^2-t^2)*kernelUy s y
  let B := 2*(t-height m t)*kernelU s y
  let R := K m d t s y - A - B
  let w := weight m y
  have hs0 := hs.1
  have hk0 : 0 < k := by linarith
  have hw : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := weight_le _ hy0
  have hR : |R| ≤ coeff k*(d^3/s^3) := by
    convert cubic hk hs.1 hs.2 hd.le hfar ht0 ht hy0 hy using 2
    unfold R A B K kernelCorrected
    ring
  have hR' : s*|w*R| ≤ coeff k*d^3*(s^2)⁻¹ := by
    rw [abs_mul,abs_of_pos hw]
    apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans hR)
      hs0.le).trans_eq
    field_simp
    ring
  have hB : s*|w*B| ≤ 4*(3*Real.pi+2)*d^2 := by
    have h1 := height_gap hm ht0
    have h2 : 2*(t-height m t) ≤ 4*d^2 := by nlinarith [h1.2,pow_le_pow_left₀ ht0 ht 2]
    unfold B
    rw [mul_left_comm w,abs_mul,abs_of_nonneg (by linarith [h1.1] : 0 ≤ 2*(t-height m t)),
      mul_left_comm s]
    exact (mul_le_mul h2 (hu hs hy0) (mul_nonneg hs0.le (abs_nonneg _))
      (by positivity)).trans_eq (by ring)
  have hA : s*|(w-1)*A| ≤ 25*k*d^2 := by
    have hbm : 2/(m:ℝ) ≤ 1 := by
      have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
      exact (div_le_one (by linarith)).mpr hm2
    have he : |w-1| ≤ k*s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hw1)]
      have hw2 : -(2/(m:ℝ))*y+1 ≤ w := Real.add_one_le_exp _
      linarith [mul_le_of_le_one_left hy0 hbm]
    have hu' : |kernelUy s y| ≤ 5/s^2 := kernelUy_abs_le_five_div_sq hs0 hs.2
    have hd' : |d^2-t^2| ≤ 5*d^2 := by
      rw [abs_le]
      constructor <;> nlinarith [pow_le_pow_left₀ ht0 ht 2]
    unfold A
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul he
      (mul_le_mul hd' hu' (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)) hs0.le).trans_eq ?_
    field_simp
    ring
  rw [show weight m y * K m d t s y - (d^2-t^2)*kernelUy s y =
    (w-1)*A + w*B + w*R by unfold R w A; ring]
  have h := (abs_add_le _ (w*R)).trans (add_le_add_right (abs_add_le ((w-1)*A) (w*B)) _)
  apply (mul_le_mul_of_nonneg_left h hs0.le).trans
  rw [mul_add,mul_add]
  unfold base
  linarith only [hR',hA,hB]

theorem column (hm : 2 ≤ m) (hk : 1 ≤ k) (hs : s ∈ Ioc 0 Real.pi)
    (hd : 0 < d) (hfar : 4*d ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hb0 : 0 ≤ b) (hb : b ≤ k*s) :
    |inner m d s b t - (d^2-t^2)*lead s b| ≤
      k*(base k*d^2 + coeff k*d^3*(s^2)⁻¹) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨a,u,v⟩ := regular_cos_angles (show d ∈ Icc 0 Real.pi by
    exact ⟨hd.le,by linarith [hs.2]⟩) hs (by linarith) (by linarith [hs.2])
  have hn (y : ℝ) := kernelN_ne_of_cos_lt a y
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (hn y)
      (kernelN_ne_of_cos_lt u (t-y)) (kernelN_ne_of_cos_lt v (t-y))).continuousAt
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) hn)
  have hK : Continuous (K m d t s) := hW.sub (continuous_const.mul hU)
  have hi : Continuous (kernelUy s) :=
    (continuous_const.sub (Real.continuous_cosh.mul continuous_const)).div
      ((Real.continuous_cosh.sub continuous_const).pow 2) (fun y => pow_ne_zero _ (hn y))
  have he : lead s b = ∫ y in (0:ℝ)..b, kernelUy s y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => kernelU_deriv_source s y (hn y))
      (hi.intervalIntegrable _ _),lead,show kernelU s 0 = 1 by simp [kernelU]]
  rw [he,Sector.inner,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (((weight_cont m).mul hK).intervalIntegrable _ _)
      ((hi.intervalIntegrable _ _).const_mul _),← Real.norm_eq_abs]
  apply integrated hb0 hb hs.1
  · unfold coeff base
    positivity
  exact fun y hy => point hm hk hs hd hfar ht0 ht hy.1.le (hy.2.trans hb)

#print axioms column
end
end VortexM2.Corner
