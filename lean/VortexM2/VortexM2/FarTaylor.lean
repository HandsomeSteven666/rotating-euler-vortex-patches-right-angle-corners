import VortexM2.RayRemainder
import Mathlib.Analysis.Calculus.MeanValue

open Set
namespace VortexM2

theorem unit_taylor_bound {f f1 f2 f3 : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ q ∈ Icc (0:ℝ) 1, HasDerivAt f (f1 q) q)
    (h1 : ∀ q ∈ Icc (0:ℝ) 1, HasDerivAt f1 (f2 q) q)
    (h2 : ∀ q ∈ Icc (0:ℝ) 1, HasDerivAt f2 (f3 q) q)
    (h3 : ∀ q ∈ Icc (0:ℝ) 1, |f3 q| ≤ C) :
    |f 1-f 0-f1 0-f2 0/2| ≤ C := by
  let A (q : ℝ) := f q - f 0 - q*f1 0 - q^2*(f2 0/2)
  let A1 (q : ℝ) := f1 q-f1 0-q*f2 0
  let A2 (q : ℝ) := f2 q-f2 0
  have hA (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : HasDerivAt A (A1 q) q := by
    have ht := hasDerivAt_id q
    have hh := (((h0 q hq).sub_const (f 0)).sub (ht.mul_const (f1 0))).sub
      ((ht.pow 2).mul_const (f2 0/2))
    convert hh using 1
    simp only [A1, id, one_mul]
    ring
  have hA1 (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : HasDerivAt A1 (A2 q) q := by
    simpa only [A1, A2, one_mul] using
      (((h1 q hq).sub_const (f1 0)).sub ((hasDerivAt_id q).mul_const (f2 0)))
  have hA2 (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : HasDerivAt A2 (f3 q) q :=
    (h2 q hq).sub_const (f2 0)
  have step {g g' : ℝ → ℝ} (hd : ∀ q ∈ Icc (0:ℝ) 1, HasDerivAt g (g' q) q)
      (hg : g 0 = 0) (hb : ∀ q ∈ Icc (0:ℝ) 1, |g' q| ≤ C) :
      ∀ q ∈ Icc (0:ℝ) 1, |g q| ≤ C := by
    intro q hq
    have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, by norm_num⟩
    have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => by simpa only [Real.norm_eq_abs] using hb x hx)
      hz hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hq.1, hg, sub_zero] at h
    exact h.trans (mul_le_of_le_one_right hC hq.2)
  have h2B := step hA2 (by simp [A2]) h3
  have h1B := step hA1 (by simp [A1]) h2B
  have hfB := step hA (by simp [A]) h1B
  simpa only [A, one_mul, one_pow] using hfB 1 ⟨by norm_num, le_rfl⟩

noncomputable def centeredRay (D T s y q : ℝ) : ℝ :=
  kernelCorrected (q*D) (q*T) s y - 2*(q*T-correctionH (q*T))*kernelU s y

noncomputable def centeredRaySlope (D T s y q : ℝ) : ℝ :=
  2*T-pairedLogSlope D T s y q-2*T*kernelU s y

noncomputable def centeredRaySecond (D T s y q : ℝ) : ℝ :=
  -(logSecond (rayPair (-D) T s y q) (rayPairSlope (-D) T s y q) (rayPairSecond (-D) T s y q)) -
    logSecond (rayPair D T s y q) (rayPairSlope D T s y q) (rayPairSecond D T s y q)

theorem centeredRay_deriv (D T s y q : ℝ)
    (hm : rayPair (-D) T s y q ≠ 0) (hp : rayPair D T s y q ≠ 0) :
    HasDerivAt (centeredRay D T s y) (centeredRaySlope D T s y q) q := by
  have hT := (hasDerivAt_id q).mul_const T
  have hc := (correctionH_deriv (q*T)).comp q hT
  have h := (corrected_ray_hasDerivAt D T s y q hm hp).sub
    ((((hT.sub hc).const_mul 2)).mul_const (kernelU s y))
  convert h using 1
  simp only [centeredRaySlope, correctedRaySlope, one_mul]
  ring

theorem centeredRaySlope_deriv (D T s y q : ℝ)
    (hm : rayPair (-D) T s y q ≠ 0) (hp : rayPair D T s y q ≠ 0) :
    HasDerivAt (centeredRaySlope D T s y) (centeredRaySecond D T s y q) q := by
  have hh := (((rayLogSlope_deriv (-D) T s y q hm).add
    (rayLogSlope_deriv D T s y q hp)).const_sub (2*T)).sub_const (2*T*kernelU s y)
  convert hh using 1
  unfold centeredRaySecond
  ring

theorem centeredRaySecond_deriv (D T s y q : ℝ)
    (hm : rayPair (-D) T s y q ≠ 0) (hp : rayPair D T s y q ≠ 0) :
    HasDerivAt (centeredRaySecond D T s y) (-rayLogThird (-D) T s y q-rayLogThird D T s y q) q :=
  ((rayLogSecond_deriv (-D) T s y q hm).neg).sub (rayLogSecond_deriv D T s y q hp)

theorem centeredRay_remainder {s d t y C : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (hd : 0 ≤ d) (hfar : 4*d ≤ s) (hC : 0 ≤ C)
    (hbound : ∀ q ∈ Icc (0:ℝ) 1, |-rayLogThird (-d) t s y q-rayLogThird d t s y q| ≤ C) :
    |kernelCorrected d t s y - (d^2-t^2)*kernelUy s y - 2*(t-correctionH t)*kernelU s y| ≤ C := by
  have hv (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      rayPair (-d) t s y q ≠ 0 ∧ rayPair d t s y q ≠ 0 := by
    have hpos : 0 < 9*s^2/(8*Real.pi^2) := by positivity
    exact ⟨(hpos.trans_le (far_Dminus_pos hs.le hsπ hd hfar hq.1 hq.2)).ne',
      (hpos.trans_le (far_Dplus_pos hs.le hsπ hd hfar hq.1 hq.2)).ne'⟩
  have h := unit_taylor_bound hC (fun q hq => centeredRay_deriv d t s y q (hv q hq).1 (hv q hq).2)
    (fun q hq => centeredRaySlope_deriv d t s y q (hv q hq).1 (hv q hq).2)
    (fun q hq => centeredRaySecond_deriv d t s y q (hv q hq).1 (hv q hq).2) hbound
  have hzero : centeredRay d t s y 0 = 0 := by
    simp only [centeredRay, zero_mul, correctionH, neg_zero, Real.exp_zero, sub_self,
      kernelCorrected, kernelW, kernelDminus, kernelDplus, kernelN, zero_sub,
      Real.cosh_neg, sub_zero, add_zero, zero_add]
    ring
  have hSlope : centeredRaySlope d t s y 0 = 0 := by
    simp only [centeredRaySlope, pairedLogSlope_at_zero, kernelU, div_eq_mul_inv]
    ring
  have hn : kernelN s y ≠ 0 := by
    have hq : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, by norm_num⟩
    simpa only [rayPair_at_zero] using (hv 0 hq).2
  have hSecond : centeredRaySecond d t s y 0 = 2*(d^2-t^2)*kernelUy s y := by
    have hh := correctedRaySecond_at_zero d t s y hn
    simp only [correctedRaySecond, zero_mul, neg_zero, Real.exp_zero, mul_one] at hh
    unfold centeredRaySecond
    linarith
  rw [hzero, hSlope, hSecond] at h
  simp only [centeredRay, one_mul, sub_zero] at h
  convert h using 1
  ring

end VortexM2
#print axioms VortexM2.centeredRay_remainder
