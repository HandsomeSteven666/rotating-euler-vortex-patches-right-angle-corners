import VortexM2.SourceEndpoint
import Mathlib.Data.Real.Pi.Bounds

open MeasureTheory Set
namespace VortexM2

noncomputable def heightAmp (a v : ℝ) : ℝ :=
  ‖(⟨Real.sinh (v/2), Real.sin (a/2)⟩ : ℂ)‖

theorem heightAmp_sq (a v : ℝ) :
    heightAmp a v ^2 = Real.sinh (v/2)^2+Real.sin (a/2)^2 := by
  unfold heightAmp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pow_two]

theorem kernelN_as_amplitude (a v : ℝ) : kernelN a v = 2*(heightAmp a v)^2 := by
  rw [heightAmp_sq, kernelN, show v=2*(v/2) by ring, show a=2*(a/2) by ring,
    Real.cosh_two_mul,Real.cos_two_mul']
  ring_nf
  have hc := Real.cosh_sq_sub_sinh_sq (v/2)
  have ht := Real.sin_sq_add_cos_sq (a/2)
  ring_nf at hc ht
  linarith

theorem heightAmp_abs_sinh_le (a v : ℝ) : |Real.sinh (v/2)| ≤ heightAmp a v := by
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ heightAmp a v from norm_nonneg _)).mp
  rw [sq_abs, heightAmp_sq]
  linarith [sq_nonneg (Real.sin (a/2))]

theorem heightAmp_abs_sin_le (a v : ℝ) : |Real.sin (a/2)| ≤ heightAmp a v := by
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ heightAmp a v from norm_nonneg _)).mp
  rw [sq_abs, heightAmp_sq]
  linarith [sq_nonneg (Real.sinh (v/2))]

theorem heightAmp_norm_shift (a v w : ℝ) :
    heightAmp a (v+w) ≤ Real.exp (|w|/2)*heightAmp a v+Real.sinh (|w|/2) := by
  let r := Real.sinh (v/2)
  let p := Real.sin (a/2)
  let cw := Real.cosh (w/2)
  let sw := Real.sinh (w/2)
  let cv := Real.cosh (v/2)
  let z : ℂ := ⟨r*cw,p⟩
  have hc : 1 ≤ cw := Real.one_le_cosh _
  have hcv : 0 ≤ cv := (Real.one_le_cosh _).trans' zero_le_one
  have hcw : 0 ≤ cw := zero_le_one.trans hc
  have hz : ‖z‖ ≤ cw*heightAmp a v := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcw (show 0 ≤ heightAmp a v from norm_nonneg _))).mp
    rw [mul_pow, heightAmp_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hc2 := pow_le_pow_left₀ zero_le_one hc 2
    dsimp [r,p,z]
    nlinarith only [mul_le_mul_of_nonneg_right hc2 (sq_nonneg p)]
  have hj : heightAmp a (v+w) = ‖z + ((cv*sw : ℝ) : ℂ)‖ := by
    unfold heightAmp
    congr 1
    apply Complex.ext
    · simp only [z, Complex.add_re, Complex.ofReal_re, r,cw,cv,sw]
      rw [show (v+w)/2=v/2+w/2 by ring,Real.sinh_add]
    · simp [z,p]
  have hcv' : cv ≤ 1+heightAmp a v := by
    have hh := Real.cosh_sq_sub_sinh_sq (v/2)
    have hh' : cv ≤ 1+|r| := by
      apply (sq_le_sq₀ hcv (show 0 ≤ 1+|r| by positivity)).mp
      dsimp [cv,r]
      rw [Real.cosh_sq, add_sq, sq_abs]
      nlinarith [abs_nonneg (Real.sinh (v/2))]
    have hr := heightAmp_abs_sinh_le a v
    linarith
  have hswabs : |sw| = Real.sinh (|w|/2) := by
    dsimp [sw]
    rw [Real.abs_sinh, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hce : cw+|sw| = Real.exp (|w|/2) := by
    rw [hswabs, ← Real.cosh_add_sinh]
    dsimp [cw]
    rw [← Real.cosh_abs (w/2), abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h2 : ‖((cv*sw : ℝ) : ℂ)‖ ≤ (1+heightAmp a v)*|sw| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcv]
    exact mul_le_mul_of_nonneg_right hcv' (abs_nonneg _)
  rw [hj]
  refine (norm_add_le _ _).trans ((add_le_add hz h2).trans_eq ?_)
  rw [← hce, ← hswabs]
  ring

theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ Real.sin x := by
  have hdiff (s : ℝ) : HasDerivAt (fun s => Real.sin s-(s-s^3/6))
      (Real.cos s-(1-s^2/2)) s := by
    convert (Real.hasDerivAt_sin s).sub
      ((hasDerivAt_id s).sub (((hasDerivAt_id s).pow 3).div_const 6)) using 1
    norm_num
    ring
  have hnon : ∀ s ∈ Ioo (0:ℝ) x, 0 ≤ deriv (fun s => Real.sin s-(s-s^3/6)) s := by
    intro s _
    rw [(hdiff s).deriv]
    exact sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  have hc : ContinuousOn (fun s : ℝ => Real.sin s-(s-s^3/6)) (Icc 0 x) := by fun_prop
  have h := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) x) hc
    (by simpa only [interior_Icc] using fun s (_ : s∈Ioo (0:ℝ) x) => (hdiff s).differentiableAt.differentiableWithinAt)
    (by simpa only [interior_Icc] using hnon)
  have hh := h ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simp only [Real.sin_zero, zero_pow, zero_div, sub_zero] at hh
  linarith

theorem sin_ge_ratio {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x/(1+x) ≤ Real.sin x := by
  apply le_trans _ (sin_cubic_lower hx0)
  apply (div_le_iff₀ (by positivity : 0 < 1+x)).mpr
  have hh : x*(1+x) ≤ 6 :=
    (mul_le_mul hx2 (show 1+x ≤ 3 by linarith) (by positivity) (by norm_num)).trans_eq (by norm_num)
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hh)]

theorem heightAmp_pos {a : ℝ} (ha : 0 < a) (hπ : a ≤ Real.pi) (v : ℝ) : 0 < heightAmp a v := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < a/2 by positivity) (by linarith [Real.pi_pos])
  exact hsin.trans_le (by simpa only [abs_of_pos hsin] using heightAmp_abs_sin_le a v)

theorem heightAmp_shift_ratio {a : ℝ} (ha : 0 < a) (hπ : a ≤ Real.pi) (v w : ℝ) :
    heightAmp a (v+w) ≤ Real.exp |w| * (1+|w|/a)*heightAmp a v := by
  let r := |w|/2
  let A := heightAmp a v
  let e := Real.exp r
  let k := |w|/a
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hA : 0 ≤ A := (heightAmp_pos ha hπ v).le
  have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < a/2 by positivity) (by linarith [Real.pi_pos])
  have ha2 : a/2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hlow : (a/2)/(1+a/2) ≤ A :=
    (sin_ge_ratio (by positivity) ha2).trans (by simpa only [abs_of_pos hsin] using heightAmp_abs_sin_le a v)
  have hrA : r ≤ (r+k)*A := by
    have hm := mul_le_mul_of_nonneg_left hlow (add_nonneg hr hk)
    have hh : (r+k)*((a/2)/(1+a/2)) = r := by
      dsimp [r,k]
      field_simp [ha.ne']
      ring
    rwa [hh] at hm
  have hsh : Real.sinh r ≤ e*r := by
    have hh := mul_le_mul_of_nonneg_left (exp_neg_mul_sinh_le r) he
    have hi : e*Real.exp (-r)=1 := by dsimp [e]; rw [← Real.exp_add]; simp
    rwa [← mul_assoc, hi, one_mul] at hh
  have he1 : 1+r ≤ e := by simpa only [add_comm] using Real.add_one_le_exp r
  have hmul : 1+r+k ≤ e*(1+k) := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ e by linarith) hk
    linarith
  have hh := (heightAmp_norm_shift a v w).trans (add_le_add_left hsh (e*A))
  calc
    heightAmp a (v+w) ≤ e*A+e*r := hh
    _ ≤ e*A+e*((r+k)*A) := add_le_add_left (mul_le_mul_of_nonneg_left hrA he) _
    _ = e*((1+r+k)*A) := by ring
    _ ≤ e*((e*(1+k))*A) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul hA) he
    _ = Real.exp |w| * (1+|w|/a)*heightAmp a v := by
      have heq : e*e = Real.exp |w| := by
        dsimp [e,r]; rw [← Real.exp_add]; congr 1; ring
      change e*(e*(1+k)*A)=Real.exp |w| * (1+k)*A
      rw [← heq]
      ring

theorem log_kernelN_height_shift_one_sided {a : ℝ} (ha : 0 < a) (hπ : a ≤ Real.pi) (v w : ℝ) :
    Real.log (kernelN a (v+w))-Real.log (kernelN a v) ≤
      2*|w|+2*Real.log (1+|w|/a) := by
  have h0 := heightAmp_pos ha hπ v
  have h1 := heightAmp_pos ha hπ (v+w)
  have hB : 0 < 1+|w|/a := by positivity
  have h := Real.log_le_log h1 (heightAmp_shift_ratio ha hπ v w)
  rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hB.ne') h0.ne',
    Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at h
  rw [kernelN_as_amplitude, kernelN_as_amplitude,
    Real.log_mul (by norm_num) (pow_ne_zero _ h0.ne'),
    Real.log_mul (by norm_num) (pow_ne_zero _ h1.ne'), Real.log_pow, Real.log_pow]
  norm_num
  linarith

theorem log_kernelN_height_shift {a : ℝ} (ha : 0 < a) (hπ : a ≤ Real.pi) (v w : ℝ) :
    |Real.log (kernelN a (v+w))-Real.log (kernelN a v)| ≤
      2*|w|+2*Real.log (1+|w|/a) := by
  have h := log_kernelN_height_shift_one_sided ha hπ v w
  have h' := log_kernelN_height_shift_one_sided ha hπ (v+w) (-w)
  rw [add_neg_cancel_right, abs_neg] at h'
  exact abs_le.mpr ⟨by linarith only [h'],h⟩

theorem log_kernelN_height_shift_periodic {a : ℝ} (ha : 0 < a) (h₂π : a < 2*Real.pi) (v w : ℝ) :
    |Real.log (kernelN a (v+w))-Real.log (kernelN a v)| ≤
      2*|w|+2*Real.log (1+|w|/(min a (2*Real.pi-a))) := by
  by_cases h : a ≤ Real.pi
  · rw [min_eq_left (by linarith)]
    exact log_kernelN_height_shift ha h v w
  · have hrev : 0 < 2*Real.pi-a := by linarith
    have hrevπ : 2*Real.pi-a ≤ Real.pi := by linarith [lt_of_not_ge h]
    have he (x : ℝ) : kernelN (2*Real.pi-a) x = kernelN a x := by
      unfold kernelN
      rw [show 2*Real.pi-a = -(a-2*Real.pi) by ring, Real.cos_neg,Real.cos_sub_two_pi]
    rw [min_eq_right (by linarith [lt_of_not_ge h]), ← he (v+w), ← he v]
    exact log_kernelN_height_shift hrev hrevπ v w

end VortexM2
#print axioms VortexM2.heightAmp_norm_shift
#print axioms VortexM2.sin_ge_ratio

#print axioms VortexM2.log_kernelN_height_shift_periodic
