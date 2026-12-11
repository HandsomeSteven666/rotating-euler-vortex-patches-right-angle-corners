import VortexM2.StreamOrbitIdentity
import VortexM2.QuadrantIntegral

open Set MeasureTheory
namespace VortexM2
set_option maxHeartbeats 3000000

noncomputable def reflectedOrbitSum (z w : ℂ) : ℝ :=
  streamOrbitDifference z w + streamOrbitDifference z (Complex.conjLIE w)

theorem polarUnit_conj_apply (θ : ℝ) : Complex.conjLIE (polarUnit θ) = polarUnit (-θ) := by
  apply Complex.ext <;> simp [polarUnit]

theorem scaledPolar_conj (r θ : ℝ) :
    Complex.conjLIE ((r : ℂ)*polarUnit θ) = (r : ℂ)*polarUnit (-θ) := by
  change (starRingEnd ℂ) ((r : ℂ)*polarUnit θ) = _
  rw [map_mul, Complex.conj_ofReal]
  have h : (starRingEnd ℂ) (polarUnit θ) = polarUnit (-θ) :=
    polarUnit_conj_apply θ
  rw [h]

theorem expPolar_conj_apply (t θ : ℝ) :
    Complex.conjLIE (expPolar t θ) = expPolar t (-θ) := by
  exact scaledPolar_conj _ _

theorem reflectedOrbitSum_measurable (z : ℂ) : Measurable (reflectedOrbitSum z) := by
  have h : Measurable (streamOrbitDifference z) := by
    unfold streamOrbitDifference
    exact (((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).add
      (Real.measurable_log.comp (measurable_const.add measurable_id).norm)).sub
      (Real.measurable_log.comp (measurable_const.sub measurable_id).norm)).sub
      (Real.measurable_log.comp (measurable_const.add measurable_id).norm)
  exact h.add (h.comp Complex.conjLIE.continuous.measurable)

theorem scaledPolar_sq (r θ : ℝ) :
    (((r : ℂ)*polarUnit θ) : ℂ)^2 = ((r^2 : ℝ) : ℂ)*polarUnit (2*θ) := by
  rw [mul_pow, polarUnit_pow, Complex.ofReal_pow]
  norm_num

theorem scaledPolar_re (r θ : ℝ) : (((r : ℂ)*polarUnit θ) : ℂ).re = r*Real.cos θ := by
  simp [polarUnit, Complex.mul_re]

theorem scaledPolar_im (r θ : ℝ) : (((r : ℂ)*polarUnit θ) : ℂ).im = r*Real.sin θ := by
  simp [polarUnit, Complex.mul_im]

theorem scaledPolar_angles_inj {a b θ φ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ∈ Icc 0 Real.pi) (hφ : φ ∈ Icc 0 Real.pi)
    (he : (a : ℂ)*polarUnit θ = (b : ℂ)*polarUnit φ) : θ = φ := by
  have h := congrArg norm he
  simp only [norm_mul, polarUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, abs_of_pos hb] at h
  rw [← h] at he
  have H := congrArg Complex.re he
  rw [scaledPolar_re, scaledPolar_re, mul_right_inj' ha.ne'] at H
  exact Real.strictAntiOn_cos.injOn hθ hφ H

theorem reflectedOrbitSum_radial_continuous {G : ℝ → ℝ} {d t θ : ℝ}
    (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) (hθ0 : 0 < θ) (hθπ : θ < Real.pi/2)
    (hneq : d ≠ 2*θ) :
    ContinuousOn (fun r : ℝ => reflectedOrbitSum (expPolar (t/2) (d/2)) ((r : ℂ)*polarUnit θ))
      (Icc (cornerRadius G θ) 1) := by
  let z := expPolar (t/2) (d/2)
  let w := fun r : ℝ => (r : ℂ)*polarUnit θ
  let v := fun r : ℝ => Complex.conjLIE (w r)
  have hz : z^2 = expPolar t d := expPolar_half_sq t d
  have hv (r : ℝ) : v r = (r : ℂ)*polarUnit (-θ) := scaledPolar_conj r θ
  have hwc : Continuous w := Complex.continuous_ofReal.mul continuous_const
  have hvc : Continuous v := Complex.conjLIE.continuous.comp hwc
  have hw0 (r : ℝ) (hr : r ∈ Icc (cornerRadius G θ) 1) : (1 : ℂ) - (w r)^2 ≠ 0 := by
    have hs : 0 < Real.sin (2*θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hrad : cornerRadius G θ ≤ r := hr.1
    have hr0 : 0 < r := (show 0 < cornerRadius G θ from Real.exp_pos _).trans_le hrad
    intro H
    have hi := congrArg Complex.im (sub_eq_zero.mp H)
    simp only [w] at hi
    rw [Complex.one_im, scaledPolar_sq, scaledPolar_im] at hi
    exact (ne_of_gt (mul_pos (pow_pos hr0 2) hs)) hi.symm
  have hv0 (r : ℝ) (hr : r ∈ Icc (cornerRadius G θ) 1) : (1 : ℂ) - (v r)^2 ≠ 0 := by
    have hs : Real.sin (2*(-θ)) < 0 := by
      rw [show 2*(-θ) = -(2*θ) by ring, Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hrad : cornerRadius G θ ≤ r := hr.1
    have hr0 : 0 < r := (show 0 < cornerRadius G θ from Real.exp_pos _).trans_le hrad
    intro H
    have hi := congrArg Complex.im (sub_eq_zero.mp H)
    rw [Complex.one_im, hv, scaledPolar_sq, scaledPolar_im] at hi
    exact (ne_of_lt (mul_neg_of_pos_of_neg (pow_pos hr0 2) hs)) hi.symm
  have hwz (r : ℝ) (hr : r ∈ Icc (cornerRadius G θ) 1) : z^2 - (w r)^2 ≠ 0 := by
    have hrad : cornerRadius G θ ≤ r := hr.1
    have hr0 : 0 < r := (show 0 < cornerRadius G θ from Real.exp_pos _).trans_le hrad
    intro H
    have he := sub_eq_zero.mp H
    simp only [w] at he
    rw [hz, expPolar, scaledPolar_sq] at he
    exact hneq (scaledPolar_angles_inj (Real.exp_pos _) (pow_pos hr0 2)
      ⟨hd0,hdπ⟩ ⟨by linarith, by linarith⟩ he)
  have hvz (r : ℝ) (hr : r ∈ Icc (cornerRadius G θ) 1) : z^2 - (v r)^2 ≠ 0 := by
    have hs : Real.sin (2*(-θ)) < 0 := by
      rw [show 2*(-θ) = -(2*θ) by ring, Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hrad : cornerRadius G θ ≤ r := hr.1
    have hr0 : 0 < r := (show 0 < cornerRadius G θ from Real.exp_pos _).trans_le hrad
    intro H
    have hi := congrArg Complex.im (sub_eq_zero.mp H)
    rw [hz, expPolar, hv, scaledPolar_sq, scaledPolar_im, scaledPolar_im] at hi
    have hpos : 0 ≤ Real.exp (-t)*Real.sin d :=
      mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hdπ)
    have hneg := mul_neg_of_pos_of_neg (pow_pos hr0 2) hs
    linarith
  have hlog (a : ℂ) (u : ℝ → ℂ) (hc : Continuous u)
      (hn : ∀ r ∈ Icc (cornerRadius G θ) 1, a-(u r)^2 ≠ 0) :
      ContinuousOn (fun r => Real.log ‖a-(u r)^2‖) (Icc (cornerRadius G θ) 1) :=
    ((continuous_const.sub (hc.pow 2)).norm.continuousOn).log
      (fun r hr => norm_ne_zero_iff.mpr (hn r hr))
  have H := ((hlog 1 w hwc hw0).sub (hlog (z^2) w hwc hwz)).add
    ((hlog 1 v hvc hv0).sub (hlog (z^2) v hvc hvz))
  refine H.congr ?_
  intro r hr
  change streamOrbitDifference z (w r) + streamOrbitDifference z (v r) = _
  rw [streamOrbitDifference_sq (hw0 r hr) (hwz r hr),
    streamOrbitDifference_sq (hv0 r hr) (hvz r hr)]

#print axioms reflectedOrbitSum_radial_continuous
end VortexM2
