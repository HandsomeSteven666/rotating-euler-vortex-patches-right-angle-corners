import VortexM2.ActualAngularBoundary

open Set MeasureTheory
namespace VortexM2

theorem signedPolarBoundaryLog_eq_ratio {d t s : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi)
    (hs : s∈Icc (0:ℝ) Real.pi) (hne : s≠d) :
    signedPolarBoundaryLog d t s =
      (Real.log (kernelDminus d t s (initialNewtonProfile s)) -
       Real.log (kernelDplus d t s (initialNewtonProfile s)))/2 := by
  let y := initialNewtonProfile s
  let z := expPolar (t/2) (d/2)
  let w := expPolar (y/2) (s/2)
  let w' := expPolar (y/2) ((-s)/2)
  have h₁ : expPolar t d-expPolar y s ≠ 0 :=
    expPolar_sub_ne_of_angle (by linarith [hs.1,hd.2,Real.pi_pos])
      (by linarith [hs.2,hd.1,Real.pi_pos]) (sub_ne_zero.mpr hne)
  have h₂ : expPolar t d-expPolar y (-s) ≠ 0 :=
    expPolar_sub_ne_of_angle (by linarith [hs.2,hd.2])
      (by linarith [hs.1,hd.1,Real.pi_pos]) (by intro he; linarith [hs.1,hd.1])
  have hp : (z-w)*(z+w) ≠ 0 := by
    rw [show (z-w)*(z+w)=z^2-w^2 by ring,show z^2=expPolar t d from expPolar_half_sq _ _,
      show w^2=expPolar y s from expPolar_half_sq _ _]
    exact h₁
  have hp' : (z-w')*(z+w') ≠ 0 := by
    rw [show (z-w')*(z+w')=z^2-w'^2 by ring,show z^2=expPolar t d from expPolar_half_sq _ _,
      show w'^2=expPolar y (-s) from expPolar_half_sq _ _]
    exact h₂
  have hpos (q : ℝ) (h : expPolar t d-expPolar y q≠0) : 0<kernelN (q-d) (t-y) := by
    have hp' := pow_pos (norm_pos_iff.mpr h) 2
    rw [norm_sq_expPolar_sub] at hp'
    exact (mul_pos_iff_of_pos_left (by positivity : 0<2*Real.exp (-(t+y)))).mp hp'
  change Real.log ‖z-w‖+Real.log ‖z-expPolar (y/2) ((s+2*Real.pi)/2)‖-
      Real.log ‖z-w'‖-Real.log ‖z-expPolar (y/2) ((2*Real.pi-s)/2)‖ = _
  rw [show (s+2*Real.pi)/2=s/2+Real.pi by ring, expPolar_add_pi,
    show (2*Real.pi-s)/2=(-s)/2+Real.pi by ring, expPolar_add_pi]
  change Real.log ‖z-w‖+Real.log ‖z-(-w)‖-Real.log ‖z-w'‖-Real.log ‖z-(-w')‖ = _
  simp only [sub_neg_eq_add]
  rw [show Real.log ‖z-w‖+Real.log ‖z+w‖-Real.log ‖z-w'‖-Real.log ‖z+w'‖ =
    (Real.log ‖z-w‖+Real.log ‖z+w‖)-(Real.log ‖z-w'‖+Real.log ‖z+w'‖) by ring,
    paired_log_norm (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
    paired_log_norm (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),
    show z^2=expPolar t d from expPolar_half_sq _ _,
    show w^2=expPolar y s from expPolar_half_sq _ _,
    show w'^2=expPolar y (-s) from expPolar_half_sq _ _,
    log_norm_expPolar_sub _ _ _ _ (hpos s h₁), log_norm_expPolar_sub _ _ _ _ (hpos (-s) h₂)]
  unfold kernelDminus kernelDplus kernelN
  rw [show -s-d=-(s+d) by ring,Real.cos_neg]
  ring

theorem initial_angular_boundary_ratio {d t : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi) (ht : 0≤t) :
    fderiv ℝ (polarStreamResidual initialNewtonProfile) (d,t) (1,0) =
    (1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi,
      ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        (Real.exp (-initialNewtonProfile s)*
          (Real.log (kernelDplus d t s (initialNewtonProfile s))-
           Real.log (kernelDminus d t s (initialNewtonProfile s))))) := by
  rw [initial_angular_boundary_identity hd ht]
  have heq : (∫ s in (0:ℝ)..Real.pi,
      ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        (Real.exp (-initialNewtonProfile s)*signedPolarBoundaryLog d t s)) =
    ∫ s in (0:ℝ)..Real.pi, -(1/2:ℝ)*(((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        (Real.exp (-initialNewtonProfile s)*
          (Real.log (kernelDplus d t s (initialNewtonProfile s))-
           Real.log (kernelDminus d t s (initialNewtonProfile s))))) := by
    apply intervalIntegral.integral_congr_ae'
    · have hn : ∀ᵐ s : ℝ ∂volume, s≠d := by rw [ae_iff]; simp
      filter_upwards [hn] with s hsd hs
      rw [signedPolarBoundaryLog_eq_ratio hd ⟨hs.1.le,hs.2⟩ hsd]
      ring
    · exact ae_of_all _ (fun s hs => False.elim (by linarith [hs.1,hs.2,Real.pi_pos]))
  rw [heq,intervalIntegral.integral_const_mul]
  ring

#print axioms initial_angular_boundary_ratio
end VortexM2
