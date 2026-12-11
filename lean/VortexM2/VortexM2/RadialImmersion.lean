import VortexM2.RootProfileSeam
import VortexM2.RotatingTestChain

namespace VortexM2
open Set Filter
open scoped Topology

noncomputable def quadrantBoundaryParam (G : ℝ → ℝ) (t : ℝ) : ℂ :=
  (Real.exp (-seamProfile G (2*t)/2) : ℂ) * polarUnit t

theorem radial_chart_derivative {R : ℝ → ℝ} {t v : ℝ}
    (hR : HasDerivAt R v t) (hpos : 0 < R t) :
    HasDerivAt (fun s => (R s : ℂ) * polarUnit s)
      (((v : ℂ)+(R t : ℂ)*Complex.I)*polarUnit t) t ∧
        ((v : ℂ)+(R t : ℂ)*Complex.I)*polarUnit t ≠ 0 := by
  have hcast := Complex.ofRealCLM.hasFDerivAt (x:=R t) |>.comp_hasDerivAt t hR
  have hmul := hcast.mul (polarUnit_hasDerivAt t)
  refine ⟨?_,?_⟩
  · change HasDerivAt (fun s => (R s : ℂ) * polarUnit s)
      (((v:ℂ)+(R t:ℂ)*Complex.I)*polarUnit t) t
    convert hmul using 1
    simp only [Complex.ofRealCLM_apply,Function.comp_apply]; ring
  · apply mul_ne_zero
    · intro h
      have hi := congrArg Complex.im h
      simp [Complex.add_im,Complex.mul_im] at hi
      exact hpos.ne' hi
    · exact norm_ne_zero_iff.mp (by rw [polarUnit_norm]; norm_num)

theorem rootQuadrantParam_regular
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    ContDiffAt ℝ 1 (quadrantBoundaryParam G) t ∧ deriv (quadrantBoundaryParam G) t ≠ 0 := by
  dsimp only
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  let R := fun s : ℝ => Real.exp (-seamProfile G (2*s)/2)
  have hseam : ContDiffAt ℝ 1 (seamProfile G) (2*t) := by
    rcases lt_trichotomy (2*t) Real.pi with hlt | heq | hgt
    · have hh := rootProfile_contDiffAt_interior x hx hz A hA
        (show 2*t∈Ioo (0:ℝ) Real.pi from ⟨by linarith [ht.1], hlt⟩)
      apply hh.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hlt] with s hs
      simp [G,seamProfile,min_eq_left (show s ≤ 2*Real.pi-s by linarith)]
    · rw [heq]
      exact rootProfile_seam_contDiffAt x hx hz A hA
    · have hh := rootProfile_contDiffAt_interior x hx hz A hA
        (show 2*Real.pi-2*t∈Ioo (0:ℝ) Real.pi from ⟨by linarith [ht.2],by linarith⟩)
      have hlin : ContDiffAt ℝ 1 (fun s : ℝ => 2*Real.pi-s) (2*t) :=
        (contDiff_const.sub contDiff_id : ContDiff ℝ 1 (fun s : ℝ => 2*Real.pi-s)).contDiffAt
      apply (hh.comp (2*t) hlin).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hgt] with s hs
      simp [G,seamProfile,min_eq_right (show 2*Real.pi-s ≤ s by linarith)]
  have hlin : ContDiffAt ℝ 1 (fun s : ℝ => 2*s) t :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun s : ℝ => 2*s)).contDiffAt
  have hR : ContDiffAt ℝ 1 R t :=
    Real.contDiff_exp.contDiffAt.comp t ((hseam.comp t hlin).neg.div_const 2)
  have hp : ContDiffAt ℝ 1 polarUnit t := by
    have hC := Complex.ofRealCLM.contDiff (n:=1)
    have H := (hC.comp Real.contDiff_cos).add
      ((hC.comp Real.contDiff_sin).mul (contDiff_const (c:=Complex.I)))
    have heq : polarUnit = (fun s : ℝ => (Real.cos s : ℂ) + (Real.sin s : ℂ)*Complex.I) := by
      funext s
      apply Complex.ext <;> simp only [polarUnit,Function.comp_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofRealCLM_apply,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add]
    rw [heq]
    exact H.contDiffAt
  have hr : HasDerivAt R (deriv R t) t :=
    (hR.differentiableAt (by norm_num)).hasDerivAt
  have hI := radial_chart_derivative hr (Real.exp_pos _)
  refine ⟨(Complex.ofRealCLM.contDiff.contDiffAt.comp t hR).mul hp,?_⟩
  change deriv (fun s => (R s : ℂ)*polarUnit s) t ≠ 0
  rw [hI.1.deriv]
  exact hI.2

#print axioms radial_chart_derivative
#print axioms rootQuadrantParam_regular
end VortexM2
