import VortexM2.RotatingTestChain
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set MeasureTheory
namespace VortexM2
set_option maxHeartbeats 750000

noncomputable def rotatingTransform (Ω : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1,polarUnit (Ω*p.1)*p.2)

theorem rotatingTransform_norm (Ω : ℝ) (p : ℝ × ℂ) :
    ‖rotatingTransform Ω p‖ = ‖p‖ := by
  simp only [rotatingTransform,Prod.norm_def,norm_mul,polarUnit_norm,one_mul]

theorem rotatingTransform_continuous (Ω : ℝ) : Continuous (rotatingTransform Ω) :=
  continuous_fst.prodMk ((polarUnit_continuous.comp (continuous_const.mul continuous_fst)).mul continuous_snd)

theorem compactSupport_of_support_bounded_ball {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [Zero F] {f : E → F} {R : ℝ}
    (hf : Function.support f ⊆ Metric.closedBall (0 : E) R) :
    HasCompactSupport f := by
  exact (isCompact_closedBall (0:E) R).of_isClosed_subset isClosed_closure
    (closure_minimal hf Metric.isClosed_closedBall)

theorem rotatingTransform_preservesCompactSupport {E : Type*} [Zero E]
    (Ω : ℝ) {f : ℝ × ℂ → E} (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ rotatingTransform Ω) := by
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall (0 : ℝ × ℂ)
  apply compactSupport_of_support_bounded_ball (R := R)
  intro p hp
  have hn := hR (subset_tsupport f (show rotatingTransform Ω p ∈ Function.support f from hp))
  rw [Metric.mem_closedBall,dist_zero_right,rotatingTransform_norm] at hn
  rwa [Metric.mem_closedBall,dist_zero_right]

theorem compactSupport_pullback_time {φ : ℝ × ℂ → ℝ}
    (hs : HasCompactSupport φ) (Ω : ℝ) (y : ℂ) :
    HasCompactSupport (fun t => pullbackTest Ω φ t y) := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0 : ℝ × ℂ)
  apply compactSupport_of_support_bounded_ball (R := R)
  intro t ht
  have h := hR (subset_tsupport φ (show (t,polarUnit (Ω*t)*y) ∈ Function.support φ from ht))
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_max_left _ _).trans h

theorem compactSupport_pullback_space {φ : ℝ × ℂ → ℝ}
    (hs : HasCompactSupport φ) (Ω t : ℝ) :
    HasCompactSupport (pullbackTest Ω φ t) := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0 : ℝ × ℂ)
  apply compactSupport_of_support_bounded_ball (R := R)
  intro y hy
  have h := hR (subset_tsupport φ (show (t,polarUnit (Ω*t)*y) ∈ Function.support φ from hy))
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,norm_mul,polarUnit_norm,one_mul] at h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_max_right _ _).trans h

theorem contDiff_pullback_space {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ) (Ω t : ℝ) :
    ContDiff ℝ ⊤ (pullbackTest Ω φ t) := by
  let e := unitComplexRotation (polarUnit (Ω*t)) (polarUnit_norm _)
  exact hφ.comp (contDiff_const.prodMk e.toContinuousLinearMap.contDiff)

noncomputable def pulledTimeDerivative (Ω : ℝ) (φ : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ :=
  fderiv ℝ φ (rotatingTransform Ω p)
    (1,polarUnit (Ω*p.1)*((Ω:ℂ)*Complex.I*p.2))

theorem pulledTimeDerivative_continuous {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (Ω : ℝ) : Continuous (pulledTimeDerivative Ω φ) := by
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hv : Continuous (fun p : ℝ × ℂ => polarUnit (Ω*p.1)*((Ω:ℂ)*Complex.I*p.2)) :=
    (polarUnit_continuous.comp (continuous_const.mul continuous_fst)).mul
      (continuous_const.mul continuous_snd)
  exact (hd.comp (rotatingTransform_continuous Ω)).clm_apply
    (continuous_const.prodMk hv)

theorem pulledTimeDerivative_compactSupport {φ : ℝ × ℂ → ℝ}
    (hs : HasCompactSupport φ) (Ω : ℝ) : HasCompactSupport (pulledTimeDerivative Ω φ) := by
  have hh := rotatingTransform_preservesCompactSupport Ω (hs.fderiv ℝ)
  apply hh.mono'
  intro p hp
  contrapose! hp
  have hz : fderiv ℝ φ (rotatingTransform Ω p) = 0 := image_eq_zero_of_nmem_tsupport (f := fderiv ℝ φ ∘ rotatingTransform Ω) hp
  rw [Function.nmem_support]
  simp [pulledTimeDerivative,hz]

theorem pulledTimeDerivative_integral_zero {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hs : HasCompactSupport φ) (Ω : ℝ) (y : ℂ) :
    (∫ t : ℝ, pulledTimeDerivative Ω φ (t,y)) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => pullbackTest Ω φ s y)
      (pulledTimeDerivative Ω φ (t,y)) t := pullbackTest_timeDerivative hφ Ω t y
  have hc := compactSupport_pullback_time hs Ω y
  have hcont : Continuous (fun t => pullbackTest Ω φ t y) :=
    continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hdc : Continuous (fun t => pulledTimeDerivative Ω φ (t,y)) :=
    (pulledTimeDerivative_continuous hφ Ω).comp (continuous_id.prodMk continuous_const)
  have hcs : HasCompactSupport (fun t => pulledTimeDerivative Ω φ (t,y)) := by
    have hEq : (fun t => pulledTimeDerivative Ω φ (t,y)) =
        deriv (fun s => pullbackTest Ω φ s y) := funext (fun t => (hd t).deriv.symm)
    rw [hEq]
    exact hc.deriv
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hdc.integrable_of_hasCompactSupport hcs) (hcont.integrable_of_hasCompactSupport hc)

#print axioms pulledTimeDerivative_integral_zero
end VortexM2
