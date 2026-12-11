import VortexM2.BiotSavartIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
open Set MeasureTheory Filter
namespace VortexM2

theorem polarUnit_nonzero (θ : ℝ) : polarUnit θ≠0 := by
  intro h
  have hn := polarUnit_norm θ
  rw [h,norm_zero] at hn
  norm_num at hn

theorem polarUnit_continuous : Continuous polarUnit := by
  have hh : Continuous (fun θ : ℝ => (Real.cos θ : ℂ)+(Real.sin θ : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
  refine hh.congr (fun θ => ?_)
  unfold polarUnit
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

theorem rotatingSet_preimage (D : Set ℂ) (Ω t : ℝ) :
    rotatingSet D Ω t = (fun z => (polarUnit (Ω*t))⁻¹*z) ⁻¹' D := by
  let a := polarUnit (Ω*t)
  have ha : a≠0 := polarUnit_nonzero _
  ext z
  change z∈(fun w : ℂ => a*w) '' D ↔ a⁻¹*z∈D
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa only [←mul_assoc,inv_mul_cancel₀ ha,one_mul] using hw
  · intro hz
    exact ⟨a⁻¹*z,hz,by change a*(a⁻¹*z)=z; rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]⟩

theorem measurable_vorticity_pair {D : Set ℂ} (hD : MeasurableSet D) (Ω : ℝ) :
    Measurable (fun p : ℝ × ℂ => vorticity D Ω p.1 p.2) := by
  let f := fun p : ℝ × ℂ => (polarUnit (Ω*p.1))⁻¹*p.2
  have hf : Continuous f := by
    apply Continuous.mul _ continuous_snd
    exact (polarUnit_continuous.comp (continuous_const.mul continuous_fst)).inv₀
      (fun p => polarUnit_nonzero _)
  have h : (fun p : ℝ × ℂ => vorticity D Ω p.1 p.2) =
      (f ⁻¹' D).indicator (fun _ => 1) := by
    funext p
    unfold vorticity
    rw [rotatingSet_preimage]
    rfl
  rw [h]
  exact measurable_const.indicator (hD.preimage hf.measurable)

theorem measurable_velocity_pair {D : Set ℂ} (hD : MeasurableSet D) (Ω : ℝ) :
    Measurable (fun p : ℝ × ℂ => velocity D Ω p.1 p.2) := by
  let S : Set ((ℝ × ℂ) × ℂ) := {q | (polarUnit (Ω*q.1.1))⁻¹*q.2∈D}
  let F : (ℝ × ℂ) × ℂ → ℂ := fun q => biotSavartKernel (q.1.2-q.2)
  have hp : Continuous (fun q : (ℝ × ℂ) × ℂ => (polarUnit (Ω*q.1.1))⁻¹*q.2) := by
    exact ((polarUnit_continuous.comp (continuous_const.mul (continuous_fst.comp continuous_fst))).inv₀
      (fun _ => polarUnit_nonzero _)).mul continuous_snd
  have hS : MeasurableSet S := hD.preimage hp.measurable
  have hF : Measurable F :=
    biotSavartKernel_measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hi := ((hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℂ))).measurable
  convert hi using 1
  funext p
  unfold velocity
  rw [rotatingSet_preimage]
  have hh : MeasurableSet ((fun z : ℂ => (polarUnit (Ω*p.1))⁻¹*z) ⁻¹' D) :=
    hD.preimage (measurable_const.mul measurable_id)
  rw [←integral_indicator hh]
  rfl

theorem measurable_weakIntegrand {D : Set ℂ} (hD : MeasurableSet D) (Ω : ℝ)
    {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ) :
    Measurable (weakIntegrand D Ω φ) := by
  have hEc : Continuous (fun q : ((ℝ × ℂ) →L[ℝ] ℝ) × (ℝ × ℂ) => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hΦ := (hφ.continuous_fderiv (by norm_num)).measurable
  have hU := measurable_velocity_pair hD Ω
  exact (measurable_vorticity_pair hD Ω).mul
    (hEc.measurable.comp (hΦ.prodMk (measurable_const.prodMk hU)))

theorem weakIntegrand_integrable {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D) (Ω : ℝ)
    {φ : ℝ × ℂ → ℝ} (hφ : ContDiff ℝ ⊤ φ) (hK : HasCompactSupport φ) :
    Integrable (weakIntegrand D Ω φ) ((volume : Measure ℝ).prod (volume : Measure ℂ)) := by
  obtain ⟨R,hR⟩ := hb.subset_ball (0:ℂ)
  have hR' (y : ℂ) (hy : y∈D) : ‖y‖≤R := by
    have h := hR hy
    rw [Metric.mem_ball,dist_zero_right] at h
    exact h.le
  let K := tsupport φ
  have hC : IsCompact K := hK
  obtain ⟨A,hA⟩ := hC.isBounded.subset_ball (0:ℝ × ℂ)
  obtain ⟨C,hC0,hvel⟩ := velocity_bounded_on_spatial_ball ho hR' (A:=A) Ω
  obtain ⟨M,hM⟩ := (hK.fderiv (𝕜:=ℝ)).exists_bound_of_continuous
    (hφ.continuous_fderiv (by norm_num))
  have hM0 : 0≤M := (norm_nonneg _).trans (hM (0:ℝ × ℂ))
  let B := M*max 1 C
  let μ := (volume : Measure ℝ).prod (volume : Measure ℂ)
  have hB : Integrable (K.indicator (fun _ => B)) μ := by
    rw [integrable_indicator_iff hC.measurableSet]
    exact integrableOn_const.mpr (Or.inr hC.measure_lt_top)
  refine hB.mono' (measurable_weakIntegrand ho.measurableSet Ω hφ).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun p => ?_)
  by_cases hp : p∈K
  · have hpA := hA hp
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def] at hpA
    have hz : ‖p.2‖≤A := (le_max_right _ _).trans hpA.le
    have hpn : ‖((1:ℝ), velocity D Ω p.1 p.2)‖≤max 1 C := by
      rw [Prod.norm_def,norm_one]
      exact max_le_max le_rfl (hvel p.1 p.2 hz)
    have hg : ‖fderiv ℝ φ p (1,velocity D Ω p.1 p.2)‖≤B :=
      ((fderiv ℝ φ p).le_opNorm _).trans
        (mul_le_mul (hM p) hpn (norm_nonneg _) hM0)
    have hv : ‖vorticity D Ω p.1 p.2‖≤1 := by
      unfold vorticity
      by_cases hu : p.2∈rotatingSet D Ω p.1 <;> simp [hu]
    rw [indicator_of_mem hp,weakIntegrand,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hg
  · rw [indicator_of_not_mem hp,weakIntegrand]
    have hf : fderiv ℝ φ p=0 := by
      by_contra hn
      exact hp (support_fderiv_subset ℝ hn)
    simp [hf]

#print axioms rotatingSet_preimage
#print axioms measurable_vorticity_pair
#print axioms measurable_velocity_pair
#print axioms weakIntegrand_integrable
end VortexM2
