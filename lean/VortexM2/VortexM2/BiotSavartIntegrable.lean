import VortexM2.WeakEuler
import Mathlib.MeasureTheory.Integral.Gamma
open Set MeasureTheory
namespace VortexM2
noncomputable def gaussianInverseRadius (z : ℂ) : ℝ := ‖z‖⁻¹*Real.exp (-‖z‖^2)

theorem gaussianInverseRadius_integrable : Integrable gaussianInverseRadius (volume : Measure ℂ) := by
  by_contra h
  have hz := integral_undef h
  have hg := Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=-1) (by norm_num) (by norm_num)
  simp only [Real.rpow_neg_one,Real.rpow_two] at hg
  change (∫ z : ℂ, gaussianInverseRadius z)=_ at hg
  rw [hz] at hg
  have hpos : 0<(2*Real.pi/2)*Real.Gamma ((-1+2)/2) :=
    mul_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num))
  linarith

theorem biotSavartKernel_norm (z : ℂ) :
    ‖biotSavartKernel z‖=(1/(2*Real.pi))*‖z‖⁻¹ := by
  unfold biotSavartKernel
  rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  by_cases hz : ‖z‖=0
  · simp [hz]
  · field_simp [hz,Real.pi_ne_zero]
    ring

theorem biotSavartKernel_measurable : Measurable biotSavartKernel := by
  unfold biotSavartKernel
  fun_prop

theorem biotSavart_integrableOn_of_bounded {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) (z : ℂ) :
    IntegrableOn (fun y => biotSavartKernel (z-y)) D := by
  obtain ⟨R,hR⟩ := hB.subset_ball z
  let C := (1/(2*Real.pi))*Real.exp (R^2)
  have hI : Integrable (fun y => C*gaussianInverseRadius (z-y)) (volume : Measure ℂ) :=
    (gaussianInverseRadius_integrable.comp_sub_left z).const_mul _
  have hm : Measurable (fun y => biotSavartKernel (z-y)) :=
    biotSavartKernel_measurable.comp (measurable_const.sub measurable_id)
  apply hI.integrableOn.mono' hm.aestronglyMeasurable
  have hmD := ae_restrict_mem (μ:=(volume : Measure ℂ)) hD
  filter_upwards [hmD] with y hy
  have hnorm : ‖z-y‖<R := by
    have hh := hR hy
    rwa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] at hh
  have hRpos : 0<R := (norm_nonneg _).trans_lt hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg (z-y)) hnorm.le 2
  have he : 1≤Real.exp (R^2)*Real.exp (-‖z-y‖^2) := by
    rw [←Real.exp_add,←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [biotSavartKernel_norm]
  dsimp only [C,gaussianInverseRadius]
  rw [show (1/(2*Real.pi)*Real.exp (R^2))*(‖z-y‖⁻¹*Real.exp (-‖z-y‖^2)) =
      ((1/(2*Real.pi))*‖z-y‖⁻¹)*(Real.exp (R^2)*Real.exp (-‖z-y‖^2)) by ring]
  exact le_mul_of_one_le_right (by positivity) he

theorem rotatingSet_isOpen {D : Set ℂ} (hD : IsOpen D) (Ω t : ℝ) :
    IsOpen (rotatingSet D Ω t) := by
  have he : polarUnit (Ω*t)≠0 := by
    intro h
    have hn := polarUnit_norm (Ω*t)
    rw [h,norm_zero] at hn
    norm_num at hn
  exact (Homeomorph.mulLeft₀ (polarUnit (Ω*t)) he).isOpenMap D hD

theorem rotatingSet_isBounded {D : Set ℂ} (hD : Bornology.IsBounded D) (Ω t : ℝ) :
    Bornology.IsBounded (rotatingSet D Ω t) := by
  obtain ⟨R,hR⟩ := hD.subset_ball (0:ℂ)
  refine (Metric.isBounded_iff_subset_ball (0:ℂ)).mpr ⟨R,?_⟩
  rintro p ⟨y,hy,rfl⟩
  have hh := hR hy
  rw [Metric.mem_ball,dist_zero_right] at hh ⊢
  rwa [norm_mul,polarUnit_norm,one_mul]

theorem rotating_patch_kernel_integrable {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (Ω : ℝ) : ∀ t z, IntegrableOn (fun y => biotSavartKernel (z-y)) (rotatingSet D Ω t) :=
  fun t z => biotSavart_integrableOn_of_bounded (rotatingSet_isOpen ho Ω t).measurableSet
    (rotatingSet_isBounded hb Ω t) z

theorem velocity_bounded_on_spatial_ball {D : Set ℂ} {R A : ℝ}
    (hD : IsOpen D) (hR : ∀ y∈D, ‖y‖≤R) (Ω : ℝ) :
    ∃ C≥0, ∀ t z, ‖z‖≤A → ‖velocity D Ω t z‖≤C := by
  let C := (1/(2*Real.pi))*Real.exp ((R+A)^2)
  let F := fun y => C*gaussianInverseRadius y
  have hF : Integrable F (volume : Measure ℂ) := gaussianInverseRadius_integrable.const_mul _
  have hF0 (y : ℂ) : 0≤F y := by dsimp [F,C,gaussianInverseRadius]; positivity
  refine ⟨∫ y, F y,integral_nonneg hF0,?_⟩
  intro t z hz
  let E := rotatingSet D Ω t
  have hE : MeasurableSet E := (rotatingSet_isOpen hD Ω t).measurableSet
  have hB (y : ℂ) (hy : y∈E) : ‖z-y‖≤R+A := by
    have hyb : ‖y‖≤R := by
      rcases hy with ⟨w,hw,rfl⟩
      rw [norm_mul,polarUnit_norm,one_mul]
      exact hR w hw
    exact (norm_sub_le z y).trans (by linarith)
  have hFa : Integrable (fun y => F (z-y)) (volume : Measure ℂ) := hF.comp_sub_left z
  have hI : Integrable (fun y => F (z-y)) ((volume : Measure ℂ).restrict E) := hFa.integrableOn
  have hM : ∀ᵐ y ∂(volume.restrict E), ‖biotSavartKernel (z-y)‖≤F (z-y) := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℂ)) hE] with y hy
    have hsq := pow_le_pow_left₀ (norm_nonneg (z-y)) (hB y hy) 2
    have he : 1≤Real.exp ((R+A)^2)*Real.exp (-‖z-y‖^2) := by
      rw [←Real.exp_add,←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [biotSavartKernel_norm]
    dsimp only [F,C,gaussianInverseRadius]
    rw [show ((1/(2*Real.pi))*Real.exp ((R+A)^2))*(‖z-y‖⁻¹*Real.exp (-‖z-y‖^2)) =
      ((1/(2*Real.pi))*‖z-y‖⁻¹)*(Real.exp ((R+A)^2)*Real.exp (-‖z-y‖^2)) by ring]
    exact le_mul_of_one_le_right (by positivity) he
  unfold velocity
  have h := norm_integral_le_of_norm_le hI hM
  refine h.trans ((integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun y => hF0 (z-y))) hFa).trans_eq ?_)
  exact integral_sub_left_eq_self F volume z

#print axioms biotSavart_integrableOn_of_bounded
#print axioms rotating_patch_kernel_integrable
#print axioms velocity_bounded_on_spatial_ball
end VortexM2
