import VortexM2.AtlasKernel

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem mass_bound (hm : 2 ≤ m) (hz : Region c Z) (hy : Level c Y) :
    ‖Atlas.mass m Z Y‖ ≤ 4400/c := by
  have hp := hz.phase.1
  have hr : ‖Complex.sinh Y/(Complex.cosh Y-Complex.cos Z)‖ ≤ 1440/c := by
    rw [norm_div]
    refine (div_le_div₀ (by positivity : 0 ≤ 180*c) (sinh_bound hy) (by positivity : 0 < c^2/8)
      ((distance hz hy).trans (Complex.re_le_norm _))).trans_eq ?_
    exact (div_eq_div_iff (by positivity) hp.ne').mpr (by ring)
  rw [Atlas.mass,norm_mul]
  refine (mul_le_mul (weight_le hm hz.phase.2 hy) (norm_add_le _ _) (norm_nonneg _)
    (by norm_num)).trans ?_
  rw [norm_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) (by norm_num : (0:ℝ)≤3)).trans ?_
  field_simp
  rw [div_le_div_iff_of_pos_right hp]
  linarith only [hz.phase.2,Real.pi_lt_four]

theorem mass_holo (m : ℕ) (hz : Region c Z) (hf : AnalyticAt ℂ f Z) (hy : Level c (f Z)) :
    AnalyticAt ℂ (fun U => Atlas.mass m U (f U)) Z := by
  have hs : AnalyticAt ℂ Complex.sinh (f Z) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall Complex.differentiable_sinh
  have hc : AnalyticAt ℂ Complex.cosh (f Z) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall Complex.differentiable_cosh
  have ht : AnalyticAt ℂ Complex.cos Z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall Complex.differentiable_cos
  have hw : AnalyticAt ℂ (fun U => weight m (f U)) Z :=
    analyticAt_cexp.comp (f:=fun U => -(2/(m:ℂ))*f U) (analyticAt_const.mul hf)
  exact hw.mul (analyticAt_const.add
    ((hs.comp (f:=f) hf).div ((hc.comp (f:=f) hf).sub ht) (nonzero hz hy)))

theorem mass_real (m : ℕ) (s y : ℝ) : Atlas.mass m s y = (Tail.mass m s y:ℂ) := by
  rw [Atlas.mass,weight,Tail.mass,Sector.weight,kernelU,kernelN]
  push_cast
  rfl

end
end VortexM2.Atlas
