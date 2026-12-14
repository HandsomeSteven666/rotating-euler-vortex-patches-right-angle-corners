import VortexM2.MfoldOrbit
import VortexM2.PolarIntegralTransfer
import VortexM2.DiskPotentialPolar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Set MeasureTheory
namespace VortexM2.Sector
noncomputable section

variable {m : ℕ} {G : ℝ → ℝ}

theorem angular (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi / m))
    (he : ∀ t, f (-t) = f t)
    (hi : IntegrableOn f (Ioo (-Real.pi) Real.pi)) :
    (∫ t in Ioo (-Real.pi) Real.pi, f t) = 2 * ∫ s in (0:ℝ)..Real.pi, f (s/m) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hd : (m:ℝ) * (2 * Real.pi / m) = 2 * Real.pi := by field_simp
  have hf : Function.Periodic f (2 * Real.pi) := by
    simpa only [nsmul_eq_mul,hd] using hp.nsmul m
  have h0 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h1 : IntervalIntegrable f volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [h0,intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    exact hi
  have ha := hf.intervalIntegrable (by positivity) h1
  have hv := hp.intervalIntegral_add_zsmul_eq (m:ℤ) (-Real.pi) ha
  have hh := hp.intervalIntegral_add_eq (-Real.pi) (-(Real.pi/m))
  rw [hh] at hv
  simp only [zsmul_eq_mul,Int.cast_natCast,hd,h0,
    show -(Real.pi/m) + 2 * Real.pi / m = Real.pi/m by ring] at hv
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (ha (-(Real.pi/m)) 0) (ha 0 (Real.pi/m))
  have hn := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := Real.pi/m) f
  simp only [he,neg_zero] at hn
  have hq := intervalIntegral.integral_comp_div (a := (0:ℝ)) (b := Real.pi) f hm0.ne'
  simp only [zero_div,smul_eq_mul] at hq
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi),
    hv,← hs,← hn,hq]
  ring

theorem polar_reduce (hm : 1 ≤ m) {g : ℂ → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hrot : ∀ a : ℂ, a ^ m = 1 → ∀ w, g (a*w) = g w)
    (hconj : ∀ w, g (Complex.conjLIE w) = g w) :
    (∫ w, g w) = 2 * ∫ s in (0:ℝ)..Real.pi, ∫ r in Ioi (0:ℝ),
      r * g ((r:ℂ)*polarUnit (s/m)) := by
  let f (θ : ℝ) := ∫ r in Ioi (0:ℝ), r * g ((r:ℂ)*polarUnit θ)
  have hp : Function.Periodic f (2 * Real.pi / m) := by
    have hr : polarUnit (2 * Real.pi / m) ^ m = 1 := by
      simpa using polarUnit_int_two_pi_div_pow hm 1
    intro θ
    apply integral_congr_ae
    refine ae_of_all _ (fun r => ?_)
    dsimp only
    rw [polarUnit_add,show (r:ℂ) * (polarUnit θ * polarUnit (2 * Real.pi / m)) =
      polarUnit (2 * Real.pi / m) * ((r:ℂ) * polarUnit θ) by ring,hrot _ hr]
  have he (θ : ℝ) : f (-θ) = f θ := by
    apply integral_congr_ae
    refine ae_of_all _ (fun r => ?_)
    dsimp only
    have h : (r:ℂ) * polarUnit (-θ) = Complex.conjLIE ((r:ℂ)*polarUnit θ) := by
      simp only [polarUnit_neg,Complex.conjLIE_apply,map_mul,Complex.conj_ofReal]
    rw [h,hconj]
  let F (p : ℝ × ℝ) := p.1 * g (Complex.polarCoord.symm p)
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let ν := (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)
  have hμ : volume.restrict _root_.polarCoord.target = μ.prod ν :=
    (Measure.prod_restrict _ _).symm
  have hI : Integrable F (μ.prod ν) := by
    rw [← hμ]
    exact polar_integrable_of_complex hgm hg
  have hi : IntegrableOn f (Ioo (-Real.pi) Real.pi) := by
    simpa only [F,complex_polar_as_unit] using hI.integral_prod_right
  rw [← angular hm hp he hi,← Complex.integral_comp_polarCoord_symm g]
  change (∫ p in _root_.polarCoord.target, F p) = _
  rw [hμ,integral_prod_symm F hI]
  simp only [F,complex_polar_as_unit]
  rfl

/-- The change of variables applies to arbitrary radial integrands, including
log singularities. No pointwise continuity on the observation ray is needed. -/
theorem radial (hm : 1 ≤ m) (f : ℝ → ℝ) (g : ℝ) (hg : 0 ≤ g) :
    (∫ r in Ico (Real.exp (-(g/m))) 1, r * f r) =
      (1/(m:ℝ)) * ∫ y in (0:ℝ)..g, Real.exp (-(2/(m:ℝ))*y) * f (Real.exp (-(y/m))) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  let R (y : ℝ) := Real.exp (-(y/m))
  have hD (y : ℝ) : HasDerivAt R (-(1/(m:ℝ))*R y) y := by
    convert (((hasDerivAt_id y).div_const (m:ℝ)).neg).exp using 1
    simp only [R,id_eq]
    ring
  have ha : StrictAnti R := fun _ _ h =>
    Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right h hm0))
  have he : R '' Icc 0 g = Icc (R g) 1 := by
    have hR0 : R 0 = 1 := by simp [R]
    rw [← hR0]
    refine Subset.antisymm ?_ (intermediate_value_Icc' hg (show Continuous R by unfold R; fun_prop).continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨ha.antitone hx.2,ha.antitone hx.1⟩
  have hi := integral_image_eq_integral_abs_deriv_smul (s := Icc 0 g)
    measurableSet_Icc (fun x _ => (hD x).hasDerivWithinAt)
    ha.injective.injOn (fun r => r * f r)
  have hi' (y : ℝ) : |-(1/(m:ℝ))*R y| • (R y * f (R y)) =
      1/(m:ℝ) * (Real.exp (-(2/(m:ℝ))*y)*f (R y)) := by
    have hR : 0 < R y := Real.exp_pos _
    have hsq : Real.exp (-(2/(m:ℝ))*y) = R y * R y := by
      unfold R
      rw [← Real.exp_add]
      congr 1
      ring
    rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/(m:ℝ)),abs_of_pos hR,smul_eq_mul,hsq]
    ring
  rw [he,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc] at hi
  simp only [hi',integral_const_mul] at hi
  rw [← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hg]
  exact hi

theorem sector_ray (hm : 1 ≤ m) (G : ℝ → ℝ) (f : ℂ → ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (hg : 0 ≤ G s) :
    (∫ r in Ioi (0:ℝ), r * (missing m G).indicator f ((r:ℂ)*polarUnit (s/m))) =
      (1/(m:ℝ)) * ∫ y in (0:ℝ)..G s, Real.exp (-(2/(m:ℝ))*y) * f (mfoldPolarPoint m s y) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  let A := Ico (Real.exp (-(G s/m))) 1
  have hA : A ⊆ Ioi 0 := fun _ hr => (Real.exp_pos _).trans_le hr.1
  have hp : phaseM m (polarUnit (s/m)) = s := by
    have hh : (m:ℝ) * |s/m| = s := by
      rw [abs_of_nonneg (div_nonneg hs.1 hm0.le)]
      field_simp
    rw [phaseM_polar (hh.trans_le hs.2),hh]
  have hh (r : ℝ) (hr : 0 < r) : (r:ℂ)*polarUnit (s/m) ∈ missing m G ↔ r ∈ A := by
    simp only [missing,mem_diff,Metric.mem_ball,dist_zero_right,patchM,mem_setOf_eq,
      patchRadiusM,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,direction_positive_mul hr,direction_unit (polarUnit_norm _),hp,not_lt,neg_div,A,mem_Ico]
    exact and_comm
  let F (r : ℝ) := r * f ((r:ℂ)*polarUnit (s/m))
  calc
    _ = ∫ r in Ioi (0:ℝ), A.indicator F r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      by_cases h : r ∈ A
      · rw [indicator_of_mem h,indicator_of_mem ((hh r hr).2 h)]
      · rw [indicator_of_not_mem h,indicator_of_not_mem (fun u => h ((hh r hr).1 u)),mul_zero]
    _ = ∫ r in A, F r := by
      rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
        inter_eq_left.mpr hA]
    _ = _ := radial hm (fun r => f ((r:ℂ)*polarUnit (s/m))) (G s) hg

#print axioms polar_reduce
#print axioms sector_ray
end
end VortexM2.Sector
