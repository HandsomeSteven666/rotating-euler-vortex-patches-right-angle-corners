import VortexM2.LogMean

open MeasureTheory
namespace VortexM2

private theorem disk_polarUnit_continuous : Continuous polarUnit := by
  have hh : Continuous (fun θ : ℝ => (Real.cos θ : ℂ)+(Real.sin θ : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
  refine hh.congr (fun θ => ?_)
  unfold polarUnit
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

theorem disk_angular_log_half_of_lt (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (hra : r < a) :
    (∫ s in (0 : ℝ)..Real.pi, Real.log ‖(a : ℂ) - (r : ℂ) * polarUnit s‖) =
      Real.pi * Real.log a := by
  let t : ℝ := r / a
  have ht_nonneg : 0 ≤ t := div_nonneg hr ha.le
  have ht_lt : t < 1 := (div_lt_iff₀ ha).2 (by simpa using hra)
  have ht_abs : |t| < 1 := by simpa only [abs_of_nonneg ht_nonneg] using ht_lt
  have hn (s : ℝ) : (1 : ℂ) - (t : ℂ) * polarUnit s ≠ 0 := by
    intro hz
    have he := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_one, norm_mul, polarUnit_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht_nonneg] at he
    exact (ne_of_lt ht_lt) he.symm
  have hf (s : ℝ) :
      Real.log ‖(a : ℂ) - (r : ℂ) * polarUnit s‖ =
        Real.log a + Real.log ‖(1 : ℂ) - (t : ℂ) * polarUnit s‖ := by
    have he : (a : ℂ) - (r : ℂ) * polarUnit s =
        (a : ℂ) * ((1 : ℂ) - (t : ℂ) * polarUnit s) := by
      dsimp [t]
      push_cast
      have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp [hac]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Real.log_mul ha.ne' (norm_ne_zero_iff.mpr (hn s))]
  have hc : Continuous (fun s : ℝ => Real.log ‖(1 : ℂ) - (t : ℂ) * polarUnit s‖) :=
    ((continuous_const.sub (continuous_const.mul disk_polarUnit_continuous)).norm).log
      (fun s => norm_ne_zero_iff.mpr (hn s))
  simp only [hf]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), log_norm_half_mean ht_abs]
  simp [smul_eq_mul]

theorem disk_norm_sq_radial_difference (a r s : ℝ) :
    ‖(a : ℂ) - (r : ℂ) * polarUnit s‖ ^ 2 = a ^ 2 - 2 * a * r * Real.cos s + r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    zero_add, zero_sub, polarUnit]
  linear_combination (r^2)*(Real.sin_sq_add_cos_sq s)

theorem disk_norm_radial_swap (a r s : ℝ) :
    ‖(a : ℂ) - (r : ℂ) * polarUnit s‖ =
      ‖(r : ℂ) - (a : ℂ) * polarUnit s‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [disk_norm_sq_radial_difference, disk_norm_sq_radial_difference]
  ring

theorem disk_norm_radial_even (a r s : ℝ) :
    ‖(a : ℂ) - (r : ℂ) * polarUnit (-s)‖ =
      ‖(a : ℂ) - (r : ℂ) * polarUnit s‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [disk_norm_sq_radial_difference, disk_norm_sq_radial_difference, Real.cos_neg]

theorem disk_angular_log_full (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (har : a ≠ r) :
    (∫ s in -Real.pi..Real.pi, Real.log ‖(a : ℂ) - (r : ℂ) * polarUnit s‖) =
      2 * Real.pi * Real.log (max a r) := by
  let f : ℝ → ℝ := fun s => Real.log ‖(a : ℂ) - (r : ℂ) * polarUnit s‖
  change (∫ s in -Real.pi..Real.pi, f s) = _
  have hn (s : ℝ) : (a : ℂ) - (r : ℂ) * polarUnit s ≠ 0 := by
    intro hz
    have he := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_mul, polarUnit_norm, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hr] at he
    exact har he
  have hcf : Continuous f :=
    ((continuous_const.sub (continuous_const.mul disk_polarUnit_continuous)).norm).log
      (fun s => norm_ne_zero_iff.mpr (hn s))
  have hhalf : (∫ s in (0 : ℝ)..Real.pi, f s) = Real.pi * Real.log (max a r) := by
    rcases lt_or_gt_of_ne har with h | h
    · rw [max_eq_right h.le]
      have he : (∫ s in (0 : ℝ)..Real.pi, f s) =
          ∫ s in (0 : ℝ)..Real.pi, Real.log ‖(r : ℂ) - (a : ℂ) * polarUnit s‖ := by
        apply intervalIntegral.integral_congr
        intro s _
        simp only [f, disk_norm_radial_swap a r s]
      rw [he, disk_angular_log_half_of_lt r a hr ha.le h]
    · rw [max_eq_left h.le]
      exact disk_angular_log_half_of_lt a r ha hr.le h
  have hrefl : (∫ s in -Real.pi..(0 : ℝ), f s) =
      ∫ s in (0 : ℝ)..Real.pi, f s := by
    have hc : (∫ s in (0 : ℝ)..Real.pi, f (-s)) = ∫ s in -Real.pi..(0 : ℝ), f s := by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := Real.pi))
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [f, disk_norm_radial_even]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcf.intervalIntegrable (-Real.pi) 0) (hcf.intervalIntegrable 0 Real.pi), hrefl, hhalf]
  ring

#print axioms disk_angular_log_half_of_lt
#print axioms disk_angular_log_full

end VortexM2
