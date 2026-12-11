import VortexM2.ActualComplexProfileBounds

open Set Finset MeasureTheory
namespace VortexM2

def absoluteRealSlopeWeight (n : ℕ) : ℚ := |newCoefficients.getD n 0| *(2+2*(n:ℚ)^2)

theorem absoluteRealSlopeWeight_cap : (Finset.range 96).sum absoluteRealSlopeWeight≤21 := by decide +kernel

theorem initial_real_slope_bound {d : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi) :
    |deriv initialNewtonProfile d|≤22 := by
  let z := centerZ d
  have hz := centerZ_range hd.1 hd.2.le
  have hz1 := centerZ_lt_one_interior hd.1 hd.2
  have hcap : (Finset.range 96).sum (fun n => (absoluteRealSlopeWeight n:ℝ))≤21 := by
    exact_mod_cast absoluteRealSlopeWeight_cap
  have hsum : |(Finset.range 96).sum (fun n => (newCoefficients.getD n 0:ℝ)*monoTerm n z)|≤21 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun n _ => ?_)).trans hcap)
    rw [abs_mul]
    have he : (absoluteRealSlopeWeight n:ℝ) =
        |((newCoefficients.getD n 0:ℚ):ℝ)| *(2+2*(n:ℝ)^2) := by
      unfold absoluteRealSlopeWeight
      push_cast
      rfl
    rw [he]
    exact mul_le_mul_of_nonneg_left (monoTerm_bound n hz.1 hz1) (abs_nonneg _)
  have hE : |monoExpr newCoefficients z|≤22 := by
    unfold monoExpr
    rw [show newCoefficients.length=96 by decide]
    exact (abs_sub (1:ℝ) _).trans (by linarith only [hsum,show |(1:ℝ)|=1 by norm_num])
  rw [initial_profile_deriv_eq_mono hd,abs_mul]
  have hq₀ : 0≤1-d/Real.pi := sub_nonneg.mpr ((div_le_iff₀ Real.pi_pos).2 (by simpa using hd.2.le))
  have hq₁ : 1-d/Real.pi≤1 := by linarith [div_pos hd.1 Real.pi_pos]
  rw [abs_of_nonneg hq₀]
  simpa only [one_mul] using mul_le_mul hq₁ hE (abs_nonneg _) (by norm_num : (0:ℝ)≤1)

#print axioms initial_real_slope_bound
end VortexM2
