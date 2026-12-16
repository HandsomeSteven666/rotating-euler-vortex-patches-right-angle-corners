import VortexM2.BoundaryLogCover

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

theorem center (m k : ℕ) (s t : ℝ) :
    Primitive.center m k s t = (rad m t:ℂ)*polarUnit (Orbit.angle m k s) := by
  rw [← Orbit.center_eq,Primitive.center,Primitive.center,mfoldPolarPoint,mfoldPolarPoint,
    zero_div,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul,Primitive.rad]
  ring

theorem radius (m : ℕ) (ht : 0 ≤ t) : |rad m t| ≤ 1 := by
  rw [Primitive.rad,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht (Nat.cast_nonneg _)))

theorem rim (m : ℕ) (s t : ℝ) :
    sweep m s t 1 1 =
      ∑ k ∈ Finset.range m, part (rad m t) (Orbit.angle m k s) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [value,center,Complex.ofReal_one,one_pow,one_mul]
  rfl

theorem shift (m : ℕ) (s d t : ℝ) :
    sweep m (s-d) t 1 1 =
      ∑ k ∈ Finset.range m, part ((rad m t:ℂ)*polarUnit (-d/m)) (Orbit.angle m k s) := by
  rw [rim]
  apply Finset.sum_congr rfl
  intro k _
  rw [part,part,mul_assoc,← polarUnit_add,
    show -d/m+Orbit.angle m k s = Orbit.angle m k (s-d) by unfold Orbit.angle;ring]

theorem sweep_cont (m : ℕ) (ht : 0 ≤ t) :
    Continuous (fun s => sweep m s t 1 1) := by
  have hp : ‖(rad m t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs];exact radius m ht
  simp_rw [rim]
  exact continuous_finset_sum _ fun k _ => (part_cont hp).comp
    (show Continuous (Orbit.angle m k) by unfold Orbit.angle;fun_prop)

theorem full (hm : 1 ≤ m) (ht : 0 ≤ t) (d : ℝ) :
    (∫ s in (0:ℝ)..2*Real.pi, sweep m (s-d) t 1 1) = 0 := by
  have hp : ‖(rad m t:ℂ) * polarUnit (-d/m)‖ ≤ 1 := by
    rw [norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact radius m ht
  simp_rw [shift m _ d t]
  rw [cover hm (part_cont hp),part_mean hp,mul_zero]

end
end VortexM2.BoundaryLog
