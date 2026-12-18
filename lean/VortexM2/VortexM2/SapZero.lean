import VortexM2.RelayScale
import VortexM2.BoundaryLogHarmonic

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog

/-- The undamped mode has an elementary primitive. -/
def zero (m : ℕ) (s : ℝ) := if m = 2 then -2*Real.sin s else 0

theorem modes_zero (m : ℕ) (F : ℝ → ℝ) (h s : ℝ) :
    modes m F h s 0 = harmonic m s := by
  simp only [modes,mode,pow_zero,mul_one,harmonic]

theorem moment_zero (hm : 2 ≤ m) (hh : h ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) :
    moment m F h 0 = zero m h := by
  rw [moment_interval hh.1 hh.2]
  simp only [modes_zero]
  rcases hm.eq_or_lt with he|he
  · subst m
    simp only [harmonic_low,zero,if_pos,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _),Real.sin_pi]
    ring
  simp only [harmonic_high he,zero,if_neg he.ne',intervalIntegral.integral_zero]

/-- Logarithmic independent variable, measured from π. -/
def time (s : ℝ) := Real.log Real.pi-Real.log s

def floorAngle := Real.pi * Real.exp (-128)

theorem floor_pos : 0 < floorAngle := by unfold floorAngle;positivity

theorem time_pi : time Real.pi = 0 := sub_self _

theorem time_nonneg (hs : s ∈ Ioc 0 Real.pi) : 0 ≤ time s :=
  sub_nonneg.mpr (Real.log_le_log hs.1 hs.2)

theorem time_bound (hs : floorAngle ≤ s) : time s ≤ 128 := by
  have hh := Real.log_le_log floor_pos hs
  rw [floorAngle,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  unfold time
  linarith only [hh]

theorem angle_lower (hl : L ≤ 128) : floorAngle ≤ 96*Limit.angle L := by
  have hh := Real.exp_le_exp.mpr (by linarith only [hl] : (-128:ℝ) ≤ 1-L)
  rw [floorAngle,Limit.angle]
  exact (mul_le_mul_of_nonneg_left hh Real.pi_pos.le).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem time_deriv (hs : 0 < s) : HasDerivAt time (-s⁻¹) s :=
  (Real.hasDerivAt_log hs.ne').const_sub _

end
end VortexM2.Sap
