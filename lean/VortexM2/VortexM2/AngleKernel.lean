import VortexM2.AngleBernoulli
import VortexM2.ResidualAngle

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open scoped ComplexConjugate

def arg (s y : ℝ) : ℂ := s + (y:ℂ)*Complex.I

theorem radius (s y : ℝ) : ‖arg s y‖^2 = s^2+y^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [arg,sq]

theorem identity (s y : ℝ) : kernelN s y = 2*‖Complex.sin (arg s y/2)‖^2 := by
  let z := arg s y/2
  have hp : z + conj z = (s:ℂ) := by simp [z,arg,map_ofNat]; ring
  have hm : z - conj z = (y:ℂ)*Complex.I := by simp [z,arg,map_ofNat]; ring
  have e : Complex.cos (z-conj z) - Complex.cos (z+conj z) =
      2 * (‖Complex.sin z‖^2 : ℝ) := by
    rw [Complex.cos_sub,Complex.cos_add,Complex.sin_conj,Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    ring
  rw [hm,hp,Complex.cos_mul_I,← Complex.ofReal_cosh,← Complex.ofReal_cos] at e
  unfold kernelN
  exact_mod_cast e

theorem inside (hs : |s| ≤ Real.pi) (hy : |y| ≤ 9/5) :
    ‖scale (arg s y)‖^2 ≤ 1/3 := by
  rw [scale,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_pow,radius,div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h1 h2
  nlinarith only [h1,h2,Real.pi_gt_d2]

def approx (n : ℕ) (s y : ℝ) := Real.log ((s^2+y^2)/2) + poly n (arg s y)

theorem pointwise (n : ℕ) (hs : |s| ≤ Real.pi) (hy : |y| ≤ 9/5) (h0 : y ≠ 0) :
    |Real.log (kernelN s y) - approx n s y| ≤ 2*(1/3:ℝ)^n := by
  have hz : arg s y ≠ 0 := by
    intro h
    have h' := radius s y
    rw [h,norm_zero] at h'
    nlinarith [sq_pos_of_ne_zero h0]
  have hk : Complex.sin (arg s y/2) ≠ 0 := by
    intro h
    have h' := kernelN_angle_pos h0 s
    rw [identity,h,norm_zero] at h'
    norm_num at h'
  have hh : (s^2+y^2)/2 = 2*‖arg s y/2‖^2 := by
    rw [norm_div,Complex.norm_ofNat,div_pow,radius]
    ring
  have hp := norm_ne_zero_iff.mpr (div_ne_zero hz (by norm_num : (2:ℂ) ≠ 0))
  rw [identity,approx,hh,Real.log_mul (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)),
    Real.log_mul (by norm_num) (pow_ne_zero _ hp),Real.log_pow,Real.log_pow]
  push_cast
  convert log_sine n (inside hs hy) hz hk using 2
  ring

end
end VortexM2.Angle
