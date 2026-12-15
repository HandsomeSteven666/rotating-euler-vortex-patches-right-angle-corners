import VortexM2.ArchTangent

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Barrier

def surface (y : ℝ) := 1/kernelN Real.pi y +
  factor * (Real.sinh y / (kernelN Real.pi y)^2)

theorem surf_pos (hy : 0 ≤ y) : 0 ≤ surface y := by
  have hA : 0 ≤ factor := by linarith [height_bounds.1]
  exact add_nonneg (div_nonneg zero_le_one (Npi _).le)
    (mul_nonneg hA (div_nonneg (Real.sinh_nonneg_iff.mpr hy) (sq_nonneg _)))

theorem linearize (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (h : u ≤ b-a)
    (hk : 0 ≤ k) (hz : 0 ≤ z) :
    u*(1/b+k*(z/b^2)) ≤ Real.log b-Real.log a + k*((1+z/a)-(1+z/b)) := by
  have hh : u/b ≤ Real.log b-Real.log a := by
    rw [div_le_iff₀ hb]
    linarith only [log_line ha hb,h]
  have he : u*(z/b^2) ≤ (1+z/a)-(1+z/b) := by
    have h₀ : a*b ≤ b^2 := by
      rw [pow_two];exact mul_le_mul_of_nonneg_right (by linarith) hb.le
    apply (mul_le_mul h (div_le_div_of_nonneg_left hz (mul_pos ha hb) h₀)
      (div_nonneg hz (sq_nonneg _)) (hu.trans h)).trans_eq
    field_simp
    ring
  rw [mul_add,← mul_div_assoc,mul_one]
  linarith only [hh,mul_le_mul_of_nonneg_left he hk]

theorem surface_le (hy : 0 < y) (hu : 0 ≤ u) (hs : u ≤ 1+Real.cos s) :
    u*surface y ≤ Real.log (kernelN Real.pi y) - Real.log (kernelN s y) +
      factor*(kernelU s y - kernelU Real.pi y) := by
  have h : u ≤ kernelN Real.pi y-kernelN s y := by
    rw [kernelN,kernelN,Real.cos_pi]; linarith
  exact linearize (kernelN_angle_pos hy.ne' s) (Npi _) hu h
    (by linarith only [height_bounds.1] : 0 ≤ factor) (Real.sinh_nonneg_iff.mpr hy.le)

theorem formula (y : ℝ) :
    surface y = (2*Real.exp (-y)*(1+Real.exp (-y))+
      factor*(2*Real.exp (-y)*(1-Real.exp (-y))))/(1+Real.exp (-y))^3 := by
  have he : kernelN Real.pi y = (1+Real.exp (-y))^2/(Real.exp (-y)*2) := by
    rw [← N_form,kernelN,kernelN,Real.cosh_neg]
  have hh : Real.sinh y = (1-Real.exp (-y)^2)/(2*Real.exp (-y)) := by
    rw [Real.sinh_eq,Real.exp_neg]
    field_simp
    ring
  rw [surface,he,hh]
  field_simp
  ring

theorem surface_bound (hy : 0 ≤ y) : ded2 (Real.exp (-y)) ≤ surface y := by
  have hx : Real.exp (-y) ∈ Icc 0 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩
  rw [formula,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right height_bounds.1 (mul_nonneg (Real.exp_pos (-y)).le
    (sub_nonneg.mpr hx.2))
  linarith only [check2 hx,h]

end
end VortexM2.Arch
