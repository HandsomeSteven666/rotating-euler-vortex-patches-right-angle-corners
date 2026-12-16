import VortexM2.BoundaryLogCompensate

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

theorem shifted (m k : ℕ) (s d t : ℝ) :
    Primitive.center m k (s+d) t =
      mfoldPolarPoint m d t * polarUnit (Orbit.angle m k s) := by
  rw [center,mfoldPolarPoint,mul_assoc,← polarUnit_add,
    show d/m + Orbit.angle m k s = Orbit.angle m k (s+d) by unfold Orbit.angle;ring]
  rfl

theorem reversed (m k : ℕ) (s d t : ℝ) :
    Primitive.center m k (s-d) t =
      conj (mfoldPolarPoint m d t) * polarUnit (Orbit.angle m k s) := by
  rw [sub_eq_add_neg,shifted,mfoldPolarPoint,mfoldPolarPoint,neg_div,polarUnit_neg,
    map_mul,Complex.conj_ofReal]
  rfl

theorem motion_weight (m : ℕ) (d t : ℝ) :
    weight m t = (mfoldPolarPoint m d t).re^2+(mfoldPolarPoint m d t).im^2 := by
  rw [← Primitive.rad_sq,mfoldPolarPoint,Primitive.rad, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    mul_pow,mul_pow,← mul_add]
  simp only [polarUnit,Real.cos_sq_add_sin_sq,mul_one]

end
end VortexM2.BoundaryLog
