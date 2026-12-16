import VortexM2.TangentFirst

open Set MeasureTheory Filter
namespace VortexM2.Tangent
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Primitive (rad)

open Complex (exp log)

def ray (m : ℕ) (s t : ℝ) := ((s:ℂ)*Complex.I-t)/m

theorem at_ray (m : ℕ) (s t : ℝ) : exp (ray m s t) = Primitive.center m 0 s t := by
  simpa only [turn,Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_add,ray]
    using turn_real m 0 s t

theorem vertical (m : ℕ) (t : ℝ) : exp (ray m 0 t) = (rad m t:ℂ) := by
  rw [ray,rad,Complex.ofReal_exp]
  push_cast
  rw [zero_mul,zero_sub,neg_div]

theorem radial (m : ℕ) (s : ℝ) :
    exp (ray m s 0) = polarUnit (Orbit.angle m 0 s) := by rw [at_ray,Orbit.center_eq]

theorem size (hm : 2 ≤ m) (s : ℝ) (ht : 0 ≤ t) :
    ‖ray m s t‖ ≤ (|s|+t)/2 := by
  have hu : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [ray,norm_div,Complex.norm_natCast]
  refine div_le_div₀ (by positivity) ((norm_sub_le _ _).trans_eq ?_) (by norm_num) hu
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht]

theorem imag (hm : m ∈ Icc 2 3) (s t y : ℝ) :
    |s|/3 ≤ |(ray m 0 y-ray m s t).im| := by
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hp : 0 < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm.1)
  simp only [ray,Complex.sub_im,Complex.div_natCast_im,Complex.ofReal_im,
    Complex.ofReal_zero,zero_mul,Complex.zero_im,Complex.neg_im,neg_zero,sub_zero,zero_div,zero_sub,abs_neg,
    Complex.mul_I_im,Complex.ofReal_re,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp hu

end
end VortexM2.Tangent
