import VortexM2.CanopyJump

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

variable (ht : Disk.audit A = true)
include ht

theorem response_gap (hx : Range x) (hz : 71 ≤ Z.re) :
    x*‖response A x Z-response A 1 Z‖ ≤ |x-1|/5 := by
  have hf : ‖factor 1 Z‖ ≤ 2 := by
    have he := norm_sub_le_norm_sub_add_norm_sub (factor 1 Z) 1 0
    rw [sub_zero,sub_zero,norm_one] at he
    linarith only [he,close one hz]
  rw [response,response,show factor x Z*Disk.q A (coord x Z)-factor 1 Z*Disk.q A (coord 1 Z) =
    (factor x Z-factor 1 Z)*Disk.q A (coord x Z) +
      factor 1 Z*(Disk.q A (coord x Z)-Disk.q A (coord 1 Z)) by ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hx.1.le).trans ?_
  rw [norm_mul,norm_mul,mul_add]
  have he := mul_le_mul (factor_gap hz x) (q_size ht hx hz) (norm_nonneg _) (by positivity)
  refine (add_le_add (mul_le_mul hx.2 he (by positivity) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (norm_nonneg _)) hx.1.le)).trans ?_
  linarith only [q_gap ht hx hz,abs_nonneg (x-1)]

theorem level (hx : Range x) (hz : 71 ≤ Z.re) : ‖lift A x Z-x‖ ≤ x/20 := by
  rw [lift,← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
  exact (mul_le_mul_of_nonneg_left (almost ht hx hz) hx.1.le).trans_eq (by ring)

theorem drift (hx : Range x) (hz : 71 ≤ Z.re) :
    ‖lift A x Z-lift A 1 Z-((x-1:ℝ):ℂ)‖ ≤ |x-1|/4 := by
  rw [lift,lift,show (x:ℂ)*response A x Z-(↑(1:ℝ):ℂ)*response A 1 Z-((x-1:ℝ):ℂ) =
    (x:ℂ)*(response A x Z-response A 1 Z) + ((x-1:ℝ):ℂ)*(response A 1 Z-1) by push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hx.1]
  exact (add_le_add (response_gap ht hx hz)
    (mul_le_mul_of_nonneg_left (almost ht one hz) (abs_nonneg _))).trans_eq (by ring)

end
end VortexM2.Canopy
