import VortexM2.CanopyRegion
import VortexM2.LensRoots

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

theorem real_log (hx : Range x) : x*|Real.log x| ≤ 96*|x-1| := by
  have hp := hx.1
  rcases le_total x 1 with he|he
  · rw [abs_of_nonpos (Real.log_nonpos hp.le he),abs_of_nonpos (sub_nonpos.mpr he)]
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    have hf := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hf
    linarith only [hf,he]
  rw [abs_of_nonneg (Real.log_nonneg he),abs_of_nonneg (sub_nonneg.mpr he)]
  exact mul_le_mul hx.2 (Real.log_le_sub_one_of_pos hp) (Real.log_nonneg he) (by norm_num)

theorem factor_gap (hz : 71 ≤ Z.re) (x : ℝ) : ‖factor x Z-factor 1 Z‖ ≤ |x-1|/100000 := by
  rw [factor,factor,sub_sub_sub_cancel_left,norm_sub_rev,← sub_mul,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (decay_le hz) (abs_nonneg _)

theorem den_gap (hx : Range x) (hz : 71 ≤ Z.re) :
    x*‖den x Z-den 1 Z‖ ≤ 97*|x-1| := by
  have hp := hx.1
  have he := VortexM2.Lens.log_diff (side hx hz) (side one hz)
  have hh : x*‖Complex.log (factor x Z)-Complex.log (factor 1 Z)‖ ≤ |x-1| := by
    have hl := he.trans (mul_le_mul_of_nonneg_left (factor_gap hz x) two_pos.le)
    exact (mul_le_mul hx.2 hl (norm_nonneg _) (by norm_num)).trans
      (by linarith only [abs_nonneg (x-1)])
  rw [den,den,sub_sub_sub_comm,sub_sub_sub_cancel_left,norm_sub_rev,
    Real.log_mul (by norm_num) hp.ne',mul_one,← Complex.ofReal_sub,show Real.log (2:ℝ) -
      (Real.log 2 + Real.log x) = -Real.log x by ring]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le).trans ?_
  rw [mul_add,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  linarith only [real_log hx,hh]

variable (ht : Disk.audit A = true)
include ht

theorem q_gap (hx : Range x) (hz : 71 ≤ Z.re) :
    x*‖Disk.q A (coord x Z)-Disk.q A (coord 1 Z)‖ ≤ |x-1|/20 := by
  have hi := Disk.q_diff ht (disk hx hz) (disk one hz)
  have he := hi.trans (mul_le_mul_of_nonneg_left (delta_coord hx one hz) two_pos.le)
  exact (mul_le_mul_of_nonneg_left he hx.1.le).trans
    (by linarith only [den_gap hx hz,abs_nonneg (x-1)])

theorem q_size (hx : Range x) (hz : 71 ≤ Z.re) : ‖Disk.q A (coord x Z)‖ ≤ 2 := by
  have he := norm_sub_le_norm_sub_add_norm_sub (Disk.q A (coord x Z)) 1 0
  rw [sub_zero,sub_zero,norm_one] at he
  linarith only [he,Disk.q_error ht (disk hx hz)]

theorem almost (hx : Range x) (hz : 71 ≤ Z.re) : ‖response A x Z-1‖ ≤ 1/20 := by
  rw [response,show factor x Z*Disk.q A (coord x Z)-1 =
      (factor x Z-1)*Disk.q A (coord x Z)+(Disk.q A (coord x Z)-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul (close hx hz) (q_size ht hx hz) (norm_nonneg _)
    (by norm_num)) (Disk.q_error ht (disk hx hz))).trans (by norm_num)

end
end VortexM2.Canopy
