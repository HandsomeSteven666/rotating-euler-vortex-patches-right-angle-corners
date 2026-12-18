import VortexM2.CanopyDrift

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

def Good (z : ℂ) : Prop := 1/2^81 ≤ |z.im| ∧ ‖z‖ ≤ 512

theorem Good.slit (h : Good z) : z ∈ Complex.slitPlane := by
  exact Or.inr (abs_pos.mp (lt_of_lt_of_le (by positivity) h.1))

theorem Good.log_size (h : Good z) : ‖Complex.log z‖ ≤ 520 := by
  have ha := h.1.trans (Complex.abs_im_le_norm _)
  have hp : (0:ℝ) < 1/2^81 := by positivity
  have hl := Real.log_le_log hp ha
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hu := Real.log_le_sub_one_of_pos (hp.trans_le ha)
  have he : |Real.log ‖z‖| ≤ 512 := by
    rw [abs_le]
    constructor <;> linarith only [hl,Real.log_two_lt_d9,hu,h.2]
  exact (Hol.log_bound z he).trans (by norm_num)

def axis (x : ℝ) : ℂ := x*Complex.I

theorem axis_size (x : ℝ) : ‖axis x‖ = |x| := by
  rw [axis,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem from_im (hp : pad 1 ≤ |p|) (hu : |z.im| ≤ |p|/4) (hn : ‖z-axis p‖ ≤ 512) :
    Good (z-axis p) := by
  refine ⟨?_,hn⟩
  have he := abs_sub_abs_le_abs_sub p z.im
  rw [abs_sub_comm p z.im] at he
  rw [axis,Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re]
  rw [pad] at hp
  linarith only [hp,hu,he]

variable (ht : Disk.audit A = true) (hx : Range x) (hz : 71 ≤ Z.re)
include ht hx hz

theorem lift_size : ‖lift A x Z‖ ≤ 128 := by
  have he := norm_sub_le_norm_sub_add_norm_sub (lift A x Z) (x:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] at he
  linarith only [he,level ht hx hz,hx.2]

theorem base_log (hp : pad 1 ≤ x) : Good (-lift A x Z-axis x) := by
  apply from_im (hp.trans (le_abs_self x))
  · have he := (Complex.abs_im_le_norm _).trans (level ht hx hz)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at he
    rw [Complex.neg_im,abs_neg,abs_of_pos hx.1]
    linarith only [he,hx.1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,axis_size,abs_of_pos hx.1]
  linarith only [lift_size ht hx hz,hx.2]

theorem side_log (hp : pad 1 ≤ |p|) (ha : |x-1| ≤ |p|) (hb : |p| ≤ 97) :
    Good (-lift A x Z-(axis p-lift A 1 Z)) := by
  rw [show -lift A x Z-(axis p-lift A 1 Z) = -(lift A x Z-lift A 1 Z)-axis p by ring]
  apply from_im hp
  · have he := (Complex.abs_im_le_norm _).trans (drift ht hx hz)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at he
    rw [Complex.neg_im,abs_neg]
    exact he.trans (by linarith only [ha])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,axis_size]
  linarith only [norm_sub_le (lift A x Z) (lift A 1 Z),lift_size ht hx hz,lift_size ht one hz,hb]

end
end VortexM2.Canopy
