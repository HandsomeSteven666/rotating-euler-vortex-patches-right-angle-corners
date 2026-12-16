import VortexM2.BoundaryLogSize

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {u : ℂ}

theorem wing (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (hfar : 96*d ≤ s)
    (hu : ‖1-u‖ ≤ 6*d/m) (hv : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) (k n : ℕ) :
    let c := polarUnit (Orbit.angle m k s)
    ‖piece u c r-series n u c r‖ ≤ 432*d^2/(m*s)*(1/4:ℝ)^n := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h0 := hs.1
  have h := small_of_far hm hs hfar hu k hr.1
  refine (piece_error h (polarUnit_norm _) hv hr n).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity) (separation hm hs k hr.1)).trans ?_
  exact le_of_eq (by field_simp;ring)

theorem motion_le (m : ℕ) (d : ℝ) (ht : 0 ≤ t) :
    ‖mfoldPolarPoint m d t‖ ≤ 1 := by
  rw [mfoldPolarPoint,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact radius m ht

def combined (n : ℕ) (u c : ℂ) (r : ℝ) :=
  (series n u c r + series n (conj u) c r + 4*(u.im:ℂ)^2*c^2*Complex.log ((r:ℂ)-c)).re

theorem both (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (hfar : 96*d ≤ s)
    (hu : ‖1-u‖ ≤ 6*d/m) (hv : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) (k n : ℕ) :
    let c := polarUnit (Orbit.angle m k s)
    |paired u c r-combined n u c r| ≤ 864*d^2/(m*s)*(1/4:ℝ)^n := by
  intro c
  have hu' : ‖1-conj u‖ ≤ 6*d/m := by
    rw [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
    exact hu
  have hv' : ‖conj u‖ ≤ 1 := by rwa [Complex.norm_conj]
  rw [paired,combined,← Complex.sub_re,add_sub_add_right_eq_sub,add_sub_add_comm]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  exact (add_le_add (wing hm hs hfar hu hv hr k n)
    (wing hm hs hfar hu' hv' hr k n)).trans_eq (by ring)

end
end VortexM2.BoundaryLog
