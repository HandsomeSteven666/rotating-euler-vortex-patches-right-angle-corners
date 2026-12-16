import VortexM2.TangentNodes
import VortexM2.LensExtension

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

def decay (Z : ℂ) := Complex.exp (1-Z)/2
def factor (x : ℝ) (Z : ℂ) := 1-x*decay Z
def den (x : ℝ) (Z : ℂ) := Z-Real.log (2*x)-Complex.log (factor x Z)
def coord (x : ℝ) (Z : ℂ) := (den x Z)⁻¹
def response (A : Wall.Poly) (x : ℝ) (Z : ℂ) := factor x Z * Disk.q A (coord x Z)
def lift (A : Wall.Poly) (x : ℝ) (Z : ℂ) := x*response A x Z

def Range (x : ℝ) := x ∈ Ioc (0:ℝ) 96
theorem one : Range 1 := by unfold Range;norm_num

theorem decay_le (hz : 71 ≤ Z.re) : ‖decay Z‖ ≤ 1/100000 := by
  rw [decay,norm_div,Complex.norm_ofNat,Complex.norm_exp,Complex.sub_re,Complex.one_re]
  have hv := Real.exp_le_exp.mpr (show 1-Z.re ≤ -(20*1) by linarith only [hz])
  rw [Real.exp_neg,show (20:ℝ)*1 = (20:ℕ)*1 by norm_num,Real.exp_nat_mul] at hv
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [Real.exp_one_gt_d9] : 2 ≤ Real.exp 1) 20
  have hu : (Real.exp 1 ^ 20)⁻¹ ≤ ((2:ℝ)^20)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh
  exact (div_le_div_of_nonneg_right (hv.trans hu) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem close (hx : Range x) (hz : 71 ≤ Z.re) : ‖factor x Z-1‖ ≤ 1/1000 := by
  rw [factor,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx.1]
  exact (mul_le_mul hx.2 (decay_le hz) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem side (hx : Range x) (hz : 71 ≤ Z.re) : 1/2 ≤ (factor x Z).re := by
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans (close hx hz))
  rw [Complex.sub_re,Complex.one_re] at he
  linarith only [he.1]

theorem high (hx : Range x) (hz : 71 ≤ Z.re) : 64 ≤ (den x Z).re := by
  have ha : Real.log (2*x) ≤ 6 := by
    have ht := Real.log_le_log (mul_pos two_pos hx.1)
      (show 2*x ≤ (2:ℝ)^8 by linarith only [hx.2])
    rw [Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    linarith only [ht,Real.log_two_lt_d9]
  have hl := log_twice ((close hx hz).trans (by norm_num))
  rw [add_sub_cancel] at hl
  have he := (Complex.re_le_norm _).trans hl
  rw [den,Complex.sub_re,Complex.sub_re,Complex.ofReal_re]
  linarith only [ha,hz,he,close hx hz]

end
end VortexM2.Canopy
