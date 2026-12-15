import VortexM2.BridgeSum
import VortexM2.M2Tail

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem cosh_quad (hv : |v| ≤ 1) : Real.cosh v - 1 ≤ v^2/2 + v^4 := by
  have ha := Real.exp_bound (x:=v) hv (n:=4) (by norm_num)
  have hb := Real.exp_bound (x:= -v) (by rwa [abs_neg]) (n:=4) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_neg] at ha hb
  rw [Real.cosh_eq]
  have he : |v|^4 = v^4 := by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_abs,pow_mul]
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2,he,sq_nonneg (v^2)]

theorem cos_quad (hx : |x| ≤ 1) : x^2/2 - x^4 ≤ 1-Real.cos x := by
  have hh : 0 ≤ |x| - |x|^3/6 := by
    linarith only [abs_nonneg x,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx 2) (abs_nonneg x)]
  have he := pow_le_pow_left₀ hh (sin_cubic_lower (abs_nonneg x)) 2
  rw [Real.sin_sq,Real.cos_abs,sub_sq,sq_abs] at he
  have ha : |x| * |x|^3 = x^4 := by
    rw [← pow_succ',show (3+1:ℕ)=2*2 by rfl,pow_mul,sq_abs,← pow_mul]
  linarith only [he,ha,sq_nonneg (1-Real.cos x),sq_nonneg (|x|^3/6),sq_nonneg (x^2)]

theorem start_small (h : Tiny d) : 25*(start d)^2 ≤ d := by
  have hp := h.angle.1
  have hh : 25*R^2*d ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Tail.tiny hp h.large) (by norm_num [R])).trans (by norm_num [R])
  rw [start]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le]

theorem norm_error (h : Tiny d) (hx : |x| ≤ 5*start d) (hv : |v| ≤ 5*start d) :
    |kernelN x v - (x^2+v^2)/2| ≤ d*(x^2+v^2) := by
  have hb : 5*start d ≤ 1 :=
    (mul_le_mul_of_nonneg_left h.mem.2 (by norm_num)).trans (by norm_num [Tail.cut])
  have he {z : ℝ} (hz : |z| ≤ 5*start d) : z^4 ≤ d*z^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at hh
    linarith only [mul_le_mul_of_nonneg_right
      (by linarith only [hh,start_small h] : z^2 ≤ d) (sq_nonneg z)]
  rw [abs_le,kernelN]
  constructor
  · linarith only [Wedge.cosh_low v,cos_quad (hx.trans hb),he hx,
      mul_nonneg h.angle.1.le (sq_nonneg v)]
  linarith only [cosh_quad (hv.trans hb),one_sub_cos_le_quad x,he hv,
    mul_nonneg h.angle.1.le (sq_nonneg x)]

end
end VortexM2.Flat
