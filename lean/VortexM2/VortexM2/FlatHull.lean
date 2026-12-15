import VortexM2.FlatScaling

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def logN (x v : ℝ) := Real.log (norm2 x v)
def fee (x : ℝ) := 100+2 * |Real.log x|
def hull (u : ℝ) := 2*fee u + fee (u-1) + fee (u+1) + 100

theorem fee_lo (x : ℝ) : 100 ≤ fee x := le_add_of_nonneg_right (by positivity)
theorem hull_lo (u : ℝ) : 500 ≤ hull u := by
  rw [hull]
  linarith only [fee_lo u,fee_lo (u-1),fee_lo (u+1)]

theorem logNc (hx : x ≠ 0) : Continuous (logN x) :=
  Continuous.log (by unfold norm2;fun_prop) (fun _ => (norm_pos hx _).ne')

theorem log_fee (hne : x ≠ 0) (hx : |x| ≤ 2*R) (hv : |v| ≤ 5*R) :
    |logN x v| ≤ fee x := by
  have hl := Real.log_le_log (sq_pos_of_ne_zero hne)
    (show x^2 ≤ norm2 x v from le_add_of_nonneg_right (sq_nonneg v))
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hh : norm2 x v ≤ (8*R)^2 := by
    have ha := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hb := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs] at ha hb
    rw [norm2]
    linarith only [ha,hb,sq_nonneg R]
  have hu := Real.log_le_log (norm_pos hne v) hh
  rw [Real.log_pow,Real.log_mul (by norm_num) rp.ne',
    show (8:ℝ) = 2^3 by norm_num,Real.log_pow] at hu
  push_cast at hu
  rw [logN,fee,abs_le]
  constructor <;> linarith only [hl,hu,Real.log_two_lt_d9,logR,abs_nonneg (Real.log x),
    neg_abs_le (Real.log x)]

def radial (u v : ℝ) := 4*v/norm2 u v

theorem radial_cont (hu : 0 < u) : Continuous (radial u) :=
  (continuous_const.mul continuous_id').div (by unfold norm2;fun_prop)
    (fun _ => (norm_pos hu.ne' _).ne')

theorem radial_le (hu : 0 < u) (v : ℝ) : |radial u v| ≤ 2/u := by
  rw [radial,abs_div,abs_of_pos (norm_pos hu.ne' v),div_le_div_iff₀ (norm_pos hu.ne' v) hu,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),norm2]
  linarith only [sq_nonneg (u-|v|),sq_abs v]

theorem rewrite_e (p u v : ℝ) : M2Tail.euclidean p u v =
    2*logN u v - logN (u-1) (v-p) - logN (u+1) (v-p) - p*radial u v := by
  unfold M2Tail.euclidean logN radial norm2
  ring

theorem continuous_e (hu : 0 < u) (hne : u ≠ 1) (p : ℝ) : Continuous (M2Tail.euclidean p u) := by
  have hh : Continuous (fun v : ℝ => v-p) := continuous_id'.sub continuous_const
  rw [show M2Tail.euclidean p u = fun v => 2*logN u v -
    logN (u-1) (v-p) - logN (u+1) (v-p) - p*radial u v from funext (rewrite_e p u)]
  exact (((continuous_const.mul (logNc hu.ne')).sub
    ((logNc (sub_ne_zero.mpr hne)).comp hh)).sub
    ((logNc (add_pos hu zero_lt_one).ne').comp hh)).sub
    (continuous_const.mul (radial_cont hu))

end
end VortexM2.Flat
