import VortexM2.PoleProfileCheck

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def coord (s : ℝ) := 1 - s/Real.pi

theorem limits (hs : s ∈ Icc 0 Real.pi) : coord s ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hs.2),
    sub_le_self _ (div_nonneg hs.1 Real.pi_pos.le)⟩

theorem recover (s : ℝ) : s = Real.pi*(1-coord s) := by
  rw [coord,sub_sub_cancel,mul_div_cancel₀ s Real.pi_ne_zero]

theorem base (s : ℝ) : centerA s = Real.pi/2*(1-(coord s)^2) := by
  have hp := Real.pi_pos
  rw [centerA,coord]
  field_simp
  ring

theorem param (s : ℝ) : centerArg s = 1-(coord s)^2 := by
  have hp := Real.pi_pos
  rw [centerArg,base]
  field_simp

theorem log_coord (hs : s ∈ Ioc 0 Real.pi) :
    1-centerZ s = -Real.log (centerArg s)*centerZ s := by
  have h : 0 < 1-Real.log (centerArg s) := by
    have e := (centerZ_range hs.1 hs.2).1
    rwa [centerZ,if_neg hs.1.ne',inv_pos] at e
  rw [centerZ,if_neg hs.1.ne']
  field_simp

theorem low_coord (hs : s ∈ Ioc 0 Real.pi) :
    coord s^2*(1+centerZ s) ≤ 2*(1-centerZ s) := by
  have hp := centerArg_pos hs.1 hs.2
  have hh := (Edge.mean hp (by rw [param]; linarith [sq_nonneg (coord s)] :
    centerArg s ≤ 1)).1
  rw [Real.log_one,zero_sub] at hh
  have h := mul_le_mul_of_nonneg_right hh (centerZ_range hs.1 hs.2).1.le
  rw [mul_assoc (1+centerArg s),← log_coord hs,param] at h
  linarith only [h]

theorem high_coord (hs : s ∈ Ioc 0 Real.pi) :
    (1-coord s^2)*(1+3*centerZ s^2+2*centerZ s^3) ≤ 6*centerZ s^3 := by
  let z := centerZ s
  let q := centerArg s
  have hz : 0 < z := (centerZ_range hs.1 hs.2).1
  have hp : 0 < q := centerArg_pos hs.1 hs.2
  have h0 : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hp.le
    (by unfold q; rw [param]; linarith [sq_nonneg (coord s)]))
  have h := Real.sum_le_exp_of_nonneg h0 4
  rw [Real.exp_neg,Real.exp_log hp] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have he : 1+3*z^2+2*z^3 =
      6*z^3*(1+(-Real.log q)+(-Real.log q)^2/2+(-Real.log q)^3/6) := by
    have hh : 1-z = -Real.log q*z := log_coord hs
    rw [show -Real.log q = (1-z)/z from (eq_div_iff hz.ne').mpr hh.symm]
    field_simp
    ring
  rw [← param,he]
  have hi := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hi
  linarith only [mul_le_mul_of_nonneg_left hi (pow_nonneg hz.le 3)]

end
end VortexM2.Pole
