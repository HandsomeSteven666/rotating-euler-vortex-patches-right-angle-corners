import VortexM2.LogFitHorner
import VortexM2.LogFitTail

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

theorem rounded (hb : 0 < b') (hx : x = (a':ℝ) / b') (hm : x ∈ Icc (0:ℝ) (1/3))
    (n : ℕ) :
    |2*x*oddSum (x^2) n 0 - (approx a' b' n : ℝ) / scale| ≤ 5 / scale := by
  have hs : x^2 ∈ Icc (0:ℝ) (1/2) :=
    ⟨sq_nonneg _, by nlinarith [hm.1,hm.2]⟩
  have hh := horner_error (n := n) (k := 0) (a' := a'*a') (mul_pos hb hb)
    (show x^2 = _ by rw [hx,div_pow,sq,sq]; push_cast; rfl) hs
  have hd := div_error (horner (a'*a') (b'*b') n 0 * (2*a')) hb
  push_cast at hd
  rw [mul_div_assoc, mul_div_assoc, ← hx] at hd
  have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*x by linarith [hm.1])
  rw [← abs_of_nonneg (show 0 ≤ 2*x by linarith [hm.1]), ← abs_mul,
      abs_of_nonneg (show 0 ≤ 2*x by linarith [hm.1])] at h
  rw [← mul_div_cancel_right₀ (2*x*oddSum (x^2) n 0) scale_pos.ne', ← sub_div,
    abs_div, abs_of_pos scale_pos]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  unfold approx
  rw [abs_le] at h hd ⊢
  constructor <;> linarith only [h,hd,hm.2]

theorem sound (hb : 0 < b') (hx : x = (a':ℝ) / b') (hm : x ∈ Icc (0:ℝ) (1/3))
    (ht : x^(2*n) ≤ 1 / scale) :
    |Real.log ((1+x)/(1-x)) - (approx a' b' n : ℝ) / scale| ≤ 6 / scale := by
  refine (abs_sub_le _ (2*x*oddSum (x^2) n 0) _).trans ?_
  exact (add_le_add ((log_tail hm n).trans ht) (rounded hb hx hm n)).trans_eq (by ring)

theorem tail_full (hx : x ∈ Icc (0:ℝ) (1/3)) : x^(2*122) ≤ 1 / scale :=
  (pow_le_pow_left₀ hx.1 hx.2 _).trans (by norm_num [scale])

set_option exponentiation.threshold 512 in
theorem tail_short (hk : 192 ≤ k*n) (hx : x ∈ Icc (0:ℝ) (1 / 2^k)) :
    x^(2*n) ≤ 1 / scale := by
  refine (pow_le_pow_left₀ hx.1 hx.2 _).trans ?_
  rw [div_pow, one_pow, ← pow_mul]
  refine one_div_le_one_div_of_le scale_pos ?_
  unfold scale
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_left_comm]
  omega

end
end VortexM2.LogFit
