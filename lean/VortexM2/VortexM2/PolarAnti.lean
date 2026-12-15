import VortexM2.PolarDilate

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}

theorem anti_error (ha : PlaneFit.side a) (hx : x ∈ PlaneFit.span)
    (hA : (A:ℝ) = radix*a) (hX : (X:ℝ) = radix*x) :
    |anti a x - decode (signed A X)| ≤ 1/2^148 := by
  have hp := radix_pos
  have hn := PlaneFit.side_ne ha
  have h₀ : A ≠ 0 := by
    have ht : (A:ℝ) ≠ 0 := by rw [hA];exact mul_ne_zero hp.ne' hn
    exact_mod_cast ht
  have hb : |a| ≤ 5*R := ha.2.trans (by linarith only [rp])
  have hh := signed_error h₀ (small_sum (small_nat hA hb) (small_nat hX (PlaneFit.inside hx)))
  rw [hA,hX,dilate hn,abs_mul,abs_mul,abs_of_pos hp] at hh
  have hf : (full:ℝ) = (scale:ℝ)*radix := by rw [full,Nat.cast_mul]
  rw [decode,hf, ← div_div, ← mul_div_cancel_left₀ (anti a x) hp.ne', ← sub_div,abs_div,
    abs_of_pos hp, div_le_iff₀ hp]
  refine hh.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (PlaneFit.inside hx) hp.le
  have h₂ := mul_le_mul_of_nonneg_left ha.2 hp.le
  refine (mul_le_mul_of_nonneg_right (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))) (by positivity)).trans ?_
  norm_num [R]
  linarith only [hp]

theorem decode_add (a b : ℤ) : decode (a+b) = decode a + decode b := by
  rw [decode,decode,decode,Int.cast_add,add_div]

theorem decode_sub (a b : ℤ) : decode (a-b) = decode a - decode b := by
  rw [decode,decode,decode,Int.cast_sub,sub_div]

theorem decode_two (a : ℤ) : decode (2*a) = 2*decode a := by
  rw [two_mul,decode_add,two_mul]

end
end VortexM2.Polar
