import VortexM2.ArcRemote

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem exp_point : 449/1000 ≤ Real.exp (-(4/5)) := by
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have h := Real.exp_bound' (x := (4/5:ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith

theorem weight_line (hm : 3 ≤ m) (hc : Shape c) (hs : s ∈ Ioc 0 Real.pi) :
    449/1000*(9/5 - 754/1000*centerA s) ≤ weight m (graph c 0 s) := by
  have ha : 0 ≤ 9/5 - 754/1000*centerA s := by linarith [capA s,Real.pi_lt_d2]
  have hb : 9/5 - 754/1000*centerA s ≤ Real.exp (4/5 - 2/(m:ℝ)*graph c 0 s) := by
    linarith only [Real.add_one_le_exp (4/5-2/(m:ℝ)*graph c 0 s),
      mul_le_mul_of_nonneg_right (rate hm) (box hc hs).1,(span hc hs).2]
  have he := mul_le_mul exp_point hb ha (Real.exp_pos _).le
  rw [← Real.exp_add,show -(4/5)+(4/5-2/(m:ℝ)*graph c 0 s) = -(2/(m:ℝ))*graph c 0 s by ring] at he
  exact he

def base (d s : ℝ) := (1996/1000*d*(449/1000))*(9/5-754/1000*centerA s)
def far (d s : ℝ) := (133/100*d*(449/1000))*(3/2*s⁻¹-377/1000)

theorem base_le (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Inner) (hs : s ∈ Ioc 0 Real.pi) :
    base d s ≤ weight m (graph c 0 s)*(2*graph c 0 d) := by
  have hw := weight_line hm hc hs
  unfold base
  linarith only [mul_le_mul_of_nonneg_right hw hd.1.le,mul_le_mul_of_nonneg_left
    (target hc hd).1 (show 0 ≤ weight m (graph c 0 s) from (Real.exp_pos _).le)]

theorem tangent_A (s : ℝ) : centerA s ≤ s/2 + Real.pi/8 := by
  rw [centerA,mul_sub,mul_one,← mul_div_assoc,sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*s-Real.pi)]

theorem far_le (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Inner) (hs : Regular d s) (hl : 3/10 < s) :
    far d s ≤ weight m (graph c 0 s)*Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  have hw : 449/1000*(3/2 - 377/1000*s) ≤ weight m (graph c 0 s) := by
    linarith only [weight_line hm hc hs.1,tangent_A s,Real.pi_lt_d2]
  have h := far_raw hc hd hs hl
  rw [div_eq_mul_inv] at h
  have he : s*(d*s⁻¹) = d := by rw [mul_left_comm,mul_inv_cancel₀ hs.1.1.ne',mul_one]
  unfold far
  linarith only [he,mul_le_mul_of_nonneg_right hw (mul_nonneg hd.1.le (inv_nonneg.mpr hs.1.1.le)),
    mul_le_mul_of_nonneg_left h (show 0 ≤ weight m (graph c 0 s) from (Real.exp_pos _).le)]

end
end VortexM2.Arc
