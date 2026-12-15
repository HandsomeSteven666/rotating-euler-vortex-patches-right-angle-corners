import VortexM2.WindowIntegral

open Set MeasureTheory Filter
namespace VortexM2.Window
noncomputable section
open Sector Bridge Primitive
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def node (a : ℝ) (k : ℕ) := a * 2^k
def digit (F : ℝ → ℝ) (a : ℝ) (k : ℕ) (u : ℝ) :=
  node a k * F (node a k * u)
def band (F : ℝ → ℝ) (a : ℝ) (n : ℕ) (u : ℝ) :=
  ∑ k ∈ Finset.range n, digit F a k u

theorem node_mono (ha : 0 < a) : Monotone (node a) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) ha.le

@[simp] theorem node_zero (a : ℝ) : node a 0 = a := by simp [node]

theorem step (a : ℝ) (k : ℕ) : node a (k+1) = node a k * 2 := by
  rw [node,node,pow_succ,mul_assoc]

theorem sum_rule {n : ℕ} (ha : 0 < a) (hi : IntervalIntegrable F volume a (node a n)) :
    IntervalIntegrable (band F a n) volume 1 2 ∧
    (∫ u in (1:ℝ)..2, band F a n u) = ∫ x in a..node a n, F x := by
  have hr : a ≤ node a n := (node_zero _).symm.trans_le (node_mono ha (Nat.zero_le _))
  have hj (k : ℕ) (hk : k < n) : IntervalIntegrable F volume (node a k) (node a (k+1)) := by
    apply hi.mono_set
    rw [uIcc_of_le (node_mono ha (Nat.le_succ k)),uIcc_of_le hr]
    exact Icc_subset_Icc ((node_zero _).symm.trans_le (node_mono ha (Nat.zero_le _)))
      (node_mono ha hk)
  have hv (k : ℕ) (hk : k ∈ Finset.range n) :
      IntervalIntegrable (digit F a k) volume 1 2 := by
    have hp : node a k ≠ 0 := by unfold node;positivity
    have he := ((hj k (Finset.mem_range.mp hk)).comp_mul_left (node a k)).const_mul (node a k)
    rw [div_self hp,step,mul_comm (node a k) 2,mul_div_cancel_right₀ _ hp] at he
    exact he
  constructor
  · simpa only [show band F a n = ∑ k ∈ Finset.range n, digit F a k by
      ext u;rw [band,Finset.sum_apply]] using
      (IntervalIntegrable.sum (Finset.range n) (f:=digit F a) hv)
  unfold band
  rw [intervalIntegral.integral_finset_sum (f:=digit F a) hv]
  have he := intervalIntegral.sum_integral_adjacent_intervals (a:=node a) (f:=F) (n:=n) hj
  rw [node_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro k _
  unfold digit
  rw [intervalIntegral.integral_const_mul,step]
  simpa only [smul_eq_mul,mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a:=(1:ℝ)) (b:=2) F (node a k)

end
end VortexM2.Window
