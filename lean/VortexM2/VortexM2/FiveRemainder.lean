import VortexM2.FiveMass

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

open scoped Topology

def partialSum (f : ℕ → ℝ) := ∑ i ∈ Finset.range 9, f i

theorem remainder {f g : ℕ → ℝ} (hf : HasSum f a) (hp : ∀ i, 0 ≤ g i)
    (h : ∀ i : ℕ, 8 ≤ i → |f (i+1)| ≤ g i - g (i+1)) :
    |a - partialSum f| ≤ g 8 := by
  have he (i : ℕ) (hi : 8 ≤ i) :
      |(∑ j ∈ Finset.range (i+1), f j) - partialSum f| ≤ g 8 - g i := by
    induction i, hi using Nat.le_induction with
    | base => simp [partialSum]
    | succ k hk ih =>
      rw [Finset.sum_range_succ,add_sub_right_comm]
      exact (abs_add_le _ _).trans ((add_le_add ih (h k hk)).trans_eq (by ring))
  have ht := hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto ((ht.sub_const (partialSum f)).abs)
  filter_upwards [eventually_ge_atTop 8] with i hi
  exact (he i hi).trans (sub_le_self _ (hp _))

theorem freq_near (n : ℕ) (x : ℝ) (hz : 0 ≤ z) :
    |freq n x z| ≤ 2*((n:ℝ)*z)/(n:ℝ)^2 := by
  rw [freq,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),abs_mul,abs_mul,abs_of_pos two_pos]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hh : |Real.sin (n*z)| ≤ n*z := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*z)] using Real.abs_sin_le_abs (x := n*z)
  exact mul_le_mul (mul_le_of_le_one_right two_pos.le (Real.abs_cos_le_one _)) hh
    (abs_nonneg _) two_pos.le

theorem tail_scalar (hi : 0 < a) :
    2/(a+1)^2 * (1/(a+1)) ≤ 1/a^2-1/(a+1)^2 := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
  ring_nf
  positivity

theorem near_scalar (hi : 0 < a) (hz : 0 ≤ z) :
    2*((a+1)*z)/(a+1)^2 * (1/(a+1)) ≤ 2*z/a-2*z/(a+1) := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
  ring_nf
  positivity

end
end VortexM2.Five
