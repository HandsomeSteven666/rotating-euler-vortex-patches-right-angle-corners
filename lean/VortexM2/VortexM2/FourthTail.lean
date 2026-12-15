import VortexM2.FourthMass

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

open scoped Topology

def partialSum (f : ℕ → ℝ) := ∑ i ∈ Finset.range 5, f i

theorem remainder {f g : ℕ → ℝ} (hf : HasSum f a) (hp : ∀ i, 0 ≤ g i)
    (h : ∀ i : ℕ, 4 ≤ i → |f (i+1)| ≤ g i - g (i+1)) :
    |a - partialSum f| ≤ g 4 := by
  have he (i : ℕ) (hi : 4 ≤ i) :
      |(∑ j ∈ Finset.range (i+1), f j) - partialSum f| ≤ g 4 - g i := by
    induction i, hi using Nat.le_induction with
    | base => simp [partialSum]
    | succ k hk ih =>
      rw [Finset.sum_range_succ,add_sub_right_comm]
      exact (abs_add_le _ _).trans ((add_le_add ih (h k hk)).trans_eq (by ring))
  have ht := hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto ((ht.sub_const (partialSum f)).abs)
  filter_upwards [eventually_ge_atTop 4] with i hi
  exact (he i hi).trans (sub_le_self _ (hp _))

def trunc (t v x z : ℝ) := partialSum (fun n => freq n x z * moment 0 t v n)

theorem tail (h : Side 0 t v) (x z : ℝ) :
    |correction 0 t v x z - trunc t v x z| ≤ 1/16 := by
  have hs := correction_sum h.1 h.2.1 v x z
  have hu := remainder (g := fun i => 1/(i:ℝ)^2) hs (fun i => by positivity) (by
    intro i hi
    have hi' : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hm := moment_mem h (show 0 < i+1 by omega)
    rw [abs_mul,abs_of_nonneg hm.1]
    apply (mul_le_mul (Five.freq_le _ _ _) hm.2 hm.1 (by positivity)).trans
    push_cast
    exact Five.tail_scalar hi')
  norm_num at hu
  exact hu

def coef (t : ℝ) (n : ℕ) := moment 0 t 0 n - (-1:ℝ)^n * moment 0 t t n

theorem expansion (t r : ℝ) :
    trunc t 0 0 r - trunc t t Real.pi r =
      2*(Real.sin r * coef t 1 + Real.sin (2*r)/4 * coef t 2 +
        Real.sin (3*r)/9 * coef t 3 + Real.sin (4*r)/16 * coef t 4) := by
  unfold trunc partialSum freq coef
  have h (n : ℕ) : Real.cos (n*Real.pi) = (-1:ℝ)^n := by simpa using Real.cos_nat_mul_pi_sub 0 n
  simp only [h,Finset.sum_range_succ,mul_zero,Real.cos_zero]
  norm_num
  ring

end
end VortexM2.Fourth
