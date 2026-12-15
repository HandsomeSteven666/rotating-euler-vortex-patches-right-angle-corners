import VortexM2.MeshExtend
import VortexM2.FourthTail

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

open scoped Topology

def cap (i : ℕ) := 2/((i+25:ℕ):ℝ)^2
def tax (v : ℝ) := ∑' i : ℕ, cap i * decay v ^ (i+25)

theorem cap_sum : Summable cap := ((hasSum_nat_add_iff' 25).mpr Five.bound_sum.hasSum).summable

theorem cap_bound (i : ℕ) (v : ℝ) :
    ‖cap i * decay v ^ (i+25)‖ ≤ cap i := by
  have hp : 0 ≤ cap i := by unfold cap; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cap i * decay v ^ (i+25) from mul_nonneg hp (pow_nonneg (Real.exp_pos _).le _))]
  exact mul_le_of_le_one_right hp (pow_le_one₀ (Real.exp_pos _).le (Five.decay_le v))

theorem tax_cont : Continuous tax :=
  continuous_tsum (f := fun i v => cap i * decay v ^ (i+25))
    (fun _ => by unfold decay;fun_prop) cap_sum cap_bound

theorem tax_sum (v : ℝ) :
    HasSum (fun i => cap i * decay v ^ (i+25)) (tax v) :=
  (Summable.of_norm_bounded _ cap_sum (fun i => cap_bound i v)).hasSum

theorem tax_le (d r v : ℝ) : |corr d r v - modes d r v| ≤ tax v := by
  have h : HasSum (fun i : ℕ => freq (i+25) d r * decay v ^ (i+25)) (corr d r v - modes d r v) := by
    have hh := (hasSum_nat_add_iff' 25).mpr (Five.corr_sum d r v)
    rw [show 25 = 24+1 from rfl,Finset.sum_range_succ'] at hh
    have hz : freq 0 d r = 0 := by simp [Five.freq]
    simp only [hz,zero_mul,add_zero] at hh
    exact hh
  apply le_of_tendsto_of_tendsto' h.tendsto_sum_nat.abs (tax_sum v).tendsto_sum_nat
  intro m
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    have hp : 0 ≤ decay v ^ (i+25) := pow_nonneg (Real.exp_pos _).le _
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (Five.freq_le _ _ _) hp)

theorem tax_moments (hl : 0 ≤ l) (hu : l ≤ u) (d : ℝ) :
    HasSum (fun i => cap i * moment l u d (i+25)) (mass l u (fun y => tax (d-y))) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun i y => cap i * (weight 4 y * decay (d-y)^(i+25)))
    (a := l) (b := u) (μ := volume) (fun i _ => cap i)
    (fun i => (show Continuous (fun y => cap i * (weight 4 y * decay (d-y)^(i+25))) by
      unfold decay weight;fun_prop).aestronglyMeasurable)
    (fun i => ae_of_all _ (fun y hy => by
      rw [uIoc_of_le hu] at hy
      dsimp only
      rw [mul_left_comm,norm_mul,Real.norm_eq_abs,abs_of_pos (Vertical.wpos _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le 4 (hl.trans hy.1.le))).trans
        (cap_bound _ _)))
    (ae_of_all _ (fun _ _ => cap_sum)) (continuous_const.intervalIntegrable _ _)
    (f := fun y => weight 4 y * tax (d-y)) (ae_of_all _ (fun y _ => by
      simpa only [mul_left_comm (weight 4 y)] using (tax_sum (d-y)).mul_left (weight 4 y)))
  simp_rw [intervalIntegral.integral_const_mul] at h
  exact h

theorem tax_mass (h : Five.Side l u d) : mass l u (fun y => tax (d-y)) ≤ 1/576 := by
  apply le_of_tendsto (tax_moments h.1 h.2.1 d).tendsto_sum_nat
  apply Eventually.of_forall
  intro m
  have H (n : ℕ) : (∑ i ∈ Finset.range n, cap i * moment l u d (i+25)) ≤
      1/576-1/((n:ℝ)+24)^2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hk := moment_mem h (show 0 < n+25 by omega)
      have he := mul_le_mul_of_nonneg_left hk.2 (show 0 ≤ cap n by unfold cap;positivity)
      apply (add_le_add ih he).trans
      unfold cap
      push_cast
      have hs := Five.tail_scalar (show 0 < (n:ℝ)+24 by positivity)
      rw [show (n:ℝ)+24+1 = (n:ℝ)+25 by ring] at hs
      rw [show (n:ℝ)+1+24 = (n:ℝ)+25 by ring]
      linarith only [hs]
  exact (H m).trans (sub_le_self _ (by positivity))

end
end VortexM2.Mesh
