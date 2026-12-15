import VortexM2.RankDense

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}
open Filter Topology

variable {g : ℕ → ℝ → ℝ} (hg : ∀ n, Continuous (g n))

def clip (n : ℕ) (z : ℝ) := z / (|z| + delta n)

def signTest (hg : ∀ n, Continuous (g n)) (n : ℕ) : WeightedBanach :=
  ⟨⟨fun s => clip n (s * g n s),by
      have hc : Continuous (fun s : PhaseInterval => (s:ℝ)*g n s) :=
        continuous_subtype_val.mul ((hg n).comp continuous_subtype_val)
      exact hc.div (hc.abs.add continuous_const)
        fun s => (add_pos_of_nonneg_of_pos (abs_nonneg _) (delta_pos n)).ne'⟩,by
    change clip n (0 * g n 0) = 0
    simp [clip]⟩

theorem sign_norm (n : ℕ) : ‖signTest hg n‖ ≤ 1 := by
  apply (ContinuousMap.norm_le (signTest hg n).1 zero_le_one).2
  intro s
  change |(s:ℝ)*g n s / (|s*g n s| + delta n)| ≤ 1
  have hp := add_pos_of_nonneg_of_pos (abs_nonneg ((s:ℝ)*g n s)) (delta_pos n)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact le_add_of_nonneg_right (delta_pos n).le

theorem clip_limit {z s : ℝ} {f : ℕ → ℝ} (hs : 0 < s) (hf : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun n => z * clip n (s * f n)) atTop (𝓝 |z|) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : |s*z| + 0 ≠ 0 := by
    rw [add_zero]
    exact (abs_pos.mpr (mul_ne_zero hs.ne' hz)).ne'
  have ht := hf.const_mul s
  have h := (ht.div (ht.abs.add delta_zero) hn).const_mul z
  have he : z * (s*z / (|s*z| + 0)) = |z| := by
    rw [add_zero,← mul_div_assoc]
    apply (div_eq_iff (abs_pos.mpr (mul_ne_zero hs.ne' hz)).ne').mpr
    rw [abs_mul,abs_of_pos hs,mul_left_comm |z|,abs_mul_abs_self]
    ring
  rw [he] at h
  exact h

end
end VortexM2.Rank
