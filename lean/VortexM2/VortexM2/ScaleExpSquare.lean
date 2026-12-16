import VortexM2.ScaleExpHorner

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

def square (X : Word) := mulDiv X X 1

def ladder (X : Word) : ℕ → Word
  | 0 => X
  | k+1 => square (ladder X k)

def budget (k : ℕ) : ℝ := 4^k/2^298

theorem budget_bounds (hk : k ≤ 20) :
    2/(scale:ℝ) ≤ budget k ∧ budget k ≤ 1 := by
  have hm : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk
  unfold budget
  exact ⟨(by norm_num [scale] : (2:ℝ)/scale ≤ 1/2^298).trans
    (div_le_div_of_nonneg_right hm (by positivity)),
    (div_le_div_of_nonneg_right hu (by positivity)).trans (by norm_num)⟩

theorem sq_cost {X : Word} (hz : ‖z‖ ≤ 1) (he : ‖z-decode X‖ ≤ budget k) (hk : k ≤ 20) :
    ‖z^2 - decode (square X)‖ ≤ budget (k+1) := by
  have hb := budget_bounds hk
  have hu : ‖decode X‖ ≤ 2 := by
    have hh := norm_sub_norm_le (decode X) z
    rw [norm_sub_rev] at hh
    linarith only [hh,hz,he,hb.2]
  have hh : ‖z^2-(decode X)^2‖ ≤ budget k * 3 := by
    rw [sq_sub_sq,norm_mul,mul_comm (budget k)]
    exact mul_le_mul ((norm_add_le _ _).trans (by linarith only [hz,hu]))
      he (norm_nonneg _) (by norm_num)
  have hv := mul_cost X X (by decide : 0 < 1)
  rw [Nat.cast_one,div_one,← pow_two] at hv
  refine (tri _ _ _).trans ((add_le_add hh (hv.trans hb.1)).trans_eq ?_)
  rw [budget,budget,pow_succ]
  ring

theorem many {X : Word} (hz : ‖z‖ ≤ 1) (he : ‖z-decode X‖ ≤ budget 0)
    (hk : k ≤ 20) : ‖z^(2^k) - decode (ladder X k)‖ ≤ budget k := by
  induction k with
  | zero => simpa only [pow_zero,pow_one,ladder] using he
  | succ k ih =>
    have hu : k ≤ 20 := by omega
    rw [pow_succ, pow_mul, ladder]
    exact sq_cost (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hz) (ih hu) hu

end
end VortexM2.ScaleExp
