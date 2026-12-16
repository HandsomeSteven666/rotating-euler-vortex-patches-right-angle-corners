import VortexM2.PrismOrigin
import VortexM2.PrismClip
import VortexM2.ExchangeContinuous

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

theorem radius (m : ℕ) :
    R^2 * Clip.limit (Exchange.cut m) ∈ Icc (clip m:ℝ) (↑(clip m+1):ℝ) := by
  have hl := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  have hu := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  norm_num at hl hu
  unfold clip Exchange.cut Clip.limit
  split <;> constructor <;> push_cast <;> field_simp <;>
    norm_num [prec] <;>
    first | rw [div_le_iff₀ (by positivity)]; linarith only [hl,hu]
          | rw [le_div_iff₀ (by positivity)]; linarith only [hl,hu]

theorem clip_pos (m : ℕ) : 0 < clip m := by unfold clip;split <;> decide

theorem clip_limit (m : ℕ) : clip m + 1 ≤ prec^2 := by unfold clip;split <;> decide

theorem pair_identity (F : ℝ → ℝ) (m : ℕ) (s t : ℝ) :
    Exchange.logPair F (Exchange.cut m) s t =
      Real.log (joint s (F s) t (F t) (Clip.limit (Exchange.cut m))) := by
  have ht := (Exchange.cut_mem m).1
  have hp : 0 < Clip.limit (Exchange.cut m) := by unfold Clip.limit;positivity
  have hv (z : ℝ) : 0 < max z (Clip.limit (Exchange.cut m)) :=
    hp.trans_le (le_max_right _ _)
  rw [Exchange.logPair,joint,Real.log_mul (hv _).ne' (hv _).ne']

end
end VortexM2.Prism
