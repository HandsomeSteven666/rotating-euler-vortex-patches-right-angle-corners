import VortexM2.ExchangePenalty
import VortexM2.ExchangeTests

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Margin (w)

/-- Two quantities shared by all columns of the correction. -/
def front (m : ℕ) (F : ℝ → ℝ) (r p s t : ℝ) :=
  s*w m F t*(2*(F s+Real.log (max (kernelN t (F t)) (Clip.limit p)))-logPair F r s t)
def back (m : ℕ) (F : ℝ → ℝ) (r s t : ℝ) :=
  w m F s*(s*logPair F r s t-2*(s*F t+s*Real.log (kernelN s (F s))-
    height m (F t)*(s*kernelU s (F s))))

theorem kernel_pair (m : ℕ) (F P : ℝ → ℝ) (r p s t : ℝ) :
    kernel m F P r p s t = P s*front m F r p s t+P t*back m F r s t := by
  unfold kernel changeWeight front back
  ring

theorem logPair_symm (F : ℝ → ℝ) (r s t : ℝ) : logPair F r s t = logPair F r t s := by
  unfold logPair kernelDminus kernelDplus
  rw [← neg_sub (F t) (F s),Real.cosh_neg,← neg_sub s t,Real.cos_neg,add_comm t s]

def cut (m : ℕ) : ℝ := if m = 2 then 1/6144 else 1/192
def corner (m : ℕ) : ℝ := if m = 2 then 1/2097152 else 1/8192
def allowance : ℝ := 1/320

theorem cut_mem (m : ℕ) : cut m ∈ Ioc 0 Real.pi := by
  unfold cut
  split <;> constructor <;> linarith only [Real.pi_gt_three]

theorem corner_mem (m : ℕ) : corner m ∈ Ioc 0 Real.pi := by
  unfold corner
  split <;> constructor <;> linarith only [Real.pi_gt_three]

theorem allowances :
    penalty 25600 165 (cut 2) (corner 2) ≤ allowance ∧
    penalty 22 1 (cut 3) (corner 3) ≤ allowance ∧ Real.pi*allowance < 1/100 := by
  norm_num [penalty,cut,corner,allowance]
  linarith only [Real.pi_lt_d2]

end
end VortexM2.Exchange
