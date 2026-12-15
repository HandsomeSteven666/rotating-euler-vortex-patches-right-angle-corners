import VortexM2.LogFitPanels

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)
open Block
open Window (gap node)
variable {c : Block}

def approxLog (c : Block) (k : ℕ) (i : Fin 32) := (logCode c k i : ℝ) / scale

theorem log_error (hk : k < count c) (i : Fin 32) :
    |Real.log (point c k i) - approxLog c k i| ≤ 368 / scale := by
  have ht : (8:ℝ) / scale ≤ 368 / scale := div_le_div_of_nonneg_right (by norm_num) scale_pos.le
  cases c <;> simp only [count] at hk <;> simp only [point,move,step,base,approxLog,logCode]
  · rw [down]
    exact power_error (by rw [abs_le]; omega) i
  · rw [slide (by omega), read_low (by omega) (by omega), Int.cast_neg, Int.cast_natCast,
      neg_div, sub_neg_eq_add]
    exact (low_node (by omega) i).trans ht
  · rw [slide (by omega), read_high (by omega) (by omega), Int.cast_natCast]
    exact (high_node (by omega) i).trans ht
  · have he : node 2 k = (2:ℝ)^((k:ℤ)+1) := by
      rw [node,zpow_add₀ (by norm_num),zpow_natCast,zpow_one,mul_comm]
    rw [he]
    exact power_error (by rw [abs_le]; omega) i
  · have he : node 8 k = (2:ℝ)^((k:ℤ)+3) := by
      rw [node,zpow_add₀ (by norm_num),zpow_natCast,mul_comm]
      norm_num
    rw [he]
    exact power_error (by rw [abs_le]; omega) i

theorem log_small (hk : k < count c) (i : Fin 32) :
    |Real.log (point c k i) - approxLog c k i| ≤ 1/2^375 :=
  (log_error hk i).trans (by norm_num [scale])

end
end VortexM2.LogFit
