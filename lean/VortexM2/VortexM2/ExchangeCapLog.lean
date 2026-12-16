import VortexM2.ExchangeBias

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

theorem drop_radius (hs : s ∈ Ioc 0 Real.pi) (hr : 0 < r) (y : ℝ) :
    s * Clip.drop r (kernelN s y) ∈ Icc 0 (2*r) := by
  have ha : Clip.limit (s-0) ≤ kernelN s y := by
    rw [sub_zero]
    exact kernelN_angular_minorant (by rw [abs_of_pos hs.1];exact hs.2)
  have hp := hs.1
  have hu : 0 < kernelN s y := lt_of_lt_of_le (by rw [sub_zero,Clip.limit];positivity) ha
  refine ⟨mul_nonneg hp.le (Clip.drop_pos r hu),?_⟩
  have he := Clip.drop_le hr hp.ne' ha
  rw [Clip.toll_eq hr hp.ne',sub_zero] at he
  have ht := Real.log_le_sub_one_of_pos (div_pos hr hp)
  rw [Real.log_div hr.ne' hp.ne'] at ht
  have hh : max 0 (Real.log r-Real.log s) ≤ r/s :=
    max_le (div_nonneg hr.le hp.le) (by linarith only [ht])
  refine (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hh two_pos.le)) hp.le).trans_eq ?_
  field_simp

def guard : ℝ := 1/2^32
def fee : ℝ := 4*12615*guard

theorem fee_pos : 0 ≤ fee := by unfold fee guard;positivity

theorem budget_guard :
    penalty 25600 165 (cut 2) (corner 2)+fee*Real.pi ≤ allowance ∧
    penalty 22 1 (cut 3) (corner 3)+fee*Real.pi ≤ allowance := by
  norm_num [penalty,cut,corner,allowance,fee,guard]
  constructor <;> linarith only [Real.pi_lt_four]

end
end VortexM2.Exchange
