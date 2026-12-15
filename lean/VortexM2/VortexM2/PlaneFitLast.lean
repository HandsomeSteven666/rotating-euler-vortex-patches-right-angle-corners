import VortexM2.PlaneFitPair

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}

def tail (q : ℝ) := 2*Real.log (1+q^2)

theorem tail_le (hq : q ∈ Icc (0:ℝ) 2) : |tail q| ≤ 8 := by
  have hl : 1 ≤ 1+q^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hu := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hl)
  unfold tail
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl))]
  linarith only [hu,pow_le_pow_left₀ hq.1 hq.2 2]

theorem upper (hq : q ∈ Icc (0:ℝ) 2) (hy : y ∈ Icc (0:ℝ) 2) :
    tail q - tail y ≤ 8 * |q-y| := by
  have hp : 0 < 1+q^2 := by positivity
  have ht : 0 < 1+y^2 := by positivity
  have hs : q^2-y^2 ≤ |q-y| * 4 := by
    rw [sq_sub_sq, mul_comm (q+y)]
    exact (mul_le_mul_of_nonneg_right (le_abs_self (q-y)) (add_nonneg hq.1 hy.1)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hq.2,hy.2] : q+y ≤ 4) (abs_nonneg _))
  have h := Real.log_le_sub_one_of_pos (div_pos hp ht)
  rw [Real.log_div hp.ne' ht.ne',div_sub_one ht.ne',add_sub_add_left_eq_sub] at h
  have hh := h.trans ((div_le_div_of_nonneg_right hs ht.le).trans
    (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))))
  unfold tail
  linarith only [hh]

theorem Pair.last (h : Pair p u q x v y) : |p*tail q - x*tail y| ≤ 1/2^219 := by
  have h₁ := upper h.src.height h.dst.height
  have h₂ := upper h.dst.height h.src.height
  rw [abs_sub_comm] at h₂
  have hh : |tail q - tail y| ≤ 8 * (1/2^224) :=
    (abs_le.mpr ⟨by linarith only [h₂], h₁⟩).trans (mul_le_mul_of_nonneg_left h.height (by norm_num))
  rw [show p*tail q - x*tail y = p*(tail q-tail y)+(p-x)*tail y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h.src.center.1]
  exact (add_le_add (mul_le_mul h.src.center.2 hh (abs_nonneg _) (by norm_num))
    (mul_le_mul h.center (tail_le h.dst.height) (abs_nonneg _) (by positivity))).trans
      (by norm_num)

end
end VortexM2.PlaneFit
