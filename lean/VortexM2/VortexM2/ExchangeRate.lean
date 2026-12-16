import VortexM2.ExchangeVertical
import VortexM2.ExchangeTwoRate
import VortexM2.ExchangeThreeRate

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

structure Rate (P : ℝ → ℝ) (u v : ℝ) : Prop where
  measurable : Measurable P
  bounds : 0 ≤ v ∧ v ≤ u
  size : ∀ s ∈ Ioc (0:ℝ) Real.pi, |s*P s| ≤ v
  motion : ∀ s ∈ Ioc (0:ℝ) Real.pi, ∀ t ∈ Ioc (0:ℝ) Real.pi,
    |s*(P s-P t)| ≤ (u-v)*|t-s|

theorem rate_two (i : Dozen.Id) : Rate (Dozen.ratio i) 25600 165 := by
  refine ⟨(Fold.size2 i).meas,by constructor <;> norm_num,fun _ hs => (ratio_cap i hs).2,?_⟩
  intro s hs t ht
  exact (ratio_motion i hs ht).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem rate_three : Rate Solo.ratio 22 1 := by
  refine ⟨Fold.size3.meas,by constructor <;> norm_num,?_,?_⟩
  · intro s hs
    rw [mul_comm]
    exact (Fold.solo_le hs).trans (by norm_num)
  intro s hs t ht
  exact (solo_motion hs ht).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem Rate.supported (h : Rate P u v) (hm : 2 ≤ m) (hf : Ridge.Data F)
    (hs : s ∈ Ioc 0 Real.pi) (hr : 0 < r) (ht : Regular s t)
    (hc : Clip.excess s r (F s) t (F t) ≠ 0) :
    |changeWeight m F P s t| ≤ u*r := by
  have h1 := (support hs hr ht (F s) (F t)).2.resolve_right hc
  have h2 : |Margin.w m F t - Margin.w m F s| ≤ r := by
    rw [abs_sub_comm]
    exact (weight_diff hm (hf.range s hs).1 (hf.range t ht.1).1).trans
      (gap_height hs hr ht hc)
  have hh : |Margin.w m F s| ≤ 1 := by
    rw [abs_of_pos (show 0 < Margin.w m F s from Real.exp_pos _)]
    exact weight_le m (hf.range s hs).1
  rw [changeWeight,show s*(P s*Margin.w m F t-P t*Margin.w m F s) =
    (s*P s)*(Margin.w m F t-Margin.w m F s)+s*(P s-P t)*Margin.w m F s by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (s*P s),abs_mul _ (Margin.w m F s)]
  have h3 := mul_le_mul (h.size s hs) h2 (abs_nonneg _) h.bounds.1
  have h4 := (mul_le_of_le_one_right (abs_nonneg _) hh).trans
    ((h.motion s hs t ht.1).trans (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h.bounds.2)))
  linarith only [h3,h4]

end
end VortexM2.Exchange
